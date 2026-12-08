// 加速度から一歩を検出 → 一歩ごとに音を鳴らす（リバーブ付き）
// 音色は4種類：単音（サイン波） / 粒（ペンタトニックの短い音をいくつか） / 風切り音（バンドパスしたホワイトノイズ）
//             / 水面（sound/waterSurface.wav をグラニュラーでループし、動きに合わせて音量を上げる）
// p5.js v2 ＋ p5.sound（v0.4系） / スマホのブラウザで実行（HTTPS必須）

let started = false;
let starting = false;

// ---- 歩行検出 ----
const THRESH = 1.2;        // ピーク閾値 [m/s^2]（端末・持ち方で要調整）
const STRONG = 6;          // これ以上を「一番強い一歩」とみなす [m/s^2]
const MIN_INTERVAL = 280;  // 一歩の最短間隔 [ms]（二重検出防止）
let gravity = 9.8;         // 重力成分の推定（ゆっくり追従）
let smoothAcc = 0;         // 平滑化した動的加速度
let prev = 0, prev2 = 0;
let lastStep = 0;
let steps = 0;
let history = [];
let motionOK = false;      // モーションセンサーが使えるか

// ---- 音階 ----
const BASE_MIDI = 50;            // 一番低い音（60 = ド / C4）
const PENTA = [0, 2, 4, 7, 9];   // メジャーペンタトニック（ド レ ミ ソ ラ）
const OCTAVES = 3;               // 何オクターブの範囲から選ぶか
const NOTE_NAMES = ['C', 'C#', 'D', 'D#', 'E', 'F', 'F#', 'G', 'G#', 'A', 'A#', 'B'];
let lastNote = -1;
let noteLabel = '';

// ---- 音色の切り替え ----
let timbre = 'grain';      // 'mono' | 'grain' | 'noise' | 'water'
let soundOn = true;

// ---- 高さの調整（半音単位、UIのスライダーで変える） ----
let monoShift = 0;         // 単音を何半音ずらすか
let noiseShift = 0;        // ノイズのフィルタ周波数を何半音ずらすか
let waterShift = 0;        // 水面の音を何半音ずらすか

// ---- 単音（サイン波） ----
const MONO_GLIDE = 0.02;   // 音程が移るときのすべり [s]
// エンベロープ：立ち上がり, 減衰, 保持, 余韻 [s]
// （p5.sound v0.4 の play() は3番目の値を「保持の秒数」と「保持の音量」の両方に使う）
const MONO_ENV = [0.01, 0.12, 0.03, 0.25];
let mono;

// ---- 粒（ぽこぽこ） ----
const VOICES = 16;         // 同時に鳴らせる粒の数（発音器を使い回す）
const MIN_GRAINS = 2;      // 一歩で鳴る粒の数（一番弱い一歩）
const MAX_GRAINS = 7;      // 一歩で鳴る粒の数（一番強い一歩）
const SPREAD = 0.25;       // 粒がばらける時間幅 [s]
let voices = [];
let voiceIndex = 0;

// ---- ノイズ（風切り音） ----
// 一歩ごとに、フィルタが「ヒュッと上がって抜ける」
const F_START = 300;       // 鳴り始めの周波数 [Hz]
const F_PEAK_MIN = 400;    // 一番弱い一歩での頂点 [Hz]
const F_PEAK_MAX = 2000;   // 一番強い一歩での頂点 [Hz]
const F_END = 400;         // 抜け際の周波数 [Hz]
const NOISE_Q = 1.5;       // フィルタの鋭さ（大きいほど「ヒュー」と鋭くなる）
let noiseBuf;              // ホワイトノイズ（2秒分）。毎回ここから切り出して使う
let noiseBus;              // 風切り音をまとめてリバーブへ送る

// ---- 水面（グラニュラーでループ） ----
const WATER_FILE = 'sound/waterSurface.wav';
const GRAIN_LEN = 0.5;     // 1粒の長さ [s]
const GRAIN_OVERLAP = 0.1; // 前後の粒が重なる長さ [s]（この間でクロスフェード）
const GRAIN_HOP = GRAIN_LEN - GRAIN_OVERLAP; // 次の粒を鳴らすまでの間隔 [s]
// 音量は「一歩ごとの立ち上がり」と「動いている間の下地」の2つを足し合わせる
const STEP_VOL = 0.8;      // 一歩で立ち上がる音量（一番強い一歩）
const STEP_ATTACK = 0.01;  // 一歩の立ち上がりの時間 [s]
const STEP_DECAY = 0.12;   // 一歩の音が消えていく速さ（時定数）[s]（大きいほど長く残る）
const MOVE_VOL = 0.3;      // 動いている間の下地の音量（一番大きく動いたとき）
const MOVE_MIN = 0.3;      // これより小さい動きでは下地は無音 [m/s^2]
const MOVE_MAX = 3;        // これ以上の動きで下地が最大 [m/s^2]
let waterBuf = null;       // 読み込んだ音
let waterLoadError = false;
let stepGain;              // 一歩ごとに立ち上げる音量
let moveGain;              // 動きの大きさに追従する下地の音量
let waterPos = 0;          // 次の粒を音のどこから切り出すか [s]
let nextGrainTime = 0;     // 次の粒を鳴らす時刻 [s]
let waterTimer = null;
let fadeIn, fadeOut;       // 粒の立ち上がり・消え際のカーブ（音量が落ち込まないsin/cos）

// ---- リバーブ・全体 ----
const REVERB_SEC = 5.5;    // 残響の長さ [s]（初期値）
const REVERB_WET = 0.6;    // 原音と残響の比率（0 = 原音だけ, 1 = 残響だけ）（初期値）
const MASTER_VOL = 0.8;    // 全体の音量（初期値）
let reverb;
let reverbOn = true;
let reverbWet = REVERB_WET;
let masterGain;
let masterVol = MASTER_VOL;

function setup() {
  // キャンバスは画面上側（#stage）の大きさに合わせる
  const stage = document.getElementById('stage');
  const cnv = createCanvas(stage.clientWidth, stage.clientHeight);
  cnv.parent(stage);
  // パネルが出たときや画面の向きが変わったときに大きさを合わせ直す
  new ResizeObserver(fitCanvas).observe(stage);
  textAlign(CENTER, CENTER);
  setupSound();
  setupUI();
}

// ================= 開始 =================

async function start() {
  if (started || starting) return;
  starting = true;
  // iPhoneのマナーモード中でも鳴らす（Safari 16.4以降）
  if (navigator.audioSession) navigator.audioSession.type = 'playback';
  // 音の再生を有効にする（awaitより前、ユーザー操作の直後に呼ぶ）
  userStartAudio();

  motionOK = true;
  if (typeof DeviceMotionEvent !== 'undefined' &&
      typeof DeviceMotionEvent.requestPermission === 'function') {
    try {
      const res = await DeviceMotionEvent.requestPermission(); // iOS
      if (res !== 'granted') motionOK = false;
    } catch (e) {
      motionOK = false;
    }
  }
  if (motionOK) window.addEventListener('devicemotion', onMotion);

  started = true;
  updateWater();
  document.getElementById('startOverlay').hidden = true;
  document.getElementById('panel').hidden = false;
}

// アプリを切り替えて戻ってきたときなどに音が止まっていたら再開する
function ensureAudio() {
  userStartAudio();
}
document.addEventListener('visibilitychange', () => {
  if (document.visibilityState === 'visible' && started) ensureAudio();
});

// ================= 歩行検出 =================

function onMotion(e) {
  const a = e.accelerationIncludingGravity;
  if (!a || a.x === null) return;

  const accMag = Math.hypot(a.x, a.y, a.z);   // 向きに依存しないよう大きさを使う
  gravity += (accMag - gravity) * 0.02;       // ローパスで重力成分を推定
  const dyn = accMag - gravity;            // 動的成分（体の上下動）
  smoothAcc += (dyn - smoothAcc) * 0.3;       // 細かいノイズを軽く除去

  // 極大点かつ閾値超え かつ 前の一歩から十分経過 → 一歩
  const now = performance.now();
  if (prev > THRESH && prev > prev2 && prev >= smoothAcc &&
      now - lastStep > MIN_INTERVAL) {
    lastStep = now;
    steps++;
    playStep(prev);
  }
  prev2 = prev;
  prev = smoothAcc;
  waterMove();

  history.push(smoothAcc);
  if (history.length > 200) history.shift();
}

// ================= 音 =================

// p5.soundの部品は作った時点でスピーカーにつながっているので、
// いったん外してから順番につなぎ直す
function chain(...nodes) {
  for (let i = 0; i < nodes.length - 1; i++) {
    nodes[i].disconnect();
    nodes[i].connect(nodes[i + 1]);
  }
}

function setupSound() {
  // 全体の音量（ミュートにも使う）：リバーブ → masterGain → スピーカー
  const ctx = getAudioContext();
  masterGain = ctx.createGain();
  masterGain.gain.value = masterVol;
  masterGain.connect(ctx.destination);

  reverb = new p5.Reverb(REVERB_SEC);
  reverb.wet(REVERB_WET);
  reverb.disconnect();
  reverb.output.connect(masterGain);
  // p5.sound（内部はTone.js）は標準で0.1秒先に音を予約するので、
  // 着地と音がずれないように0にする
  reverb.node.context.lookAhead = 0;

  // --- 単音：サイン波 → エンベロープ → リバーブ ---
  {
    const osc = new p5.SinOsc();
    const env = new p5.Envelope(...MONO_ENV);
    chain(osc, env, reverb);
    osc.start();
    mono = { osc, env };
  }

  // --- 粒：三角波 → エンベロープ → ローパス → パン → リバーブ（VOICES個を使い回す） ---
  for (let i = 0; i < VOICES; i++) {
    const osc = new p5.TriOsc();
    const env = new p5.Envelope(0.005, 0.1, 0.15, 0.1);
    const lp = new p5.LowPass(3000);
    const pan = new p5.Panner();
    chain(osc, env, lp, pan, reverb);
    osc.start(); // 鳴らしっぱなしにして、エンベロープで音を出す
    voices.push({ osc, env, lp, pan });
  }

  // --- ノイズ：一歩ごとに Web Audio のノードを作る（ノイズ → バンドパス → 音量 → noiseBus → リバーブ） ---
  noiseBuf = makeNoise(ctx, 2);
  noiseBus = ctx.createGain();
  reverb.setInput(noiseBus);

  // --- 水面：粒（BufferSource → 粒ごとの音量） → stepGain と moveGain（並列） → リバーブ ---
  stepGain = ctx.createGain();
  moveGain = ctx.createGain();
  stepGain.gain.value = 0;
  moveGain.gain.value = 0;
  reverb.setInput(stepGain);
  reverb.setInput(moveGain);
  // 重なる部分で音量が落ち込まないよう、sin / cos のカーブでクロスフェードする
  const N = 64;
  fadeIn = new Float32Array(N);
  fadeOut = new Float32Array(N);
  for (let i = 0; i < N; i++) {
    const x = (i / (N - 1)) * (Math.PI / 2);
    fadeIn[i] = Math.sin(x);
    fadeOut[i] = Math.cos(x);
  }
  loadWater(ctx);
}

// sound/waterSurface.wav を読み込む
async function loadWater(ctx) {
  try {
    const res = await fetch(WATER_FILE);
    if (!res.ok) throw new Error(res.status);
    waterBuf = await ctx.decodeAudioData(await res.arrayBuffer());
    updateWater();
  } catch (e) {
    console.error('水面の音を読み込めません', e);
    waterLoadError = true;
  }
}

// 水面を選んでいるときだけ粒を鳴らし続ける
function updateWater() {
  if (timbre === 'water' && waterBuf && started) {
    if (!waterTimer) {
      nextGrainTime = getAudioContext().currentTime + 0.05;
      waterTimer = setInterval(scheduleGrains, 50);
    }
  } else if (waterTimer) {
    clearInterval(waterTimer);
    waterTimer = null;
    const t = getAudioContext().currentTime;
    for (const gn of [stepGain, moveGain]) {
      gn.gain.cancelScheduledValues(t);
      gn.gain.setTargetAtTime(0, t, 0.02);
    }
  }
}

// 0.2秒先までの粒を予約する（タイマーのずれがあっても途切れないように）
function scheduleGrains() {
  const now = getAudioContext().currentTime;
  if (nextGrainTime < now) nextGrainTime = now + 0.01; // 画面を離れていたときなど
  while (nextGrainTime < now + 0.2) {
    playWaterGrain(nextGrainTime);
    nextGrainTime += GRAIN_HOP;
  }
}

// 500msの粒を1つ鳴らす。再生速度でピッチを変え、切り出し位置は元の速さで進める
// （ピッチを変えても水の流れる速さは変わらない）
function playWaterGrain(t) {
  const ctx = getAudioContext();
  const rate = Math.pow(2, waterShift / 12);
  const span = GRAIN_LEN * rate;           // 元の音から読む長さ [s]
  if (waterPos + span > waterBuf.duration) waterPos = 0; // 最後まで来たら頭に戻る

  const src = ctx.createBufferSource();
  src.buffer = waterBuf;
  src.playbackRate.value = rate;

  const g = ctx.createGain();
  g.gain.value = 0;
  g.gain.setValueCurveAtTime(fadeIn, t, GRAIN_OVERLAP);
  g.gain.setValueCurveAtTime(fadeOut, t + GRAIN_LEN - GRAIN_OVERLAP, GRAIN_OVERLAP);

  src.connect(g);
  g.connect(stepGain);
  g.connect(moveGain);
  src.start(t, waterPos, span);
  waterPos += GRAIN_HOP;
}

// 一歩：検出した瞬間に音量を立ち上げ、すぐ消えていく
function waterStep(k) {
  const gn = stepGain.gain;
  const t = getAudioContext().currentTime;
  gn.cancelScheduledValues(t);
  gn.setValueAtTime(gn.value, t);
  gn.linearRampToValueAtTime(STEP_VOL * (0.4 + 0.6 * k), t + STEP_ATTACK);
  gn.setTargetAtTime(0, t + STEP_ATTACK, STEP_DECAY);
}

// 下地：加速度が届くたびに（フレームを待たずに）動きの大きさを音量にする
function waterMove() {
  if (timbre !== 'water' || !soundOn) return;
  const m = constrain(map(Math.abs(smoothAcc), MOVE_MIN, MOVE_MAX, 0, 1), 0, 1);
  moveGain.gain.setTargetAtTime(MOVE_VOL * m, getAudioContext().currentTime, 0.02);
}

// ホワイトノイズのバッファを作る
function makeNoise(ctx, sec) {
  const buf = ctx.createBuffer(1, ctx.sampleRate * sec, ctx.sampleRate);
  const d = buf.getChannelData(0);
  for (let i = 0; i < d.length; i++) d[i] = Math.random() * 2 - 1;
  return buf;
}

function midiToFreq(m) {
  return 440 * Math.pow(2, (m - 69) / 12);
}

function noteName(m) {
  return NOTE_NAMES[m % 12] + (Math.floor(m / 12) - 1);
}

// 音階からランダムに1音選ぶ（直前と同じ音は避ける）
function randomNote() {
  let n;
  do {
    const oct = Math.floor(Math.random() * OCTAVES);
    const deg = PENTA[Math.floor(Math.random() * PENTA.length)];
    n = BASE_MIDI + oct * 12 + deg;
  } while (n === lastNote);
  lastNote = n;
  return n;
}

// 一歩ぶんの音を、選んでいる音色で鳴らす
function playStep(strength) {
  if (!soundOn) return;
  // 踏み込みの強さを 0〜1 にする
  const k = constrain(map(strength, THRESH, STRONG, 0, 1), 0, 1);
  if (timbre === 'mono') playMono(k);
  else if (timbre === 'grain') playBurst(k);
  else if (timbre === 'noise') playNoise(k);
  else waterStep(k);
}

// --- 単音：一歩でサイン波を1音。強く踏むほど大きく ---
function playMono(k) {
  const midi = randomNote() + monoShift;
  mono.osc.freq(midiToFreq(midi), MONO_GLIDE);
  mono.osc.amp(0.25 + 0.35 * k, 0);
  mono.env.play();
  noteLabel = noteName(midi);
}

// --- 粒：一歩で短い音の粒をいくつか。強く踏むほど粒が多く、大きく、明るい ---
function playBurst(k) {
  const n = Math.round(MIN_GRAINS + (MAX_GRAINS - MIN_GRAINS) * k);
  const names = [];
  for (let i = 0; i < n; i++) {
    // 1粒目はすぐ鳴らし、残りは少しずつばらけて鳴らす
    const delay = i === 0 ? 0 : random(SPREAD);
    const midi = randomNote();
    setTimeout(() => playGrain(midi, k), delay * 1000);
    names.push(noteName(midi));
  }
  noteLabel = names.join(' ');
}

function playGrain(midi, k) {
  const v = voices[voiceIndex];
  voiceIndex = (voiceIndex + 1) % VOICES;

  v.osc.freq(midiToFreq(midi));
  v.osc.amp(0.15 + 0.25 * k, 0);         // 強く踏むほど大きく
  v.lp.freq(1500 + 5000 * k);            // 強く踏むほど明るく
  v.pan.pan(random(-0.8, 0.8));          // 左右にランダムに散らす
  v.env.releaseTime(random(0.05, 0.15)); // 余韻の長さを少しばらつかせる
  v.env.play();
}

// --- ノイズ：一歩ごとに風切り音。強く踏むほど大きく、長く、高くまで上がる ---
function playNoise(k) {
  const ctx = getAudioContext();
  const t = ctx.currentTime;
  const dur = 0.3 + 0.15 * k;

  const src = ctx.createBufferSource();
  src.buffer = noiseBuf;

  const bp = ctx.createBiquadFilter();
  bp.type = 'bandpass';
  bp.Q.value = NOISE_Q;
  // 高さの調整：3つの周波数を同じ比率でまとめてずらす（12半音 = 2倍）
  const r = Math.pow(2, noiseShift / 12);
  const fTop = F_PEAK_MIN + (F_PEAK_MAX - F_PEAK_MIN) * k;
  bp.frequency.setValueAtTime(F_START * r, t);
  bp.frequency.exponentialRampToValueAtTime(fTop * r, t + dur * 0.4); // ヒュッと上がって
  bp.frequency.exponentialRampToValueAtTime(F_END * r, t + dur);      // 抜ける

  const g = ctx.createGain();
  g.gain.setValueAtTime(0.0001, t);
  g.gain.exponentialRampToValueAtTime(0.2 + 0.6 * k, t + dur * 0.35);
  g.gain.exponentialRampToValueAtTime(0.0001, t + dur);

  src.connect(bp).connect(g).connect(noiseBus);
  src.start(t, Math.random() * 1.4); // 毎回ノイズの切り出し位置を変える
  src.stop(t + dur + 0.05);
  noteLabel = '~ whoosh';
}

// ---- 全体の音量・リバーブ ----
function applyMaster() {
  const t = getAudioContext().currentTime;
  masterGain.gain.setTargetAtTime(soundOn ? masterVol : 0, t, 0.02);
}

function applyReverbMix() {
  reverb.wet(reverbOn ? reverbWet : 0);  // OFFのときは原音だけ
}

// ================= 操作パネル =================

function setupUI() {
  const $ = (id) => document.getElementById(id);

  $('startBtn').addEventListener('click', start);

  // 音 ON / OFF
  $('soundBtn').addEventListener('click', (e) => {
    ensureAudio();
    soundOn = !soundOn;
    e.currentTarget.classList.toggle('on', soundOn);
    e.currentTarget.textContent = soundOn ? '音 ON' : '音 OFF';
    applyMaster();
  });

  // テスト：歩かなくても一歩ぶん鳴らす
  $('testBtn').addEventListener('click', () => {
    ensureAudio();
    playStep(THRESH + (STRONG - THRESH) * random(0.3, 0.9));
  });

  // 音色の切り替え
  const segButtons = document.querySelectorAll('#timbreSeg button');
  segButtons.forEach((btn) => {
    btn.addEventListener('click', () => {
      ensureAudio();
      timbre = btn.dataset.timbre;
      segButtons.forEach((b) => b.classList.toggle('on', b === btn));
      noteLabel = timbre !== 'water' ? '' : waterLoadError ? '水面の音を読み込めません' : '≈ water';
      updateWater();
    });
  });

  // 高さ（単音・ノイズ・水面）：半音単位
  const signed = (n) => (n > 0 ? '+' + n : n < 0 ? '−' + -n : '0');
  const monoPitch = $('monoPitchSlider');
  const noisePitch = $('noisePitchSlider');
  const waterPitch = $('waterPitchSlider');
  const showPitch = () => {
    $('monoPitchVal').textContent = signed(monoShift);
    $('noisePitchVal').textContent = signed(noiseShift);
    $('waterPitchVal').textContent = signed(waterShift);
  };
  waterPitch.addEventListener('input', () => {
    waterShift = parseInt(waterPitch.value, 10);
    showPitch();
  });
  monoPitch.addEventListener('input', () => {
    monoShift = parseInt(monoPitch.value, 10);
    showPitch();
  });
  noisePitch.addEventListener('input', () => {
    noiseShift = parseInt(noisePitch.value, 10);
    showPitch();
  });
  showPitch();

  // 音量
  const vol = $('volSlider');
  vol.value = MASTER_VOL;
  const showVol = () => ($('volVal').textContent = Math.round(vol.value * 100) + '%');
  vol.addEventListener('input', () => {
    masterVol = parseFloat(vol.value);
    showVol();
    applyMaster();
  });
  showVol();

  // リバーブ ON / OFF
  const revLen = $('revLenSlider');
  const revMix = $('revMixSlider');
  $('revBtn').addEventListener('click', (e) => {
    ensureAudio();
    reverbOn = !reverbOn;
    e.currentTarget.classList.toggle('on', reverbOn);
    e.currentTarget.textContent = reverbOn ? 'ON' : 'OFF';
    revLen.disabled = revMix.disabled = !reverbOn;
    applyReverbMix();
  });

  // 残響の長さ：残響を作り直す処理が重いので、指を離したとき（change）に反映する
  revLen.value = REVERB_SEC;
  const showLen = () => ($('revLenVal').textContent = parseFloat(revLen.value).toFixed(1) + ' 秒');
  revLen.addEventListener('input', showLen);
  revLen.addEventListener('change', () => reverb.set(parseFloat(revLen.value)));
  showLen();

  // 原音と残響の比率
  revMix.value = REVERB_WET;
  const showMix = () => {
    const w = Math.round(revMix.value * 100);
    $('revMixVal').textContent = (100 - w) + ' : ' + w;
  };
  revMix.addEventListener('input', () => {
    reverbWet = parseFloat(revMix.value);
    showMix();
    applyReverbMix();
  });
  showMix();
}

// ================= 表示 =================

function draw() {
  background(20);
  if (!started) return;

  const h = height;

  // 上から：歩数 → 音名 → 波形（文字は固定の位置、波形は残りの高さに合わせる）
  fill(255);
  noStroke();
  textSize(40);
  text(steps, width / 2, 34);
  textSize(13);
  text('steps', width / 2, 62);
  textSize(18);
  text(noteLabel, width / 2, 88);

  const top = 110;                    // 波形を描く範囲の上端
  const area = max(h - top - 8, 40);  // 波形を描く範囲の高さ

  if (!motionOK) {
    textSize(14);
    fill(255, 160, 160);
    text('モーションセンサーが使えません\n（テストボタンで音を確認できます）', width / 2, top + area * 0.4);
    return;
  }

  // 動的加速度の波形と閾値ライン
  const cy = top + area * 0.7;
  const sc = constrain(area * 0.09, 4, 20); // 1 m/s^2 あたりのピクセル（範囲の高さに合わせる）
  stroke(255, 80, 80);
  line(0, cy - THRESH * sc, width, cy - THRESH * sc);
  stroke(255, 120);
  line(0, cy, width, cy);
  noFill();
  stroke(120, 200, 255);
  beginShape();
  for (let i = 0; i < history.length; i++) {
    // 画面からはみ出さないように上下を制限する
    vertex(map(i, 0, 199, 0, width), constrain(cy - history[i] * sc, top, h - 2));
  }
  endShape();
}

function fitCanvas() {
  const stage = document.getElementById('stage');
  const w = stage.clientWidth, h = stage.clientHeight;
  if (w > 0 && h > 0 && (w !== width || h !== height)) resizeCanvas(w, h);
}

function windowResized() {
  fitCanvas();
}