'use strict';
{
/* ---------- basics ---------- */
const SR = 48000, MAX = 360, BUCKET = 2048;           // session rate, longest song (s), waveform bucket
const $ = s => document.querySelector(s);
const clamp = (v, a, b) => Math.min(b, Math.max(a, v));
const esc = s => String(s).replace(/[&<>"']/g, c => '&#' + c.charCodeAt(0) + ';');
const db2g = d => 10 ** (d / 20);
const faderGain = v => v <= 0 ? 0 : (v / .75) ** 2.5;   // .75 of travel = 0 dB, top = +6 dB
const wait = ms => new Promise(r => setTimeout(r, ms));
const framed = (() => { try { return self !== top; } catch { return true; } })();

const newTrack = i => ({ name: '', gain: 0, drive: 0, comp: 0, low: 0, mid: 0, high: 0, pan: 0, send: 0, vol: .75, mute: false, solo: false, input: 1, nudge: 0 });
const newSession = n => ({
  id: Date.now().toString(36) + Math.random().toString(36).slice(2, 6), name: 'New song', updated: Date.now(),
  tracks: Array.from({ length: n }, (_, i) => newTrack(i)),
  fx: { time: .34, fb: .35, echo: .6, verb: .45 }, master: { push: .2, tone: 0, level: .75 },
  bpm: 100, click: false, count: true, speed: 0, loop: { on: false, a: 0, b: 0 }
});
let S = newSession(4), bufs = [], peaks = [], sel = 0, tab = 'track', undo = null, busy = false;
const speed = () => 2 ** (S.speed / 12);
const songEnd = () => Math.max(0, ...bufs.map((b, i) => b ? b.duration + S.tracks[i].nudge / 1000 : 0));

/* ---------- audio graph: identical for live playback and export ---------- */
function curve(fn) { const n = 4097, c = new Float32Array(n); for (let i = 0; i < n; i++) c[i] = fn((i / (n - 1) * 2 - 1) * 4); return c; }
const sat = curve(x => { const a = Math.abs(x); return Math.sign(x) * (a < .5 ? a : .5 + .9 * Math.tanh((a - .5) / .9)); });
const ceiling = curve(x => { const a = Math.abs(x); return Math.sign(x) * (a < .7 ? a : .7 + .28 * Math.tanh((a - .7) / .28)); });
const driveCurve = d => { if (d < .005) return curve(x => x); const k = 1 + d * 11, norm = Math.tanh(k * .5) / .5; return curve(x => x * (1 - d) + d * Math.tanh(k * (x + .08 * d)) / norm - d * Math.tanh(k * .08 * d) / norm); };
const G_ = (c, v = 1) => { const g = c.createGain(); g.gain.value = v; return g; };
const filt = (c, type, f, q) => { const b = c.createBiquadFilter(); b.type = type; b.frequency.value = f; if (q) b.Q.value = q; return b; };
const chain = (...n) => { for (let i = 1; i < n.length; i++) n[i - 1].connect(n[i]); return n[n.length - 1]; };
function shaper(c, crv, over) { const pre = G_(c, .25), w = c.createWaveShaper(); w.curve = crv; w.oversample = over; pre.connect(w); return { pre, w }; }

function makeStrip(c) {
  const s = { tape: G_(c), in: G_(c), sh: shaper(c, driveCurve(0), '2x'), low: filt(c, 'lowshelf', 120), mid: filt(c, 'peaking', 900, .8), high: filt(c, 'highshelf', 6500), comp: c.createDynamicsCompressor(), fader: G_(c), pan: c.createStereoPanner(), send: G_(c, 0), drive: 0 };
  s.comp.attack.value = .008; s.comp.release.value = .16;
  chain(s.tape, s.in, s.sh.pre); chain(s.sh.w, s.low, s.mid, s.high, s.comp, s.fader, s.pan, s.send);
  return s;
}
function makeFx(c) {
  const f = { in: G_(c), delay: c.createDelay(2), fb: G_(c), echo: G_(c), verb: G_(c), out: G_(c) };
  const lp = filt(c, 'lowpass', 3200), hp = filt(c, 'highpass', 160), sh = shaper(c, sat, 'none');
  chain(f.in, f.delay, lp, hp, sh.pre); chain(sh.w, f.fb, f.delay); chain(sh.w, f.echo, f.out);
  const wow = c.createOscillator(), depth = G_(c, .0006); wow.frequency.value = .7; chain(wow, depth); depth.connect(f.delay.delayTime); wow.start();
  const conv = c.createConvolver(), n = Math.round(c.sampleRate * 2.2), ir = c.createBuffer(2, n, c.sampleRate);
  let seed = 7; const rnd = () => ((seed = seed * 16807 % 2147483647) / 1073741823.5) - 1;
  for (let ch = 0; ch < 2; ch++) { const d = ir.getChannelData(ch); let y = 0; for (let i = 0; i < n; i++) { const t = i / c.sampleRate, a = .55 * Math.exp(-t * 1.6) + .06; y += a * (rnd() - y); d[i] = y * Math.exp(-t * 3) * Math.min(1, t / .012); } }
  conv.buffer = ir; f.in.connect(conv); chain(sh.w, G_(c, .4), conv); chain(conv, f.verb, f.out);
  return f;
}
function makeMaster(c) {
  const m = { in: G_(c), push: G_(c), s1: shaper(c, sat, '2x'), low: filt(c, 'lowshelf', 250), high: filt(c, 'highshelf', 3500), comp: c.createDynamicsCompressor(), level: G_(c), s2: shaper(c, ceiling, 'none') };
  m.comp.attack.value = .02; m.comp.release.value = .22; m.comp.knee.value = 8;
  chain(m.in, m.push, m.s1.pre); chain(m.s1.w, m.low, m.high, m.comp, m.level, m.s2.pre); m.out = m.s2.w;
  return m;
}
const put = (c, p, v, now) => now ? (p.value = v) : p.setTargetAtTime(v, c.currentTime, .015);
function applyStrip(c, s, t, on, now) {
  put(c, s.in.gain, db2g(t.gain), now);
  if (s.drive !== t.drive) { s.sh.w.curve = null; s.sh.w.curve = driveCurve(t.drive); s.drive = t.drive; }
  put(c, s.low.gain, t.low, now); put(c, s.mid.gain, t.mid, now); put(c, s.high.gain, t.high, now);
  s.comp.threshold.value = -36 * t.comp; s.comp.ratio.value = 1 + 5 * t.comp; s.comp.knee.value = 10 * t.comp;
  put(c, s.fader.gain, on ? faderGain(t.vol) : 0, now); put(c, s.pan.pan, t.pan, now); put(c, s.send.gain, t.send ** 1.5, now);
}
function applyBus(c, f, m, now) {
  put(c, f.delay.delayTime, S.fx.time, now); put(c, f.fb.gain, S.fx.fb * .95, now); put(c, f.echo.gain, S.fx.echo, now); put(c, f.verb.gain, S.fx.verb * 1.6, now);
  const p = S.master.push;
  put(c, m.push.gain, db2g(p * 14), now); put(c, m.low.gain, -S.master.tone * 5, now); put(c, m.high.gain, S.master.tone * 5, now);
  m.comp.threshold.value = -20 * p; m.comp.ratio.value = 1 + 3 * p; put(c, m.level.gain, faderGain(S.master.level), now);
}
const audible = i => { const t = S.tracks[i]; return S.tracks.some(x => x.solo) ? t.solo : !t.mute; };

/* offline render, used for mix, stems and merging */
async function render({ list, master, fx, spd = 1, tail = 2.5, flat = false }) {
  const end = Math.max(.1, ...list.map(i => bufs[i] ? bufs[i].duration + S.tracks[i].nudge / 1000 : 0));
  const lat = master ? LAT.full : LAT.strip, skip = Math.round(lat * SR), n = Math.ceil((end / spd + tail) * SR);
  const c = new OfflineAudioContext(2, n + skip, SR), m = makeMaster(c), f = makeFx(c), out = master ? m.in : c.destination;
  applyBus(c, f, m, true); if (master) m.out.connect(c.destination); if (fx) f.out.connect(out);
  for (const i of list) {
    const b = bufs[i]; if (!b) continue;
    const s = makeStrip(c), src = c.createBufferSource(), nd = S.tracks[i].nudge / 1000;
    applyStrip(c, s, S.tracks[i], true, true); s.pan.connect(out); if (fx) s.send.connect(f.in);
    src.buffer = b; src.playbackRate.value = spd; src.connect(s.tape); src.start(Math.max(0, nd) / spd, Math.max(0, -nd));
  }
  const r = await c.startRendering();
  return [r.getChannelData(0).subarray(skip), r.getChannelData(1).subarray(skip)];
}
/* the compressors look ahead a few ms: measure it so exports, merges and the click stay aligned */
const LAT = { strip: .006, full: .012 };
async function measureLat() {
  for (const k of ['strip', 'full']) {
    const c = new OfflineAudioContext(1, 4800, SR), s = makeStrip(c), src = c.createBufferSource(), b = c.createBuffer(1, 8, SR);
    b.getChannelData(0)[0] = .3; src.buffer = b; src.connect(s.tape); applyStrip(c, s, newTrack(), true, true);
    if (k === 'full') { const m = makeMaster(c); s.pan.connect(m.in); m.out.connect(c.destination); } else s.pan.connect(c.destination);
    src.start(0); const d = (await c.startRendering()).getChannelData(0); let bi = 0;
    for (let i = 1; i < d.length; i++) if (Math.abs(d[i]) > Math.abs(d[bi])) bi = i;
    if (bi < 2400) LAT[k] = bi / SR;
  }
  if (E) E.clickDelay.delayTime.value = LAT.full;
}

/* ---------- live engine ---------- */
let ctx = null, E = null, mic = null;
const session = t => { try { navigator.audioSession.type = t; } catch {} };
async function recorderNode(c, onChunk) {
  let node;
  if (c.audioWorklet) {
    if (!c._rec) c._rec = (async () => {
      try { await c.audioWorklet.addModule('recorder.js'); }
      catch { const t = await (await fetch('recorder.js')).text(); await c.audioWorklet.addModule(URL.createObjectURL(new Blob([t], { type: 'text/javascript' }))); }
    })();
    try { await c._rec; node = new AudioWorkletNode(c, 'recorder', { numberOfInputs: 1, numberOfOutputs: 1, outputChannelCount: [1] }); node.port.onmessage = e => onChunk(e.data); } catch {}
  }
  if (!node) { // very old or locked-down browsers
    node = c.createScriptProcessor(2048, 2, 1);
    node.onaudioprocess = e => { const b = e.inputBuffer; onChunk({ f: Math.round(e.playbackTime * c.sampleRate) - 2048, a: b.getChannelData(0).slice(), b: b.getChannelData(1).slice(), stereo: true }); };
  }
  chain(node, G_(c, 0), c.destination);
  return node;
}
function buildLive() {
  ctx = new (self.AudioContext || self.webkitAudioContext)({ latencyHint: 'interactive' });
  const c = ctx, strips = S.tracks.map(() => makeStrip(c)), f = makeFx(c), m = makeMaster(c);
  E = { strips, f, m, meters: [], out: c.createAnalyser(), click: G_(c), clickDelay: c.createDelay(.2) };
  strips.forEach(s => { const a = c.createAnalyser(); a.fftSize = 1024; s.pan.connect(m.in); s.send.connect(f.in); s.high.connect(a); E.meters.push(a); });
  f.out.connect(m.in); chain(m.out, E.out); m.out.connect(c.destination); E.out.fftSize = 2048;
  E.clickDelay.delayTime.value = LAT.full; chain(E.click, E.clickDelay, c.destination);
  applyAll(true);
  c.onstatechange = () => { if (c === ctx && c.state === 'interrupted' && T.on) stop(); };
}
function applyAll(now) {
  if (!E || E.strips.length !== S.tracks.length) return;
  E.strips.forEach((s, i) => applyStrip(ctx, s, S.tracks[i], audible(i), now)); applyBus(ctx, E.f, E.m, now);
}
function dropCtx() { if (ctx) { const c = ctx; ctx = E = null; c.close().catch(() => {}); } }
async function ready() {   // iOS sometimes hands back a dead context after the app was in the background: rebuild it
  if (!mic) session('playback');
  if (!ctx || ctx.state === 'closed') buildLive();
  for (let k = 0; k < 2; k++) {
    ctx.resume().catch(() => {});
    const t = ctx.currentTime; for (let i = 0; i < 30 && !(ctx.state === 'running' && ctx.currentTime > t); i++) await wait(20);
    if (ctx.state === 'running' && ctx.currentTime > t) return;
    if (k || mic) break; dropCtx(); buildLive();
  }
  if (ctx.state !== 'running') throw new Error('Audio could not start. Close the app, open it again and press Play.');
}

/* microphone */
const prefs = (() => { try { return JSON.parse(localStorage.woodshed || '{}'); } catch { return {}; } })();
const savePrefs = () => { try { localStorage.woodshed = JSON.stringify(prefs); } catch {} };
async function openMic() {
  if (mic) return;
  if (T.on) await stop();
  if (!navigator.mediaDevices?.getUserMedia) throw new Error('This page has no microphone access. It needs an https address.');
  session('play-and-record');
  const audio = { echoCancellation: false, noiseSuppression: false, autoGainControl: false, channelCount: { ideal: 2 } };
  if (prefs.device) audio.deviceId = { ideal: prefs.device };
  let stream;
  try { stream = await navigator.mediaDevices.getUserMedia({ audio }); }
  catch (e) {
    session('playback');
    throw new Error(e.name === 'NotFoundError' ? 'No microphone found.' : framed ? 'The microphone is off here. Allow it if asked, and open this page in Safari, because the Claude app cannot record.' : 'The microphone is blocked. Allow it in Settings > Apps > Safari > Microphone, then try again.');
  }
  dropCtx(); buildLive();               // new context so it matches the rate the hardware switched to
  mic = { stream, chunks: [], keep: false, last: 0 };
  await ready();
  mic.src = ctx.createMediaStreamSource(stream); mic.split = G_(ctx); mic.src.connect(mic.split);
  mic.level = ctx.createAnalyser(); mic.level.fftSize = 1024; mic.src.connect(mic.level);
  mic.node = await recorderNode(ctx, d => { if (!mic) return; mic.last = d.f + d.a.length; if (mic.keep) mic.chunks.push(d); });
  mic.src.connect(mic.node);
  stream.getAudioTracks()[0].onended = () => { if (mic?.stream === stream) { if (T.rec) stop(); closeMic(); arm.clear(); drawMix(); toast('The microphone was disconnected.'); } };
  monitor();
}
function closeMic() { if (!mic) return; mic.stream.getTracks().forEach(t => t.stop()); try { mic.src.disconnect(); mic.split.disconnect(); } catch {} mic = null; session('playback'); }
function monitor() { if (!mic) return; mic.split.disconnect(); if (prefs.monitor) arm.forEach(i => mic.split.connect(E.strips[i].in)); }
const arm = new Set();
async function toggleArm(i) {
  if (T.rec) return;
  if (arm.has(i)) { arm.delete(i); if (!arm.size && !T.on) closeMic(); }
  else { arm.add(i); try { await openMic(); } catch (e) { arm.delete(i); toast(e.message); } }
  monitor(); drawMix();
}
/* time between a sound leaving the app and coming back through the mic */
const trip = () => prefs.sync ?? clamp((ctx?.outputLatency || ctx?.baseLatency || .012) + .012 + LAT.full, .01, .3);

/* ---------- transport ---------- */
const T = { on: false, pos: 0, passes: [], rec: null, cap: null };
const looping = () => S.loop.on && S.loop.b - S.loop.a > .2;
function position() {
  if (!T.on || !ctx) return T.pos;
  const now = ctx.currentTime; let p = T.passes[0]; for (const q of T.passes) if (q.t0 <= now) p = q;
  return p ? p.p0 + Math.max(0, now - p.t0) * speed() : T.pos;
}
const timeOf = (p, pos) => p.t0 + (pos - p.p0) / speed();
function startPass(t0, p0, end) {
  const sp = speed(), srcs = [];
  bufs.forEach((b, i) => {
    if (!b) return; const nd = S.tracks[i].nudge / 1000; let off = p0 - nd, when = t0;
    if (off < 0) { when -= off / sp; off = 0; }
    if (off >= b.duration) return; const dur = end == null ? null : end - nd - off; if (dur !== null && dur <= 0) return;
    const s = ctx.createBufferSource(); s.buffer = b; s.playbackRate.value = sp; s.connect(E.strips[i].tape);
    dur === null ? s.start(when, off) : s.start(when, off, dur); srcs.push(s);
  });
  T.passes.push({ t0, p0, end, srcs, beat: Math.ceil(p0 * S.bpm / 60 - 1e-6) });
}
function tick(t, accent) {
  const o = ctx.createOscillator(), g = G_(ctx, 0); o.frequency.value = accent ? 1760 : 1175; chain(o, g, E.click);
  g.gain.setValueAtTime(accent ? .5 : .32, t); g.gain.exponentialRampToValueAtTime(.001, t + .045); o.start(t); o.stop(t + .05);
}
let timer = 0;
function start(pos, { lead = 0, loop = looping() } = {}) {
  T.on = true; T.passes = []; T.loop = loop;
  if (loop && (pos >= S.loop.b || pos < S.loop.a)) pos = S.loop.a;
  const beat = 60 / S.bpm / speed(), t0 = ctx.currentTime + .12 + lead * beat;
  for (let k = 0; k < lead; k++) tick(t0 - (lead - k) * beat, k % 4 === 0);
  startPass(t0, pos, loop ? S.loop.b : null); T.pos = pos; T.t0 = t0;
  clearInterval(timer); timer = setInterval(pump, 40); pump();
  navigator.wakeLock?.request('screen').then(w => { if (T.on) T.lock = w; else w.release(); }).catch(() => {});
}
function pump() {
  if (!T.on || !ctx) return; const now = ctx.currentTime, last = T.passes.at(-1);
  if (T.loop && last.end != null) { const e = timeOf(last, last.end); if (e - now < .35) startPass(Math.max(e, now), S.loop.a, S.loop.b); }
  if (S.click && !T.cap) for (const p of T.passes) for (;;) { const q = p.beat * 60 / S.bpm, t = timeOf(p, q); if (t > now + .3 || (p.end != null && q >= p.end - 1e-4)) break; if (t >= now - .02) tick(Math.max(t, now), p.beat % 4 === 0); p.beat++; }
  if (T.passes.length > 1 && T.passes[1].t0 < now - .5) T.passes.shift();
  if (T.rec?.to && now >= T.rec.to + .1) return void stop();
  const p = position();
  if (p >= MAX) { stop(); toast('Reached the 6 minute limit.'); }
  else if (!T.rec && !T.loop && p > songEnd() + (T.cap ? 2.5 : .4) && now > T.t0 + .3) stop(true);
}
async function play() {
  if (busy) return; if (T.on) return stop();
  try { await ready(); } catch (e) { return toast(e.message); }
  if (!T.on) start(T.pos >= songEnd() - .05 && !looping() ? 0 : T.pos); keys();
}
async function stop(ended) {
  if (!T.on) return; const at = ctx.currentTime, rec = T.rec, cap = T.cap; T.pos = ended ? 0 : clamp(position(), 0, MAX);
  T.on = false; clearInterval(timer); T.lock?.release().catch(() => {}); T.lock = null;
  T.passes.forEach(p => p.srcs.forEach(s => { try { s.stop(); } catch {} })); T.passes = [];
  E.click.gain.setValueAtTime(0, at); const c = ctx, e = E; setTimeout(() => { if (c === ctx) e.click.gain.setValueAtTime(1, c.currentTime); }, 400);
  E.strips.forEach(s => { s.tape.gain.cancelScheduledValues(0); s.tape.gain.value = 1; });
  if (rec) { T.pos = rec.region ? S.loop.a : rec.p; await endRec(rec.to ? Math.min(rec.to, at) : at); }
  if (cap) { T.cap = null; finishCapture(cap); }
  keys(); drawTape();
}
/* recording: Record from stop, Record while playing (punch in), Record again (punch out) */
async function record() {
  if (busy || T.cap) return;
  if (T.rec) { if (T.rec.region || ctx.currentTime < T.rec.from) return stop(); const at = ctx.currentTime; E.strips.forEach((s, i) => T.rec.list.includes(i) && s.tape.gain.setValueAtTime(1, at)); return endRec(at); }
  if (!arm.size) { arm.add(sel); drawMix(); }
  if (!mic) { try { await openMic(); } catch (e) { arm.clear(); drawMix(); return toast(e.message); } drawMix(); }
  if (T.on && T.loop) await stop();
  try { await ready(); } catch (e) { return toast(e.message); }
  const list = [...arm], region = looping(); let from, p, to = null;
  if (T.on) { from = ctx.currentTime + .01; p = position() + .01 * speed(); }
  else {
    if (T.pos >= MAX - 1) T.pos = 0;
    p = region ? S.loop.a : T.pos; const roll = region ? Math.min(p, 240 / S.bpm) : 0;
    start(p - roll, { lead: S.count ? 4 : 0, loop: false }); from = T.t0 + roll / speed();
    if (region) to = from + (S.loop.b - p) / speed();
  }
  mic.chunks = []; mic.keep = true;
  T.rec = { from, p, to, list, region, spd: speed() };
  list.forEach(i => { const g = E.strips[i].tape.gain; g.setValueAtTime(0, from); if (to) g.setValueAtTime(1, to); });
  keys(); if (tab === 'setup') drawPanel();
}
async function endRec(to) {
  const r = T.rec; if (!r) return; T.rec = null; busy = true; keys();
  const L = trip(), sr = ctx.sampleRate;
  for (let i = 0; i < 100 && mic && mic.last < (to + L) * sr; i++) await wait(20);
  const ch = mic ? mic.chunks : []; if (mic) { mic.keep = false; mic.chunks = []; }
  const f0 = Math.round((r.from + L) * sr), n = Math.round((to - r.from) * sr);
  if (n > sr * .1 && ch.length) {
    const a = new Float32Array(n), b = new Float32Array(n); let st = false, pk = 0;
    for (const c of ch) { const o = c.f - f0, s = Math.max(0, -o), e = Math.min(c.a.length, n - o); if (e > s) { a.set(c.a.subarray(s, e), o + s); b.set(c.b.subarray(s, e), o + s); st ||= c.stereo; } }
    for (let i = 0; i < n; i++) { const v = Math.abs(a[i]); if (v > pk) pk = v; }
    snapshot(r.list);
    for (const i of r.list) { const k = S.tracks[i].input, src = k === 3 && st ? [a, b] : k === 2 ? [b] : [a]; writeTake(i, src.map(x => resample(x, r.spd * SR / sr)), r.p); }
    toast(pk < .002 ? 'That take is silent. Check the microphone.' : pk > .985 ? 'Recorded, but the input clipped. Move back or play softer.' : prefs.sync == null && bufs.filter(Boolean).length > r.list.length ? 'Recorded. If it sounds late, run the sync check in Setup.' : 'Recorded.');
  }
  busy = false; if (!arm.size && !T.on) closeMic(); keys(); drawAll();
}
function resample(x, ratio) {     // cubic; output length = input * ratio
  if (Math.abs(ratio - 1) < 1e-7) return x; const n = Math.round(x.length * ratio), y = new Float32Array(n), N = x.length - 1;
  for (let i = 0; i < n; i++) { const p = i / ratio, j = Math.floor(p), t = p - j, a = x[Math.max(0, j - 1)], b = x[Math.min(N, j)], c = x[Math.min(N, j + 1)], d = x[Math.min(N, j + 2)]; y[i] = b + .5 * t * (c - a + t * (2 * a - 5 * b + 4 * c - d + t * (3 * (b - c) + d - a))); }
  return y;
}
const mkbuf = chs => { const b = new AudioBuffer({ length: Math.max(1, chs[0].length), numberOfChannels: chs.length, sampleRate: SR }); chs.forEach((c, k) => b.copyToChannel(c, k)); return b; };
function writeTake(i, take, pos) {
  const old = bufs[i]; let at = Math.round((pos - S.tracks[i].nudge / 1000) * SR);
  if (at < 0) { take = take.map(t => t.subarray(-at)); at = 0; }
  const n = take[0].length, len = Math.min(MAX * SR, Math.max(old?.length || 0, at + n)), nc = Math.max(old?.numberOfChannels || 1, take.length), F = 384; // 8 ms crossfades
  const out = []; for (let c = 0; c < nc; c++) {
    const d = new Float32Array(len), t = take[Math.min(c, take.length - 1)]; if (old) d.set(old.getChannelData(Math.min(c, old.numberOfChannels - 1)));
    for (let k = 0; k < n && at + k < len; k++) { const g = Math.min(1, k / F, (n - 1 - k) / F); d[at + k] = t[k] * g + d[at + k] * (1 - g); }
    out.push(d);
  }
  setBuf(i, mkbuf(out));
}
function setBuf(i, b, save = true) {
  bufs[i] = b; if (!b) peaks[i] = null; else {
    const d = b.getChannelData(0), n = Math.ceil(d.length / BUCKET), p = new Float32Array(n);
    for (let k = 0; k < n; k++) { let m = 0; for (let j = k * BUCKET, e = Math.min(d.length, j + BUCKET); j < e; j += 2) { const v = d[j] < 0 ? -d[j] : d[j]; if (v > m) m = v; } p[k] = m; }
    peaks[i] = p;
  }
  if (save) { saveAudio(i); touch(); }
}
function snapshot(list) { undo = list.map(i => ({ i, b: bufs[i] || null, t: { ...S.tracks[i] } })); $('#undo').disabled = false; $('#undo').textContent = 'Undo'; }
function doUndo() {
  if (!undo || T.rec || busy) return; if (T.on) stop();
  undo = undo.map(u => { const cur = { i: u.i, b: bufs[u.i] || null, t: { ...S.tracks[u.i] } }; Object.assign(S.tracks[u.i], u.t); setBuf(u.i, u.b); return cur; });
  $('#undo').textContent = $('#undo').textContent === 'Undo' ? 'Redo' : 'Undo'; applyAll(); drawAll();
}

/* sync check: play short chirps, find them in the mic signal */
async function syncCheck() {
  if (T.on || busy) return; busy = true; toast('Listening to six chirps. Keep the room quiet.', 6000);
  const had = arm.size;
  try {
    await openMic(); await ready(); const sr = ctx.sampleRate, n = Math.round(sr * .012), ch = new Float32Array(n);
    for (let i = 0; i < n; i++) { const t = i / sr; ch[i] = Math.sin(2 * Math.PI * (1500 * t + 3500 / .012 / 2 * t * t)) * Math.sin(Math.PI * i / n); }
    const b = ctx.createBuffer(1, n, sr); b.copyToChannel(ch, 0); mic.split.disconnect(); mic.chunks = []; mic.keep = true;
    const t0 = ctx.currentTime + .4; for (let k = 0; k < 6; k++) { const s = ctx.createBufferSource(); s.buffer = b; s.connect(E.click); s.start(t0 + k * .5); }
    await wait(3700); const cs = mic.chunks; mic.keep = false; mic.chunks = []; const got = [];
    for (let k = 0; k < 6; k++) {
      const f0 = Math.round((t0 + k * .5) * sr), W = Math.round(sr * .42), x = new Float32Array(W + n);
      for (const c of cs) for (let j = 0, o = c.f - f0; j < c.a.length; j++) if (o + j >= 0 && o + j < x.length) x[o + j] = c.a[j];
      let best = 0, at = 0, sum = 0; for (let l = 0; l < W; l++) { let v = 0; for (let j = 0; j < n; j++) v += x[l + j] * ch[j]; v = Math.abs(v); sum += v; if (v > best) { best = v; at = l; } }
      if (best > 8 * sum / W && best > 1e-5) got.push(at / sr);
    }
    got.sort((a, b) => a - b); const med = got[got.length >> 1];
    if (got.length < 4 || got.filter(g => Math.abs(g - med) < .004).length < 4) throw new Error('Could not hear the chirps clearly. Turn the volume up, use the phone speaker or hold an earbud to the mic, and try again.');
    prefs.sync = med; savePrefs(); toast(`Synced. Overdubs are now moved ${Math.round(med * 1000)} ms earlier.`);
  } catch (e) { toast(e.message, 7000); }
  busy = false; if (!had) closeMic(); else monitor(); drawPanel(); keys();
}

/* ---------- merge, import, export ---------- */
async function working(msg, fn) { if (busy) return; if (T.on) await stop(); busy = true; $('#stat').textContent = msg; await wait(30); try { return await fn(); } catch (e) { toast(e.message || String(e), 7000); } finally { busy = false; keys(); drawAll(); } }
const merge = (list, to, fx) => working('Merging', async () => {
  const r = await render({ list, master: false, fx, tail: fx ? 2.5 : 0 }), all = [...new Set([...list, to])], n = Math.min(r[0].length, MAX * SR);
  snapshot(all); const names = list.map(i => S.tracks[i].name).filter(Boolean).join('+');
  list.forEach(i => { if (i !== to) { S.tracks[i] = newTrack(); setBuf(i, null); } });
  S.tracks[to] = { ...newTrack(), name: names.slice(0, 24) || 'Merged' }; setBuf(to, mkbuf(r.map(c => c.slice(0, n)))); sel = to; applyAll(); toast('Merged. Undo brings the originals back.');
});
const importFiles = files => working('Importing', async () => {
  await ready(); files = [...files]; const zip = files.find(f => /\.zip$/i.test(f.name)); if (zip) return restore(zip);
  let i = sel; const jobs = [];
  for (const f of files) { while (i < S.tracks.length && bufs[i] && !(i === sel && files.length === 1)) i++; if (i >= S.tracks.length) { toast('No empty track left. Clear or merge some first.'); break; } jobs.push([i++, f]); }
  snapshot(jobs.map(j => j[0]));
  for (const [k, f] of jobs) {
    let b; try { b = await ctx.decodeAudioData(await f.arrayBuffer()); } catch { toast(`${f.name} is not audio this device can read.`); continue; }
    const chs = []; for (let c = 0; c < Math.min(2, b.numberOfChannels); c++) chs.push(resample(b.getChannelData(c), SR / b.sampleRate).subarray(0, MAX * SR));
    S.tracks[k].name ||= f.name.replace(/\.\w+$/, '').slice(0, 24); setBuf(k, mkbuf(chs));
  }
});
function wav(chs, float) {
  const n = chs[0].length, nc = chs.length, bps = float ? 4 : 3, size = n * nc * bps, out = new ArrayBuffer(44 + size), v = new DataView(out), s = (o, t) => [...t].forEach((c, i) => v.setUint8(o + i, c.charCodeAt(0)));
  s(0, 'RIFF'); v.setUint32(4, 36 + size, true); s(8, 'WAVEfmt '); v.setUint32(16, 16, true); v.setUint16(20, float ? 3 : 1, true); v.setUint16(22, nc, true); v.setUint32(24, SR, true); v.setUint32(28, SR * nc * bps, true); v.setUint16(32, nc * bps, true); v.setUint16(34, bps * 8, true); s(36, 'data'); v.setUint32(40, size, true);
  if (float) { const f = new Float32Array(out, 44); for (let c = 0; c < nc; c++) for (let i = 0; i < n; i++) f[i * nc + c] = chs[c][i]; }
  else { const u = new Uint8Array(out, 44); let o = 0; for (let i = 0; i < n; i++) for (let c = 0; c < nc; c++) { const x = clamp(Math.round(chs[c][i] * 8388607), -8388608, 8388607); u[o++] = x; u[o++] = x >> 8; u[o++] = x >> 16; } }
  return out;
}
const CRC = Uint32Array.from({ length: 256 }, (_, n) => { for (let k = 0; k < 8; k++) n = n & 1 ? 0xEDB88320 ^ (n >>> 1) : n >>> 1; return n; });
function zipOf(files) {           // stored, no compression: audio barely shrinks
  const parts = [], dir = []; let off = 0; const enc = new TextEncoder();
  for (const [name, buf] of files) {
    const u = new Uint8Array(buf), nm = enc.encode(name); let crc = -1; for (let i = 0; i < u.length; i++) crc = CRC[(crc ^ u[i]) & 255] ^ (crc >>> 8); crc = ~crc >>> 0;
    const head = (sig, extra) => { const v = new DataView(new ArrayBuffer(extra ? 46 : 30)); let o = 0; const w2 = x => (v.setUint16(o, x, true), o += 2), w4 = x => (v.setUint32(o, x, true), o += 4); w4(sig); if (extra) w2(20); w2(20); w2(2048); w2(0); w2(0); w2(0x5821); w4(crc); w4(u.length); w4(u.length); w2(nm.length); w2(0); if (extra) { w2(0); w2(0); w2(0); w4(0); w4(off); } return v.buffer; };
    dir.push(head(0x02014b50, true), nm); parts.push(head(0x04034b50), nm, u); off += 30 + nm.length + u.length;
  }
  const size = dir.reduce((a, d) => a + d.byteLength, 0), e = new DataView(new ArrayBuffer(22)); e.setUint32(0, 0x06054b50, true); e.setUint16(8, files.length, true); e.setUint16(10, files.length, true); e.setUint32(12, size, true); e.setUint32(16, off, true);
  return new Blob([...parts, ...dir, e.buffer], { type: 'application/zip' });
}
async function unzip(file) {
  const tail = new DataView(await file.slice(Math.max(0, file.size - 22)).arrayBuffer()); if (tail.byteLength < 22 || tail.getUint32(0, true) !== 0x06054b50) throw new Error('That zip is not a Woodshed backup.');
  const size = tail.getUint32(12, true), off = tail.getUint32(16, true), d = await file.slice(off, off + size).arrayBuffer(), v = new DataView(d), out = {};
  for (let o = 0; o < size;) { const nl = v.getUint16(o + 28, true), len = v.getUint32(o + 24, true), lo = v.getUint32(o + 42, true); if (v.getUint16(o + 10, true)) throw new Error('That zip is not a Woodshed backup.'); out[new TextDecoder().decode(new Uint8Array(d, o + 46, nl))] = file.slice(lo + 30 + nl, lo + 30 + nl + len); o += 46 + nl + v.getUint16(o + 30, true) + v.getUint16(o + 32, true); }
  return out;
}
const fname = s => (s.replace(/[^\p{L}\p{N} ._-]/gu, '').trim() || 'song');
const tname = i => `${i + 1} ${fname(S.tracks[i].name || 'Track')}.wav`;
const used = () => bufs.map((b, i) => b ? i : -1).filter(i => i >= 0);
const chans = b => Array.from({ length: b.numberOfChannels }, (_, c) => b.getChannelData(c));
const exportMix = () => working('Mixing', async () => { const r = await render({ list: used().filter(audible), master: true, fx: true, spd: speed() }); deliver(new Blob([wav(r)], { type: 'audio/wav' }), fname(S.name) + ' mix.wav'); });
const exportStems = () => working('Rendering stems', async () => { const f = []; for (const i of used()) f.push([tname(i), wav(await render({ list: [i], master: false, fx: true, spd: speed() }))]); deliver(zipOf(f), fname(S.name) + ' stems.zip'); });
const exportBackup = () => working('Packing', async () => { const f = [['session.json', new TextEncoder().encode(JSON.stringify(S)).buffer]]; for (const i of used()) f.push([tname(i), wav(chans(bufs[i]), true)]); deliver(zipOf(f), fname(S.name) + ' backup.zip'); });
async function restore(file) {
  const z = await unzip(file); if (!z['session.json']) throw new Error('That zip is not a Woodshed backup.');
  const j = JSON.parse(await z['session.json'].text()), base = newSession(j.tracks?.length === 4 ? 4 : 8), num = (o, d) => { for (const k in d) if (typeof o?.[k] === typeof d[k] && (typeof d[k] !== 'number' || isFinite(o[k]))) d[k] = o[k]; };
  num(j.fx, base.fx); num(j.master, base.master); num(j.loop, base.loop); base.tracks.forEach((t, i) => num(j.tracks?.[i], t)); for (const k of ['name', 'bpm', 'click', 'count', 'speed']) if (typeof j[k] === typeof base[k]) base[k] = j[k];
  await saveNow(); adopt(base, []);
  for (const n in z) { const i = parseInt(n) - 1; if (!/\.wav$/.test(n) || !S.tracks[i]) continue; const a = await z[n].arrayBuffer(), nc = new DataView(a).getUint16(22, true), f = new Float32Array(a, 44), len = f.length / nc; setBuf(i, mkbuf(Array.from({ length: nc }, (_, c) => Float32Array.from({ length: len }, (_, k) => f[k * nc + c])))); }
  toast('Backup opened as a new session.');
}
async function captureMix() {      // print the mix in real time, fader moves included
  if (busy || T.rec) return; if (T.cap) return stop(); if (T.on) await stop(); if (!used().length) return toast('Record something first.');
  try { await ready(); const cap = { chunks: [] }; cap.node = await recorderNode(ctx, d => cap.chunks.push(d)); cap.stop = () => E?.m.out.disconnect(cap.node); E.m.out.connect(cap.node); start(0, { loop: false }); cap.from = T.t0 + LAT.full; T.cap = cap; cap.sr = ctx.sampleRate; } catch (e) { return toast(e.message); }
  keys(); drawPanel(); toast('Capturing. Ride the faders and knobs, then press Stop.');
}
async function finishCapture(cap) {
  await wait(150); try { cap.stop(); cap.node.disconnect(); } catch {} const f0 = Math.round(cap.from * cap.sr), last = cap.chunks.at(-1), n = last ? last.f + last.a.length - f0 : 0; if (n < cap.sr * .3) return drawPanel();
  const out = ['a', 'b'].map(k => { const d = new Float32Array(n); for (const c of cap.chunks) { const o = c.f - f0, s = Math.max(0, -o); if (s < c[k].length) d.set(c[k].subarray(s), o + s); } return resample(d, SR / cap.sr); });
  deliver(new Blob([wav(out)], { type: 'audio/wav' }), fname(S.name) + ' live mix.wav'); drawPanel();
}
async function deliver(blob, name) {
  const url = URL.createObjectURL(blob), file = new File([blob], name, { type: blob.type }), can = !framed && navigator.canShare?.({ files: [file] });
  sheet(`<h2>${esc(name)}</h2><p>${(blob.size / 1e6).toFixed(1)} MB. ${/wav$/.test(name) ? '48 kHz, 24-bit.' : ''}</p>${/wav$/.test(name) ? `<audio controls src="${url}"></audio>` : ''}<div class="row"><button class="b go" id="sv">${can ? 'Save or share' : 'Save file'}</button><button class="b" data-x>Close</button></div>`, d => {
    d.querySelector('#sv').onclick = async () => {
      try {
        if (can) return await navigator.share({ files: [file] });
        if (framed && self.claude?.use) { const dl = await claude.use('downloads'); if (!dl) return toast('Saving is not available in this view.'); return await dl.save({ filename: name, data: blob }); }
        const a = document.createElement('a'); a.href = url; a.download = name; a.click();
      } catch (e) { if (e.name !== 'AbortError') toast('That was not saved. ' + (e.message || '')); }
    };
  });
  $('#dlg').addEventListener('close', () => setTimeout(() => URL.revokeObjectURL(url), 60000), { once: true });
}

/* ---------- storage ---------- */
let idb = null, saveT = 0;
const openDb = () => new Promise((res, rej) => { const r = indexedDB.open('woodshed', 1); r.onupgradeneeded = () => { r.result.createObjectStore('sessions', { keyPath: 'id' }); r.result.createObjectStore('audio'); }; r.onsuccess = () => res(r.result); r.onerror = () => rej(r.error); });
const tx = (store, mode, fn) => new Promise((res, rej) => { if (!idb) return rej(new Error('no storage')); const t = idb.transaction(store, mode), q = fn(t.objectStore(store)); t.oncomplete = () => res(q.result); t.onerror = t.onabort = () => rej(t.error); });
const saveFail = () => toast('This take is not saved on the phone. Storage is full or blocked, so export a backup now.', 9000);
function saveAudio(i) { const b = bufs[i], key = S.id + ':' + i; return tx('audio', 'readwrite', s => b ? s.put(chans(b).map(c => c.slice()), key) : s.delete(key)).catch(saveFail); }
const saveNow = () => { clearTimeout(saveT); saveT = 0; return tx('sessions', 'readwrite', s => s.put(JSON.parse(JSON.stringify(S)))).catch(() => {}); };
const touch = () => { S.updated = Date.now(); if (!saveT) saveT = setTimeout(saveNow, 500); };
function adopt(s, list) { arm.clear(); closeMic(); S = s; sel = 0; undo = null; $('#undo').disabled = true; T.pos = 0; bufs = S.tracks.map(() => null); peaks = S.tracks.map(() => null); list.forEach((chs, i) => { if (chs) setBuf(i, mkbuf(chs), false); }); dropCtx(); touch(); drawAll(); }
async function openSession(id) { const s = await tx('sessions', 'readonly', o => o.get(id)); if (!s) return; const a = await Promise.all(s.tracks.map((_, i) => tx('audio', 'readonly', o => o.get(id + ':' + i)))); if (!a.slice(4).some(Boolean)) { s.tracks.length = 4; a.length = 4; } adopt(s, a); }
async function removeSession(s) { await tx('sessions', 'readwrite', o => o.delete(s.id)); for (let i = 0; i < 8; i++) await tx('audio', 'readwrite', o => o.delete(s.id + ':' + i)); }

/* ---------- drawing ---------- */
const TINT = ['#e2a896', '#a9bfae', '#9fb4c7', '#bba9cb'];
const span = () => Math.min(MAX, 10 * Math.ceil(.1 * Math.max(30, songEnd() * 1.1 + 5, position() + 8, S.loop.on ? S.loop.b + 3 : 0)));
let view = 30;
function drawTape() {
  const cv = $('#cv'), w = cv.clientWidth, h = cv.clientHeight, d = Math.min(3, devicePixelRatio || 1); if (!w) return; if (!drag) view = span();
  if (cv.width !== Math.round(w * d) || cv.height !== Math.round(h * d)) { cv.width = Math.round(w * d); cv.height = Math.round(h * d); }
  const g = cv.getContext('2d'), n = S.tracks.length, lh = h / n, X = t => t / view * w, px = X(position()); g.setTransform(d, 0, 0, d, 0, 0); g.clearRect(0, 0, w, h);
  if (S.loop.on) { g.fillStyle = '#ece7e112'; g.fillRect(X(S.loop.a), 0, X(S.loop.b - S.loop.a), h); }
  for (let i = 0; i < n; i++) {
    const y = i * lh + lh / 2; g.fillStyle = i === sel ? '#ece7e140' : '#ece7e114'; g.fillRect(0, y - .5, w, 1); const p = peaks[i]; if (!p) continue;
    g.fillStyle = TINT[i % 4]; const nd = S.tracks[i].nudge / 1000;
    for (let x = 0; x < w; x += 4) { const a = Math.floor((x / w * view - nd) * SR / BUCKET), b = Math.max(a + 1, Math.floor(((x + 4) / w * view - nd) * SR / BUCKET)); let m = 0; for (let k = Math.max(0, a); k < b && k < p.length; k++) if (p[k] > m) m = p[k]; if (m > .001) { const q = Math.max(1, Math.sqrt(m) * lh * .92); g.globalAlpha = audible(i) ? (x <= px ? 1 : .5) : .16; g.beginPath(); g.roundRect ? g.roundRect(x, y - q / 2, 2.4, q, 1.2) : g.rect(x, y - q / 2, 2.4, q); g.fill(); } }
  }
  g.globalAlpha = 1;
  if (T.rec && ctx && ctx.currentTime > T.rec.from) { g.fillStyle = '#e2a896'; const a = X(T.rec.p), b = X(position()); T.rec.list.forEach(i => g.fillRect(a, i * lh + 1, Math.max(1, b - a), lh - 2)); }
  if (S.loop.on) { g.fillStyle = '#ece7e1'; for (const t of [S.loop.a, S.loop.b]) { g.fillRect(X(t) - .75, 0, 1.5, h); g.beginPath(); g.arc(X(t), h - 7, 7, 0, 7); g.fill(); } }
  $('#hint').hidden = !!(used().length || T.on || arm.size);
}
function drawMix() {
  $('#mix').innerHTML = S.tracks.map((t, i) => `<div class="st ${i === sel ? 'sel' : ''}" data-i="${i}"><button class="arm" aria-pressed="${arm.has(i)}" aria-label="Arm track ${i + 1}"><i></i></button><div class="fd" role="slider" tabindex="0" aria-label="Track ${i + 1} level" aria-valuemin="0" aria-valuemax="100" aria-valuenow="${Math.round(t.vol * 100)}"><div class="slot"></div><div class="zero" style="top:calc(21px + (100% - 42px)*.25)"></div><div class="mt"><b></b></div><div class="cap" style="top:calc(21px + (100% - 42px)*${1 - t.vol})"></div></div><div class="ms"><button data-m="mute" aria-pressed="${t.mute}" aria-label="Mute track ${i + 1}">M</button><button data-m="solo" aria-pressed="${t.solo}" aria-label="Solo track ${i + 1}">S</button></div><button class="tp" aria-label="Track ${i + 1} ${esc(t.name)}, open settings">${esc(t.name || i + 1)}</button></div>`).join('');
  bars = [...document.querySelectorAll('.mt b')]; $('#hint').hidden = !!(used().length || T.on || arm.size);
}
let bars = [];
const pct = v => Math.round(v * 100) + '%', dB = v => (v > 0 ? '+' : '') + v.toFixed(1) + ' dB';
const K = (label, obj, key, min, max, def, fmt) => ({ label, obj, key, min, max, def, fmt });
const knobs = {
  track: () => { const t = S.tracks[sel]; return [K('Gain', t, 'gain', -24, 24, 0, dB), K('Drive', t, 'drive', 0, 1, 0, pct), K('Squeeze', t, 'comp', 0, 1, 0, pct), K('Pan', t, 'pan', -1, 1, 0, v => Math.abs(v) < .01 ? 'Centre' : (v < 0 ? 'L' : 'R') + Math.round(Math.abs(v) * 100)), K('Low', t, 'low', -12, 12, 0, dB), K('Mid', t, 'mid', -12, 12, 0, dB), K('High', t, 'high', -12, 12, 0, dB), K('Echo send', t, 'send', 0, 1, 0, pct)]; },
  echo: () => [K('Time', S.fx, 'time', .04, 1, .34, v => Math.round(v * 1000) + ' ms'), K('Repeats', S.fx, 'fb', 0, 1, .35, pct), K('Echo', S.fx, 'echo', 0, 1, .6, pct), K('Reverb', S.fx, 'verb', 0, 1, .45, pct)],
  master: () => [K('Push', S.master, 'push', 0, 1, .2, pct), K('Tone', S.master, 'tone', -1, 1, 0, v => Math.abs(v) < .01 ? 'Flat' : v < 0 ? 'Dark ' + pct(-v) : 'Bright ' + pct(v)), K('Level', S.master, 'level', 0, 1, .75, v => v <= 0 ? 'Off' : dB(20 * Math.log10(faderGain(v))))],
  setup: () => [K('Tempo', S, 'bpm', 40, 220, 100, v => Math.round(v) + ' bpm'), K('Speed', S, 'speed', -12, 12, 0, v => (v > 0 ? '+' : '') + v.toFixed(1) + ' st')]
};
let live = [];
const dial = k => { const f = (k.obj[k.key] - k.min) / (k.max - k.min), a = -135 + f * 270, z = k.min < 0 ? 0 : -135, p = d => { const r = (d - 90) * Math.PI / 180; return `${25 + 22 * Math.cos(r)} ${25 + 22 * Math.sin(r)}`; }, lo = Math.min(a, z), hi = Math.max(a, z); return `<path d="M${p(-135)}A22 22 0 1 1 ${p(135)}" stroke="#ece7e124" fill="none" stroke-width="3"/>${hi - lo > .5 ? `<path d="M${p(lo)}A22 22 0 ${hi - lo > 180 ? 1 : 0} 1 ${p(hi)}" style="stroke:var(--tc)" fill="none" stroke-width="3" stroke-linecap="round"/>` : ''}<circle cx="25" cy="25" r="16" fill="#26262c" stroke="#ece7e133" stroke-width="1"/><path d="M25 12v9" transform="rotate(${a} 25 25)" stroke="#ece7e1" stroke-width="2.500" stroke-linecap="round"/>`; };
const knobHtml = (k, i) => `<div class="k" data-k="${i}" role="slider" tabindex="0" aria-label="${k.label}" aria-valuemin="${k.min}" aria-valuemax="${k.max}" aria-valuenow="${k.obj[k.key]}" aria-valuetext="${k.fmt(k.obj[k.key])}"><svg viewBox="0 0 50 50">${dial(k)}</svg><span>${k.label}</span><span class="v">${k.fmt(k.obj[k.key])}</span></div>`;
function drawPanel() {
  $('#tabs').innerHTML = [['track', 'Track ' + (sel + 1)], ['echo', 'Echo'], ['master', 'Master'], ['setup', 'Setup']].map(([k, l]) => `<button role="tab" data-t="${k}" aria-selected="${k === tab}">${l}</button>`).join('');
  document.documentElement.style.setProperty('--tc', tab === 'track' ? TINT[sel % 4] : TINT[0]); live = knobs[tab](); const ks = live.map(knobHtml).join(''), P = $('#pan');
  if (tab === 'track') P.innerHTML = `<div class="kn w">${ks}</div>`;
  if (tab === 'echo') P.innerHTML = `<div class="kn">${ks}</div><div class="row"><button class="b" id="esync">Match echo to tempo</button></div>`;
  if (tab === 'master') P.innerHTML = `<div class="mst">${ks}<div class="vu"><svg viewBox="0 0 100 62" role="img" aria-label="Output meter"><rect width="100" height="62" rx="5" fill="#0b0b0e"/><path d="M14 34A46 46 0 0 1 70 21" fill="none" stroke="#ece7e1" stroke-width="2"/><path d="M70 21A46 46 0 0 1 86 34" fill="none" stroke="#e2a896" stroke-width="4"/><path id="ndl" d="M50 60V18" stroke="#ece7e1" stroke-width="1.800" transform="rotate(-48 50 60)"/></svg></div></div><div class="row"><button class="b" id="cap" aria-pressed="${!!T.cap}">${T.cap ? 'Stop and keep mix' : 'Capture live mix'}</button><span id="gr" style="font-size:14px">Bus squeeze 0.0 dB</span></div>`;
  if (tab === 'setup') P.innerHTML = `<div style="display:flex"><div class="kn" style="flex:1;grid-template-columns:1fr 1fr">${ks}</div><div style="flex:1.1;display:grid;gap:6px;padding-right:4px"><button class="b" data-p="count" aria-pressed="${S.count}">Count-in</button><button class="b" data-p="mon" aria-pressed="${!!prefs.monitor}">Hear input</button></div></div><div class="row" style="flex-wrap:nowrap"><button class="b" id="tap">Tap</button><button class="b" id="sync">${prefs.sync == null ? 'Sync check' : 'Sync ' + Math.round(prefs.sync * 1000) + ' ms'}</button><select id="dev" aria-label="Input"><option value="">Default input</option></select></div>`;
  if (tab === 'setup') listInputs();
}
async function listInputs() { try { const d = (await navigator.mediaDevices.enumerateDevices()).filter(x => x.kind === 'audioinput' && x.deviceId && x.label), s = $('#dev'); if (!s) return; for (const x of d) { const o = new Option(x.label, x.deviceId); o.selected = x.deviceId === prefs.device; s.add(o); } } catch {} }
function keys() {
  const P = (id, v) => $(id).setAttribute('aria-pressed', v); P('#play', T.on); P('#rec', !!T.rec); P('#loop', S.loop.on); P('#click', S.click);
  $('#pp').setAttribute('d', T.on ? 'M4 4h16v16H4z' : 'M5 3l16 9-16 9z'); $('#pl').textContent = T.on ? 'Stop' : 'Play';
  $('#sess').textContent = S.name + ' ▾'; if (!busy) $('#stat').textContent = '';
}
function drawAll() { drawMix(); drawPanel(); keys(); drawTape(); }
const lev = new Float32Array(2048), fall = []; let vu = -40, fr = 0, shown = -1;
const peakOf = a => { const b = lev.subarray(0, a.fftSize); a.getFloatTimeDomainData(b); let m = 0; for (const v of b) { const x = v < 0 ? -v : v; if (x > m) m = x; } return m; };
function frame() {
  requestAnimationFrame(frame); fr++; const p = position();
  if (fr % 3 === 0 && (p !== shown || T.rec)) { shown = p; drawTape(); }
  $('#head').style.transform = `translateX(${p / view * $('#cv').clientWidth}px)`;
  const s = Math.floor(p * 10) / 10, t = `${Math.floor(s / 60)}:${(s % 60).toFixed(1).padStart(4, '0')}`; if ($('#time').textContent !== t) { $('#time').textContent = t; const b = Math.floor(p * S.bpm / 60 + 1e-6); $('#bar').textContent = `Bar ${Math.floor(b / 4) + 1}.${b % 4 + 1}`; }
  const st = $('#stat'), r = T.rec; if (r) st.textContent = ctx.currentTime < r.from ? (ctx.currentTime < T.t0 ? 'Count-in ' + Math.ceil((T.t0 - ctx.currentTime) * S.bpm / 60 * speed()) : 'Ready') : 'Recording'; else if (!busy) st.textContent = T.cap ? 'Capturing mix' : arm.size ? 'Armed, press Record' : ''; st.classList.toggle('on', !!r);
  if (ctx && E && ctx.state === 'running') {
    const inp = mic?.level && arm.size ? peakOf(mic.level) : 0;
    E.meters.forEach((a, i) => { const v = arm.has(i) && !(T.on && !T.rec) ? inp : peakOf(a), d = clamp((20 * Math.log10(v + 1e-6) + 54) / 54, 0, 1); fall[i] = Math.max(d, (fall[i] || 0) - .02); if (bars[i]) bars[i].style.clipPath = `inset(${(1 - fall[i]) * 100}% 0 0 0)`; });
    if (tab === 'master') { const b = lev; E.out.getFloatTimeDomainData(b); let q = 0; for (const v of b) q += v * v; const d = 10 * Math.log10(q / b.length + 1e-6); vu += (d - vu) * .12; $('#ndl')?.setAttribute('transform', `rotate(${clamp((vu + 26) * 4 - 48, -48, 48)} 50 60)`); if (fr % 8 === 0 && $('#gr')) $('#gr').textContent = `Bus squeeze ${Math.abs(E.m.comp.reduction?.value ?? E.m.comp.reduction).toFixed(1)} dB`; }
  }
}

/* ---------- controls ---------- */
let toastT = 0; function toast(m, ms = 3800) { const t = $('#toast'), d = $('#dlg'); (d.open ? d : document.body).append(t); t.textContent = m; t.hidden = false; clearTimeout(toastT); toastT = setTimeout(() => t.hidden = true, ms); }
function sheet(html, bind) { const d = $('#dlg'); document.body.append($('#toast')); d.innerHTML = html; d.querySelectorAll('[data-x]').forEach(b => b.onclick = () => d.close()); bind?.(d); const h = d.querySelector('h2'); h.tabIndex = -1; h.autofocus = true; if (!d.open) d.showModal(); h.focus({ preventScroll: true }); d.scrollTop = 0; }
$('#dlg').addEventListener('click', e => { if (e.target === e.currentTarget) e.currentTarget.close(); });
$('#dlg').addEventListener('close', () => document.body.append($('#toast')));

function setKnob(el, k, v) {
  k.obj[k.key] = clamp(v, k.min, k.max);
  if (k.key === 'speed') { if (T.rec) { k.obj.speed = 12 * Math.log2(T.rec.spd); return toast('Speed is locked while recording.'); } }
  if (k.key === 'bpm') k.obj.bpm = Math.round(k.obj.bpm);
  const f = k.fmt(k.obj[k.key]); el.querySelector('svg').innerHTML = dial(k); el.querySelector('.v').textContent = f; el.setAttribute('aria-valuenow', k.obj[k.key]); el.setAttribute('aria-valuetext', f);
  if (k.key === 'bpm') T.passes.forEach(p => p.beat = Math.ceil(position() * S.bpm / 60)); applyAll(); touch();
}
function changeSpeed(el, k, v) {    // keep the playhead continuous while the pitch moves
  if (k.key !== 'speed' || !T.on || T.rec) return setKnob(el, k, v);
  const now = ctx.currentTime, p = position(), cur = T.passes.filter(q => q.t0 <= now).at(-1) || T.passes[0]; T.passes.filter(q => q !== cur).forEach(q => q.srcs.forEach(s => { try { s.stop(); } catch {} })); T.passes = [cur];
  setKnob(el, k, v); if (cur.t0 <= now) { cur.t0 = now; cur.p0 = p; } cur.srcs.forEach(s => s.playbackRate.value = speed());
}
let lastTap = [0, null];
const dbl = el => { const n = performance.now(), key = el.dataset.k ?? 'f' + el.parentNode.dataset.i, hit = n - lastTap[0] < 320 && lastTap[1] === key; lastTap = [hit ? 0 : n, key]; return hit; };
$('#pan').addEventListener('pointerdown', e => {
  const el = e.target.closest('.k'); if (!el) return; const k = live[el.dataset.k]; el.setPointerCapture(e.pointerId);
  if (dbl(el)) return changeSpeed(el, k, k.def);
  let y = e.clientY, x = e.clientX, v = k.obj[k.key]; const r = k.max - k.min;
  el.onpointermove = m => { v = clamp(v + ((y - m.clientY) + (m.clientX - x)) / 170 * r, k.min, k.max); y = m.clientY; x = m.clientX; const c = k.min < 0 && Math.abs(v) < r * .012 ? 0 : v; changeSpeed(el, k, c); };
  el.onpointerup = el.onpointercancel = () => el.onpointermove = null;
});
$('#pan').addEventListener('keydown', e => { const el = e.target.closest('.k'), d = { ArrowUp: 1, ArrowRight: 1, ArrowDown: -1, ArrowLeft: -1 }[e.key]; if (el && d) { e.preventDefault(); const k = live[el.dataset.k]; changeSpeed(el, k, k.obj[k.key] + d * (k.key === 'bpm' ? 1 : (k.max - k.min) / 50)); } });
let taps = [];
$('#pan').addEventListener('click', async e => {
  const b = e.target.closest('button'); if (!b) return;
  if (b.id === 'cap') captureMix(); if (b.id === 'sync') syncCheck();
  if (b.id === 'esync') { let t = 45 / S.bpm; while (t > 1) t /= 2; S.fx.time = t; applyAll(); touch(); drawPanel(); }
  if (b.id === 'tap') { const n = performance.now(); if (n - (taps.at(-1) || 0) > 2000) taps = []; taps.push(n); taps = taps.slice(-6); if (taps.length > 2) { S.bpm = clamp(Math.round(60000 * (taps.length - 1) / (n - taps[0])), 40, 220); touch(); const el = $('.k[data-k="0"]'); setKnob(el, live[0], S.bpm); } }
  if (b.dataset.p === 'count') { S.count = !S.count; b.setAttribute('aria-pressed', S.count); touch(); }
  if (b.dataset.p === 'mon') { prefs.monitor = !prefs.monitor; savePrefs(); b.setAttribute('aria-pressed', prefs.monitor); monitor(); if (prefs.monitor) toast('Use headphones, or the speaker will feed back.'); }
});
$('#pan').addEventListener('change', async e => { if (e.target.id !== 'dev') return; prefs.device = e.target.value; delete prefs.sync; savePrefs(); if (T.rec) return; if (mic) { closeMic(); try { await openMic(); } catch (x) { arm.clear(); toast(x.message); } drawMix(); } });
$('#tabs').onclick = e => { const b = e.target.closest('button'); if (b) { tab = b.dataset.t; drawPanel(); } };
function select(i) { if (i === sel) return; sel = i; document.querySelectorAll('.st').forEach((s, k) => s.classList.toggle('sel', k === i)); drawPanel(); drawTape(); }
$('#mix').addEventListener('pointerdown', e => {
  const st = e.target.closest('.st'); if (!st) return; const i = +st.dataset.i; const fd = e.target.closest('.fd'); if (!fd) return; select(i);
  const t = S.tracks[i]; fd.setPointerCapture(e.pointerId); if (dbl(fd)) return setFader(fd, t, .75); let y = e.clientY, v = t.vol; const h = fd.clientHeight - 42;
  fd.onpointermove = m => { v = clamp(v - (m.clientY - y) / h, 0, 1); y = m.clientY; setFader(fd, t, Math.abs(v - .75) < .012 ? .75 : v); }; fd.onpointerup = fd.onpointercancel = () => fd.onpointermove = null;
});
function setFader(fd, t, v) { t.vol = clamp(v, 0, 1); fd.querySelector('.cap').style.top = `calc(21px + (100% - 42px)*${1 - t.vol})`; fd.setAttribute('aria-valuenow', Math.round(t.vol * 100)); applyAll(); touch(); }
$('#mix').addEventListener('keydown', e => { const fd = e.target.closest('.fd'), d = { ArrowUp: 1, ArrowDown: -1 }[e.key]; if (fd && d) { e.preventDefault(); const t = S.tracks[fd.parentNode.dataset.i]; setFader(fd, t, t.vol + d * .02); } });
$('#mix').addEventListener('click', e => {
  const st = e.target.closest('.st'), b = e.target.closest('button'); if (!st || !b) return; const i = +st.dataset.i;
  if (b.className === 'arm') { select(i); return void toggleArm(i); }
  if (b.dataset.m) { const t = S.tracks[i]; t[b.dataset.m] = !t[b.dataset.m]; b.setAttribute('aria-pressed', t[b.dataset.m]); applyAll(); touch(); drawTape(); return; }
  if (i !== sel || tab !== 'track') { tab = 'track'; sel = -1; select(i); } else trackSheet(i);
});
const picker = document.createElement('input'); picker.type = 'file'; picker.multiple = true; picker.accept = 'audio/*,.wav,.mp3,.m4a,.aac,.aif,.aiff,.flac,.zip'; picker.hidden = true; document.body.append(picker);
picker.onchange = () => { const f = [...picker.files]; picker.value = ''; if (f.length) { $('#dlg').close(); importFiles(f); } };
function trackSheet(i) {
  const t = S.tracks[i], b = bufs[i];
  sheet(`<h2>Track ${i + 1}</h2><label for="nm">Name</label><input type="text" id="nm" maxlength="24" autocomplete="off" value="${esc(t.name)}"><label for="inp">Records from</label><select id="inp"><option value="1">Input 1 (phone mic)</option><option value="2">Input 2 (interface)</option><option value="3">Inputs 1 and 2, stereo</option></select>
  <label>Move in time: <span id="nv">${t.nudge} ms</span></label><div class="row" style="padding-top:0">${[-10, -1, 1, 10].map(n => `<button class="b" data-n="${n}">${n > 0 ? '+' : '−'}${Math.abs(n)}</button>`).join('')}</div>
  <div class="row"><button class="b" id="im">Import audio</button><button class="b" id="mg" ${used().length < 2 ? 'disabled' : ''}>Merge tracks</button><button class="b red" id="cl" ${b ? '' : 'disabled'}>Clear track</button><button class="b go" data-x>Done</button></div>`, d => {
    d.querySelector('#inp').value = t.input; d.querySelector('#nm').onchange = e => { t.name = e.target.value.trim(); touch(); drawMix(); }; d.querySelector('#inp').onchange = e => { t.input = +e.target.value; touch(); };
    d.querySelectorAll('[data-n]').forEach(x => x.onclick = () => { t.nudge = clamp(t.nudge + +x.dataset.n, -500, 500); d.querySelector('#nv').textContent = t.nudge + ' ms'; touch(); drawTape(); });
    d.querySelector('#im').onclick = () => picker.click(); d.querySelector('#mg').onclick = () => mergeSheet(i);
    d.querySelector('#cl').onclick = async () => { d.close(); if (T.on) await stop(); snapshot([i]); setBuf(i, null); drawAll(); toast('Cleared. Undo brings it back.'); };
  });
}
function mergeSheet(i) {
  sheet(`<h2>Merge tracks</h2><p>Prints the chosen tracks, with their EQ, squeeze, drive, level and pan, onto one stereo track and frees the rest.</p>${used().map(k => `<label class="ck"><input type="checkbox" value="${k}" checked>${k + 1} ${esc(S.tracks[k].name)}</label>`).join('')}<label for="to">Put the result on</label><select id="to">${S.tracks.map((t, k) => `<option value="${k}" ${k === i ? 'selected' : ''}>Track ${k + 1} ${esc(t.name)}</option>`).join('')}</select><label class="ck"><input type="checkbox" id="wfx" checked>Print the echo and reverb too</label><div class="row"><button class="b go" id="go">Merge</button><button class="b" data-x>Cancel</button></div>`, d => {
    d.querySelector('#go').onclick = () => { const l = [...d.querySelectorAll('input[value]:checked')].filter(x => x.id !== 'wfx').map(x => +x.value), to = +d.querySelector('#to').value; if (l.length < 2) return toast('Choose at least two tracks.'); if (bufs[to] && !l.includes(to)) return toast(`Track ${to + 1} has a part that is not being merged. Pick another.`); const fx = d.querySelector('#wfx').checked; d.close(); merge(l, to, fx); };
  });
}
$('#export').onclick = () => { if (!used().length) return toast('Record or import something first.'); sheet(`<h2>Export</h2><div class="li"><button id="x1">Mix<br><span style="font-weight:400">One stereo WAV, as you hear it</span></button></div><div class="li"><button id="x2">Stems<br><span style="font-weight:400">Zip of each track through its own channel, for another app</span></button></div><div class="li"><button id="x3">Backup<br><span style="font-weight:400">Zip of raw tracks and all settings, opens again here</span></button></div><div class="row"><button class="b" data-x>Close</button></div>`, d => [['#x1', exportMix], ['#x2', exportStems], ['#x3', exportBackup]].forEach(([q, f]) => d.querySelector(q).onclick = () => { d.close(); f(); })); };
$('#sess').onclick = async () => {
  if (T.on) await stop(); await saveNow(); let all = [S]; try { all = (await tx('sessions', 'readonly', s => s.getAll())).sort((a, b) => b.updated - a.updated); } catch {}
  sheet(`<h2>Sessions</h2><label for="sn">This session's name</label><input type="text" id="sn" maxlength="60" autocomplete="off" value="${esc(S.name)}"><div style="margin-top:14px">${all.filter(s => s.id !== S.id).map(s => `<div class="li"><button data-o="${esc(s.id)}">${esc(s.name)}<br><span style="font-weight:400">${s.tracks.length} tracks, ${new Date(s.updated).toLocaleDateString()}</span></button><button class="b red" data-d="${esc(s.id)}">Delete</button></div>`).join('')}</div><div class="row"><button class="b" data-w="4">New session</button><button class="b" id="ob">Open backup</button><button class="b go" data-x>Done</button></div>`, d => {
    d.querySelector('#sn').onchange = e => { S.name = e.target.value.trim() || 'New song'; touch(); keys(); }; d.querySelector('#ob').onclick = () => picker.click();
    d.querySelectorAll('[data-w]').forEach(b => b.onclick = async () => { await saveNow(); d.close(); adopt(newSession(+b.dataset.w), []); });
    d.querySelectorAll('[data-o]').forEach(b => b.onclick = async () => { await saveNow(); d.close(); openSession(b.dataset.o); });
    d.querySelectorAll('[data-d]').forEach(b => b.onclick = async () => { if (b.dataset.sure) { await removeSession({ id: b.dataset.d }); b.closest('.li').remove(); } else { b.dataset.sure = 1; b.textContent = 'Delete for good?'; } });
  });
};
$('#help').onclick = () => sheet(`<h2>How to use it</h2><ul><li>Pick a track and press Record. You get a four-beat count, then you are recording. Press Stop when done.</li><li>To add a part, tap the ring at the top of another track and press Record.</li><li>To fix a mistake, press Play, then press Record at the bad spot and again when it is over. Or turn on Loop, drag the two handles around the spot, and press Record: only that part is replaced.</li><li>Tap a track's name once for its knobs, twice for name, import, merge and clear. Double-tap any knob or fader to reset it.</li></ul><h3>Getting overdubs in time</h3><ul><li>Use wired or USB headphones. Bluetooth is late, and the phone speaker leaks into the mic.</li><li>Run Sync check in Setup once. It plays chirps and measures the delay of your phone. Repeat it if you change headphones or interface. With headphones, hold one side to the mic.</li></ul><h3>Keeping your songs</h3><ul><li>Everything stays on this device. Export a backup of anything you care about, because deleting the app or clearing website data deletes the songs.</li><li>Songs can be up to 6 minutes.</li></ul><div class="row"><button class="b go" data-x>Done</button></div>`);
$('#undo').onclick = doUndo; $('#play').onclick = play; $('#rec').onclick = record;
$('#rtz').onclick = async () => { const on = T.on && !T.rec && !T.cap; if (T.on) await stop(); T.pos = looping() ? S.loop.a : 0; drawTape(); if (on) play(); };
$('#click').onclick = () => { S.click = !S.click; T.passes.forEach(p => p.beat = Math.ceil(position() * S.bpm / 60)); touch(); keys(); };
$('#loop').onclick = async () => { if (T.rec || T.cap) return; const p = position(), on = T.on; if (!S.loop.on && S.loop.b - S.loop.a < .3) { const a = Math.round(p * S.bpm / 240) * 240 / S.bpm; S.loop.a = Math.min(a, MAX - 10); S.loop.b = S.loop.a + 960 / S.bpm; } S.loop.on = !S.loop.on; if (on) { await stop(); T.pos = p; play(); } touch(); keys(); drawTape(); };
let drag = null;
$('#tl').addEventListener('pointerdown', async e => {
  if (T.rec || T.cap || busy) return; const box = $('#tl'), r = box.getBoundingClientRect(), at = x => clamp((x - r.left) / r.width * view, 0, MAX), t = at(e.clientX), near = p => Math.abs(p - t) / view * r.width; box.setPointerCapture(e.pointerId);
  const h = S.loop.on ? (near(S.loop.a) < near(S.loop.b) ? 'a' : 'b') : null; drag = h && near(S.loop[h]) < 22 ? h : 'seek'; const was = T.on; if (T.on) stop(); if (drag === 'seek') T.pos = t;
  box.onpointermove = m => { const q = at(m.clientX); if (drag === 'seek') T.pos = q; else { S.loop[drag] = drag === 'a' ? Math.min(q, S.loop.b - .3) : Math.max(q, S.loop.a + .3); drawTape(); } };
  box.onpointerup = box.onpointercancel = () => { box.onpointermove = box.onpointerup = box.onpointercancel = null; drag = null; touch(); drawTape(); if (was) play(); };
});
addEventListener('keydown', e => { if ($('#dlg').open || /INPUT|SELECT/.test(e.target.tagName)) return; if (e.code === 'Space') { e.preventDefault(); e.target.blur?.(); play(); } if (e.key === 'r') record(); });
document.addEventListener('visibilitychange', async () => { if (!document.hidden) return; if (T.rec || mic) { if (T.on) await stop(); arm.clear(); closeMic(); drawMix(); } saveNow(); });
addEventListener('pagehide', saveNow);
const ro = new ResizeObserver(() => drawTape()); ro.observe($('#tl'));

/* ---------- boot ---------- */
(async () => {
  bufs = S.tracks.map(() => null); peaks = bufs.slice(); drawAll(); requestAnimationFrame(frame);
  measureLat().catch(() => {});
  try { idb = await openDb(); const all = await tx('sessions', 'readonly', s => s.getAll()); all.sort((a, b) => b.updated - a.updated); if (all[0] && !used().length && !T.on) await openSession(all[0].id); navigator.storage?.persist?.(); }
  catch { toast('This browser is not letting the app save songs. Private browsing does that.', 7000); }
  if (!framed && 'serviceWorker' in navigator) navigator.serviceWorker.register('sw.js').catch(() => {});
})();
self.__ws = { T, LAT, prefs, arm, get S() { return S; }, get bufs() { return bufs; }, get ctx() { return ctx; }, get E() { return E; }, get mic() { return mic; }, render, merge, setBuf, mkbuf, used, zipOf, wav, restore, start, stop, record, play, syncCheck, trip, get busy() { return busy; } };
}
