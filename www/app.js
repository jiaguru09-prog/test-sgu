let isPoweredOn = true;
let currentUnit = 'hazard';
let currentMode = 'standby';
let subTone = 1;
let currentVolume = 1.0;

const AudioCtx = window.AudioContext || window.webkitAudioContext;
let audioCtx = null;
let masterBus = null;
let tapBassFilter = null;
const bufferCache = {};
const rawArrayCache = {};
const trimBoundsCache = {};
const seamlessPackBuffers = {};
const packLoopPoints = {};

let manualSource = null;
let manualGain = null;
let manualStartTime = 0;
let isManHeld = false;
let manPlayToken = 0;

let manTailRemaining = 0;
let manTailUntil = 0;
let manTailTimer = null;

let trackOffsets = {};

let hornSource = null;
let hornGain = null;
let isHornActive = false;
let isHornHeld = false;
let hornPlayToken = 0;

const HORN_VOL_MULT = 0.78;
const MAN_TAIL_DURATION = 0.025;

const PACK_FILE = 'sounds/pack.wav';
const PACK_SLICES = {
  standby: { start: 7.10, end: 8.15 },
  pa:      { start: 36.15, end: 36.60 },
  radio:   { start: 41.05, end: 41.65 }
};

const modeOrder = ['hilo', 'yelp', 'wail', 'standby', 'pa', 'radio'];
const modeAngles = {
  hilo: -125,
  yelp: -75,
  wail: -25,
  standby: 25,
  pa: 75,
  radio: 125
};

const sirenModes = ['hilo', 'yelp', 'wail'];
const packModes = ['standby', 'pa', 'radio'];

function resetTrackOffsets() {
  trackOffsets = {};
}

function initAudioCtx() {
  if (!audioCtx) {
    audioCtx = new AudioCtx();

    const lowBoost = audioCtx.createBiquadFilter();
    lowBoost.type = 'lowshelf';
    lowBoost.frequency.value = 220;
    lowBoost.gain.value = 5.0;

    tapBassFilter = audioCtx.createBiquadFilter();
    tapBassFilter.type = 'peaking';
    tapBassFilter.frequency.value = 145;
    tapBassFilter.Q.value = 1.2;
    tapBassFilter.gain.value = 0.0;

    const hornBody = audioCtx.createBiquadFilter();
    hornBody.type = 'peaking';
    hornBody.frequency.value = 880;
    hornBody.Q.value = 1.1;
    hornBody.gain.value = 3.5;

    const smoothHighs = audioCtx.createBiquadFilter();
    smoothHighs.type = 'lowpass';
    smoothHighs.frequency.value = 5200;

    lowBoost.connect(tapBassFilter);
    tapBassFilter.connect(hornBody);
    hornBody.connect(smoothHighs);
    smoothHighs.connect(audioCtx.destination);

    masterBus = lowBoost;
  }
  if (audioCtx.state === 'suspended') {
    audioCtx.resume().catch(() => {});
  }
}

function buildSeamlessLoopBuffer(sourceBuf, startSec, endSec, customFadeSec = 0.04) {
  const sr = sourceBuf.sampleRate;
  const channels = sourceBuf.numberOfChannels;
  const startSample = Math.max(0, Math.min(sourceBuf.length - 100, Math.floor(startSec * sr)));
  const endSample = Math.max(startSample + Math.floor(sr * 0.15), Math.min(sourceBuf.length, Math.floor(endSec * sr)));

  const fadeSamples = Math.min(Math.floor(sr * customFadeSec), Math.floor((endSample - startSample) * 0.35));
  const outLength = Math.max(Math.floor(sr * 0.12), (endSample - startSample) - fadeSamples);

  const loopBuf = audioCtx.createBuffer(channels, outLength, sr);

  for (let ch = 0; ch < channels; ch++) {
    const src = sourceBuf.getChannelData(ch);
    const dst = loopBuf.getChannelData(ch);

    for (let i = 0; i < outLength; i++) {
      if (i < fadeSamples) {
        const t = i / fadeSamples;
        const gainIn = Math.sin(t * Math.PI * 0.5);
        const gainOut = Math.cos(t * Math.PI * 0.5);
        const headVal = src[startSample + i];
        const tailVal = src[startSample + outLength + i];
        dst[i] = headVal * gainIn + tailVal * gainOut;
      } else {
        dst[i] = src[startSample + i];
      }
    }
  }

  return loopBuf;
}

function buildAttackPlusTailBuffer(sourceBuf, startSec, endSec, tailDurationSec = 0.15) {
  const sr = sourceBuf.sampleRate;
  const channels = sourceBuf.numberOfChannels;
  const sIdx = Math.max(0, Math.min(sourceBuf.length - 200, Math.floor(startSec * sr)));
  const eIdx = Math.max(sIdx + Math.floor(sr * 0.35), Math.min(sourceBuf.length - 2, Math.floor(endSec * sr)));

  const tailLen = Math.floor(sr * tailDurationSec);
  const crossfadeLen = Math.floor(sr * 0.035);
  const rawLoopStart = Math.max(sIdx + Math.floor(sr * 0.25), eIdx - tailLen);

  const data0 = sourceBuf.getChannelData(0);
  let alignedStart = rawLoopStart;
  for (let i = rawLoopStart - 400; i <= rawLoopStart + 400; i++) {
    if (i > sIdx + 100 && i < eIdx - 300 && data0[i - 1] <= 0 && data0[i] >= 0) {
      alignedStart = i;
      break;
    }
  }

  const alignedSlope = data0[alignedStart] - data0[alignedStart - 1];
  let alignedEnd = eIdx - 10;
  let bestScore = Infinity;
  for (let i = alignedStart + Math.floor(sr * 0.10); i <= eIdx; i++) {
    if (data0[i - 1] <= 0 && data0[i] >= 0) {
      const slope = data0[i] - data0[i - 1];
      const score = Math.abs(data0[i] - data0[alignedStart]) + Math.abs(slope - alignedSlope) * 0.5;
      if (score < bestScore) {
        bestScore = score;
        alignedEnd = i;
      }
    }
  }

  const outLength = alignedEnd - sIdx;
  const outBuf = audioCtx.createBuffer(channels, outLength, sr);
  const loopStartInOut = alignedStart - sIdx;

  for (let ch = 0; ch < channels; ch++) {
    const src = sourceBuf.getChannelData(ch);
    const dst = outBuf.getChannelData(ch);

    for (let i = 0; i < outLength; i++) {
      dst[i] = src[sIdx + i];
    }

    for (let k = 0; k < crossfadeLen; k++) {
      const t = k / crossfadeLen;
      const gTail = Math.cos(t * Math.PI * 0.5);
      const gHead = Math.sin(t * Math.PI * 0.5);
      const endPos = outLength - crossfadeLen + k;
      const startPos = loopStartInOut + k;
      if (endPos < outLength && startPos < outLength) {
        dst[endPos] = dst[endPos] * gTail + dst[startPos] * gHead;
      }
    }
  }

  return {
    buf: outBuf,
    loopStart: loopStartInOut / sr,
    loopEnd: outLength / sr
  };
}

function detectAudioBounds(audioBuf, url) {
  if (url === PACK_FILE) {
    return { start: 0, end: audioBuf.duration };
  }

  const data = audioBuf.getChannelData(0);
  const sampleRate = audioBuf.sampleRate;
  const startThreshold = 0.08;
  const endThreshold = 0.035;

  let firstActiveSample = 0;
  for (let i = 0; i < data.length; i++) {
    if (Math.abs(data[i]) > startThreshold) {
      firstActiveSample = i;
      break;
    }
  }

  let lastActiveSample = data.length - 1;
  for (let i = data.length - 1; i >= 0; i--) {
    if (Math.abs(data[i]) > endThreshold) {
      lastActiveSample = i;
      break;
    }
  }

  let startSec = firstActiveSample / sampleRate;
  let endSec = lastActiveSample / sampleRate;

  if (url.endsWith('_hilo_2.wav') || url.endsWith('_yelp_2.wav') || url.endsWith('_manual.wav')) {
    startSec = Math.min(audioBuf.duration * 0.4, startSec + 0.14);
  }

  if (url.endsWith('_hilo_2.wav')) {
    endSec = Math.max(startSec + 0.25, endSec - 0.32);
  } else if (url.endsWith('_wail_2.wav')) {
    endSec = Math.max(startSec + 0.25, endSec - 0.38);
  }

  if (endSec <= startSec + 0.1 || endSec > audioBuf.duration) {
    endSec = audioBuf.duration;
  }

  return { start: startSec, end: endSec };
}

async function fetchRawAudio(url) {
  if (rawArrayCache[url]) return rawArrayCache[url];
  try {
    const resp = await fetch(url);
    if (!resp.ok) return null;
    const arrayBuf = await resp.arrayBuffer();
    rawArrayCache[url] = arrayBuf;
    return arrayBuf;
  } catch (e) {
    return null;
  }
}

async function loadSoundBuffer(url) {
  if (bufferCache[url]) return bufferCache[url];
  initAudioCtx();
  try {
    const raw = await fetchRawAudio(url);
    if (!raw) return null;
    const audioBuf = await audioCtx.decodeAudioData(raw.slice(0));
    if (!audioBuf || audioBuf.length === 0) return null;
    bufferCache[url] = audioBuf;
    trimBoundsCache[url] = detectAudioBounds(audioBuf, url);

    if (url === PACK_FILE) {
      Object.entries(PACK_SLICES).forEach(([mode, slice]) => {
        if (mode === 'pa') {
          const paResult = buildAttackPlusTailBuffer(audioBuf, slice.start, slice.end, 0.15);
          seamlessPackBuffers[mode] = paResult.buf;
          packLoopPoints[mode] = { start: paResult.loopStart, end: paResult.loopEnd };
        } else {
          const b = buildSeamlessLoopBuffer(audioBuf, slice.start, slice.end, 0.04);
          seamlessPackBuffers[mode] = b;
          packLoopPoints[mode] = { start: 0, end: b.duration };
        }
      });
    }

    return audioBuf;
  } catch (e) {
    return null;
  }
}

function preloadUnitSounds(unit) {
  const names = [
    'wail_1', 'wail_2', 'yelp_1', 'yelp_2',
    'hilo_1', 'hilo_2', 'horn'
  ];
  names.forEach(n => {
    const url = `sounds/${unit}_${n}.wav`;
    fetchRawAudio(url).then(() => {
      if (audioCtx) loadSoundBuffer(url);
    });
  });

  fetchRawAudio(PACK_FILE).then(() => {
    if (audioCtx) loadSoundBuffer(PACK_FILE);
  });
}
function syncGains() {
  if (!audioCtx) return;
  const now = audioCtx.currentTime;
  const inManTail = !isManHeld && manTailUntil > now;

  if (manualGain) {
    manualGain.gain.cancelScheduledValues(now);
    if (isHornActive) {
      manualGain.gain.setTargetAtTime(0.0, now, 0.008);
    } else if (isManHeld) {
      manualGain.gain.setTargetAtTime(currentVolume, now, 0.006);
    } else if (inManTail) {
      const remaining = Math.max(0.008, manTailUntil - now);
      const ratio = Math.min(1, remaining / MAN_TAIL_DURATION);
      manualGain.gain.setValueAtTime(Math.max(0.001, currentVolume * ratio), now);
      manualGain.gain.linearRampToValueAtTime(0.0, manTailUntil);
    } else {
      manualGain.gain.setTargetAtTime(0.0, now, 0.006);
    }
  }

  if (hornGain) {
    hornGain.gain.cancelScheduledValues(now);
    const targetHornVol = isHornActive ? (currentVolume * HORN_VOL_MULT) : 0.0;
    hornGain.gain.setTargetAtTime(targetHornVol, now, 0.006);
  }
}

function setSignalLed(active) {
  const ledSig = document.getElementById('ledSig');
  if (!ledSig) return;
  if (active) ledSig.classList.add('sig-active');
  else ledSig.classList.remove('sig-active');
}

function setTactileLock(locked) {
  document.querySelectorAll('.tactile-lock-group').forEach(row => {
    if (locked) row.classList.add('locked');
    else row.classList.remove('locked');
  });
}

function updateModeReadouts(text) {
  document.querySelectorAll('.mode-readout').forEach(el => {
    el.innerText = text;
  });
}

function updateSubKnobState() {
  const isSiren = isPoweredOn && currentMode && sirenModes.includes(currentMode);

  document.querySelectorAll('.siren-dial-unit').forEach(unit => {
    if (isSiren) unit.classList.remove('locked');
    else unit.classList.add('locked');
  });

  document.querySelectorAll('.siren-knob-el').forEach(knob => {
    const angle = isSiren ? (subTone === 1 ? -45 : 45) : 0;
    knob.style.transform = `rotate(${angle}deg)`;
  });

  document.querySelectorAll('.siren-dial-readout').forEach(el => {
    if (isSiren) {
      el.innerText = `ТОН ${subTone}`;
    } else {
      el.innerText = 'LOCKED';
    }
  });
}

function togglePower() {
  initAudioCtx();
  isPoweredOn = !isPoweredOn;
  const pwrBtn = document.getElementById('pwrBtn');
  const faceplate = document.getElementById('faceplate');
  const pwrCaption = document.getElementById('pwrCaption');
  const ledPwr = document.getElementById('ledPwr');

  if (isPoweredOn) {
    pwrBtn.classList.remove('pwr-off');
    pwrBtn.classList.add('pwr-on');
    ledPwr.classList.add('pwr-active');
    faceplate.classList.remove('disabled');
    pwrCaption.innerText = 'СИСТЕМА АКТИВНА';
    resetTrackOffsets();
    selectMode('standby');
  } else {
    pwrBtn.classList.remove('pwr-on');
    pwrBtn.classList.add('pwr-off');
    ledPwr.classList.remove('pwr-active');
    setSignalLed(false);
    faceplate.classList.add('disabled');
    pwrCaption.innerText = 'ПИТАНИЕ ВЫКЛЮЧЕНО';
    stopAllSounds();
    resetTrackOffsets();
    currentMode = null;
    setTactileLock(true);
    updateSubKnobState();
    document.querySelectorAll('[data-mode]').forEach(b => b.classList.remove('active', 'siren-on'));
    document.getElementById('mainStatusText').innerText = 'OFF';
    updateModeReadouts('OFF');
  }
}

function openUnitSheet() {
  document.getElementById('sheetBackdrop').classList.add('open');
  document.getElementById('unitSheet').classList.add('open');
}

function closeUnitSheet() {
  document.getElementById('sheetBackdrop').classList.remove('open');
  document.getElementById('unitSheet').classList.remove('open');
}

function chooseUnit(unitKey, brandWord, modelWord, el) {
  initAudioCtx();
  currentUnit = unitKey;
  preloadUnitSounds(unitKey);
  resetTrackOffsets();
  document.getElementById('topBrandTitle').innerHTML = `${brandWord} <span>${modelWord}</span>`;

  document.body.classList.remove('unit-hazard', 'unit-federal', 'unit-elina');
  document.body.classList.add('unit-' + unitKey);

  document.querySelectorAll('.sheet-item').forEach(i => i.classList.remove('selected'));
  el.classList.add('selected');
  closeUnitSheet();
  updateSubKnobState();

  if (isManHeld) {
    stopManualSound();
    startManualPlay();
  }
}

function selectMode(mode) {
  if (!isPoweredOn) return;
  initAudioCtx();
  if (currentMode !== mode) {
    subTone = 1;
    resetTrackOffsets();
  }
  currentMode = mode;
  stopManualSound();
  resetTrackOffsets();
  setTactileLock(false);

  document.querySelectorAll('.mode-knob-el').forEach(knob => {
    knob.style.transform = `rotate(${modeAngles[mode]}deg)`;
  });

  document.querySelectorAll('[data-mode]').forEach(b => b.classList.remove('active', 'siren-on'));
  const isSiren = sirenModes.includes(mode);

  document.querySelectorAll(`[data-mode="${mode}"]`).forEach(btn => {
    btn.classList.add(isSiren ? 'siren-on' : 'active');
  });

  updateSubKnobState();

  setSignalLed(isHornActive || isManHeld);
  const label = isSiren ? `${mode.toUpperCase()} ${subTone}` : mode.toUpperCase();
  updateModeReadouts(label);
  document.getElementById('mainStatusText').innerText = isHornActive ? 'AIR HORN' : label;

  if (isManHeld) {
    startManualPlay();
  }
}

function cycleMode() {
  if (!isPoweredOn) return;
  if (!currentMode) {
    selectMode(modeOrder);
    return;
  }
  const idx = modeOrder.indexOf(currentMode);
  const next = modeOrder[(idx + 1) % modeOrder.length];
  selectMode(next);
}

function cycleSirenTone() {
  if (!isPoweredOn || !currentMode || !sirenModes.includes(currentMode)) return;
  subTone = (subTone === 1) ? 2 : 1;
  resetTrackOffsets();

  updateSubKnobState();

  const label = `${currentMode.toUpperCase()} ${subTone}`;
  updateModeReadouts(label);
  if (!isHornActive) {
    document.getElementById('mainStatusText').innerText = label;
  }

  if (isManHeld) {
    stopManualSound();
    startManualPlay();
  }
}
function getSoundUrlForManual() {
  if (currentMode === 'wail' && subTone === 1) {
    return `sounds/${currentUnit}_hilo_2.wav`;
  }
  if (sirenModes.includes(currentMode)) {
    return `sounds/${currentUnit}_${currentMode}_${subTone}.wav`;
  }
  return null;
}

function scheduleManTailDecay(durationSec) {
  if (!audioCtx || !manualSource || durationSec <= 0.005) {
    stopManualSound();
    if (isPoweredOn && !isHornActive) {
      setSignalLed(false);
      document.getElementById('mainStatusText').innerText = getIdleDisplayText();
    }
    return;
  }

  const now = audioCtx.currentTime;
  const token = manPlayToken;
  manTailRemaining = durationSec;
  manTailUntil = now + durationSec;
  syncGains();

  if (manTailTimer) clearTimeout(manTailTimer);
  manTailTimer = setTimeout(() => {
    if (token !== manPlayToken || isManHeld || isHornActive) return;
    stopManualSound();
    if (isPoweredOn) {
      setSignalLed(false);
      document.getElementById('mainStatusText').innerText = getIdleDisplayText();
    }
  }, durationSec * 1000);
}

function stopManualSound() {
  if (manTailTimer) {
    clearTimeout(manTailTimer);
    manTailTimer = null;
  }
  manTailUntil = 0;
  manTailRemaining = 0;

  if (manualSource) {
    const key = manualSource._trackKey;
    const bounds = manualSource._bounds || { start: 0, end: manualSource._duration || 0 };
    const playableSpan = bounds.end - bounds.start;
    if (key && key !== 'pack_pa' && playableSpan > 0 && audioCtx && manualStartTime > 0) {
      const elapsed = Math.max(0, audioCtx.currentTime - manualStartTime);
      const prevRel = Math.max(0, (trackOffsets[key] || bounds.start) - bounds.start);
      trackOffsets[key] = bounds.start + ((prevRel + elapsed) % playableSpan);
    }
    try { manualSource.stop(); } catch (e) {}
    manualSource.disconnect();
    manualSource = null;
  }

  if (manualGain) {
    manualGain.disconnect();
    manualGain = null;
  }
}

function killHornSource() {
  if (hornGain && audioCtx) {
    hornGain.gain.cancelScheduledValues(audioCtx.currentTime);
    hornGain.gain.setValueAtTime(0.0, audioCtx.currentTime);
    hornGain.disconnect();
    hornGain = null;
  }
  if (hornSource) {
    try { hornSource.stop(); } catch (e) {}
    hornSource.disconnect();
    hornSource = null;
  }
}

function stopHornSound() {
  hornPlayToken++;
  killHornSource();
  isHornActive = false;
  syncGains();
}

function stopAllSounds() {
  manPlayToken++;
  isHornHeld = false;
  isManHeld = false;
  document.querySelectorAll('.btn-man-el').forEach(b => b.classList.remove('pressed'));
  document.querySelectorAll('.btn-horn-el').forEach(b => b.classList.remove('pressed'));
  stopManualSound();
  stopHornSound();
}

function emergencyStop() {
  if (!isPoweredOn) return;
  stopAllSounds();
  resetTrackOffsets();
  setSignalLed(false);
  currentMode = null;
  subTone = 1;
  setTactileLock(true);
  updateSubKnobState();
  document.querySelectorAll('[data-mode]').forEach(b => b.classList.remove('active', 'siren-on'));
  document.querySelectorAll('.mode-knob-el').forEach(k => {
    k.style.transform = 'rotate(0deg)';
  });
  updateModeReadouts('—');
  document.getElementById('mainStatusText').innerText = '—';
}

function getIdleDisplayText() {
  if (!currentMode) return '—';
  return sirenModes.includes(currentMode)
    ? `${currentMode.toUpperCase()} ${subTone}`
    : currentMode.toUpperCase();
}
function releaseHornBtn() {
  if (!isHornHeld && !isHornActive) return;
  isHornHeld = false;
  document.querySelectorAll('.btn-horn-el').forEach(b => b.classList.remove('pressed'));

  hornPlayToken++;
  isHornActive = false;
  killHornSource();

  if (!isPoweredOn) return;

  if (isManHeld && currentMode) {
    setSignalLed(true);
    const label = sirenModes.includes(currentMode)
      ? `${currentMode.toUpperCase()} ${subTone}`
      : 'MANUAL';
    document.getElementById('mainStatusText').innerText = label;
    if (!manualSource) {
      startManualPlay();
    } else {
      syncGains();
    }
    return;
  }

  stopManualSound();
  setSignalLed(false);
  document.getElementById('mainStatusText').innerText = getIdleDisplayText();
}

async function triggerHorn() {
  if (!isPoweredOn || !currentMode) return;

  initAudioCtx();
  const token = ++hornPlayToken;
  isHornHeld = true;
  document.querySelectorAll('.btn-horn-el').forEach(b => b.classList.add('pressed'));

  let url = `sounds/${currentUnit}_horn.wav`;
  let buf = bufferCache[url] || await loadSoundBuffer(url);
  if (!buf) {
    url = `sounds/${currentUnit}_hilo_2.wav`;
    buf = bufferCache[url] || await loadSoundBuffer(url);
  }
  if (!buf || !isPoweredOn || !isHornHeld || token !== hornPlayToken) return;

  if (manualSource) {
    stopManualSound();
  }

  killHornSource();
  isHornActive = true;
  syncGains();

  const bounds = trimBoundsCache[url] || { start: 0, end: buf.duration };
  hornSource = audioCtx.createBufferSource();
  hornSource.buffer = buf;
  hornSource.loop = true;
  hornSource.loopStart = bounds.start;
  hornSource.loopEnd = bounds.end;

  hornGain = audioCtx.createGain();
  hornGain.gain.setValueAtTime(0.001, audioCtx.currentTime);
  hornGain.gain.linearRampToValueAtTime(currentVolume * HORN_VOL_MULT, audioCtx.currentTime + 0.006);

  hornSource.connect(hornGain);
  hornGain.connect(masterBus);
  hornSource.start(0, bounds.start);

  setSignalLed(true);
  document.getElementById('mainStatusText').innerText = 'AIR HORN';
}

async function startManualPlay() {
  if (!isPoweredOn || !currentMode || !isManHeld) return;
  const token = ++manPlayToken;

  let playBuf = null;
  let trackKey = '';
  let loopBounds = null;
  let startOffset = 0;

  if (packModes.includes(currentMode)) {
    const rawPack = bufferCache[PACK_FILE] || await loadSoundBuffer(PACK_FILE);
    if (!rawPack || !isManHeld || !isPoweredOn || token !== manPlayToken) return;

    playBuf = seamlessPackBuffers[currentMode];
    trackKey = `pack_${currentMode}`;
    const lp = packLoopPoints[currentMode] || { start: 0, end: playBuf.duration };
    loopBounds = { start: lp.start, end: lp.end };

    if (currentMode === 'pa') {
      startOffset = 0;
    } else {
      let saved = trackOffsets[trackKey];
      startOffset = (typeof saved === 'number' && saved >= loopBounds.start && saved < loopBounds.end)
        ? saved
        : loopBounds.start;
    }
  } else {
    const targetUrl = getSoundUrlForManual();
    if (!targetUrl) return;

    playBuf = bufferCache[targetUrl] || await loadSoundBuffer(targetUrl);
    if (!playBuf || !isManHeld || !isPoweredOn || token !== manPlayToken) return;

    trackKey = targetUrl;
    const bounds = trimBoundsCache[targetUrl] || { start: 0, end: playBuf.duration };
    const safeStart = Math.max(0, Math.min(bounds.start, playBuf.duration - 0.1));
    const safeEnd = Math.max(safeStart + 0.08, Math.min(bounds.end, playBuf.duration));
    loopBounds = { start: safeStart, end: safeEnd };

    let saved = trackOffsets[trackKey];
    startOffset = (typeof saved === 'number' && saved >= loopBounds.start && saved < loopBounds.end)
      ? saved
      : loopBounds.start;
  }

  stopManualSound();

  const now = audioCtx.currentTime;
  if (tapBassFilter) {
    tapBassFilter.gain.cancelScheduledValues(now);
    if (currentMode === 'pa') {
      tapBassFilter.gain.setValueAtTime(3.8, now);
      tapBassFilter.gain.setTargetAtTime(0.0, now + 0.09, 0.045);
    } else {
      tapBassFilter.gain.setValueAtTime(0.0, now);
    }
  }

  manualSource = audioCtx.createBufferSource();
  manualSource.buffer = playBuf;
  manualSource.loop = true;
  manualSource.loopStart = loopBounds.start;
  manualSource.loopEnd = loopBounds.end;
  manualSource._trackKey = trackKey;
  manualSource._bounds = loopBounds;
  manualSource._duration = playBuf.duration;

  manualGain = audioCtx.createGain();
  const initialVol = isHornActive ? 0.0 : currentVolume;
  manualGain.gain.setValueAtTime(initialVol, now);

  manualSource.connect(manualGain);
  manualGain.connect(masterBus);

  manualStartTime = now;
  manualSource.start(0, startOffset);

  setSignalLed(true);
  if (!isHornActive) {
    const label = sirenModes.includes(currentMode)
      ? `${currentMode.toUpperCase()} ${subTone}`
      : 'MANUAL';
    document.getElementById('mainStatusText').innerText = label;
  }
}

function pressMan() {
  if (!isPoweredOn || !currentMode) return;
  initAudioCtx();

  isManHeld = true;
  document.querySelectorAll('.btn-man-el').forEach(b => b.classList.add('pressed'));

  if (isHornActive) {
    stopHornSound();
    isHornHeld = false;
    document.querySelectorAll('.btn-horn-el').forEach(b => b.classList.remove('pressed'));
  }

  startManualPlay();
}

function releaseMan() {
  if (!isManHeld) return;
  isManHeld = false;
  document.querySelectorAll('.btn-man-el').forEach(b => b.classList.remove('pressed'));

  if (isPoweredOn && manualSource && manualGain && audioCtx) {
    scheduleManTailDecay(MAN_TAIL_DURATION);
    return;
  }

  stopManualSound();
  if (isPoweredOn && !isHornActive) {
    setSignalLed(false);
    document.getElementById('mainStatusText').innerText = getIdleDisplayText();
  }
}

function bindInstantHold(selector, downFn, upFn) {
  document.querySelectorAll(selector).forEach(el => {
    el.addEventListener('mousedown', (e) => {
      if (e.button === 0) downFn();
    });
    el.addEventListener('mouseup', upFn);
    el.addEventListener('mouseleave', upFn);
    el.addEventListener('touchstart', (e) => {
      e.preventDefault();
      downFn();
    }, { passive: false });
    el.addEventListener('touchend', (e) => {
      e.preventDefault();
      upFn();
    });
    el.addEventListener('touchcancel', upFn);
  });
}

bindInstantHold('.btn-horn-el', triggerHorn, releaseHornBtn);
bindInstantHold('.btn-man-el', pressMan, releaseMan);

let draggingVol = false;
let volStartY = 0;
let volStartVal = currentVolume;

function updateVolumeUI(val) {
  currentVolume = Math.max(0, Math.min(1, val));
  const deg = -135 + currentVolume * 270;
  document.querySelectorAll('.vol-knob-el').forEach(k => {
    k.style.transform = `rotate(${deg}deg)`;
  });

  const pct = Math.round(currentVolume * 100);
  document.querySelectorAll('.vol-readout').forEach(el => {
    el.innerText = pct + '%';
  });
  const meterPercent = document.getElementById('meterPercent');
  if (meterPercent) meterPercent.innerText = pct + '%';

  const activeCount = Math.round(currentVolume * 10);
  document.querySelectorAll('.meter-seg').forEach((seg, idx) => {
    if (idx < activeCount) seg.classList.add('active');
    else seg.classList.remove('active');
  });

  syncGains();
}

updateVolumeUI(1.0);

document.querySelectorAll('.vol-knob-el').forEach(knob => {
  knob.addEventListener('mousedown', (e) => {
    draggingVol = true;
    volStartY = e.clientY;
    volStartVal = currentVolume;
  });

  knob.addEventListener('touchstart', (e) => {
    if (e.cancelable) e.preventDefault();
    if (e.touches && e.touches.length > 0) {
      draggingVol = true;
      volStartY = e.touches.clientY;
      volStartVal = currentVolume;
    }
  }, { passive: false });

  knob.addEventListener('wheel', (e) => {
    e.preventDefault();
    updateVolumeUI(currentVolume + (e.deltaY < 0 ? 0.05 : -0.05));
  }, { passive: false });
});

window.addEventListener('mousemove', (e) => {
  if (draggingVol) {
    updateVolumeUI(volStartVal + (volStartY - e.clientY) / 140);
  }
});

window.addEventListener('mouseup', () => {
  draggingVol = false;
});

window.addEventListener('touchmove', (e) => {
  if (!draggingVol) return;
  if (e.cancelable) e.preventDefault();
  if (e.touches && e.touches.length > 0) {
    updateVolumeUI(volStartVal + (volStartY - e.touches.clientY) / 140);
  }
}, { passive: false });

window.addEventListener('touchend', () => {
  draggingVol = false;
});

window.addEventListener('touchcancel', () => {
  draggingVol = false;
});

document.addEventListener('visibilitychange', () => {
  if (document.hidden) {
    stopAllSounds();
    if (isPoweredOn) setSignalLed(false);
    document.getElementById('mainStatusText').innerText = getIdleDisplayText();
  }
});

window.addEventListener('pagehide', () => {
  stopAllSounds();
});

document.addEventListener('pointerdown', () => {
  initAudioCtx();
  preloadUnitSounds(currentUnit);
}, { once: true });

preloadUnitSounds(currentUnit);
selectMode('standby');