// Runs on the audio thread. Sends every input block, stamped with the exact
// context frame it arrived on, so takes can be placed to the sample.
class Recorder extends AudioWorkletProcessor {
  constructor() { super(); this.size = 2048; this.fresh(); }
  fresh() { this.a = new Float32Array(this.size); this.b = new Float32Array(this.size); this.n = 0; this.stereo = false; }
  process(inputs) {
    const inp = inputs[0], N = 128;
    if (this.n === 0) this.frame = currentFrame;
    if (inp && inp[0]) {
      this.a.set(inp[0], this.n);
      this.b.set(inp[1] || inp[0], this.n);
      if (inp[1]) this.stereo = true;
    }
    this.n += N;
    if (this.n >= this.size) {
      const a = this.a, b = this.b;
      this.port.postMessage({ f: this.frame, a, b, stereo: this.stereo }, [a.buffer, b.buffer]);
      this.fresh();
    }
    return true;
  }
}
registerProcessor('recorder', Recorder);
