require import AllCore Distr DBool List.
require (*--*) BitWord.
clone import BitWord as BW.
op du : word distr = DWord.dunifin.

module Pad = {
  proc enc(m : word) : word = {
    var k;
    k <$ du;
    return m +^ k;
  }
}.

lemma pad_uniform (m : word) (c : word) &m :
  Pr[Pad.enc(m) @ &m : res = c] = mu1 du c.
