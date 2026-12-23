require import AllCore Distr DBool List.
require (*--*) BitWord.
clone import BitWord as BW.
op du : word distr = DWord.dunifin.

module XorCasc = {
  proc run(m : word) : word * word = {
    var k1, k2;
    k1 <$ du;
    k2 <$ du;
    return (k1, m +^ k1 +^ k2);
  }
}.

lemma xor_casc_uniform (m c1 c2 : word) &m :
  Pr[XorCasc.run(m) @ &m : res = (c1, c2)] = mu1 du c1 * mu1 du c2.
