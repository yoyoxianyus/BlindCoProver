require import AllCore Distr DBool.
require (*--*) DLog.
clone DLog as DL.
import DL.G DL.GP DL.FD DL.GP.ZModE.

op hbase : group.

module Okamoto = {
  proc run(w1 w2 : exp) : bool = {
    var r1, r2, t, c, z1, z2;
    r1 <$ dt;
    r2 <$ dt;
    t <- g ^ r1 * hbase ^ r2;
    c <$ dt;
    z1 <- r1 + c * w1;
    z2 <- r2 + c * w2;
    return g ^ z1 * hbase ^ z2 = t * (g ^ w1 * hbase ^ w2) ^ c;
  }
}.

lemma okamoto_complete (w1 w2 : exp) &m : Pr[Okamoto.run(w1, w2) @ &m : res] = 1%r.
