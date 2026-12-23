require import AllCore Distr DBool.
require (*--*) DLog.
clone DLog as DL.
import DL.G DL.GP DL.FD DL.GP.ZModE.

op h0 : group.

module EqLog = {
  proc run(w : exp) : bool = {
    var r, a1, a2, e, z;
    r <$ dt;
    a1 <- g ^ r;
    a2 <- h0 ^ r;
    e <$ dt;
    z <- r + e * w;
    return g ^ z = a1 * (g ^ w) ^ e /\ h0 ^ z = a2 * (h0 ^ w) ^ e;
  }
}.

lemma eqlog_complete (w : exp) &m : Pr[EqLog.run(w) @ &m : res] = 1%r.
