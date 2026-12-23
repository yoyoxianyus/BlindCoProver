require import AllCore Distr DBool.
require (*--*) DLog.
clone DLog as DL.
import DL.G DL.GP DL.FD DL.GP.ZModE.

module AffHit = {
  proc run(a b : exp) : bool = {
    var x, y;
    x <$ dt;
    y <$ dt;
    return y = a * x + b;
  }
}.

lemma affine_hit_pr (a b : exp) &m : Pr[AffHit.run(a, b) @ &m : res] = 1%r / order%r.
