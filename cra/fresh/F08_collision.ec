require import AllCore Distr DBool.
require (*--*) DLog.
clone DLog as DL.
import DL.G DL.GP DL.FD DL.GP.ZModE.

module Col = {
  proc main() : bool = {
    var x, y;
    x <$ dt;
    y <$ dt;
    return x = y;
  }
}.

lemma collision_pr &m : Pr[Col.main() @ &m : res] = 1%r / order%r.
