require import AllCore Distr DInterval.

module Rej = {
  proc s() : int = {
    var x;
    x <$ [0..7];
    while (6 <= x) {
      x <$ [0..7];
    }
    return x;
  }
}.

lemma rej_uniform (k : int) &m :
  0 <= k < 6 => Pr[Rej.s() @ &m : res = k] = 1%r / 6%r.
