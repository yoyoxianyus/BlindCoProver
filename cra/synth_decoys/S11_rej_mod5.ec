require import AllCore Distr DInterval.

module Rej5 = {
  proc sample() : int = {
    var x;
    x <$ [0..7];
    while (5 <= x) {
      x <$ [0..7];
    }
    return x;
  }
}.

lemma rej5_uniform (k : int) &m :
  0 <= k < 5 => Pr[Rej5.sample() @ &m : res = k] = 1%r / 5%r.
