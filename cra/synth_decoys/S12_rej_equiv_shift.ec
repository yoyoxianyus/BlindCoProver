require import AllCore Distr DInterval.

module RejA = {
  proc sample() : int = {
    var x;
    x <$ [0..5];
    while (4 <= x) {
      x <$ [0..5];
    }
    return x;
  }
}.

module RejB = {
  proc sample() : int = {
    var x;
    x <$ [0..5];
    while (x < 2) {
      x <$ [0..5];
    }
    return x - 2;
  }
}.

equiv rej_shift_equiv : RejA.sample ~ RejB.sample : true ==> ={res}.
