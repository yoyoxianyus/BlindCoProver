require import AllCore Distr DBool.
require (*--*) DLog.
clone DLog as DL.
import DL.G DL.GP DL.FD DL.GP.ZModE.

module Enc = {
  proc main(sk : exp, m : group) : group * group = {
    var y;
    y <$ dt;
    return (g ^ y, (g ^ sk) ^ y * m);
  }
}.

module ReEnc = {
  proc main(sk : exp, m : group) : group * group = {
    var y, r, c;
    y <$ dt;
    c <- (g ^ y, (g ^ sk) ^ y * m);
    r <$ dt;
    return (c.`1 * g ^ r, c.`2 * (g ^ sk) ^ r);
  }
}.

equiv rerand_fresh : ReEnc.main ~ Enc.main : ={sk, m} ==> ={res}.
