require import AllCore Distr DBool.
require (*--*) DLog.
clone DLog as DL.
import DL.G DL.GP DL.FD DL.GP.ZModE.

module TwinA = {
  proc run(x1 x2 : exp, m : group) : group * group * group = {
    var y, r;
    y <$ dt;
    r <$ dt;
    return (g ^ y * g ^ r, (g ^ x1) ^ y * (g ^ x1) ^ r * m, (g ^ x2) ^ y * (g ^ x2) ^ r);
  }
}.

module TwinB = {
  proc run(x1 x2 : exp, m : group) : group * group * group = {
    var y;
    y <$ dt;
    return (g ^ y, (g ^ x1) ^ y * m, (g ^ x2) ^ y);
  }
}.

equiv twin_rerand_equiv : TwinA.run ~ TwinB.run : ={x1, x2, m} ==> ={res}.
