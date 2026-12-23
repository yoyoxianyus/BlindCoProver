require import AllCore Distr DBool.
require (*--*) DLog.
clone DLog as DL.
import DL.G DL.GP DL.FD DL.GP.ZModE.

module BlindA = {
  proc run(a b : exp) : group * group = {
    var r, t;
    r <$ dt;
    t <$ dt;
    return (g ^ (r + t), (g ^ a) ^ (r + t) * g ^ b);
  }
}.

module BlindB = {
  proc run(a b : exp) : group * group = {
    var u;
    u <$ dt;
    return (g ^ u, (g ^ a) ^ u * g ^ b);
  }
}.

equiv blind_exp_equiv : BlindA.run ~ BlindB.run : ={a, b} ==> ={res}.
