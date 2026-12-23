require import AllCore Distr DBool.
require (*--*) DLog.
clone DLog as DL.
import DL.G DL.GP DL.FD DL.GP.ZModE.

module MaskStep = {
  proc run(x m : group) : group * group = {
    var r, s;
    r <$ dt;
    s <$ dt;
    return (g ^ r, x ^ r * m * g ^ s);
  }
}.

module MaskRef = {
  proc run(x m : group) : group * group = {
    var r, u;
    r <$ dt;
    u <$ dt;
    return (g ^ r, g ^ u);
  }
}.

equiv mask_cancel_equiv : MaskStep.run ~ MaskRef.run : ={x, m} ==> ={res}.
