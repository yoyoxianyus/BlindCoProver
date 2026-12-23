require import AllCore Int Real Distr DBool.
require (*--*) DiffieHellman.

pragma +implicits.
clone DiffieHellman as DH.
import DH.DDH DH.G DH.GP DH.FD DH.GP.ZModE.

module type MaskOrcl = {
  proc query(m : group) : group * group
}.

module type MaskAdv (O : MaskOrcl) = {
  proc run(pk : group) : bool
}.

module RealM : MaskOrcl = {
  var pk : group
  proc query(m : group) : group * group = {
    var y;
    y <$ dt;
    return (g ^ y, pk ^ y * m);
  }
}.

module ShiftM : MaskOrcl = {
  var pk : group
  var base : exp
  proc query(m : group) : group * group = {
    var r;
    r <$ dt;
    return (g ^ (base + r), pk ^ (base + r) * m);
  }
}.

module GReal (A : MaskAdv) = {
  proc main() : bool = {
    var sk, b;
    sk <$ dt;
    RealM.pk <- g ^ sk;
    b <@ A(RealM).run(g ^ sk);
    return b;
  }
}.

module GShift (A : MaskAdv) = {
  proc main() : bool = {
    var sk, t, b;
    sk <$ dt;
    t <$ dt;
    ShiftM.pk <- g ^ sk;
    ShiftM.base <- t;
    b <@ A(ShiftM).run(g ^ sk);
    return b;
  }
}.

section MaskEq.
  declare module A <: MaskAdv { -RealM, -ShiftM }.
  lemma oracle_shift_eq &m :
    Pr[GReal(A).main() @ &m : res] = Pr[GShift(A).main() @ &m : res].
