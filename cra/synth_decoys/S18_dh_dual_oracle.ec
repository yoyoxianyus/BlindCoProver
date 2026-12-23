require import AllCore Int Real Distr DBool.
require (*--*) DiffieHellman.

pragma +implicits.
clone DiffieHellman as DH.
import DH.DDH DH.G DH.GP DH.FD DH.GP.ZModE.

module type ShiftOrcl = {
  proc enc(m0 m1 : group) : group * group
}.

module type ShiftAdv (O : ShiftOrcl) = {
  proc guess(pk : group) : bool
}.

module Track = {
  var bad : bool
  var a   : exp
  var c   : exp
}.

module ShiftO1 : ShiftOrcl = {
  var k : exp
  proc enc(m0 m1 : group) : group * group = {
    var u, v;
    u <$ dt;
    v <$ dt;
    return (g ^ (u + k), g ^ (v + k * u));
  }
}.

module ShiftO2 : ShiftOrcl = {
  proc enc(m0 m1 : group) : group * group = {
    var u, v;
    u <$ dt;
    v <$ dt;
    return (g ^ u, g ^ v);
  }
}.

module GShift1 (A : ShiftAdv) = {
  proc main() : bool = {
    var x, y, z, b, b';
    x <$ dt;
    y <$ dt;
    z <$ dt;
    Track.a <- x;
    Track.c <- y;
    Track.bad <- (z = x + y);
    ShiftO1.k <- x;
    b <$ {0,1};
    b' <@ A(ShiftO1).guess(g ^ x);
    return b' = b;
  }
}.

module GShift2 (A : ShiftAdv) = {
  proc main() : bool = {
    var x, y, z, b, b';
    x <$ dt;
    y <$ dt;
    z <$ dt;
    Track.a <- x;
    Track.c <- y;
    Track.bad <- (z = x + y);
    b <$ {0,1};
    b' <@ A(ShiftO2).guess(g ^ x);
    return b' = b;
  }
}.

section DualShift.
  declare module A <: ShiftAdv { -ShiftO1, -ShiftO2, -Track }.
  declare axiom A_ll : forall (O <: ShiftOrcl { -A }), islossless O.enc => islossless A(O).guess.

  lemma dual_shift_good &m :
    Pr[GShift1(A).main() @ &m : res /\ !Track.bad] =
    Pr[GShift2(A).main() @ &m : res /\ !Track.bad].
