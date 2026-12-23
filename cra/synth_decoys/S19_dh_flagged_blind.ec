require import AllCore Int Real Distr DBool.
require (*--*) DiffieHellman.

pragma +implicits.
clone DiffieHellman as DH.
import DH.DDH DH.G DH.GP DH.FD DH.GP.ZModE.

module type BlindOrcl = {
  proc query(m0 m1 : group) : group * group
}.

module type BlindAdv (O : BlindOrcl) = {
  proc guess(pk : group) : bool
}.

module Ev = {
  var bad : bool
  var s1  : exp
  var s2  : exp
}.

module BlindO : BlindOrcl = {
  var gx : group
  var gy : group
  var b  : bool

  proc query(m0 m1 : group) : group * group = {
    var r, t;
    r <$ dt;
    t <$ dt;
    return (g ^ r * gy ^ t, gx ^ r * (if b then m1 else m0));
  }
}.

module GBlindNoFlag (A : BlindAdv) = {
  proc main() : bool = {
    var x, y, z, b';
    x <$ dt;
    y <$ dt;
    z <$ dt;
    BlindO.gx <- g ^ x;
    BlindO.gy <- g ^ y;
    BlindO.b <$ {0,1};
    b' <@ A(BlindO).guess(g ^ x);
    return b' = BlindO.b;
  }
}.

module GBlindFlag (A : BlindAdv) = {
  proc main() : bool = {
    var x, y, z, b';
    x <$ dt;
    y <$ dt;
    z <$ dt;
    Ev.s1 <- x;
    Ev.s2 <- y;
    Ev.bad <- (z = x * y);
    BlindO.gx <- g ^ x;
    BlindO.gy <- g ^ y;
    BlindO.b <$ {0,1};
    b' <@ A(BlindO).guess(g ^ x);
    return b' = BlindO.b;
  }
}.

section FlagBlind.
  declare module A <: BlindAdv { -BlindO, -Ev }.
  declare axiom A_ll : forall (O <: BlindOrcl { -A }), islossless O.query => islossless A(O).guess.

  lemma blind_flag_eq &m :
    Pr[GBlindNoFlag(A).main() @ &m : res] = Pr[GBlindFlag(A).main() @ &m : res].
