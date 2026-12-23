require import AllCore Int Real Distr DBool.
require (*--*) DiffieHellman.

pragma +implicits.
clone DiffieHellman as DH.
import DH.DDH DH.G DH.GP DH.FD DH.GP.ZModE.
import DH.GP.ZModE.ZModpField.

module type LR_Orcl = {
  proc enc(m0 m1 : group) : group * group
}.

module type MQ_Adversary (O : LR_Orcl) = {
  proc guess(pk : group) : bool
}.
module Ideal_Oracle : LR_Orcl = {
  proc enc(m0 m1 : group) : group * group = {
    var u, v;
    u <$ dt;
    v <$ dt;
    return (g ^ u, g ^ v);
  }
}.

module FlagOnly = {
  var bad : bool
}.
module IdealFlag (A : MQ_Adversary) = {
  proc main() : bool = {
    var x, y, z, b, b';
    x <$ dt;
    y <$ dt;
    z <$ dt;
    FlagOnly.bad <- (z = x * y);
    b <$ {0,1};
    b' <@ A(Ideal_Oracle).guess(g ^ x);
    return b' = b;
  }
}.
section S_L5.
  declare module A <: MQ_Adversary { -Ideal_Oracle, -FlagOnly }.
  declare axiom A_ll : forall (O <: LR_Orcl { -A }), islossless O.enc => islossless A(O).guess.
  lemma L5_bad_bound &m :
    Pr[IdealFlag(A).main() @ &m : FlagOnly.bad] = 1%r / order%r.
