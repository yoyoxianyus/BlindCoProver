require import AllCore Int Real Distr DBool.
require (*--*) DiffieHellman.

pragma +implicits.
clone DiffieHellman as DH.
import DH.DDH DH.G DH.GP DH.FD DH.GP.ZModE.

module type RandOrcl = {
  proc eval(x : group) : group * group
}.

module type RandAdv (O : RandOrcl) = {
  proc decide(h : group) : bool
}.

module DummyO : RandOrcl = {
  proc eval(x : group) : group * group = {
    var a, b;
    a <$ dt;
    b <$ dt;
    return (g ^ a, g ^ b);
  }
}.

module GBit (A : RandAdv) = {
  proc main() : bool = {
    var s, b, b';
    s <$ dt;
    b <$ {0,1};
    b' <@ A(DummyO).decide(g ^ s);
    return b' = b;
  }
}.

section BitHalf.
  declare module A <: RandAdv { -DummyO }.
  declare axiom A_ll : forall (O <: RandOrcl { -A }), islossless O.eval => islossless A(O).decide.
  lemma oracle_bit_half &m :
    Pr[GBit(A).main() @ &m : res] = 1%r / 2%r.
