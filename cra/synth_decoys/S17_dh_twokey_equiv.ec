require import AllCore Int Real Distr DBool.
require (*--*) DiffieHellman.

pragma +implicits.
clone DiffieHellman as DH.
import DH.DDH DH.G DH.GP DH.FD DH.GP.ZModE.

module type PairOrcl = {
  proc enc(m0 m1 : group) : group * group * group
}.

module type PairAdv (O : PairOrcl) = {
  proc guess(pk1 pk2 : group) : bool
}.

module PairReal : PairOrcl = {
  var pk1 : group
  var pk2 : group
  var b   : bool

  proc enc(m0 m1 : group) : group * group * group = {
    var y;
    y <$ dt;
    return (g ^ y, pk1 ^ y * (if b then m1 else m0), pk2 ^ y);
  }
}.

module PairRerand : PairOrcl = {
  var pk1 : group
  var pk2 : group
  var gy  : group
  var gz1 : group
  var gz2 : group
  var b   : bool

  proc enc(m0 m1 : group) : group * group * group = {
    var r, s;
    r <$ dt;
    s <$ dt;
    return (gy ^ r * g ^ s, gz1 ^ r * pk1 ^ s * (if b then m1 else m0), gz2 ^ r * pk2 ^ s);
  }
}.

module GPairReal (A : PairAdv) = {
  proc main() : bool = {
    var x1, x2, b';
    x1 <$ dt;
    x2 <$ dt;
    PairReal.pk1 <- g ^ x1;
    PairReal.pk2 <- g ^ x2;
    PairReal.b <$ {0,1};
    b' <@ A(PairReal).guess(g ^ x1, g ^ x2);
    return b' = PairReal.b;
  }
}.

module GPairRerand (A : PairAdv) = {
  proc main() : bool = {
    var x1, x2, y, b';
    x1 <$ dt;
    x2 <$ dt;
    y  <$ dt;
    PairRerand.pk1 <- g ^ x1;
    PairRerand.pk2 <- g ^ x2;
    PairRerand.gy  <- g ^ y;
    PairRerand.gz1 <- g ^ (x1 * y);
    PairRerand.gz2 <- g ^ (x2 * y);
    PairRerand.b <$ {0,1};
    b' <@ A(PairRerand).guess(g ^ x1, g ^ x2);
    return b' = PairRerand.b;
  }
}.

section TwinMulti.
  declare module A <: PairAdv { -PairReal, -PairRerand }.
  declare axiom A_ll : forall (O <: PairOrcl { -A }), islossless O.enc => islossless A(O).guess.

  lemma twin_pair_real_rerand &m :
    Pr[GPairReal(A).main() @ &m : res] = Pr[GPairRerand(A).main() @ &m : res].
