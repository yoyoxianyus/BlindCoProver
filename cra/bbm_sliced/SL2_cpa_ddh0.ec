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
module LR_Oracle : LR_Orcl = {
  var pk : group
  var b  : bool
  proc enc(m0 m1 : group) : group * group = {
    var y;
    y <$ dt;
    return (g ^ y, pk ^ y * (if b then m1 else m0));
  }
}.
module MQ_CPA (A : MQ_Adversary) = {
  proc main() : bool = {
    var sk, b';
    sk <$ dt;
    LR_Oracle.pk <- g ^ sk;
    LR_Oracle.b  <$ {0,1};
    b' <@ A(LR_Oracle).guess(g ^ sk);
    return b' = LR_Oracle.b;
  }
}.
module RSR_Oracle : LR_Orcl = {
  var gx : group
  var gy : group
  var gz : group
  var b  : bool
  proc enc(m0 m1 : group) : group * group = {
    var r, s;
    r <$ dt;
    s <$ dt;
    return (gy ^ r * g ^ s, gz ^ r * gx ^ s * (if b then m1 else m0));
  }
}.
module DDH_RSR (A : MQ_Adversary) : DH.DDH.Adversary = {
  proc guess(gx gy gz : group) : bool = {
    var b';
    RSR_Oracle.gx <- gx;
    RSR_Oracle.gy <- gy;
    RSR_Oracle.gz <- gz;
    RSR_Oracle.b  <$ {0,1};
    b' <@ A(RSR_Oracle).guess(gx);
    return b' = RSR_Oracle.b;
  }
}.

section S_L2.
  declare module A <: MQ_Adversary { -LR_Oracle, -RSR_Oracle }.
  declare axiom A_ll : forall (O <: LR_Orcl { -A }), islossless O.enc => islossless A(O).guess.
  lemma L2_cpa_ddh0 &m :
    Pr[MQ_CPA(A).main() @ &m : res] = Pr[DDH0(DDH_RSR(A)).main() @ &m : res].
