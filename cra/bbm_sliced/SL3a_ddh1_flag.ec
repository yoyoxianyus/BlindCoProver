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
module Flag = {
  var bad : bool
  var x   : exp
  var y   : exp
  var z   : exp
}.
module DDH1_Flag (A : MQ_Adversary) = {
  proc main() : bool = {
    var x, y, z, b';
    x <$ dt;
    y <$ dt;
    z <$ dt;
    Flag.x   <- x;
    Flag.y   <- y;
    Flag.z   <- z;
    Flag.bad <- (z = x * y);
    RSR_Oracle.gx <- g ^ x;
    RSR_Oracle.gy <- g ^ y;
    RSR_Oracle.gz <- g ^ z;
    RSR_Oracle.b  <$ {0,1};
    b' <@ A(RSR_Oracle).guess(g ^ x);
    return b' = RSR_Oracle.b;
  }
}.

section S_L3a.
  declare module A <: MQ_Adversary { -RSR_Oracle, -Flag }.
  declare axiom A_ll : forall (O <: LR_Orcl { -A }), islossless O.enc => islossless A(O).guess.
  lemma L3a_ddh1_flag &m :
    Pr[DDH1(DDH_RSR(A)).main() @ &m : res] = Pr[DDH1_Flag(A).main() @ &m : res].
