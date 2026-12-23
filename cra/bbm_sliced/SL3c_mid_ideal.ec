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
module Flag = {
  var bad : bool
  var x   : exp
  var y   : exp
  var z   : exp
}.
module Ideal_Mid_Oracle : LR_Orcl = {
  var x : exp
  proc enc(m0 m1 : group) : group * group = {
    var w, u;
    w <$ dt;
    u <$ dt;
    return (g ^ u, g ^ (w + x * u));
  }
}.
module Ideal_Mid (A : MQ_Adversary) = {
  proc main() : bool = {
    var x, y, z, b, b';
    x <$ dt;
    y <$ dt;
    z <$ dt;
    Flag.x   <- x;
    Flag.y   <- y;
    Flag.z   <- z;
    Flag.bad <- (z = x * y);
    Ideal_Mid_Oracle.x <- x;
    b <$ {0,1};
    b' <@ A(Ideal_Mid_Oracle).guess(g ^ x);
    return b' = b;
  }
}.
module Ideal_Oracle : LR_Orcl = {
  proc enc(m0 m1 : group) : group * group = {
    var u, v;
    u <$ dt;
    v <$ dt;
    return (g ^ u, g ^ v);
  }
}.

module Ideal (A : MQ_Adversary) = {
  proc main() : bool = {
    var x, y, z, b, b';
    x <$ dt;
    y <$ dt;
    z <$ dt;
    Flag.bad <- (z = x * y);
    b <$ {0,1};
    b' <@ A(Ideal_Oracle).guess(g ^ x);
    return b' = b;
  }
}.
section S_L3c.
  declare module A <: MQ_Adversary { -Ideal_Mid_Oracle, -Ideal_Oracle, -Flag }.
  declare axiom A_ll : forall (O <: LR_Orcl { -A }), islossless O.enc => islossless A(O).guess.
  lemma L3c_mid_ideal_good &m :
    Pr[Ideal_Mid(A).main() @ &m : res /\ !Flag.bad] =
    Pr[Ideal(A).main() @ &m : res /\ !Flag.bad].
