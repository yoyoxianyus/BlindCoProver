require import AllCore Int Real Distr DBool.
require (*--*) DiffieHellman.

pragma +implicits.
clone DiffieHellman as DH.
import DH.DDH DH.G DH.GP DH.FD DH.GP.ZModE.

module type PingOrcl = {
  proc ping(m : group) : group
}.

module type PingAdv (O : PingOrcl) = {
  proc run(h : group) : bool
}.

module PingO : PingOrcl = {
  proc ping(m : group) : group = {
    var u;
    u <$ dt;
    return g ^ u;
  }
}.

module BadState = {
  var hit : bool
}.

module GPing (A : PingAdv) = {
  proc main() : bool = {
    var u, v, b;
    u <$ dt;
    v <$ dt;
    BadState.hit <- (u = v);
    b <@ A(PingO).run(g ^ u);
    return b;
  }
}.

section BadProb.
  declare module A <: PingAdv { -PingO, -BadState }.
  declare axiom A_ll : forall (O <: PingOrcl { -A }), islossless O.ping => islossless A(O).run.
  lemma oracle_bad_pr &m :
    Pr[GPing(A).main() @ &m : BadState.hit] = 1%r / order%r.
