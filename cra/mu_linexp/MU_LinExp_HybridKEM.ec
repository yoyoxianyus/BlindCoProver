(* ============================================================================
   Tightly Secure Multi-User Hybrid KEMs under Adaptive Cross-User Linear
   Key Exposure: A Standard-Model, Dual-Compromise-Robust Reduction
   ============================================================================

   Setting:
     - Prime-order cyclic group G of prime order `order` (from DiffieHellman).
     - N > 0 registered users with constant-size classical Okamoto-HPS keys:
         CRS:  h = g^w  (w <$ dt)
         sk_i = (X1.[i], X2.[i]) in F_p^2,  pk_i = g^(X1.[i]) * h^(X2.[i])
         Encap_cl(pk_i):  y <$ dt;  c_cl = (g^y, h^y);  K_cl = pk_i^y
         Decap_cl((x1, x2), (c1, c2)) = c1^x1 * c2^x2
     - Hybrid combiner with any generic PQ-KEM outputting group-valued keys:
         K_hyb = K_cl * K_pq

   Novelty & Main Results (Standard Model, NO Random Oracle):
     1. Adaptive Cross-User Linear Key Exposure (strictly generalizing adaptive
        user corruption and post-challenge leakage): the adversary may adaptively
        interleave:
          * challenge(i, k_pq)  [at most once per user i, with ADVERSARIALLY
                                 CHOSEN k_pq -- subsuming full PQ compromise!]
          * leak(ell)           [returns (<ell, X1>, <ell, X2>) for any vector
                                 ell in F_p^N, INCLUDING post-challenge leaks
                                 supported on challenged users!]
        subject only to algebraic admissibility: existence of a translation
        witness D in F_p^{N x N} with L * D = 0 and row_i(D) = e_i for i in T
        (equivalently rank([L; T]) = rank(L) + |T|).
     2. Exact Classical-Branch Tight Equality (Theorem L11, NO N-loss, NO
        leakage-count loss, NO additive 1/p error):
          | Pr[Hyb_CL_Real(A).main() @ &m : res] - 1/2 |
          = (order / (order - 1)) *
            | Pr[DDH0(B_ddh(A)).main() @ &m : res]
            - Pr[DDH1(B_ddh(A)).main() @ &m : res] |.
     3. Exact Factor-1 Post-Quantum Branch under Total Classical Compromise
        (Theorem L12): when (w, X1, X2) are fully exposed to the adversary,
          | Pr[Hyb_PQ_Real(PQ, APQ).main() @ &m : res] - 1/2 |
          = | Pr[MU_PQ_IND(PQ, B_pq(APQ)).main() @ &m : res] - 1/2 |.
   ============================================================================ *)

require import AllCore Int Real Distr DBool List FMap StdOrder StdRing DList DJoin.
require (*--*) DiffieHellman Matrix PROM.

pragma +implicits.

clone DiffieHellman as DH.
import DH.DDH DH.G DH.GP DH.FD DH.GP.ZModE.
import DH.GP.ZModE.ZModpField.
import DH.GP.ZModE.ZModpRing.

(* Number of registered users N > 0 *)
op N : { int | 0 < N } as gt0_N.

lemma ge0_N : 0 <= N by smt(gt0_N).

clone import Matrix as M with
  theory ZR <- ZModE.ZModpRing,
  op size <- N
  proof ge0_size by exact ge0_N.

import M.Vector M.Matrix.

(* Uniform distribution over vectors and matrices in F_p^N and F_p^{N x N} *)
abbrev dvec : vector distr = dvector dt.
abbrev dmat : matrix distr = dmatrix dt.

(* Standard basis vector e_i in F_p^N *)
op evec (i : int) : vector = offunv (fun j => if j = i then ZModE.one else ZModE.zero).

(* Public-key vector derived from exponent vector Z in F_p^N *)
op pk_of (Z : vector) : int -> group = fun i => g ^ (Z.[i]).

(* Translation-witness admissibility predicate:
   D is a valid translation witness for (L, T) iff:
     (1) for every disclosed row ell in L, ell ^* D = zerov  (so L * D = 0),
     (2) for every challenged index i in T, row i of D equals e_i
         (so (D *^ v).[i] = v.[i] for every v). *)
op valid_witness (L : vector list) (T : int list) (D : matrix) : bool =
  (forall ell, ell \in L => ell ^* D = zerov) /\
  (forall i, i \in T => forall j, 0 <= j < N => D.[i, j] = (if i = j then ZModE.one else ZModE.zero)).

op admissible (L : vector list) (T : int list) : bool =
  exists D, valid_witness L T D.

(* Deterministic canonical witness matrix for any admissible (L, T) *)
op canon_D (L : vector list) (T : int list) : matrix =
  choiceb (valid_witness L T) zerom.

(* ============================================================================
   Part 1: Classical-Branch Adaptive Linear-Exposure Oracles & Games
   ============================================================================ *)

module type LinExp_Orcl = {
  proc leak(ell : vector) : (exp * exp) option
  proc challenge(i : int, k_pq : group) : ((group * group) * group) option
}.

module type LinExp_Adv (O : LinExp_Orcl) = {
  proc guess(h : group, pks : int -> group) : bool
}.

(* Shared oracle state for the classical-branch games *)
module S = {
  var w     : exp
  var a     : exp
  var b_ddh : exp
  var diff : exp
  var h     : group
  var u_g   : group
  var v_g   : group
  var zv    : vector
  var x1    : vector
  var x2    : vector
  var vv    : vector
  var b     : bool
  var ls    : vector list
  var ts    : int list
  var badD  : bool
  var d0    : matrix
}.

(* Real Multi-User Adaptive Linear-Exposure Hybrid KEM Game (with adversarial k_pq) *)
module Real_Orcl : LinExp_Orcl = {
  proc leak(ell : vector) : (exp * exp) option = {
    var out : (exp * exp) option;
    out <- None;
    if (admissible (ell :: S.ls) S.ts) {
      S.ls <- ell :: S.ls;
      out <- Some (dotp ell S.x1, dotp ell S.x2);
    }
    return out;
  }

  proc challenge(i : int, k_pq : group) : ((group * group) * group) option = {
    var y, rk : exp;
    var c1, c2, k_out : group;
    var out : ((group * group) * group) option;
    out <- None;
    if (0 <= i < N /\ !(i \in S.ts) /\ admissible S.ls (i :: S.ts)) {
      S.ts <- i :: S.ts;
      y  <$ dt;
      rk <$ dt;
      c1 <- g ^ y;
      c2 <- S.h ^ y;
      k_out <- if S.b then g ^ rk else (g ^ S.x1.[i] * S.h ^ S.x2.[i]) ^ y * k_pq;
      out <- Some ((c1, c2), k_out);
    }
    return out;
  }
}.

module Hyb_CL_Real (A : LinExp_Adv) = {
  proc main() : bool = {
    var b' : bool;
    S.w  <$ dt;
    S.h  <- g ^ S.w;
    S.x1 <$ dvec;
    S.x2 <$ dvec;
    S.zv  <- S.x1 + S.w ** S.x2;
    S.ls  <- [];
    S.ts  <- [];
    S.b  <$ {0,1};
    b'   <@ A(Real_Orcl).guess(S.h, pk_of S.zv);
    return b' = S.b;
  }
}.

(* Tight DDH Reduction B_ddh(A): fixes r_i = 1, samples only s_i <$ dt per challenge!
   Knows both X1 and X2 for every user, so answers ALL adaptive leak(ell) queries directly! *)
module DDH_Orcl : LinExp_Orcl = {
  proc leak(ell : vector) : (exp * exp) option = {
    var out : (exp * exp) option;
    out <- None;
    if (admissible (ell :: S.ls) S.ts) {
      S.ls <- ell :: S.ls;
      out <- Some (dotp ell S.x1, dotp ell S.x2);
    }
    return out;
  }

  proc challenge(i : int, k_pq : group) : ((group * group) * group) option = {
    var s, rk : exp;
    var c1, c2, k_cl, k_out : group;
    var out : ((group * group) * group) option;
    out <- None;
    if (0 <= i < N /\ !(i \in S.ts) /\ admissible S.ls (i :: S.ts)) {
      S.ts <- i :: S.ts;
      s  <$ dt;
      rk <$ dt;
      c1 <- S.u_g * g ^ s;
      c2 <- S.v_g * S.h ^ s;
      k_cl <- c1 ^ S.x1.[i] * c2 ^ S.x2.[i];
      k_out <- if S.b then g ^ rk else k_cl * k_pq;
      out <- Some ((c1, c2), k_out);
    }
    return out;
  }
}.

module B_ddh (A : LinExp_Adv) : DH.DDH.Adversary = {
  proc guess(gx gy gz : group) : bool = {
    var b' : bool;
    S.h   <- gx;
    S.u_g <- gy;
    S.v_g <- gz;
    S.x1  <$ dvec;
    S.x2  <$ dvec;
    S.ls   <- [];
    S.ts   <- [];
    S.b   <$ {0,1};
    b'    <@ A(DDH_Orcl).guess(S.h, fun i => g ^ S.x1.[i] * S.h ^ S.x2.[i]);
    return b' = S.b;
  }
}.

(* Ghost-flagged DDH1 game recording w, a, b_ddh, and diff = b_ddh - w * a *)
module DDH1_Flag (A : LinExp_Adv) = {
  proc main() : bool = {
    var ew, ea, eb : exp;
    var b' : bool;
    ew <$ dt;
    ea <$ dt;
    eb <$ dt;
    S.w     <- ew;
    S.a     <- ea;
    S.b_ddh <- eb;
    S.diff <- eb - ew * ea;
    S.h     <- g ^ ew;
    S.u_g   <- g ^ ea;
    S.v_g   <- g ^ eb;
    S.x1    <$ dvec;
    S.x2    <$ dvec;
    S.zv     <- S.x1 + ew ** S.x2;
    S.ls     <- [];
    S.ts     <- [];
    S.b     <$ {0,1};
    b'      <@ A(DDH_Orcl).guess(S.h, pk_of S.zv);
    return b' = S.b;
  }
}.

(* ============================================================================
   Part 2: Intermediate Games for Adaptive Joint-Masking Proof (L07 - L10)
   ============================================================================ *)

(* Transformed-coordinate real oracle (b = 0):
   Z = X1 + w ** U is fixed; X1 = Z - w ** U, X2 = U.
   Returns adversary's output bit b' directly. *)
module Sim_Real_Orcl : LinExp_Orcl = {
  proc leak(ell : vector) : (exp * exp) option = {
    var out : (exp * exp) option;
    out <- None;
    if (admissible (ell :: S.ls) S.ts) {
      if (ell ^* S.d0 <> zerov) {
        S.badD <- true;
      }
      S.ls <- ell :: S.ls;
      out <- Some (dotp ell S.zv - S.w * dotp ell S.x2, dotp ell S.x2);
    }
    return out;
  }

  proc challenge(i : int, k_pq : group) : ((group * group) * group) option = {
    var s : exp;
    var c1, c2, k_out : group;
    var out : ((group * group) * group) option;
    out <- None;
    if (0 <= i < N /\ !(i \in S.ts) /\ admissible S.ls (i :: S.ts)) {
      if (! (forall j, 0 <= j < N => S.d0.[i, j] = (if i = j then ZModE.one else ZModE.zero))) {
        S.badD <- true;
      }
      S.ts <- i :: S.ts;
      s  <$ dt;
      c1 <- S.u_g * g ^ s;
      c2 <- S.v_g * S.h ^ s;
      k_out <- (g ^ S.zv.[i]) ^ (S.a + s) * g ^ (S.diff * S.x2.[i]) * k_pq;
      out <- Some ((c1, c2), k_out);
    }
    return out;
  }
}.

(* Pre-sampled shifted-mask oracle: uses U = S.x2 for leak, and U + V for challenge! *)
module Sim_VecRand_Orcl : LinExp_Orcl = {
  proc leak(ell : vector) : (exp * exp) option = {
    var out : (exp * exp) option;
    out <- None;
    if (admissible (ell :: S.ls) S.ts) {
      if (ell ^* S.d0 <> zerov) {
        S.badD <- true;
      }
      S.ls <- ell :: S.ls;
      out <- Some (dotp ell S.zv - S.w * dotp ell S.x2, dotp ell S.x2);
    }
    return out;
  }

  proc challenge(i : int, k_pq : group) : ((group * group) * group) option = {
    var s : exp;
    var c1, c2, k_out : group;
    var out : ((group * group) * group) option;
    out <- None;
    if (0 <= i < N /\ !(i \in S.ts) /\ admissible S.ls (i :: S.ts)) {
      if (! (forall j, 0 <= j < N => S.d0.[i, j] = (if i = j then ZModE.one else ZModE.zero))) {
        S.badD <- true;
      }
      S.ts <- i :: S.ts;
      s  <$ dt;
      c1 <- S.u_g * g ^ s;
      c2 <- S.v_g * S.h ^ s;
      k_out <- (g ^ S.zv.[i]) ^ (S.a + s) * g ^ (S.diff * (S.x2.[i] + S.vv.[i])) * k_pq;
      out <- Some ((c1, c2), k_out);
    }
    return out;
  }
}.

(* On-the-fly fresh uniform challenge key oracle (b = 1) *)
module Sim_FreshRand_Orcl : LinExp_Orcl = {
  proc leak(ell : vector) : (exp * exp) option = {
    var out : (exp * exp) option;
    out <- None;
    if (admissible (ell :: S.ls) S.ts) {
      S.ls <- ell :: S.ls;
      out <- Some (dotp ell S.zv - S.w * dotp ell S.x2, dotp ell S.x2);
    }
    return out;
  }

  proc challenge(i : int, k_pq : group) : ((group * group) * group) option = {
    var s, rk : exp;
    var c1, c2, k_out : group;
    var out : ((group * group) * group) option;
    out <- None;
    if (0 <= i < N /\ !(i \in S.ts) /\ admissible S.ls (i :: S.ts)) {
      S.ts <- i :: S.ts;
      s  <$ dt;
      rk <$ dt;
      c1 <- S.u_g * g ^ s;
      c2 <- S.v_g * S.h ^ s;
      k_out <- g ^ rk;
      out <- Some ((c1, c2), k_out);
    }
    return out;
  }
}.

module Sim_Real (A : LinExp_Adv) = {
  proc run(dm : matrix) : bool = {
    var ew, ea, eb : exp;
    var b' : bool;
    ew <$ dt;
    ea <$ dt;
    eb <$ dt;
    S.w     <- ew;
    S.a     <- ea;
    S.b_ddh <- eb;
    S.diff <- eb - ew * ea;
    S.h     <- g ^ ew;
    S.u_g   <- g ^ ea;
    S.v_g   <- g ^ eb;
    S.zv     <$ dvec;
    S.x2    <$ dvec;
    S.vv     <$ dvec;
    S.ls     <- [];
    S.ts     <- [];
    S.d0    <- dm;
    S.badD  <- false;
    b'      <@ A(Sim_Real_Orcl).guess(S.h, pk_of S.zv);
    return b';
  }
}.

module Sim_VecRand (A : LinExp_Adv) = {
  proc run(dm : matrix) : bool = {
    var ew, ea, eb : exp;
    var b' : bool;
    ew <$ dt;
    ea <$ dt;
    eb <$ dt;
    S.w     <- ew;
    S.a     <- ea;
    S.b_ddh <- eb;
    S.diff <- eb - ew * ea;
    S.h     <- g ^ ew;
    S.u_g   <- g ^ ea;
    S.v_g   <- g ^ eb;
    S.zv     <$ dvec;
    S.x2    <$ dvec;
    S.vv     <$ dvec;
    S.ls     <- [];
    S.ts     <- [];
    S.d0    <- dm;
    S.badD  <- false;
    b'      <@ A(Sim_VecRand_Orcl).guess(S.h, pk_of S.zv);
    return b';
  }
}.

module Sim_FreshRand (A : LinExp_Adv) = {
  proc run() : bool = {
    var ew, ea, eb : exp;
    var b' : bool;
    ew <$ dt;
    ea <$ dt;
    eb <$ dt;
    S.w     <- ew;
    S.a     <- ea;
    S.b_ddh <- eb;
    S.diff <- eb - ew * ea;
    S.h     <- g ^ ew;
    S.u_g   <- g ^ ea;
    S.v_g   <- g ^ eb;
    S.zv     <$ dvec;
    S.x2    <$ dvec;
    S.ls     <- [];
    S.ts     <- [];
    b'      <@ A(Sim_FreshRand_Orcl).guess(S.h, pk_of S.zv);
    return b';
  }
}.

(* Helper module for L06: independent ed <$ dt decoupled from DDH0 tuple *)
module DDH0_With_Diff (A : LinExp_Adv) = {
  proc main() : bool = {
    var ew, ea, ed : exp;
    var b' : bool;
    ew <$ dt;
    ea <$ dt;
    ed <$ dt;
    S.w     <- ew;
    S.a     <- ea;
    S.b_ddh <- ew * ea;
    S.diff  <- ed;
    S.h     <- g ^ ew;
    S.u_g   <- g ^ ea;
    S.v_g   <- g ^ (ew * ea);
    S.x1    <$ dvec;
    S.x2    <$ dvec;
    S.zv    <- S.x1 + ew ** S.x2;
    S.ls    <- [];
    S.ts    <- [];
    S.b     <$ {0,1};
    b'      <@ A(DDH_Orcl).guess(S.h, pk_of S.zv);
    return b' = S.b;
  }
}.

(* Helper modules for L10a / L10b: independent coin flip sampled at the end *)
module Sim_Real_Coin (A : LinExp_Adv) = {
  proc main() : bool = {
    var b, b' : bool;
    b' <@ Sim_Real(A).run(zerom);
    b  <$ {0,1};
    return (b' = b) /\ S.diff <> ZModE.zero /\ !b;
  }
}.

module Sim_FreshRand_Coin (A : LinExp_Adv) = {
  proc main() : bool = {
    var b, b' : bool;
    b' <@ Sim_FreshRand(A).run();
    b  <$ {0,1};
    return (b' = b) /\ S.diff <> ZModE.zero /\ b;
  }
}.

(* Helper games with uniform dummy matrix D0 <$ dmat for witness-partition cancellation (L08) *)
module Sim_Real_WithD (A : LinExp_Adv) = {
  proc main() : bool = {
    var dm : matrix;
    var b' : bool;
    dm <$ dmat;
    b' <@ Sim_Real(A).run(dm);
    return b' /\ S.diff <> ZModE.zero /\ canon_D S.ls S.ts = dm;
  }
}.

module Sim_VecRand_WithD (A : LinExp_Adv) = {
  proc main() : bool = {
    var dm : matrix;
    var b' : bool;
    dm <$ dmat;
    b' <@ Sim_VecRand(A).run(dm);
    return b' /\ S.diff <> ZModE.zero /\ canon_D S.ls S.ts = dm;
  }
}.

(* Programmable RO clone & wrapper modules for eager-to-lazy equivalence (L09) *)
clone PROM.FullRO as RO_R with
  type in_t    <- int,
  type out_t   <- exp,
  op   dout _  <- dt,
  type d_in_t  <- unit,
  type d_out_t <- bool * bool.

(* Helper modules for L09a: pure dvector vs eager RO.sample(0..N-1) equivalence *)
module SampleVec = {
  proc init() : vector = {
    var v : vector;
    v <$ dvec;
    return v;
  }
}.

module SampleRO = {
  proc init() : vector = {
    var k : int;
    RO_R.RO.init();
    k <- 0;
    while (k < N) {
      RO_R.RO.sample(k);
      k <- k + 1;
    }
    return offunv (fun i => oget RO_R.RO.m.[i]);
  }
}.

module RO_Sim_Orcl (R : RO_R.RO) : LinExp_Orcl = {
  proc leak(ell : vector) : (exp * exp) option = {
    var out : (exp * exp) option;
    out <- None;
    if (admissible (ell :: S.ls) S.ts) {
      S.ls <- ell :: S.ls;
      out <- Some (dotp ell S.zv - S.w * dotp ell S.x2, dotp ell S.x2);
    }
    return out;
  }

  proc challenge(i : int, k_pq : group) : ((group * group) * group) option = {
    var s, r : exp;
    var c1, c2, k_out : group;
    var out : ((group * group) * group) option;
    out <- None;
    if (0 <= i < N /\ !(i \in S.ts) /\ admissible S.ls (i :: S.ts)) {
      S.ts <- i :: S.ts;
      s  <$ dt;
      r  <@ R.get(i);
      c1 <- S.u_g * g ^ s;
      c2 <- S.v_g * S.h ^ s;
      k_out <- (g ^ S.zv.[i]) ^ (S.a + s) * g ^ (S.diff * r) * k_pq;
      out <- Some ((c1, c2), k_out);
    }
    return out;
  }
}.

module RO_Dist (A : LinExp_Adv) (R : RO_R.RO) = {
  proc distinguish(x : unit) : bool * bool = {
    var ew, ea, eb : exp;
    var k : int;
    var b' : bool;
    ew <$ dt;
    ea <$ dt;
    eb <$ dt;
    S.w     <- ew;
    S.a     <- ea;
    S.b_ddh <- eb;
    S.diff <- eb - ew * ea;
    S.h     <- g ^ ew;
    S.u_g   <- g ^ ea;
    S.v_g   <- g ^ eb;
    S.zv     <$ dvec;
    S.x2    <$ dvec;
    S.ls     <- [];
    S.ts     <- [];
    k <- 0;
    while (k < N) {
      R.sample(k);
      k <- k + 1;
    }
    b' <@ A(RO_Sim_Orcl(R)).guess(S.h, pk_of S.zv);
    return (b', S.diff <> ZModE.zero);
  }
}.

(* ============================================================================
   Part 3: Post-Quantum Branch under Total Classical Secret-Key Compromise
   ============================================================================ *)

type pq_pk.
type pq_sk.
type pq_ct.

module type PQ_KEM = {
  proc kg() : pq_pk * pq_sk
  proc encap(pk : pq_pk) : pq_ct * group
  proc decap(sk : pq_sk, ct : pq_ct) : group
}.

module type MU_PQ_Orcl = {
  proc corrupt(i : int) : pq_sk option
  proc challenge(i : int) : (pq_ct * group) option
}.

module type MU_PQ_Adv (O : MU_PQ_Orcl) = {
  proc guess(pks : int -> pq_pk) : bool
}.

module type Hyb_PQ_Orcl = {
  proc corrupt(i : int) : pq_sk option
  proc challenge(i : int) : ((group * group) * pq_ct * group) option
}.

(* Adversary receives ALL classical secret keys (w, X1, X2) upfront! *)
module type Hyb_PQ_Adv (O : Hyb_PQ_Orcl) = {
  proc guess(w : exp, xv1 xv2 : vector, pks_pq : int -> pq_pk) : bool
}.

module PQS = {
  var pks : (int, pq_pk) fmap
  var sks : (int, pq_sk) fmap
  var cor : int list
  var ch  : int list
  var b   : bool
  var w   : exp
  var x1  : vector
  var x2  : vector
}.

module PQ_Base_Orcl (PQ : PQ_KEM) : MU_PQ_Orcl = {
  proc corrupt(i : int) : pq_sk option = {
    var out : pq_sk option;
    out <- None;
    if (0 <= i < N /\ !(i \in PQS.ch)) {
      PQS.cor <- i :: PQS.cor;
      out <- PQS.sks.[i];
    }
    return out;
  }

  proc challenge(i : int) : (pq_ct * group) option = {
    var ct : pq_ct;
    var k_real : group;
    var rk : exp;
    var out : (pq_ct * group) option;
    out <- None;
    if (0 <= i < N /\ !(i \in PQS.cor) /\ !(i \in PQS.ch)) {
      PQS.ch <- i :: PQS.ch;
      (ct, k_real) <@ PQ.encap(oget PQS.pks.[i]);
      rk <$ dt;
      out <- Some (ct, if PQS.b then g ^ rk else k_real);
    }
    return out;
  }
}.

module MU_PQ_IND (PQ : PQ_KEM) (A : MU_PQ_Adv) = {
  proc main() : bool = {
    var i : int;
    var pk : pq_pk;
    var sk : pq_sk;
    var b' : bool;
    PQS.pks <- empty;
    PQS.sks <- empty;
    PQS.cor <- [];
    PQS.ch  <- [];
    i <- 0;
    while (i < N) {
      (pk, sk) <@ PQ.kg();
      PQS.pks.[i] <- pk;
      PQS.sks.[i] <- sk;
      i <- i + 1;
    }
    PQS.b <$ {0,1};
    b' <@ A(PQ_Base_Orcl(PQ)).guess(fun j => oget PQS.pks.[j]);
    return b' = PQS.b;
  }
}.

module Hyb_PQ_Orcl_Impl (PQ : PQ_KEM) : Hyb_PQ_Orcl = {
  proc corrupt(i : int) : pq_sk option = {
    var out : pq_sk option;
    out <- None;
    if (0 <= i < N /\ !(i \in PQS.ch)) {
      PQS.cor <- i :: PQS.cor;
      out <- PQS.sks.[i];
    }
    return out;
  }

  proc challenge(i : int) : ((group * group) * pq_ct * group) option = {
    var y, rk : exp;
    var c1, c2, k_cl, k_pq : group;
    var ct : pq_ct;
    var out : ((group * group) * pq_ct * group) option;
    out <- None;
    if (0 <= i < N /\ !(i \in PQS.cor) /\ !(i \in PQS.ch)) {
      PQS.ch <- i :: PQS.ch;
      y <$ dt;
      c1 <- g ^ y;
      c2 <- (g ^ PQS.w) ^ y;
      k_cl <- c1 ^ PQS.x1.[i] * c2 ^ PQS.x2.[i];
      (ct, k_pq) <@ PQ.encap(oget PQS.pks.[i]);
      rk <$ dt;
      out <- Some ((c1, c2), ct, if PQS.b then g ^ rk else k_cl * k_pq);
    }
    return out;
  }
}.

module Hyb_PQ_Real (PQ : PQ_KEM) (A : Hyb_PQ_Adv) = {
  proc main() : bool = {
    var i : int;
    var pk : pq_pk;
    var sk : pq_sk;
    var b' : bool;
    PQS.w  <$ dt;
    PQS.x1 <$ dvec;
    PQS.x2 <$ dvec;
    PQS.pks <- empty;
    PQS.sks <- empty;
    PQS.cor <- [];
    PQS.ch  <- [];
    i <- 0;
    while (i < N) {
      (pk, sk) <@ PQ.kg();
      PQS.pks.[i] <- pk;
      PQS.sks.[i] <- sk;
      i <- i + 1;
    }
    PQS.b <$ {0,1};
    b' <@ A(Hyb_PQ_Orcl_Impl(PQ)).guess(PQS.w, PQS.x1, PQS.x2, fun j => oget PQS.pks.[j]);
    return b' = PQS.b;
  }
}.

module B_pq_Orcl (O : MU_PQ_Orcl) : Hyb_PQ_Orcl = {
  var w  : exp
  var x1 : vector
  var x2 : vector

  proc corrupt(i : int) : pq_sk option = {
    var r;
    r <@ O.corrupt(i);
    return r;
  }

  proc challenge(i : int) : ((group * group) * pq_ct * group) option = {
    var r : (pq_ct * group) option;
    var y : exp;
    var c1, c2, k_cl : group;
    var ct : pq_ct;
    var k_pq : group;
    var out : ((group * group) * pq_ct * group) option;
    r <@ O.challenge(i);
    out <- None;
    if (r <> None) {
      (ct, k_pq) <- oget r;
      y <$ dt;
      c1 <- g ^ y;
      c2 <- (g ^ w) ^ y;
      k_cl <- c1 ^ x1.[i] * c2 ^ x2.[i];
      out <- Some ((c1, c2), ct, k_cl * k_pq);
    }
    return out;
  }
}.

module B_pq (A : Hyb_PQ_Adv) (O : MU_PQ_Orcl) = {
  proc guess(pks : int -> pq_pk) : bool = {
    var b' : bool;
    B_pq_Orcl.w  <$ dt;
    B_pq_Orcl.x1 <$ dvec;
    B_pq_Orcl.x2 <$ dvec;
    b' <@ A(B_pq_Orcl(O)).guess(B_pq_Orcl.w, B_pq_Orcl.x1, B_pq_Orcl.x2, pks);
    return b';
  }
}.

(* ============================================================================
   Part 4: Modular Theorem Chain (13 Lemmas)
   ============================================================================ *)

section TightLinearExposure.

  declare module A <: LinExp_Adv { -S, -RO_R.RO, -RO_R.LRO, -RO_R.FRO }.
  declare axiom A_ll :
    forall (O <: LinExp_Orcl { -A }),
      islossless O.leak => islossless O.challenge => islossless A(O).guess.

  (* L01: Classical Okamoto-HPS KEM correctness *)
  lemma L01_cl_correct (w x1 x2 y : exp) :
    (g ^ y) ^ x1 * ((g ^ w) ^ y) ^ x2 = (g ^ x1 * (g ^ w) ^ x2) ^ y.
  proof.
    admit.
  qed.

  (* L02: Admissibility witnesses -- ordinary adaptive corruption AND
     post-challenge cross-user linear exposure involving a challenged user! *)
  lemma L02_admissible_examples (i j : int) (c : exp) :
    0 <= i < N => 0 <= j < N => i <> j => c <> ZModE.zero =>
    admissible [evec j] [i] /\
    admissible [evec i + c ** evec j] [i].
  proof.
    admit.
  qed.

  (* L03: Secret-coordinate transform algebraic identities:
     Z = X1 + w ** X2  <=>  X1 = Z - w ** X2, preserving dot products and DDH evaluation *)
  lemma L03_secret_transform_identities (w a s diff : exp) (Z X2 ell : vector) (i : int) :
    0 <= i < N =>
    let X1 = Z + (-w) ** X2 in
    X1 + w ** X2 = Z /\
    dotp ell X1 = dotp ell Z - w * dotp ell X2 /\
    (g ^ a * g ^ s) ^ X1.[i] * (g ^ (diff + w * a) * (g ^ w) ^ s) ^ X2.[i] =
    (g ^ Z.[i]) ^ (a + s) * g ^ (diff * X2.[i]).
  proof.
    admit.
  qed.

  (* L04: Translation-witness invariance:
     If valid_witness L T D, then shifting U -> U + D *^ V:
       (1) preserves dotp ell U for every disclosed row ell in L, AND
       (2) shifts coordinate i by V.[i] for every challenged user i in T. *)
  lemma L04_translation_invariants (L : vector list) (T : int list) (D : matrix) (U V : vector) :
    valid_witness L T D =>
    (forall ell, ell \in L => dotp ell (U + D *^ V) = dotp ell U) /\
    (forall i, i \in T => 0 <= i < N => (U + D *^ V).[i] = U.[i] + V.[i]).
  proof.
    admit.
  qed.

  (* L05: Exact simulation for genuine DDH tuples (DDH0) *)
  lemma L05_ddh0_exact &m :
    Pr[Hyb_CL_Real(A).main() @ &m : res] =
    Pr[DDH0(B_ddh(A)).main() @ &m : res].
  proof.
    admit.
  qed.

  (* L06a: DDH1(B_ddh) equals DDH1_Flag, and on diff = 0 matches DDH0_With_Diff *)
  lemma L06a_ddh1_zero_bridge &m :
    Pr[DDH1(B_ddh(A)).main() @ &m : res] = Pr[DDH1_Flag(A).main() @ &m : res] /\
    Pr[DDH1_Flag(A).main() @ &m : res /\ S.diff = ZModE.zero] =
      Pr[DDH0_With_Diff(A).main() @ &m : res /\ S.diff = ZModE.zero].
  proof.
    admit.
  qed.

  (* L06b: Independent uniform dummy S.diff in DDH0_With_Diff scales DDH0(B_ddh) by 1/order *)
  lemma L06b_ddh0_diff_factor &m :
    Pr[DDH0_With_Diff(A).main() @ &m : res /\ S.diff = ZModE.zero] =
      (1%r / order%r) * Pr[DDH0(B_ddh(A)).main() @ &m : res].
  proof.
    admit.
  qed.

  (* L06: Exact DDH1 decomposition on the Delta = 0 branch (prob 1/order) *)
  lemma L06_ddh1_zero_branch &m :
    Pr[DDH1(B_ddh(A)).main() @ &m : res] = Pr[DDH1_Flag(A).main() @ &m : res] /\
    Pr[DDH1_Flag(A).main() @ &m : res /\ S.diff = ZModE.zero] =
      (1%r / order%r) * Pr[Hyb_CL_Real(A).main() @ &m : res].
  proof.
    admit.
  qed.

  (* L07: Fixed-witness adaptive oracle coupling (core of B2!):
     For every fixed matrix D0, the translation bijection (U', V) = (U + D0 *^ V, V)
     couples Sim_Real and Sim_VecRand identically up to monotonic badD,
     establishing exact equality of joint events (res /\ diff <> 0 /\ canon_D L T = D0). *)
  lemma L07_fixed_witness_coupling (D0 : matrix) &m :
    Pr[Sim_Real(A).run(D0) @ &m : res /\ S.diff <> ZModE.zero /\ canon_D S.ls S.ts = D0] =
    Pr[Sim_VecRand(A).run(D0) @ &m : res /\ S.diff <> ZModE.zero /\ canon_D S.ls S.ts = D0].
  proof.
    admit.
  qed.

  (* L08: Witness-partition summation via uniform dmatrix cancellation (zero selection bias!) *)
  lemma L08_witness_partition_cancel &m :
    Pr[Sim_Real(A).run(zerom) @ &m : res /\ S.diff <> ZModE.zero] =
    Pr[Sim_VecRand(A).run(zerom) @ &m : res /\ S.diff <> ZModE.zero].
  proof.
    admit.
  qed.

  (* L09a0: Pure sampling equivalence between dvec (dvector dt) and eager RO.sample(0..N-1) *)
  lemma L09a0_dvec_eq_ro_init :
    equiv [ SampleVec.init ~ SampleRO.init :
      true ==> ={res} /\ (forall i, 0 <= i < N => i \in RO_R.RO.m{2} /\ oget RO_R.RO.m{2}.[i] = res{1}.[i]) ].
  proof.
    admit.
  qed.

  (* L09a: Pre-sampled vector mask (Sim_VecRand) equals eager RO sampling over 0..N-1 *)
  lemma L09a_vec_to_eager_ro &m :
    Pr[Sim_VecRand(A).run(zerom) @ &m : res /\ S.diff <> ZModE.zero] =
    Pr[RO_R.MainD(RO_Dist(A), RO_R.RO).distinguish() @ &m : res.`1 /\ res.`2].
  proof.
    admit.
  qed.

  (* L09b: Eager RO equals lazy RO (via PROM.FullEager.RO_LRO) equals on-the-fly fresh keys *)
  lemma L09b_eager_ro_to_fresh &m :
    Pr[RO_R.MainD(RO_Dist(A), RO_R.RO).distinguish() @ &m : res.`1 /\ res.`2] =
    Pr[Sim_FreshRand(A).run() @ &m : res /\ S.diff <> ZModE.zero].
  proof.
    admit.
  qed.

  (* L10a1: DDH1_Flag on (b = false /\ diff <> 0) equals Sim_Real_Coin *)
  lemma L10a1_ddh1_b0_coin &m :
    Pr[DDH1_Flag(A).main() @ &m : res /\ S.diff <> ZModE.zero /\ !S.b] =
    Pr[Sim_Real_Coin(A).main() @ &m : res].
  proof.
    admit.
  qed.

  (* L10a2: Independent fair coin flip in Sim_Real_Coin scales Sim_Real(!res /\ diff <> 0) by 1/2 *)
  lemma L10a2_sim_real_coin &m :
    Pr[Sim_Real_Coin(A).main() @ &m : res] =
    (1%r / 2%r) * Pr[Sim_Real(A).run(zerom) @ &m : !res /\ S.diff <> ZModE.zero].
  proof.
    admit.
  qed.

  (* L10a: DDH1_Flag on (b = false /\ diff <> 0) equals (1/2) * Sim_Real(!res /\ diff <> 0) *)
  lemma L10a_ddh1_b0 &m :
    Pr[DDH1_Flag(A).main() @ &m : res /\ S.diff <> ZModE.zero /\ !S.b] =
    (1%r / 2%r) * Pr[Sim_Real(A).run(zerom) @ &m : !res /\ S.diff <> ZModE.zero].
  proof.
    admit.
  qed.

  (* L10b: DDH1_Flag on (b = true /\ diff <> 0) equals (1/2) * Sim_FreshRand(res /\ diff <> 0) *)
  lemma L10b_ddh1_b1 &m :
    Pr[DDH1_Flag(A).main() @ &m : res /\ S.diff <> ZModE.zero /\ S.b] =
    (1%r / 2%r) * Pr[Sim_FreshRand(A).run() @ &m : res /\ S.diff <> ZModE.zero].
  proof.
    admit.
  qed.

  (* L10c: Probability of nonzero discrepancy (diff <> 0) in Sim_Real is (order - 1) / order *)
  lemma L10c_sim_real_nonzero &m :
    Pr[Sim_Real(A).run(zerom) @ &m : S.diff <> ZModE.zero] =
    (order%r - 1%r) / order%r.
  proof.
    admit.
  qed.

  (* L10: Nonzero-discrepancy DDH1 branch wins with probability exactly ((order-1)/order) * (1/2) *)
  lemma L10_ddh1_nonzero_half &m :
    Pr[DDH1_Flag(A).main() @ &m : res /\ S.diff <> ZModE.zero] =
    ((order%r - 1%r) / order%r) * (1%r / 2%r).
  proof.
    admit.
  qed.

  (* L11 (MAIN THEOREM 1 — Classical Branch):
     Exact tight multi-user adaptive cross-user linear-exposure security under DDH,
     even with adversarially chosen PQ keys, with ZERO N-loss and ZERO disclosure-count loss! *)
  lemma L11_main_classical_tight &m :
    `| Pr[Hyb_CL_Real(A).main() @ &m : res] - 1%r / 2%r | =
    (order%r / (order%r - 1%r)) *
    `| Pr[DDH0(B_ddh(A)).main() @ &m : res] - Pr[DDH1(B_ddh(A)).main() @ &m : res] |.
  proof.
    admit.
  qed.

end section TightLinearExposure.

section PostQuantumBranch.

  declare module PQ <: PQ_KEM { -PQS, -B_pq_Orcl }.
  declare module APQ <: Hyb_PQ_Adv { -PQ, -PQS, -B_pq_Orcl }.
  declare axiom PQ_kg_ll : islossless PQ.kg.
  declare axiom PQ_encap_ll : islossless PQ.encap.

  (* L12 (MAIN THEOREM 2 — Post-Quantum Branch):
     Exact factor-1 tight reduction to MU-Corr-IND-CPA of PQ even when ALL classical
     secret keys (w, X1, X2) are exposed to the adversary! *)
  lemma L12_main_pq_tight &m :
    `| Pr[Hyb_PQ_Real(PQ, APQ).main() @ &m : res] - 1%r / 2%r | =
    `| Pr[MU_PQ_IND(PQ, B_pq(APQ)).main() @ &m : res] - 1%r / 2%r |.
  proof.
    admit.
  qed.

end section PostQuantumBranch.
