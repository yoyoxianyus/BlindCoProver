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
rewrite log_bij !logDr !logrzM' !logDr !logrzM'.
ring.
  qed.

  (* L02: Admissibility witnesses -- ordinary adaptive corruption AND
     post-challenge cross-user linear exposure involving a challenged user! *)
  lemma L02_admissible_examples (i j : int) (c : exp) :
    0 <= i < N => 0 <= j < N => i <> j => c <> ZModE.zero =>
    admissible [evec j] [i] /\
    admissible [evec i + c ** evec j] [i].
  proof.
move=> hi hj hij hc.
have row : forall (v : Vector.vector) (D : Matrix.matrix) (k t : int),
  0 <= k < N =>
  (forall r, 0 <= r < N => r <> k => v.[r] = zero) =>
  (v ^* D).[t] = v.[k] * D.[k,t].
+ move=> v D k t hk hv.
  rewrite mulvmxE (@Big.BAdd.bigD1 _ _ k) ?mem_range ?range_uniq //=.
  rewrite Big.BAdd.big1_seq ?addr0 //=.
  move=> r @/predC1; rewrite mem_range => -[hr hrb].
  by rewrite (@hv r hrb hr) mul0r.
have basis : forall (D : Matrix.matrix) (k t : int),
  0 <= k < N => (evec k ^* D).[t] = D.[k,t].
+ move=> D k t hk; rewrite (@row _ _ k) //.
  + by move=> r hr hrk; rewrite /evec offunvE //= hrk.
  by rewrite /evec offunvE //= mul1r.
have scaled : forall (D : Matrix.matrix) (t : int),
  ((c ** evec j) ^* D).[t] = c * D.[j,t].
+ move=> D t; rewrite (@row _ _ j) //.
  + by move=> r hr hrj; rewrite scalevE /evec offunvE //= hrj mulr0.
  by rewrite scalevE /evec offunvE //= mulr1.
pose F := fun (a : ZModE.exp) =>
  offunm (fun r t => if i = r then (if i = t then one else zero)
                     else (if i = t then a else zero)).
have Fi : forall a t, 0 <= t < N =>
  (F a).[i,t] = if i = t then one else zero.
+ by move=> a t ht; rewrite /F offunmE //=.
have Fj : forall a t, 0 <= t < N =>
  (F a).[j,t] = if i = t then a else zero.
+ by move=> a t ht; rewrite /F offunmE //= hij.
rewrite /admissible /valid_witness; split.
+ exists (F zero); split.
  + move=> v /mem_seq1 ->; apply/eq_vectorP=> t ht.
    by rewrite basis // Fj // Vector.offun0E if_same.
  by move=> r /mem_seq1 -> t ht; apply Fi.
exists (F (- (ZModE.inv c))); split.
+ move=> v /mem_seq1 ->; apply/eq_vectorP=> t ht.
  rewrite mulvmxDl Vector.offunD basis // scaled Fi // Fj // Vector.offun0E.
  case: (i = t) => /=.
  + by rewrite mulrN mulfV // addrN.
  by rewrite mulr0 addr0.
by move=> r /mem_seq1 -> t ht; apply Fi.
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
move=> hi /=.
split.
- apply (Vector.ZModule.addIr (w ** X2)).
  rewrite -!Vector.ZModule.addrA -!scalevDl.
  have hw : (-w) + (w + w) = w by ring.
  by rewrite hw.
split.
- have hs : dotp ell ((-w) ** X2) = (-w) * dotp ell X2.
  + rewrite /dotp Big.BAdd.mulr_sumr.
    apply Big.BAdd.eq_bigr => j _ /=.
    by rewrite scalevE; ring.
  by rewrite dotpDr hs; ring.
by rewrite scalevE log_bij !logDr !logrzM' !logDr !logrzM'; ring.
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
move => hvalid; split.
move: hvalid => [hL hT].
move=> x hx.
have hc : dotp x (D *^ V) = dotp (D *^ V) x by rewrite dotpC.
rewrite dotpDr hc dotp_mulmxv hL //.
have hz : dotp V zerov = zero.
  by rewrite /dotp Big.BAdd.big1 //= => j; rewrite mulr0.
by rewrite hz addr0.
move: hvalid => [hL hT].
move=> i hi ri.
have he : (D *^ V).[i] = (onem *^ V).[i].
  rewrite !mulmxvE.
  apply Big.BAdd.eq_big_int => j rj.
  by rewrite /= hT // offun1E.
by rewrite Vector.offunD he mulmx1v.
  qed.

  (* L05: Exact simulation for genuine DDH tuples (DDH0) *)
  lemma L05_ddh0_exact &m :
    Pr[Hyb_CL_Real(A).main() @ &m : res] =
    Pr[DDH0(B_ddh(A)).main() @ &m : res].
  proof.
byequiv.
proc.
inline *.
wp.
call (_: ={S.h, S.x1, S.x2, S.ls, S.ts, S.b} /\
  S.v_g{2} = S.h{2} ^ (loge S.u_g{2})); last first.
+ rnd; wp; rnd; rnd; wp; rnd{2}; rnd; skip; progress;
  try (by apply/fun_ext => i; rewrite /pk_of Vector.offunD Vector.scalevE DH.GP.expD DH.GP.expM);
  smt(dt_ll loggK DH.GP.expM).
proc.
auto => />.
proc.
sp 1 1.
if; first by move=> />.
+ wp; rnd.
  rnd (fun (t : ZModE.exp) => t - loge S.u_g{2})
      (fun (t : ZModE.exp) => loge S.u_g{2} + t).
  wp; skip; progress; try ring; try by rewrite !dt1E.
  - by rewrite log_bij !(logDr, logrzM, logg1); ring.
  - by rewrite log_bij !(logDr, logrzM, logg1); ring.
have Hprod : forall (x h : group) (a b t : ZModE.exp),
  (x * g ^ (t - loge x)) ^ a *
  (h ^ loge x * h ^ (t - loge x)) ^ b =
  (g ^ a * h ^ b) ^ t.
+ move=> xx hh aa bb tt.
  by rewrite log_bij !logDr !logrzM !logDr !logrzM !logg1; ring.
by rewrite Hprod /=; smt().
by skip; smt().
by smt().
by smt().
  qed.

  (* L06a: DDH1(B_ddh) equals DDH1_Flag, and on diff = 0 matches DDH0_With_Diff *)
  lemma L06a_ddh1_zero_bridge &m :
    Pr[DDH1(B_ddh(A)).main() @ &m : res] = Pr[DDH1_Flag(A).main() @ &m : res] /\
    Pr[DDH1_Flag(A).main() @ &m : res /\ S.diff = ZModE.zero] =
      Pr[DDH0_With_Diff(A).main() @ &m : res /\ S.diff = ZModE.zero].
  proof.
split.
byequiv (_ : ={glob S, glob A} ==> ={res}) => //.
proc; inline *.
wp.
call (_: ={S.b, S.h, S.u_g, S.v_g, S.x1, S.x2, S.ls, S.ts}).
- by sim.
- by sim.
auto => />; progress.
by apply/fun_ext=> i; rewrite /pk_of Vector.offunD Vector.scalevE DH.GP.expD DH.GP.expM.
byequiv (_ : ={glob A} ==> (res{1} /\ S.diff{1} = ZModE.zero) <=> (res{2} /\ S.diff{2} = ZModE.zero)) => //.
proc.
seq 3 3 : (={glob A} /\ ={ew, ea} /\ ed{2} = eb{1} - ew{1} * ea{1}).
- rnd (fun t => t - ew{1} * ea{1}) (fun t => t + ew{1} * ea{1}).
  by auto => />; smt(DH.FD.dt1E DH.FD.dt_fu subrK addrK).
- case (eb{1} = ew{1} * ea{1}).
  + call (_: ={S.b, S.h, S.u_g, S.v_g, S.x1, S.x2, S.ls, S.ts}).
    * by sim.
    * by sim.
    by auto => /> /#.
  + have hll : islossless A(DDH_Orcl).guess by apply (A_ll DDH_Orcl); proc; islossless.
    call{1} hll; call{2} hll.
    by auto => />; smt(subr_eq0).
  qed.

  (* L06b: Independent uniform dummy S.diff in DDH0_With_Diff scales DDH0(B_ddh) by 1/order *)
  lemma L06b_ddh0_diff_factor &m :
    Pr[DDH0_With_Diff(A).main() @ &m : res /\ S.diff = ZModE.zero] =
      (1%r / order%r) * Pr[DDH0(B_ddh(A)).main() @ &m : res].
  proof.
have Hsame : forall (t : ZModE.exp),
  Pr[DDH0_With_Diff(A).main() @ &m : res /\ S.diff = t] =
  Pr[DDH0_With_Diff(A).main() @ &m : res /\ S.diff = zero].
+ move=> t; byequiv (: ={glob A} ==> ={res} /\ (S.diff{1} = t <=> S.diff{2} = zero)) => //.
  proc.
  call (: ={S.h, S.u_g, S.v_g, S.x1, S.x2, S.ls, S.ts, S.b}); 1,2: by sim.
  rnd; wp; rnd; rnd; wp.
  rnd (fun x => if x = t then zero else if x = zero then t else x).
  by auto => />; smt(dt1E dt_fu).
have Hfun : forall (v w : Vector.vector) (x : ZModE.exp),
    pk_of (v + x ** w) = (fun i => g ^ v.[i] * (g ^ x) ^ w.[i]).
+ move=> v w x; apply fun_ext => i.
  by rewrite /pk_of Vector.offunD Vector.scalevE DH.GP.expD DH.GP.expM.
have Hgame :
  Pr[DDH0(B_ddh(A)).main() @ &m : res] =
  Pr[DDH0_With_Diff(A).main() @ &m : res].
+ byequiv (: ={glob A} ==> ={res}) => //.
  proc; inline B_ddh(A).guess; wp.
  call (: ={S.h, S.u_g, S.v_g, S.x1, S.x2, S.ls, S.ts, S.b}); 1,2: by sim.
  rnd; wp; rnd; rnd; wp; rnd{2}.
  by auto => />; rewrite ?Hfun; smt(dt_ll).
have Hpart : forall (xs : ZModE.exp list), uniq xs =>
  Pr[DDH0_With_Diff(A).main() @ &m : res /\ S.diff \in xs] =
  (size xs)%r * Pr[DDH0_With_Diff(A).main() @ &m : res /\ S.diff = zero].
+ elim=> [|x xs ih] /=.
  - by rewrite Pr[mu_false].
  move=> [hx hu].
  have -> : Pr[DDH0_With_Diff(A).main() @ &m : res /\ (S.diff = x \/ S.diff \in xs)] =
            Pr[DDH0_With_Diff(A).main() @ &m : (res /\ S.diff = x) \/ (res /\ S.diff \in xs)].
  - by rewrite Pr[mu_eq] /#.
  rewrite Pr[mu_disjoint] 1:/#.
  by rewrite (@Hsame x) (@ih hu) fromintD RField.mulrDl /=.
have Hp : Pr[DDH0_With_Diff(A).main() @ &m : res /\ S.diff \in DZmodP.Support.enum] =
          (size DZmodP.Support.enum)%r * Pr[DDH0_With_Diff(A).main() @ &m : res /\ S.diff = zero].
+ by apply Hpart; apply DZmodP.Support.enum_uniq.
have He : Pr[DDH0_With_Diff(A).main() @ &m : res] =
          Pr[DDH0_With_Diff(A).main() @ &m : res /\ S.diff \in DZmodP.Support.enum].
+ by rewrite Pr[mu_eq]; smt(DZmodP.Support.enumP).
have Hnz : order%r <> 0%r by smt(DZmodP.cardE DZmodP.Support.card_gt0).
have Hc : size DZmodP.Support.enum = order by exact DZmodP.cardE.
by rewrite Hgame He Hp Hc RField.mulrA -Real.divrK //.
  qed.

  (* L06: Exact DDH1 decomposition on the Delta = 0 branch (prob 1/order) *)
  lemma L06_ddh1_zero_branch &m :
    Pr[DDH1(B_ddh(A)).main() @ &m : res] = Pr[DDH1_Flag(A).main() @ &m : res] /\
    Pr[DDH1_Flag(A).main() @ &m : res /\ S.diff = ZModE.zero] =
      (1%r / order%r) * Pr[Hyb_CL_Real(A).main() @ &m : res].
  proof.
have h06a := L06a_ddh1_zero_bridge &m.
case: h06a => h06a1 h06a2.
have h06b := L06b_ddh0_diff_factor &m.
have h05 := L05_ddh0_exact &m.
split.
exact h06a1.
by rewrite h06a2 h06b h05.
  qed.

  (* L07: Fixed-witness adaptive oracle coupling (core of B2!):
     For every fixed matrix D0, the translation bijection (U', V) = (U + D0 *^ V, V)
     couples Sim_Real and Sim_VecRand identically up to monotonic badD,
     establishing exact equality of joint events (res /\ diff <> 0 /\ canon_D L T = D0). *)
  lemma L07_fixed_witness_coupling (D0 : matrix) &m :
    Pr[Sim_Real(A).run(D0) @ &m : res /\ S.diff <> ZModE.zero /\ canon_D S.ls S.ts = D0] =
    Pr[Sim_VecRand(A).run(D0) @ &m : res /\ S.diff <> ZModE.zero /\ canon_D S.ls S.ts = D0].
  proof.
byequiv; [ | smt | smt].
have hL : forall l t v,
  valid_witness (v :: l) t D0 <=>
  v ^* D0 = zerov /\ valid_witness l t D0.
+ rewrite /valid_witness; smt(List.in_cons).
have hT : forall l t i,
  valid_witness l (i :: t) D0 <=>
  (forall j, 0 <= j < N => D0.[i,j] = if i = j then one else zero) /\
  valid_witness l t D0.
+ rewrite /valid_witness; smt(List.in_cons).
have hBad : forall l t, admissible l t => !valid_witness l t D0 =>
  canon_D l t <> D0.
+ move=> l t h hn; rewrite /canon_D.
  by have := choicebP (valid_witness l t) zerom h; smt().
have hDot : forall v x y, v ^* D0 = zerov =>
  dotp v (x + D0 *^ y) = dotp v x.
+ move=> v x y hv.
  rewrite dotpDr (@dotpC v (D0 *^ y)) dotp_mulmxv hv.
  have hz : dotp y zerov = zero by rewrite /dotp Big.BAdd.big1 //=; smt(Vector.offun0E mulr0).
  by rewrite hz addr0.
have hRow : forall (i : int) (x y : Vector.vector), 0 <= i < N =>
  (forall j, 0 <= j < N => D0.[i,j] = if i = j then one else zero) =>
  (x + D0 *^ y).[i] = x.[i] + y.[i].
+ move=> i x y hi hr; rewrite Vector.offunD.
  have he : (D0 *^ y).[i] = (onem *^ y).[i].
  + rewrite !mulmxvE; apply Big.BAdd.eq_big_int => j hj /=.
    by rewrite hr // (@offun1E i j) //; smt().
  by rewrite he mulmx1v.
proc.
call (_: S.badD,
  ={S.w, S.a, S.diff, S.h, S.u_g, S.v_g, S.zv, S.vv, S.ls, S.ts, S.badD, S.d0} /\
  S.d0{2} = D0 /\
  S.x2{1} = S.x2{2} + (D0 *^ S.vv{2}) /\
  valid_witness S.ls{1} S.ts{1} D0,
  S.badD{1} /\ S.badD{2} /\
  (admissible S.ls{1} S.ts{1} /\ !valid_witness S.ls{1} S.ts{1} D0) /\
  (admissible S.ls{2} S.ts{2} /\ !valid_witness S.ls{2} S.ts{2} D0)).
+ apply A_ll.
+ proc; sp 1 1; if => //; auto; smt().
+ move=> *; proc; sp 1; if; auto; smt().
+ move=> *; proc; sp 1; if; auto; smt().
+ proc; sp 1 1; if => //; auto; smt().
+ move=> *; proc; sp 1; if; auto; smt(dt_ll).
+ move=> *; proc; sp 1; if; auto; smt(dt_ll).
swap{1} 13 -1; swap{2} 13 -1.
wp.
rnd (fun x => Vector.ZModule.(-) x (D0 *^ S.vv{2}))
    (fun x => x + (D0 *^ S.vv{2})).
have h0 : valid_witness [] [] D0 by rewrite /valid_witness; smt(List.in_nil).
have hf : Distr.is_full dvec by apply dvector_fu; apply dt_fu.
have hu : Distr.is_funiform dvec by apply dvector_funi; [apply dt_fu | apply Distr.funi_uni; apply dt_funi].
have hk : forall (x y : Vector.vector), x + y + Vector.([-]) y = x by move=> x y; rewrite Vector.ZModule.addrK.
auto => />; move: hf hu; rewrite /Distr.is_full /Distr.is_funiform; smt(Vector.ZModule.subrK).
  qed.

  (* L08: Witness-partition summation via uniform dmatrix cancellation (zero selection bias!) *)
  lemma L08_witness_partition_cancel &m :
    Pr[Sim_Real(A).run(zerom) @ &m : res /\ S.diff <> ZModE.zero] =
    Pr[Sim_VecRand(A).run(zerom) @ &m : res /\ S.diff <> ZModE.zero].
  proof.
byequiv (: ={glob A} /\ arg{1} = zerom /\ arg{2} = zerom ==>
  (res{1} /\ S.diff{1} <> zero) = (res{2} /\ S.diff{2} <> zero)) => //; 2: smt().
bypr (S.ls, S.ts, res /\ S.diff <> zero){1}
     (S.ls, S.ts, res /\ S.diff <> zero){2} => //=; 1: smt().
move=> &1 &2 [L T b] [hA [-> ->]].
have [D hD] : exists D, admissible L T => valid_witness L T D by
  case: (admissible L T) => [ [D h] | _ ]; [exists D | exists zerom].
byequiv (: ={glob A, arg} ==>
  (admissible S.ls S.ts){1} /\ (admissible S.ls S.ts){2} /\
  (valid_witness S.ls S.ts D){1} = (valid_witness S.ls S.ts D){2} /\
  ((valid_witness S.ls S.ts D){2} => ={S.ls, S.ts, res, S.diff})) => [| /# | /#].
have hdot : forall (x y z : Vector.vector), x ^* D = zerov =>
    dotp x (y + D *^ z) = dotp x y.
+ move=> x y z hx.
  have hc : dotp x (D *^ z) = dotp (D *^ z) x by rewrite dotpC.
  rewrite dotpDr hc dotp_mulmxv hx.
  suff -> : dotp z zerov = zero by rewrite addr0.
  rewrite /dotp; apply Big.BAdd.big1 => i _ /=; smt(Vector.offun0E mulr0).
have hrow : forall (i : int) (z : Vector.vector), 0 <= i < N =>
    (forall j, 0 <= j < N => D.[i,j] = if i = j then one else zero) =>
    (D *^ z).[i] = z.[i].
+ move=> i z hi hr.
  have he : (D *^ z).[i] = (onem *^ z).[i].
  + rewrite /( *^ ) !offunvE //= !Big.BAdd.big_seq.
    apply Big.BAdd.eq_bigr => j /mem_range hj /=.
    by rewrite hr // Matrix.offun1E //; smt().
  by rewrite he mulmx1v.
have hcons : forall x xs ts,
  valid_witness (x :: xs) ts D <=> x ^* D = zerov /\ valid_witness xs ts D
  by rewrite /valid_witness; smt(List.in_cons).
have hidx : forall i xs ts,
  valid_witness xs (i :: ts) D <=> (forall j, 0 <= j < N => D.[i,j] = if i = j then one else zero) /\ valid_witness xs ts D
  by rewrite /valid_witness; smt(List.in_cons).
have hnil : valid_witness [] [] D by rewrite /valid_witness; smt(List.in_nil).
have hv : forall xs ts, valid_witness xs ts D => admissible xs ts
  by move=> xs ts h; exists D.
have hval : admissible [] [] by exists D.
have hfu : Distr.is_full dvec by apply dvector_fu; exact dt_fu.
have huni : Distr.is_funiform dvec by apply dvector_funi; [exact dt_fu | apply Distr.funi_uni; exact dt_funi].
proc.
call (_: !valid_witness S.ls S.ts D,
  ={S.d0, S.ls, S.ts, S.diff, S.w, S.a, S.u_g, S.v_g, S.h, S.zv} /\
  S.x2{1} = S.x2{2} + D *^ S.vv{2},
  (admissible S.ls S.ts){1} /\ (admissible S.ls S.ts){2} /\
  (valid_witness S.ls S.ts D){1} = (valid_witness S.ls S.ts D){2}).
+ exact A_ll.
+ proc; sp 1 1; if; 1: smt(); auto => />; smt(Vector.offunD).
+ move=> *; proc; sp 1; if; auto => />; smt(dt_ll).
+ move=> *; proc; sp 1; if; auto => />; smt(dt_ll).
+ proc; sp 1 1; if; 1: smt(); auto => />; smt(Vector.offunD).
+ move=> *; proc; sp 1; if; auto => />; smt(dt_ll).
+ move=> *; proc; sp 1; if; auto => />; smt(dt_ll).
swap{1} 12 1; swap{2} 12 1.
wp; rnd (fun v => v + (- (D *^ S.vv{2}))) (fun v => v + D *^ S.vv{2}).
move: hfu huni; rewrite /Distr.is_full /Distr.is_funiform => hfu huni.
auto => />; smt(Vector.ZModule.addrK Vector.ZModule.addrNK).
  qed.

  (* L09a0: Pure sampling equivalence between dvec (dvector dt) and eager RO.sample(0..N-1) *)
  lemma L09a0_dvec_eq_ro_init :
    equiv [ SampleVec.init ~ SampleRO.init :
      true ==> ={res} /\ (forall i, 0 <= i < N => i \in RO_R.RO.m{2} /\ oget RO_R.RO.m{2}.[i] = res{1}.[i]) ].
  proof.
proc.
alias{1} 1 xs = witness <: M.R list>.
alias{1} 1 rb = witness <: M.R>.
alias{1} 1 nn = N.
inline *.
sp 3 2.
transitivity{1} {
  xs <$ djoin (nseq nn dt);
  v <- offunv (nth witness xs);
}
(nn{2} = N ==> ={v})
(nn{1} = N /\ k{2} = 0 /\ RO_R.RO.m{2} = empty ==> v{1} = offunv (fun i => oget RO_R.RO.m{2}.[i]) /\
 forall i, 0 <= i < N => i \in RO_R.RO.m{2} /\ oget RO_R.RO.m{2}.[i] = v{1}.[i]) => //.
+ by move=> />; smt().
+ rndsem*{2} 0; auto => />; smt().
wp.
pose good := fun (p : M.R list) (m : (int, M.R) fmap) =>
  forall i, (i \in m <=> 0 <= i < List.size p) /\
    (0 <= i < List.size p => oget m.[i] = nth witness p i).
pose p := nseq 0 (witness <:M.R>).
pose j := N.
have hj : 0 <= j by exact M.ge0_size.
conseq (: nn{1} = j /\ k{2} + j = N /\ k{2} = List.size p /\ good p RO_R.RO.m{2}
 ==> forall i, 0 <= i < N => i \in RO_R.RO.m{2} /\
 oget RO_R.RO.m{2}.[i] = nth witness (p ++ xs{1}) i).
+ by rewrite /good /p /j nseq0 /=; smt(mem_empty).
+ rewrite /p nseq0 /=; move=> &1 &2 _ l mm h; split.
  + apply/M.Vector.eq_vectorP => i hi.
    by rewrite !M.Vector.offunvE //=; smt().
  by move=> i hi; rewrite M.Vector.offunvE //=; smt().
elim: j hj p => [|j hj ih] p.
+ rcondf{2} 1; first by auto => /#.
  rnd{1}; skip; rewrite /good; move=> />; smt(nseq0 djoin_nil dunit_ll supp_dunit cats0).
rcondt{2} 1; first by auto => /#.
transitivity{1} {
  rb <$ dt;
  nn <- j;
  xs <$ djoin (nseq nn dt);
  xs <- rb :: xs;
}
(nn{1} = j + 1 ==> ={xs})
(k{2} + (j + 1) = N /\ k{2} = List.size p /\ good p RO_R.RO.m{2}
 ==> forall i, 0 <= i < N => i \in RO_R.RO.m{2} /\
 oget RO_R.RO.m{2}.[i] = nth witness (p ++ xs{1}) i); 1,2: smt().
+ rndsem*{2} 0; auto => />; rewrite nseqS // djoin_cons /= dmap_dprodE /=; smt().
rcondt{2} 4; first by auto; rewrite /good; smt().
seq 2 5 : (nn{1} = j /\ k{2} + j = N /\
 k{2} = List.size (rcons p rb{1}) /\
 good (rcons p rb{1}) RO_R.RO.m{2}).
+ wp; rnd; wp; skip; rewrite /good; move=> />.
  smt(size_rcons nth_rcons mem_set get_setE size_ge0).
exlim rb{1} => b.
wp.
by conseq (ih (rcons p b)) => />; smt(cat_rcons).
  qed.

  (* L09a: Pre-sampled vector mask (Sim_VecRand) equals eager RO sampling over 0..N-1 *)
  lemma L09a_vec_to_eager_ro &m :
    Pr[Sim_VecRand(A).run(zerom) @ &m : res /\ S.diff <> ZModE.zero] =
    Pr[RO_R.MainD(RO_Dist(A), RO_R.RO).distinguish() @ &m : res.`1 /\ res.`2].
  proof.
byequiv => //.
proc.
inline{2} RO_R.RO.init RO_Dist(A,RO_R.RO).distinguish.
wp.
call (: ={S.w,S.a,S.diff,S.h,S.u_g,S.v_g,S.zv,S.x2,S.ls,S.ts} /\
  (forall i, 0 <= i < N => RO_R.RO.m{2}.[i] = Some (S.x2{1}.[i] + S.vv{1}.[i]))).
- proc; auto; smt().
- proc; sp 1 1; if; [by smt() | | by auto; smt()].
  inline *; wp; rnd{2}; auto; smt(dt_ll domE).
wp.
seq 12 17 : (={glob A,S.w,S.a,S.diff,S.h,S.u_g,S.v_g,S.zv,S.x2} /\
  S.ls{2} = [] /\ S.ts{2} = [] /\ k{2} = 0 /\ RO_R.RO.m{2} = empty).
- by auto; smt().
conseq (: k{2} = 0 /\ RO_R.RO.m{2} = empty ==>
  forall i, 0 <= i < N => RO_R.RO.m{2}.[i] = Some (S.x2{1}.[i] + S.vv{1}.[i])); 1,2: by smt().
alias{1} 1 xs = nseq 0 zero.
alias{1} 1 cnt = N.
sp 2 0.
transitivity{1} { xs <$ djoin (nseq cnt dt); S.vv <- offunv (nth witness xs); }
 (cnt{2} = N /\ ={S.x2} ==> ={S.vv,S.x2})
 (cnt{1} = N /\ k{2} = 0 /\ RO_R.RO.m{2} = empty ==>
  forall i, 0 <= i < N => RO_R.RO.m{2}.[i] = Some (S.x2{1}.[i] + S.vv{1}.[i])).
- by move=> />; smt().
- by move=> />; smt().
- rndsem*{2} 0; rnd; skip => />; rewrite /dvector; smt().
wp.
exlim cnt{1}, S.x2{1}, RO_R.RO.m{2} => n v old.
conseq (: cnt{1} = n /\ k{2} = N - n /\ RO_R.RO.m{2} = old /\
  (forall j, N - n <= j => old.[j] = None) ==>
  forall j, j < N => RO_R.RO.m{2}.[j] =
    if j < N - n then old.[j] else Some (v.[j] + nth witness xs{1} (j - (N - n)))).
- by smt(emptyE).
- by smt(offunvE).
elim/natind: n old => [n hn old|n hn ih old].
- rcondf{2} 1; first by auto; smt().
  rnd{1}; skip => />; smt(nseq0_le djoin_nil dunit_ll).
rcondt{2} 1; first by auto; smt().
transitivity{1} { ew <$ dt; cnt <- cnt - 1; xs <$ djoin (nseq cnt dt); xs <- ew :: xs; }
 (={cnt} /\ cnt{1} = n + 1 ==> ={xs})
 (cnt{1} = n + 1 /\ k{2} = N - (n + 1) /\ RO_R.RO.m{2} = old /\
  (forall j, N - (n + 1) <= j => old.[j] = None) ==>
  forall j, j < N => RO_R.RO.m{2}.[j] =
    if j < N - (n + 1) then old.[j] else Some (v.[j] + nth witness xs{1} (j - (N - (n + 1))))).
- by move=> />; smt().
- by move=> />; smt().
- rndsem*{2} 0; rnd; skip => />.
  by rewrite nseqS // djoin_cons /= dmap_dprodE /=; smt().
seq 2 2 : (cnt{1} = n /\ k{2} = N - n /\
  RO_R.RO.m{2} = old.[N - (n+1) <- v.[N - (n+1)] + ew{1}] /\
  (forall j, N - n <= j => RO_R.RO.m{2}.[j] = None)).
- inline *; wp.
  rnd (fun x => v.[N - (n+1)] + x) (fun y => y - v.[N - (n+1)]).
  wp; skip => />; smt(domE get_setE dt1E dt_fu ZModE.ZModpRing.addrC ZModE.ZModpRing.subrK ZModE.ZModpRing.addrK).
wp; exlim RO_R.RO.m{2} => mm.
conseq (ih mm); move=> />; smt(get_setE).
  qed.

  (* L09b: Eager RO equals lazy RO (via PROM.FullEager.RO_LRO) equals on-the-fly fresh keys *)
  lemma L09b_eager_ro_to_fresh &m :
    Pr[RO_R.MainD(RO_Dist(A), RO_R.RO).distinguish() @ &m : res.`1 /\ res.`2] =
    Pr[Sim_FreshRand(A).run() @ &m : res /\ S.diff <> ZModE.zero].
  proof.
have dll : forall (i : int), is_lossless dt by move=> *; exact dt_ll.
have -> : Pr[RO_R.MainD(RO_Dist(A), RO_R.RO).distinguish() @ &m : res.`1 /\ res.`2] =
          Pr[RO_R.MainD(RO_Dist(A), RO_R.LRO).distinguish() @ &m : res.`1 /\ res.`2].
+ by byequiv (RO_R.FullEager.RO_LRO (RO_Dist(A)) dll).
byequiv (_ : ={glob A, glob S} ==> (res{1}.`1 /\ res{1}.`2) <=> (res{2} /\ S.diff{2} <> zero))=> //.
proc.
inline *.
wp.
call (_: S.diff = zero, ={glob S} /\ (forall j, j \in RO_R.RO.m{1} => j \in S.ts{1}), ={S.diff});
 [by apply A_ll
 |by proc; auto=> />; smt()
 |by move=> *; proc; inline *; try (sp 1; if); auto=> />; smt(dt_ll)
 |by move=> *; proc; inline *; try (sp 1; if); auto=> />; smt(dt_ll)
 |
 |by move=> *; proc; inline *; try (sp 1; if); auto=> />; smt(dt_ll)
 |by move=> *; proc; inline *; try (sp 1; if); auto=> />; smt(dt_ll)
 |while{1} true (N - k{1}); [by auto=> /# | by auto=> />; smt(FMap.mem_empty)]].
have K1 : forall (a b c x : ZModE.exp), b <> zero =>
  (a + b * x + c - c - a) * ZModE.inv b = x by move=> *; field; smt().
have K2 : forall (a b c x : ZModE.exp), b <> zero =>
  a + b * ((x - c - a) * ZModE.inv b) + c = x by move=> *; field; smt().
have K3 : forall (u v : group) (y : ZModE.exp),
  g ^ (loge u + y + loge v) = u * g ^ y * v
  by move=> *; rewrite log_bij !logDr !loggK.
proc; sp 1 1; if; [by smt() | | by auto=> /#].
inline *.
rcondt{1} 5; first by auto=> /#.
wp.
rnd (fun x => loge (g ^ S.zv{1}.[i{1}] ^ (S.a{1} + s{1})) + S.diff{1} * x + loge k_pq{1})
    (fun y => (y - loge k_pq{1} - loge (g ^ S.zv{1}.[i{1}] ^ (S.a{1} + s{1}))) * ZModE.inv S.diff{1}).
auto=> />; rewrite ?FMap.get_set_sameE /=; smt(dt1E dt_fu FMap.mem_set FMap.get_set_sameE List.in_cons).
  qed.

  (* L10a1: DDH1_Flag on (b = false /\ diff <> 0) equals Sim_Real_Coin *)
  lemma L10a1_ddh1_b0_coin &m :
    Pr[DDH1_Flag(A).main() @ &m : res /\ S.diff <> ZModE.zero /\ !S.b] =
    Pr[Sim_Real_Coin(A).main() @ &m : res].
  proof.
byequiv => //. proc. inline Sim_Real(A).run.
have dp : forall (u v t : Vector.vector) (w : ZModE.exp),
  dotp u (v + w ** t) - w * dotp u t = dotp u v.
+ move=> u v t w; rewrite Vector.dotpDr.
  have -> : dotp u (w ** t) = w * dotp u t.
  + rewrite /dotp Big.BAdd.mulr_sumr.
    by apply Big.BAdd.eq_bigr => i _ /=; rewrite Vector.scalevE; ring.
  by ring.
have enc : forall (v t : Vector.vector) (w a d s : ZModE.exp) (i : int),
  g ^ (v + w ** t).[i] ^ (a + s) * g ^ ((d - w * a) * t.[i]) =
  (g ^ a * g ^ s) ^ v.[i] * (g ^ d * (g ^ w) ^ s) ^ t.[i].
+ move=> v t w a d s i; rewrite Vector.offunD Vector.scalevE log_bij
    !(DH.GP.logDr, logrzM).
  by ring.
swap{2} 21 -2.
wp.
symmetry.
call (_: S.b, ={S.h, S.u_g, S.v_g, S.zv, S.x2, S.ls, S.ts, S.diff} /\
  S.zv{2} = S.x1{2} + S.w{1} ** S.x2{2} /\
  S.h{2} = g ^ S.w{1} /\ S.u_g{2} = g ^ S.a{1} /\
  S.v_g{2} = g ^ S.b_ddh{1} /\
  S.diff{1} = S.b_ddh{1} - S.w{1} * S.a{1}, true).
+ by apply A_ll.
+ proc; sp 1 1; if; [smt() | | by auto => /#].
  wp; try rnd{2}; auto => /=; smt(dt_ll).
+ by move=> *; proc; sp 1; if; auto; smt(dt_ll).
+ by move=> *; proc; sp 1; if; auto; smt(dt_ll).
+ proc; sp 1 1; if; [smt() | | by auto => /#].
  wp; try rnd{2}; auto => /=; smt(dt_ll).
+ by move=> *; proc; sp 1; if; auto; smt(dt_ll).
+ by move=> *; proc; sp 1; if; auto; smt(dt_ll).
have dvU := dvector_funi dt dt_fu (funi_uni dt dt_funi).
have dvL := dvector_ll dt dt_ll.
have dvF := dvector_fu dt dt_fu.
swap{1} 12 1.
swap{2} 11 1.
rnd; wp; rnd{1}.
rnd (fun (v : Vector.vector) => v + (-(ew{1} ** S.x2{1})))
    (fun (v : Vector.vector) => v + ew{1} ** S.x2{1}).
rnd; wp; do 3! rnd; wp; try rnd{1}; auto => />;
  rewrite ?Vector.ZModule.addrK ?Vector.ZModule.addrNK ?dvL ?dvF /=; smt(dt_ll dmatrix_ll Vector.ZModule.addrK Vector.ZModule.addrNK).
  qed.

  (* L10a2: Independent fair coin flip in Sim_Real_Coin scales Sim_Real(!res /\ diff <> 0) by 1/2 *)
  lemma L10a2_sim_real_coin &m :
    Pr[Sim_Real_Coin(A).main() @ &m : res] =
    (1%r / 2%r) * Pr[Sim_Real(A).run(zerom) @ &m : !res /\ S.diff <> ZModE.zero].
  proof.
byphoare (: (glob A) = (glob A){m} /\ (glob S) = (glob S){m} ==> res) => //.
proc.
seq 1 : (!b' /\ S.diff <> zero)
  Pr[Sim_Real(A).run(zerom) @ &m : !res /\ S.diff <> zero]
  (1%r / 2%r) _ 0%r true => //=.
+ call (: (glob A) = (glob A){m} /\ (glob S) = (glob S){m} /\ dm = zerom ==> !res /\ S.diff <> zero) => //.
  bypr => &0; rewrite Pr[mu_ge0] => /> *.
  byequiv (: ={glob A, glob S, dm} ==> ={res, S.diff}) => //.
  by proc; sim.
+ by rnd (pred1 false); skip => />; rewrite dbool1E /#.
+ by hoare; rnd; skip => /#.
  qed.

  (* L10a: DDH1_Flag on (b = false /\ diff <> 0) equals (1/2) * Sim_Real(!res /\ diff <> 0) *)
  lemma L10a_ddh1_b0 &m :
    Pr[DDH1_Flag(A).main() @ &m : res /\ S.diff <> ZModE.zero /\ !S.b] =
    (1%r / 2%r) * Pr[Sim_Real(A).run(zerom) @ &m : !res /\ S.diff <> ZModE.zero].
  proof.
rewrite L10a1_ddh1_b0_coin.
exact L10a2_sim_real_coin.
  qed.

  (* L10b: DDH1_Flag on (b = true /\ diff <> 0) equals (1/2) * Sim_FreshRand(res /\ diff <> 0) *)
  lemma L10b_ddh1_b1 &m :
    Pr[DDH1_Flag(A).main() @ &m : res /\ S.diff <> ZModE.zero /\ S.b] =
    (1%r / 2%r) * Pr[Sim_FreshRand(A).run() @ &m : res /\ S.diff <> ZModE.zero].
  proof.
have lin : forall (v u : Vector.vector) (a : ZModE.exp),
  dotp v (a ** u) = a * dotp v u.
+ move=> v u a; rewrite /dotp Big.BAdd.mulr_sumr.
  apply Big.BAdd.eq_bigr => i _ /=; rewrite scalevE; ring.
have uni : Distr.is_funiform dvec by
  apply dvector_funi; [apply dt_fu | apply Distr.funi_uni; apply dt_funi].
have fac : Pr[Sim_FreshRand_Coin(A).main() @ &m : res] =
  1%r / 2%r * Pr[Sim_FreshRand(A).run() @ &m : res /\ S.diff <> zero].
+ byphoare (_: (glob A) = (glob A){m} ==> _) => //.
  pose p := Pr[Sim_FreshRand(A).run() @ &m : res /\ S.diff <> zero].
  proc; swap 1 1.
  seq 1 : b (1%r / 2%r) p _ 0%r ((glob A) = (glob A){m}) => //.
  + by auto.
  + by rnd (pred1 true); auto; smt(DBool.dbool1E).
  + call (_: (glob A) = (glob A){m} ==> res /\ S.diff <> zero); last by auto; smt().
    bypr => &m0; rewrite /p Pr[mu_ge0] /= => h.
    by byequiv (_: ={glob A} ==> ={res, S.diff}) => //; sim.
  + by hoare; call (_: true ==> true); [proc; auto; call (_: true); try proc; auto | auto]; smt().
rewrite -fac.
have full : Distr.is_full dvec by apply dvector_fu; apply dt_fu.
byequiv (_: ={glob A} ==> (res{1} /\ S.diff{1} <> zero /\ S.b{1}) = res{2}) => //.
proc; inline Sim_FreshRand(A).run; wp.
swap{1} 12 -1; swap{2} 12 -1.
swap{2} 17 -2; wp.
seq 16 15 : (={glob A, S.h, S.u_g, S.v_g, S.diff, S.x2, S.zv, S.ls, S.ts, S.w} /\ S.b{1} = b{2} /\
  (S.zv = S.x1 + S.w ** S.x2){1}).
+ rnd; wp; rnd (fun v => v + ew{1} ** S.x2{1})
    (fun v => Vector.ZModule.(-) v (ew{1} ** S.x2{1})).
  by auto => />; smt(Vector.ZModule.addrK Vector.ZModule.subrK).
case (S.b{1}).
+ call (_: ={S.h, S.u_g, S.v_g, S.diff, S.x2, S.zv, S.ls, S.ts, S.w} /\ S.b{1} /\
    (S.zv = S.x1 + S.w ** S.x2){1}).
  + by proc; sp 1 1; if; [smt() | auto => />; smt(dotpDr addrK) | auto; smt()].
  + by proc; sp 1 1; if; [smt() | auto => />; smt(dotpDr addrK) | auto; smt()].
  by auto; smt().
call{1} (_: true ==> true); last (call{2} (_: true ==> true); last by auto; smt()).
+ by apply (A_ll (<: DDH_Orcl)); islossless; smt(dt_ll).
+ by apply (A_ll (<: Sim_FreshRand_Orcl)); islossless; smt(dt_ll).
  qed.

  (* L10c: Probability of nonzero discrepancy (diff <> 0) in Sim_Real is (order - 1) / order *)
  lemma L10c_sim_real_nonzero &m :
    Pr[Sim_Real(A).run(zerom) @ &m : S.diff <> ZModE.zero] =
    (order%r - 1%r) / order%r.
  proof.
have ha : islossless A(Sim_Real_Orcl).guess.
+ apply (A_ll Sim_Real_Orcl); islossless.
have hv : is_lossless dvec by apply dvector_ll; exact dt_ll.
rewrite Pr[mu_not].
have -> : Pr[Sim_Real(A).run(zerom) @ &m : true] = 1%r.
+ byphoare (_: true ==> true) => //.
  proc; call ha; auto => />; smt(dt_ll).
have -> : Pr[Sim_Real(A).run(zerom) @ &m : S.diff = zero] = 1%r / order%r.
+ byphoare (_: true ==> _) => //.
  proc.
  seq 3 : (eb = ew * ea) (1%r / order%r) 1%r _ 0%r => //.
  + rnd (pred1 (ew * ea)); auto => />; smt(dt_ll dt1E).
  + call ha; auto => />; smt(subr_eq0).
  + hoare; call (_: true ==> true); first by trivial.
    auto => />; smt(subr_eq0).
by field; smt(order_gt0).
  qed.

  (* L10: Nonzero-discrepancy DDH1 branch wins with probability exactly ((order-1)/order) * (1/2) *)
  lemma L10_ddh1_nonzero_half &m :
    Pr[DDH1_Flag(A).main() @ &m : res /\ S.diff <> ZModE.zero] =
    ((order%r - 1%r) / order%r) * (1%r / 2%r).
  proof.
have hfr : Pr[Sim_FreshRand(A).run() @ &m : res /\ S.diff <> ZModE.zero] = Pr[Sim_Real(A).run(zerom) @ &m : res /\ S.diff <> ZModE.zero].
+ by rewrite -(L09b_eager_ro_to_fresh &m) -(L09a_vec_to_eager_ro &m) (L08_witness_partition_cancel &m).
have htot : Pr[Sim_Real(A).run(zerom) @ &m : S.diff <> ZModE.zero] = Pr[Sim_Real(A).run(zerom) @ &m : res /\ S.diff <> ZModE.zero] + Pr[Sim_Real(A).run(zerom) @ &m : !res /\ S.diff <> ZModE.zero].
+ by rewrite Pr[mu_split res]; congr; rewrite Pr[mu_eq] /#.
have hsplit : Pr[DDH1_Flag(A).main() @ &m : res /\ S.diff <> ZModE.zero] = Pr[DDH1_Flag(A).main() @ &m : res /\ S.diff <> ZModE.zero /\ S.b] + Pr[DDH1_Flag(A).main() @ &m : res /\ S.diff <> ZModE.zero /\ !S.b].
+ by rewrite Pr[mu_split S.b]; congr; rewrite Pr[mu_eq] /#.
have hR := (L10c_sim_real_nonzero &m).
have hb1 := (L10b_ddh1_b1 &m).
have hb0 := (L10a_ddh1_b0 &m).
rewrite hsplit hb1 hb0 hfr.
have hsum : Pr[Sim_Real(A).run(zerom) @ &m : res /\ S.diff <> ZModE.zero] + Pr[Sim_Real(A).run(zerom) @ &m : !res /\ S.diff <> ZModE.zero] = (order%r - 1%r) / order%r.
+ by rewrite -htot hR.
rewrite -hsum.
by ring.
  qed.

  (* L11 (MAIN THEOREM 1 — Classical Branch):
     Exact tight multi-user adaptive cross-user linear-exposure security under DDH,
     even with adversarially chosen PQ keys, with ZERO N-loss and ZERO disclosure-count loss! *)
  lemma L11_main_classical_tight &m :
    `| Pr[Hyb_CL_Real(A).main() @ &m : res] - 1%r / 2%r | =
    (order%r / (order%r - 1%r)) *
    `| Pr[DDH0(B_ddh(A)).main() @ &m : res] - Pr[DDH1(B_ddh(A)).main() @ &m : res] |.
  proof.
case: (L06_ddh1_zero_branch &m) => hF h0.
rewrite -(L05_ddh0_exact &m) hF.
have -> : Pr[DDH1_Flag(A).main() @ &m : res] =
  1%r / order%r * Pr[Hyb_CL_Real(A).main() @ &m : res] +
  (order%r - 1%r) / order%r * (1%r / 2%r).
  by rewrite Pr[mu_split S.diff = zero] h0 (L10_ddh1_nonzero_half &m).
pose p := Pr[Hyb_CL_Real(A).main() @ &m : res].
have ho : 1%r < order%r by smt(ge2_p).
have -> : p - (1%r / order%r * p +
  (order%r - 1%r) / order%r * (1%r / 2%r)) =
  (order%r - 1%r) / order%r * (p - 1%r / 2%r).
  by field; smt().
have hn : 0%r <= (order%r - 1%r) / order%r
  by apply RealOrder.divr_ge0; smt().
rewrite RealOrder.normrM (RealOrder.ger0_norm hn).
by field; smt().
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
suff -> : Pr[Hyb_PQ_Real(PQ, APQ).main() @ &m : res] = Pr[MU_PQ_IND(PQ, B_pq(APQ)).main() @ &m : res] by smt.
byequiv (: ={glob PQ, glob APQ} ==> ={res}) => //.
proc.
inline B_pq(APQ, PQ_Base_Orcl(PQ)).guess.
swap{1} [1..3] 7.
wp.
call (_: ={glob PQ, PQS.pks, PQS.sks,
           PQS.cor, PQS.ch, PQS.b} /\
         PQS.w{1} = B_pq_Orcl.w{2} /\
         PQS.x1{1} = B_pq_Orcl.x1{2} /\
         PQS.x2{1} = B_pq_Orcl.x2{2}); last first.
+ rnd; rnd; rnd; wp; rnd.
  while (={i, glob PQ, glob APQ, PQS.pks, PQS.sks,
           PQS.cor, PQS.ch}).
  + by wp; call (_: true); auto => />.
  by auto => />.
+ by proc; inline *; sp; skip; smt().
proc; inline *; sp.
if; [smt() | | by rcondf{2} ^if; auto => /> /#].
rcondt{2} ^if; first by move=> &hr; wp; rnd; call (_: true); auto => />.
swap{1} 6 -4.
swap{2} [8..11] -5.
wp.
rnd (fun (z : ZModE.exp) => z - loge k_cl{1})
    (fun (z : ZModE.exp) => z + loge k_cl{1}).
have hshift : forall (k : group) (z : ZModE.exp),
    k * g ^ (z - loge k) = g ^ z.
+ by move=> k z; rewrite log_bij logDr !loggK
    ZModE.ZModpRing.addrC ZModE.ZModpRing.subrK.
have hchoice : forall (b : bool) (k t : group) (z : ZModE.exp),
    (if b then g ^ z else k * t) = k * (if b then g ^ (z - loge k) else t).
+ by move=> b k t z; case b => //=; rewrite hshift.
wp; rnd; call (_: true); auto => />;
  rewrite ?ZModE.ZModpRing.addrK ?ZModE.ZModpRing.subrK ?hchoice;
  smt(dt1E dt_fu ZModE.ZModpRing.addrK ZModE.ZModpRing.subrK).
  qed.

end section PostQuantumBranch.
