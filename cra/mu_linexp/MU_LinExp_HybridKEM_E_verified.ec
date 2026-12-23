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
by rewrite DH.GP.log_bij !DH.GP.logrzM !DH.GP.logDr !DH.GP.logrzM; ring.
  qed.

  (* L02: Admissibility witnesses -- ordinary adaptive corruption AND
     post-challenge cross-user linear exposure involving a challenged user! *)
  lemma L02_admissible_examples (i j : int) (c : exp) :
    0 <= i < N => 0 <= j < N => i <> j => c <> ZModE.zero =>
    admissible [evec j] [i] /\
    admissible [evec i + c ** evec j] [i].
  proof.
move=> hi hj hij hc.
have hji : j <> i by smt().
have he : forall (r k : int), 0 <= r < N => (evec r).[k] =
    (if k = r then ZModE.one else ZModE.zero).
  move=> r k hr.
  case: (0 <= k < N) => hk.
  + by rewrite /evec offunvE.
  by rewrite getv_out //; smt().
have hrow : forall (r : int) (D : matrix) (k : int),
    0 <= r < N => (evec r ^* D).[k] = D.[r,k].
  move=> r D k hr.
  rewrite mulvmxE (@Big.BAdd.bigD1 _ _ r) ?(mem_range, range_uniq) //=.
  rewrite he //= mul1r Big.BAdd.big1 ?addr0 //= => t htr.
  by rewrite he // htr /= mul0r.
have hscale : forall (D : matrix) (k : int),
    ((c ** evec j) ^* D).[k] = c * D.[j,k].
  move=> D k.
  rewrite mulvmxE (@Big.BAdd.bigD1 _ _ j) ?(mem_range, range_uniq) //=.
  rewrite scalevE he //= mulr1 Big.BAdd.big1 ?addr0 //= => t htj.
  by rewrite scalevE he // htj /= mulr0 mul0r.
rewrite /admissible /valid_witness.
split.
+ exists (offunm (fun r k => if r = i then (evec i).[k] else ZModE.zero)).
  split.
  + move=> v; rewrite mem_seq1 => ->.
    apply/eq_vectorP => k hk.
    by rewrite hrow // offunmE //= hji /=.
  move=> r; rewrite mem_seq1 => -> k hk.
  by rewrite offunmE //= he // (@eq_sym k i).
exists (offunm (fun r k => if r = i then (evec i).[k]
                          else - (ZModE.inv c * (evec i).[k]))).
split.
+ move=> v; rewrite mem_seq1 => ->.
  apply/eq_vectorP => k hk.
  rewrite mulvmxDl Vector.offunD hrow // hscale !offunmE //= hji /=.
  by rewrite mulrN mulrA (@ZModpField.mulrV c hc) mul1r addrN.
move=> r; rewrite mem_seq1 => -> k hk.
by rewrite offunmE //= he // (@eq_sym k i).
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
move=> _ /=.
split.
- apply/eq_vectorP=> j _.
  rewrite !Vector.offunD !scalevE.
  by ring.
split.
- rewrite dotpDr -mulNr.
  congr.
  rewrite /dotp Big.BAdd.mulr_sumr.
  apply/Big.BAdd.eq_bigr=> j _ /=.
  rewrite scalevE.
  by ring.
rewrite scalevE.
rewrite -!DH.GP.expM -!DH.GP.expD -!DH.GP.expM -DH.GP.expD -pow_bij.
by ring.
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
move=> [hL hT]; split.
+ move=> ell hell.
  rewrite dotpC dotpDl dotp_mulmxv (@hL ell hell).
  have hz : dotp V zerov = ZModE.zero.
  + by rewrite /dotp M.Big.BAdd.big1 //= => j; rewrite mulr0.
  by rewrite hz addr0 dotpC.
+ move=> i hi ri.
  have he : (D *^ V).[i] = (onem *^ V).[i].
  + rewrite !mulmxvE !M.Big.BAdd.big_seq.
    apply: M.Big.BAdd.eq_bigr => /= j /mem_range rj.
    by rewrite (@hT i hi j rj) offun1E //=.
  by rewrite offunD he mulmx1v.
  qed.

  (* L05: Exact simulation for genuine DDH tuples (DDH0) *)
  lemma L05_ddh0_exact &m :
    Pr[Hyb_CL_Real(A).main() @ &m : res] =
    Pr[DDH0(B_ddh(A)).main() @ &m : res].
  proof.
have pkE : forall (w : exp) (u v : vector),
    pk_of (u + w ** v) = (fun i => g ^ u.[i] * (g ^ w) ^ v.[i]).
  by move=> w u v; apply/fun_ext => i; rewrite /pk_of /= ?offunD ?scalevE DH.GP.expD DH.GP.expM.
have cE : forall (h : group) (x1 x2 y : exp),
    (g ^ y) ^ x1 * (h ^ y) ^ x2 = (g ^ x1 * h ^ x2) ^ y.
  by move=> h x1 x2 y; move: (L01_cl_correct (loge h) x1 x2 y); rewrite DH.GP.expgK.
have shE : forall (h : group) (a z : exp),
    h ^ a * h ^ (z - a) = h ^ z.
  by move=> h a z; rewrite -DH.GP.expD ZModE.ZModpRing.addrC ZModE.ZModpRing.subrK.
have guE : forall (u : group) (z : exp),
    u * g ^ (z - loge u) = g ^ z.
  by move=> u z; move: (shE g (loge u) z); rewrite DH.GP.expgK.
byequiv (_ : ={glob A} ==> ={res}) => //.
proc.
inline B_ddh(A).guess.
wp.
call (_ : ={S.h, S.x1, S.x2, S.b, S.ls, S.ts} /\
          S.v_g{2} = S.h{2} ^ (loge S.u_g{2}));
  last (wp; rnd; wp; rnd; rnd; wp; rnd{2}; rnd; skip => />; smt(dt_ll loggK DH.GP.expM)).
- by proc; auto => />; smt().
- proc.
  sp; if; [by auto => />; smt() | | by auto => />; smt()].
  wp; rnd.
  rnd (fun z => z - loge S.u_g{2}) (fun z => z + loge S.u_g{2}).
  wp; skip => />.
  by smt(ZModE.ZModpRing.addrK ZModE.ZModpRing.subrK).
  qed.

  (* L06: Exact DDH1 decomposition on the Delta = 0 branch (prob 1/order) *)
  lemma L06_ddh1_zero_branch &m :
    Pr[DDH1(B_ddh(A)).main() @ &m : res] = Pr[DDH1_Flag(A).main() @ &m : res] /\
    Pr[DDH1_Flag(A).main() @ &m : res /\ S.diff = ZModE.zero] =
      (1%r / order%r) * Pr[Hyb_CL_Real(A).main() @ &m : res].
  proof.
have pkE : forall (w : exp) (u v : vector),
  pk_of (u + w ** v) = (fun i => g ^ u.[i] * (g ^ w) ^ v.[i]).
+ by move=> w u v; apply fun_ext => i; rewrite /pk_of offunD scalevE DH.GP.expD DH.GP.expM.
split.
+ byequiv (: ={glob A} ==> ={res}) => //.
  proc; inline B_ddh(A).guess; wp.
  call (_: ={S.h,S.u_g,S.v_g,S.x1,S.x2,S.ls,S.ts,S.b}); first 2 by sim.
  by auto => /> *; rewrite pkE.
rewrite (L05_ddh0_exact &m).
have H0 : Pr[DDH0(B_ddh(A)).main() @ &m : res] =
          Pr[DDH0_With_Diff(A).main() @ &m : res].
+ byequiv (: ={glob A} ==> ={res}) => //.
  proc; inline B_ddh(A).guess; wp.
  call (_: ={S.h,S.u_g,S.v_g,S.x1,S.x2,S.ls,S.ts,S.b}); first 2 by sim.
  wp; rnd; wp; rnd; rnd; wp; rnd{2}; auto => />.
  by move=> *; rewrite pkE.
rewrite H0.
have Hll : islossless A(DDH_Orcl).guess.
+ by apply (A_ll (<: DDH_Orcl)); proc; islossless; smt(dt_ll).
have Hz : Pr[DDH1_Flag(A).main() @ &m : res /\ S.diff = ZModE.zero] =
          Pr[DDH0_With_Diff(A).main() @ &m : res /\ S.diff = ZModE.zero].
+ byequiv (: ={glob A} ==> (res{1} /\ S.diff{1} = ZModE.zero) <=>
                           (res{2} /\ S.diff{2} = ZModE.zero)) => //.
  proc.
  seq 3 3 : (={glob A,ew,ea} /\ eb{1} - ew{1} * ea{1} = ed{2}).
  + rnd (fun z => z - ew{1} * ea{1}) (fun d => d + ew{1} * ea{1}).
    by auto => />; smt(dt1E dt_fu subrK addrK).
  case (ed{2} = ZModE.zero).
  + call (_: ={S.h,S.u_g,S.v_g,S.x1,S.x2,S.ls,S.ts,S.b}); first 2 by sim.
    by auto => />; smt(subr_eq0).
  by call{1} Hll; call{2} Hll; auto => />; smt().
rewrite Hz.
have Heq : forall (x : exp),
   Pr[DDH0_With_Diff(A).main() @ &m : res /\ S.diff = x] =
   Pr[DDH0_With_Diff(A).main() @ &m : res /\ S.diff = ZModE.zero].
+ move=> x.
  byequiv (: ={glob A} ==> ={res} /\ (S.diff{1} = x <=> S.diff{2} = ZModE.zero)) => //.
  proc.
  call (_: ={S.h,S.u_g,S.v_g,S.x1,S.x2,S.ls,S.ts,S.b}); first 2 by sim.
  wp; rnd; wp; rnd; rnd; wp.
  rnd (fun z => z - x) (fun d => d + x).
  by auto => />; smt(dt1E dt_fu subrK addrK subr_eq0).
have Hsum : forall (xs : exp list), uniq xs =>
   Pr[DDH0_With_Diff(A).main() @ &m : res /\ S.diff \in xs] =
   (size xs)%r * Pr[DDH0_With_Diff(A).main() @ &m : res /\ S.diff = ZModE.zero].
+ elim => [|x xs ih] /=.
  + by rewrite Pr[mu_false].
  move=> [hx hu].
  have -> : Pr[DDH0_With_Diff(A).main() @ &m :
                 res /\ (S.diff = x \/ S.diff \in xs)] =
            Pr[DDH0_With_Diff(A).main() @ &m :
                 (res /\ S.diff = x) \/ (res /\ S.diff \in xs)].
  + by rewrite Pr[mu_eq] /#.
  rewrite Pr[mu_disjoint] 1:/# (@Heq x) (ih hu) fromintD.
  by ring.
have -> : Pr[DDH0_With_Diff(A).main() @ &m : res] =
          Pr[DDH0_With_Diff(A).main() @ &m : res /\ S.diff \in DZmodP.Support.enum].
+ by rewrite Pr[mu_eq] // => &hr; rewrite DZmodP.Support.enumP /=.
rewrite Hsum 1:DZmodP.Support.enum_uniq -/DZmodP.Support.card DZmodP.cardE.
by field; smt(eq_fromint gt0_order).
  qed.

  (* L07: Fixed-witness adaptive oracle coupling (core of B2!):
     For every fixed matrix D0, the translation bijection (U', V) = (U + D0 *^ V, V)
     couples Sim_Real and Sim_VecRand identically up to monotonic badD,
     establishing exact equality of joint events (res /\ diff <> 0 /\ canon_D L T = D0). *)
  lemma L07_fixed_witness_coupling (D0 : matrix) &m :
    Pr[Sim_Real(A).run(D0) @ &m : res /\ S.diff <> ZModE.zero /\ canon_D S.ls S.ts = D0] =
    Pr[Sim_VecRand(A).run(D0) @ &m : res /\ S.diff <> ZModE.zero /\ canon_D S.ls S.ts = D0].
  proof.
have hl : forall L T (e U V : vector), valid_witness (e :: L) T D0 =>
  dotp e (U + D0 *^ V) = dotp e U.
+ move=> L T e U V h.
  have [f _] := L04_translation_invariants (e :: L) T D0 U V h.
  by apply f; rewrite in_cons.
have hi : forall L T i (U V : vector), valid_witness L (i :: T) D0 => 0 <= i < N =>
  (U + D0 *^ V).[i] = U.[i] + V.[i].
+ move=> L T i U V h hr.
  have [_ f] := L04_translation_invariants L (i :: T) D0 U V h.
  by apply f => //; rewrite in_cons.
have hc : forall L T, admissible L T => canon_D L T = D0 => valid_witness L T D0.
+ move=> L T; rewrite /admissible /canon_D => /choicebP /(_ zerom) hv he; by rewrite -he.
byequiv (_ : ={dm, glob A} ==> (res{1} /\ S.diff{1} <> ZModE.zero /\ canon_D S.ls{1} S.ts{1} = D0) <=> (res{2} /\ S.diff{2} <> ZModE.zero /\ canon_D S.ls{2} S.ts{2} = D0)) => //.
proc.
call (_ : !valid_witness S.ls S.ts D0,
  ={S.ls,S.ts,S.zv,S.w,S.a,S.h,S.u_g,S.v_g,S.diff,S.vv} /\
  S.x2{1} = S.x2{2} + D0 *^ S.vv{2},
  !valid_witness S.ls{1} S.ts{1} D0 /\ admissible S.ls{1} S.ts{1} /\ admissible S.ls{2} S.ts{2}); 
  3,6: (move=> &m2 hb; proc; sp 1; if; [if |]; auto => />; rewrite /valid_witness; smt(in_cons dt_ll));
  3,5: (move=> &m1; proc; sp 1; if; [if |]; auto => />; rewrite /valid_witness; smt(in_cons dt_ll));
  last first.
+ have hf : is_full dvec by apply/dvector_fu/dt_fu.
  have hu : is_funiform dvec by apply/dvector_funi; [apply dt_fu | apply/funi_uni/dt_funi].
  have he : valid_witness [] [] D0 by rewrite /valid_witness /=.
  swap{1} 12 1; swap{2} 12 1.
  wp; rnd (fun x => x + -(D0 *^ S.vv{2})) (fun x => x + D0 *^ S.vv{2}).
  auto => />; smt(Vector.ZModule.addrK Vector.ZModule.subrK).
+ apply A_ll.
+ proc; sp 1 1; if => //.
  - if{1}; if{2}; auto => &1 &2;
    move: (hl S.ls{2} S.ts{2} ell{2} S.x2{2} S.vv{2}); smt().
+ proc; sp 1 1; if => //.
  - if{1}; if{2}; auto => &1 &2;
    move: (hi S.ls{2} S.ts{2} i{2} S.x2{2} S.vv{2}); smt().
  qed.

  (* L08: Witness-partition summation via uniform dmatrix cancellation (zero selection bias!) *)
  lemma L08_witness_partition_cancel &m :
    Pr[Sim_Real(A).run(zerom) @ &m : res /\ S.diff <> ZModE.zero] =
    Pr[Sim_VecRand(A).run(zerom) @ &m : res /\ S.diff <> ZModE.zero].
  proof.
have hp : forall (D : matrix),
  Pr[Sim_Real(A).run(zerom) @ &m : res /\ S.diff <> ZModE.zero /\ canon_D S.ls S.ts = D] =
  Pr[Sim_VecRand(A).run(zerom) @ &m : res /\ S.diff <> ZModE.zero /\ canon_D S.ls S.ts = D].
+ move=> D.
  have hr :
    Pr[Sim_Real(A).run(zerom) @ &m : res /\ S.diff <> ZModE.zero /\ canon_D S.ls S.ts = D] =
    Pr[Sim_Real(A).run(D) @ &m : res /\ S.diff <> ZModE.zero /\ canon_D S.ls S.ts = D].
  - byequiv (_ : ={glob A} ==> ={res, S.diff, S.ls, S.ts}) => //.
    proc.
    call (_ : ={S.w, S.a, S.diff, S.h, S.u_g, S.v_g, S.zv, S.x2, S.vv, S.ls, S.ts}).
    + by proc; sp 1 1; if => //; try (if{1}; if{2}); auto => /> /#.
    + by proc; sp 1 1; if => //; try (if{1}; if{2}); auto => /> /#.
    + by auto => /> /#.
  rewrite hr L07_fixed_witness_coupling.
  byequiv (_ : ={glob A} ==> ={res, S.diff, S.ls, S.ts}) => //.
    proc.
    call (_ : ={S.w, S.a, S.diff, S.h, S.u_g, S.v_g, S.zv, S.x2, S.vv, S.ls, S.ts}).
    + by proc; sp 1 1; if => //; try (if{1}; if{2}); auto => /> /#.
    + by proc; sp 1 1; if => //; try (if{1}; if{2}); auto => /> /#.
    + by auto => /> /#.
have hs : forall (ds : matrix list), uniq ds =>
  Pr[Sim_Real(A).run(zerom) @ &m : List.has (fun D => res /\ S.diff <> ZModE.zero /\ canon_D S.ls S.ts = D) ds] =
  Pr[Sim_VecRand(A).run(zerom) @ &m : List.has (fun D => res /\ S.diff <> ZModE.zero /\ canon_D S.ls S.ts = D) ds].
+ move=> ds; elim: ds => /= [|D ds ih [hn hu]].
  - by rewrite Pr[mu_false] Pr[mu_false].
  rewrite Pr[mu_disjoint].
  - by move=> &hr; rewrite List.hasP; smt().
  rewrite Pr[mu_disjoint].
  - by move=> &hr; rewrite List.hasP; smt().
  by rewrite hp (ih hu).
pose ds := Finite.to_seq (support dmat).
have hall : forall D, D \in ds.
+ move=> D; rewrite /ds Finite.mem_to_seq.
  - by apply/uniform_finite/dmatrix_uni/funi_uni/dt_funi.
  - by apply/dmatrix_fu/dt_fu.
have -> : Pr[Sim_Real(A).run(zerom) @ &m : res /\ S.diff <> ZModE.zero] =
  Pr[Sim_Real(A).run(zerom) @ &m : List.has (fun D => res /\ S.diff <> ZModE.zero /\ canon_D S.ls S.ts = D) ds].
+ by rewrite Pr[mu_eq] // => &hr; rewrite List.hasP; smt().
have -> : Pr[Sim_VecRand(A).run(zerom) @ &m : res /\ S.diff <> ZModE.zero] =
  Pr[Sim_VecRand(A).run(zerom) @ &m : List.has (fun D => res /\ S.diff <> ZModE.zero /\ canon_D S.ls S.ts = D) ds].
+ by rewrite Pr[mu_eq] // => &hr; rewrite List.hasP; smt().
by apply/hs/Finite.uniq_to_seq.
  qed.

  (* L09a0: Pure sampling equivalence between dvec (dvector dt) and eager RO.sample(0..N-1) *)
  lemma L09a0_dvec_eq_ro_init :
    equiv [ SampleVec.init ~ SampleRO.init :
      true ==> ={res} /\ (forall i, 0 <= i < N => i \in RO_R.RO.m{2} /\ oget RO_R.RO.m{2}.[i] = res{1}.[i]) ].
  proof.
conseq (: true ==> ={res}) _ (: true ==> forall i, 0 <= i < N =>
  i \in RO_R.RO.m /\ oget RO_R.RO.m.[i] = res.[i]) => //=.
+ proc; inline *.
  while (0 <= k <= N /\ forall i, 0 <= i < k => i \in RO_R.RO.m).
  + auto => />; smt(mem_set).
  auto => />; smt(ge0_N offunvE).
+ bypr (res{1}) (res{2}) => //= &1 &2 v.
  have -> : Pr[SampleVec.init() @ &1 : res = v] = mu1 dvec v.
  + by byphoare (: true ==> res = v) => //; proc; rnd; skip.
  rewrite dvector1E eq_sym.
  have [n hn] : exists n, n = N by exists N.
  rewrite (_ : 0 = N - n) 1:/#.
  byphoare (: true ==> res = v) => //.
  proc; inline *; sp.
  pose P j (m : (int, exp) fmap) :=
    (forall i, 0 <= i < j => oget m.[i] = v.[i]) /\
    (forall i, j <= i => i \notin m).
  conseq (: k = N - n /\ P k RO_R.RO.m ==> _).
  + move=> />; smt(mem_empty).
  have h : 0 <= n by smt(ge0_N).
  have h' : n <= N by smt().
  clear hn.
  elim n h h' => [hN | n hn ih hN].
  + rcondf 1; first by auto => /#.
    conseq (: _: =1%r) => //=.
    + by move=> *; rewrite StdBigop.Bigreal.BRM.big_geq 1:/#.
    skip => />; move=> *; apply/eq_vectorP => i hi.
    rewrite offunvE //=; smt().
  rcondt 1; first by auto => /#.
  rcondt 4; first by auto => />; smt().
  pose j := N - (n + 1).
  seq 5 : (oget RO_R.RO.m.[j] = v.[j])
    (mu1 dt v.[j]) (StdBigop.Bigreal.BRM.bigi predT (fun i => mu1 dt v.[i]) (N - n) N)
    _ 0%r
    (k = N - n /\ (forall i, 0 <= i < j => oget RO_R.RO.m.[i] = v.[i]) /\
     (forall i, k <= i => i \notin RO_R.RO.m)) => //.
  + auto => />; smt(get_setE mem_set).
  + wp; rnd (pred1 v.[j]); wp; skip => />; smt(get_set_sameE pred1E).
  + have hnN : n <= N by smt().
    conseq (ih hnN) => />; smt().
  + have hj : 0 <= j < N by smt().
    have hv : forall (m : (int, exp) fmap), offunv (fun i => oget m.[i]) = v => oget m.[j] = v.[j].
    + by move=> m <-; rewrite offunvE.
    hoare.
    while (j < k /\ oget RO_R.RO.m.[j] <> v.[j]).
    + auto => />; smt(get_setE).
    skip => />; smt().
  move=> &hr _.
  rewrite eq_sym StdBigop.Bigreal.BRM.big_ltn 1:/#.
  by rewrite (_ : N - (n + 1) + 1 = N - n) 1:/#.
  qed.

  (* L09a: Pre-sampled vector mask (Sim_VecRand) equals eager RO sampling over 0..N-1 *)
  lemma L09a_vec_to_eager_ro &m :
    Pr[Sim_VecRand(A).run(zerom) @ &m : res /\ S.diff <> ZModE.zero] =
    Pr[RO_R.MainD(RO_Dist(A), RO_R.RO).distinguish() @ &m : res.`1 /\ res.`2].
  proof.
have Hshift : forall (z : vector),
  equiv [SampleVec.init ~ SampleRO.init : true ==>
    forall i, 0 <= i < N => i \in RO_R.RO.m{2} /\
    oget RO_R.RO.m{2}.[i] = z.[i] + res{1}.[i]].
+ move=> z.
  transitivity SampleVec.init
    (true ==> res{2} = z + res{1})
    (true ==> ={res} /\ (forall i, 0 <= i < N => i \in RO_R.RO.m{2} /\ oget RO_R.RO.m{2}.[i] = res{1}.[i])).
  + by move=> />.
  + by move=> />; smt(offunD).
  + proc.
    rnd (fun v => z + v) (fun v => -z + v).
    auto=> />; smt(Vector.ZModule.addKr Vector.ZModule.addNKr dvector_funi dvector_fu dt_fu dt_funi).
  + exact L09a0_dvec_eq_ro_init.
byequiv (_ : ={glob A} ==> (res{1} /\ S.diff{1} <> ZModE.zero) = (res{2}.`1 /\ res{2}.`2)) => //; last by smt().
proc.
inline RO_Dist(A, RO_R.RO).distinguish.
wp.
swap{2} 1 15.
swap{1} 13 4.
call (_: ={S.w, S.a, S.diff, S.h, S.u_g, S.v_g, S.zv, S.x2, S.ls, S.ts} /\
  (forall i, 0 <= i < N => i \in RO_R.RO.m{2} /\
   oget RO_R.RO.m{2}.[i] = S.x2{1}.[i] + S.vv{1}.[i])).
+ proc.
  sp 1 1.
  if; first by smt().
  + inline *.
    try (rcondf{2} ^if; first by auto=> />; smt(dt_ll)).
    if{1}; wp; try (rnd{2}; wp; rnd); auto=> />; smt(dt_ll).
  + by auto=> />; smt().
+ proc.
  sp 1 1.
  if; first by smt().
  + inline *.
    try (rcondf{2} ^if; first by auto=> />; smt(dt_ll)).
    if{1}; wp; try (rnd{2}; wp; rnd); auto=> />; smt(dt_ll).
  + by auto=> />; smt().
outline {1} 17 by { S.vv <@ SampleVec.init(); }.
outline {2} [16 .. 18] by { SampleRO.init(); }.
seq 16 15 : ( ={glob A, S.w, S.a, S.diff, S.h, S.u_g, S.v_g, S.zv, S.x2, S.ls, S.ts} ).
+ by auto.
exists* S.x2{1}; elim*=> z.
call (Hshift z).
by auto=> />; smt().
  qed.

  (* L09b: Eager RO equals lazy RO (via PROM.FullEager.RO_LRO) equals on-the-fly fresh keys *)
  lemma L09b_eager_ro_to_fresh &m :
    Pr[RO_R.MainD(RO_Dist(A), RO_R.RO).distinguish() @ &m : res.`1 /\ res.`2] =
    Pr[Sim_FreshRand(A).run() @ &m : res /\ S.diff <> ZModE.zero].
  proof.
have -> : Pr[RO_R.MainD(RO_Dist(A), RO_R.RO).distinguish() @ &m : res.`1 /\ res.`2] =
    Pr[RO_R.MainD(RO_Dist(A), RO_R.LRO).distinguish() @ &m : res.`1 /\ res.`2].
  by byequiv (RO_R.FullEager.RO_LRO (RO_Dist(A)) _) => //=; apply dt_ll.
byequiv (: ={glob A} ==> (res{1}.`1 /\ res{1}.`2) <=> (res{2} /\ S.diff{2} <> ZModE.zero)) => //.
proc; inline *; wp.
call (_: S.diff = ZModE.zero,
         ={S.w, S.a, S.diff, S.h, S.u_g, S.v_g, S.zv, S.x2, S.ls, S.ts} /\
         (forall j, j \in RO_R.RO.m{1} => j \in S.ts{1}),
         ={S.diff});
1: exact A_ll;
1: (by proc; sp 1 1; if => //; auto => /> /#);
1: (by move=> ??; proc; sp 1; if; auto => /> /#);
1: (by move=> ?; proc; sp 1; if; auto => /> /#);
2: (by move=> ??; proc; sp 1; if; inline *; auto => />; smt(dt_ll));
2: (by move=> ?; proc; sp 1; if; auto => />; smt(dt_ll));
2: (by while{1} true (N - k{1}); auto => />; smt(mem_empty)).
proc; sp 1 1; if => //.
inline *; rcondt{1} ^if; first by auto => /> /#.
wp.
rnd (fun t => t * S.diff{1} + loge ((g ^ S.zv.[i]) ^ (S.a + s)){1} + loge k_pq{1})
    (fun t => (t - loge k_pq{1} - loge ((g ^ S.zv.[i]) ^ (S.a + s)){1}) * ZModE.inv S.diff{1}).
auto => />; progress.
+ by rewrite -ZModpRing.mulrA mulVf 1:/# ZModpRing.mulr1 !ZModpRing.subrK.
+ by rewrite !ZModpRing.addrK -ZModpRing.mulrA mulfV 1:/# ZModpRing.mulr1.
+ by rewrite get_set_sameE /= DH.GP.log_bij !DH.GP.logDr !DH.GP.loggK
     (ZModpRing.mulrC S.diff{2}) (ZModpRing.addrC (r0L * S.diff{2})).
+ by smt(mem_set).
  qed.

  (* L10a: DDH1_Flag on (b = false /\ diff <> 0) equals (1/2) * Sim_Real(!res /\ diff <> 0) *)
  lemma L10a_ddh1_b0 &m :
    Pr[DDH1_Flag(A).main() @ &m : res /\ S.diff <> ZModE.zero /\ !S.b] =
    (1%r / 2%r) * Pr[Sim_Real(A).run(zerom) @ &m : !res /\ S.diff <> ZModE.zero].
  proof.
have coin : Pr[Sim_Real_Coin(A).main() @ &m : res] =
    (1%r / 2%r) * Pr[Sim_Real(A).run(zerom) @ &m : !res /\ S.diff <> ZModE.zero].
+ byphoare (: (glob A) = (glob A){m} /\ (glob S) = (glob S){m} ==> _) => //.
  pose p := Pr[Sim_Real(A).run(zerom) @ &m : !res /\ S.diff <> ZModE.zero].
  proc.
  seq 1 : (!b' /\ S.diff <> ZModE.zero) p (1%r / 2%r) _ 0%r => //.
  + call (: dm = zerom /\ (glob A) = (glob A){m} /\ (glob S) = (glob S){m}
            ==> !res /\ S.diff <> ZModE.zero) => //.
    bypr => &m0; rewrite /p Pr[mu_ge0] /= => -[-> h].
    byequiv (: ={dm, glob A, glob S} ==> ={res, S.diff}) => //.
    by sim.
  + by rnd (pred1 false); skip => />; rewrite dbool1E /pred1 /#.
  by hoare; auto => /> /#.
rewrite -coin.
byequiv => //.
proc; inline Sim_Real(A).run.
swap{2} 21 -2.
swap{1} 12 -1.
swap{2} 13 -1.
have vll : is_lossless dvec by exact/dvector_ll/dt_ll.
have vfu : is_full dvec by exact/dvector_fu/dt_fu.
have vuni : is_funiform dvec by apply dvector_funi; [exact dt_fu | exact/funi_uni/dt_funi].
have cancel : forall (w : exp) (X Y : vector), X + w ** Y + (-w) ** Y = X.
+ by move=> w X Y; apply/eq_vectorP => i hi; rewrite !offunD !scalevE mulNr addrK.
seq 16 19 : (={glob A, S.w, S.a, S.diff, S.h, S.u_g, S.v_g, S.x2, S.zv, S.ls, S.ts} /\
  S.b{1} = b{2} /\ S.x1{1} = (S.zv + (-S.w) ** S.x2){1} /\
  S.h{1} = (g ^ S.w){1} /\ S.u_g{1} = (g ^ S.a){1} /\
  S.v_g{1} = (g ^ (S.diff + S.w * S.a)){1}).
+ rnd; wp; rnd{2}.
  rnd (fun x => x + ew{1} ** S.x2{1}) (fun z => z + (-ew{1}) ** S.x2{1}).
  rnd; wp; do 3! rnd; wp; skip => />.
  have rev : forall (w : exp) (X Y : vector), X + (-w) ** Y + w ** Y = X.
  + by move=> w X Y; have := cancel (-w) X Y; rewrite opprK.
  smt(subrK).
wp.
case (S.b{1}).
+ have ll1 : islossless A(DDH_Orcl).guess by apply (A_ll DDH_Orcl); proc; islossless.
  have ll2 : islossless A(Sim_Real_Orcl).guess by apply (A_ll Sim_Real_Orcl); proc; islossless.
  by call{1} ll1; call{2} ll2; skip => /> /#.
  have dot : forall (w : exp) (Z X ell : vector),
    dotp ell (Z + (-w) ** X) = dotp ell Z - w * dotp ell X.
  + move=> w Z X ell.
    by have := L03_secret_transform_identities w w w w Z X ell 0; smt(gt0_N).
  have key : forall (w a s d : exp) (Z X : vector) (i : int), 0 <= i < N =>
    (g ^ a * g ^ s) ^ (Z + (-w) ** X).[i] * (g ^ (d + w * a) * (g ^ w) ^ s) ^ X.[i] =
    (g ^ Z.[i]) ^ (a + s) * g ^ (d * X.[i]).
  + move=> w a s d Z X i hi.
    by have := L03_secret_transform_identities w a s d Z X Z i hi; smt().
call (_: ={S.w, S.a, S.diff, S.h, S.u_g, S.v_g, S.x2, S.zv, S.ls, S.ts} /\
  !S.b{1} /\ S.x1{1} = (S.zv + (-S.w) ** S.x2){1} /\
  S.h{1} = (g ^ S.w){1} /\ S.u_g{1} = (g ^ S.a){1} /\
  S.v_g{1} = (g ^ (S.diff + S.w * S.a)){1}).
+ proc; sp 1 1; if; [smt() | | by auto => /> /#].
  try (wp; rnd{1}; rnd).
  by if{2}; auto => />; smt(dt_ll).
+ proc; sp 1 1; if; [smt() | | by auto => /> /#].
  try (wp; rnd{1}; rnd).
  if{2}; auto => &1 &2 H;
    (have K : forall (s : exp),
      (g ^ S.a{1} * g ^ s) ^ (S.zv{1} + (-S.w{1}) ** S.x2{1}).[i{1}] *
      (g ^ (S.diff{1} + S.w{1} * S.a{1}) * (g ^ S.w{1}) ^ s) ^ S.x2{1}.[i{1}] =
      (g ^ S.zv{1}.[i{1}]) ^ (S.a{1} + s) * g ^ (S.diff{1} * S.x2{1}.[i{1}])
      by move=> s; apply key; smt());
    clear key dot cancel vll vfu vuni;
    smt(dt_ll).
by skip => /> /#.
  qed.

  (* L10b: DDH1_Flag on (b = true /\ diff <> 0) equals (1/2) * Sim_FreshRand(res /\ diff <> 0) *)
  lemma L10b_ddh1_b1 &m :
    Pr[DDH1_Flag(A).main() @ &m : res /\ S.diff <> ZModE.zero /\ S.b] =
    (1%r / 2%r) * Pr[Sim_FreshRand(A).run() @ &m : res /\ S.diff <> ZModE.zero].
  proof.
have hd : forall (w : exp) (z x l : vector),
  dotp l (z + (-w) ** x) = dotp l z - w * dotp l x.
+ move=> w z x l.
  have hi : 0 <= 0 < N by smt(gt0_N).
  by have [ _ [h _]] := L03_secret_transform_identities w w w w z x l 0 hi.
have hn : forall (w : exp) (x : vector), (-w) ** x = -(w ** x).
+ by move=> w x; apply/eq_vectorP => i hi; rewrite offunN !scalevE mulNr.
have hu : is_funiform dvec by apply dvector_funi; [exact dt_fu | apply funi_uni; exact dt_funi].
have hc : Pr[Sim_FreshRand_Coin(A).main() @ &m : res] =
  (1%r / 2%r) * Pr[Sim_FreshRand(A).run() @ &m : res /\ S.diff <> ZModE.zero].
+ byphoare (_: (glob A) = (glob A){m} ==> res) => //.
proc.
seq 1 : (b' /\ S.diff <> ZModE.zero)
  Pr[Sim_FreshRand(A).run() @ &m : res /\ S.diff <> ZModE.zero] (1%r / 2%r)
  _ 0%r (true) => //.
  + call (_: (glob A) = (glob A){m} ==> res /\ S.diff <> ZModE.zero); last by auto.
    by bypr => &m0; rewrite Pr[mu_ge0] /= => h; byequiv (_: ={glob A} ==> ={res, S.diff}) => //; proc; sim.
  + by rnd (pred1 true); skip => />; rewrite dbool1E; smt().
  + by hoare; auto; smt().

rewrite -hc.
byequiv (_: ={glob A} ==> (res{1} /\ S.diff{1} <> ZModE.zero /\ S.b{1}) = res{2}) => //.
  proc.
  swap{2} 2 -1.
  inline Sim_FreshRand(A).run.
  swap{1} 16 -15.
  seq 1 1 : (={glob A} /\ S.b{1} = b{2}); first by auto.
  case: (S.b{1}); first last.
  have h1 : islossless A(DDH_Orcl).guess by apply (A_ll DDH_Orcl); islossless.
  have h2 : islossless A(Sim_FreshRand_Orcl).guess by apply (A_ll Sim_FreshRand_Orcl); islossless.
  wp; call{1} h1; call{2} h2; auto => />; smt(dt_ll dvector_ll).
  + wp.
    call (_: S.b{1} /\ ={S.ls, S.ts, S.h, S.u_g, S.v_g, S.x2, S.diff, S.w, S.zv} /\
              S.x1{1} = S.zv{2} + (-S.w{2}) ** S.x2{2}).
    + by proc; auto; smt().
    + proc; sp; if; first by smt().
      + by wp; rnd; rnd; wp; skip => />; smt().
      by auto => />.
    swap{1} 12 -1; swap{2} 12 -1.
    wp; rnd (fun x => x + S.w{1} ** S.x2{1}) (fun z => z + (-S.w{1}) ** S.x2{1}).
    auto => />; progress; rewrite ?hn ?Vector.ZModule.addrK ?Vector.ZModule.subrK //; try apply hu.
    have hf : is_full dvec by apply dvector_fu; exact dt_fu.
    by apply hf.
  qed.

  (* L10c: Probability of nonzero discrepancy (diff <> 0) in Sim_Real is (order - 1) / order *)
  lemma L10c_sim_real_nonzero &m :
    Pr[Sim_Real(A).run(zerom) @ &m : S.diff <> ZModE.zero] =
    (order%r - 1%r) / order%r.
  proof.
have avll : islossless A(Sim_Real_Orcl).guess.
+ by apply (A_ll Sim_Real_Orcl); proc; islossless.
have vll : is_lossless dvec by apply dvector_ll; exact dt_ll.
byphoare (_ : true ==> _) => //.
proc.
seq 3 : (eb - ew * ea <> ZModE.zero) ((order%r - 1%r) / order%r) 1%r _ 0%r => //;
  [ | conseq (_: true ==> true: =1%r) (_: eb - ew * ea <> ZModE.zero ==> S.diff <> ZModE.zero) => //=;
      [by call (: true); auto | by call avll; auto => />; smt()]
    | by hoare; call (: true); auto ].
rnd (predC (pred1 (ew * ea))); auto => />.
split; first exact dt_ll.
move=> _ v _ _ v0 _ _; split.
+ rewrite mu_not dt_ll dt1E; field; smt(order_gt0).
by move=> _ v1 _; rewrite subr_eq0 /predC /pred1.
  qed.

  (* L10: Nonzero-discrepancy DDH1 branch wins with probability exactly ((order-1)/order) * (1/2) *)
  lemma L10_ddh1_nonzero_half &m :
    Pr[DDH1_Flag(A).main() @ &m : res /\ S.diff <> ZModE.zero] =
    ((order%r - 1%r) / order%r) * (1%r / 2%r).
  proof.
have hs : Pr[Sim_Real(A).run(zerom) @ &m : S.diff <> ZModE.zero] =
  Pr[Sim_Real(A).run(zerom) @ &m : res /\ S.diff <> ZModE.zero] +
  Pr[Sim_Real(A).run(zerom) @ &m : !res /\ S.diff <> ZModE.zero].
+ rewrite Pr[mu_split res]; congr; by rewrite Pr[mu_eq] /#.
have hb : Pr[DDH1_Flag(A).main() @ &m : res /\ S.diff <> ZModE.zero] =
  Pr[DDH1_Flag(A).main() @ &m : res /\ S.diff <> ZModE.zero /\ S.b] +
  Pr[DDH1_Flag(A).main() @ &m : res /\ S.diff <> ZModE.zero /\ !S.b].
+ rewrite Pr[mu_split S.b]; congr; by rewrite Pr[mu_eq] /#.
rewrite hb L10b_ddh1_b1 L10a_ddh1_b0.
rewrite -L09b_eager_ro_to_fresh -L09a_vec_to_eager_ro -L08_witness_partition_cancel.
rewrite -(L10c_sim_real_nonzero &m) hs.
ring.
  qed.

  (* L11 (MAIN THEOREM 1 — Classical Branch):
     Exact tight multi-user adaptive cross-user linear-exposure security under DDH,
     even with adversarially chosen PQ keys, with ZERO N-loss and ZERO disclosure-count loss! *)
  lemma L11_main_classical_tight &m :
    `| Pr[Hyb_CL_Real(A).main() @ &m : res] - 1%r / 2%r | =
    (order%r / (order%r - 1%r)) *
    `| Pr[DDH0(B_ddh(A)).main() @ &m : res] - Pr[DDH1(B_ddh(A)).main() @ &m : res] |.
  proof.
have gt1 : 1 < order by move: DH.prime_p; rewrite /IntDiv.prime; case.
have [hddh hz] := L06_ddh1_zero_branch &m.
have hf : Pr[DDH1_Flag(A).main() @ &m : res] =
  (1%r / order%r) * Pr[Hyb_CL_Real(A).main() @ &m : res] +
  ((order%r - 1%r) / order%r) * (1%r / 2%r).
+ by rewrite Pr[mu_split S.diff = ZModE.zero] hz L10_ddh1_nonzero_half.
rewrite -L05_ddh0_exact hddh hf -RealOrder.normrZ.
+ by apply RealOrder.divr_ge0; smt().
congr.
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
have hmul : forall (u : group) (z : exp), u * g ^ (z - loge u) = g ^ z.
+ by move=> u z; rewrite -{1}(@DH.GP.expgK u) -DH.GP.expD addrC subrK.
have -> : Pr[Hyb_PQ_Real(PQ, APQ).main() @ &m : res] =
          Pr[MU_PQ_IND(PQ, B_pq(APQ)).main() @ &m : res]; last done.
byequiv (: ={glob PQ, glob APQ} ==> ={res}) => //.
proc.
inline B_pq(APQ, PQ_Base_Orcl(PQ)).guess.
swap{1} [1..3] 7.
wp.
call (: ={glob PQ, PQS.pks, PQS.sks, PQS.cor, PQS.ch, PQS.b} /\
        PQS.w{1} = B_pq_Orcl.w{2} /\ PQS.x1{1} = B_pq_Orcl.x1{2} /\
        PQS.x2{1} = B_pq_Orcl.x2{2}); last first.
+ rnd; rnd; rnd; wp; rnd.
  while (={i, glob PQ, glob APQ, PQS.pks, PQS.sks, PQS.cor, PQS.ch}).
  - by wp; call (: true); auto => />.
  by auto => />.
+ by proc; inline *; sim.
+ proc; inline *; sp.
  if; [by smt() | | by rcondf{2} 3; [move=> &hr |]; auto => />; smt()].
  - rcondt{2} 7; first by move=> &hr; wp; rnd; call (_: true); auto.
    swap{1} 6 -4.
    swap{2} 8 -5.
    wp.
    rnd (fun (z : exp) => z - loge k_cl{1})
        (fun (z : exp) => z + loge k_cl{1}).
    wp; rnd; call (: true); auto => />; progress; smt(dt1E dt_fu addrK subrK).
  qed.

end section PostQuantumBranch.
