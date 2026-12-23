(* Tight Multi-Challenge (Adaptive q-Query) IND-CPA Security of ElGamal under DDH
   via Two-Exponent DDH Random Self-Reducibility (Bellare-Boldyreva-Micali, EUROCRYPT 2000).

   Unlike the generic hybrid reduction (which loses a factor q in the number of encryption
   queries), this theorem proves a query-independent tight bound:
     | Pr[MQ_CPA(A).main() @ &m : res] - 1/2 |
       <= | Pr[DDH0(DDH_RSR(A)).main() @ &m : res] - Pr[DDH1(DDH_RSR(A)).main() @ &m : res] |
          + 1 / order
   for ANY lossless adaptive multi-query adversary A. *)

require import AllCore Int Real Distr DBool.
require (*--*) DiffieHellman.

pragma +implicits.

clone DiffieHellman as DH.
import DH.DDH DH.G DH.GP DH.FD DH.GP.ZModE.
import DH.GP.ZModE.ZModpField.

(* Left-or-Right encryption oracle interface *)
module type LR_Orcl = {
  proc enc(m0 m1 : group) : group * group
}.

(* Adaptive multi-challenge CPA adversary *)
module type MQ_Adversary (O : LR_Orcl) = {
  proc guess(pk : group) : bool
}.

(* Real multi-challenge ElGamal LR-CPA oracle & game *)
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

(* Tight DDH reduction via two-exponent random self-reducibility *)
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

(* Ghost-flagged games for upto-bad analysis on the event z = x * y *)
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

(* Intermediate shifted ideal oracle: (g^u, g^(w + x*u)) decomposes the 2D bijection into two 1D bijections *)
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

(* Ideal oracle returning independent uniform ciphertexts (g^u, g^v) *)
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

section TightSecurity.
  declare module A <: MQ_Adversary { -LR_Oracle, -RSR_Oracle, -Ideal_Mid_Oracle, -Ideal_Oracle, -Flag }.
  declare axiom A_ll : forall (O <: LR_Orcl { -A }), islossless O.enc => islossless A(O).guess.

  (* Lemma 1: Pure field-algebraic invertibility of the affine RSR map when z <> x * y *)
  lemma L1_rsr_lin_bij (x y z k w r : exp) :
    z <> x * y =>
    (z - x * y) * ((w - k) / (z - x * y)) + k = w /\
    (((z - x * y) * r + k) - k) / (z - x * y) = r.
  proof.
move=> hneq.
have hz : z - x * y <> zero by smt.
by split; field; rewrite -(: z - x * y = (-y) * x + z) //; ring.
  qed.

  (* Lemma 2: Exact equivalence between multi-challenge ElGamal CPA and DDH0(DDH_RSR(A)) *)
  lemma L2_cpa_ddh0 &m :
    Pr[MQ_CPA(A).main() @ &m : res] = Pr[DDH0(DDH_RSR(A)).main() @ &m : res].
  proof.
byequiv => //.
proc.
inline DDH_RSR(A).guess.
wp.
call (_: LR_Oracle.b{1} = RSR_Oracle.b{2} /\
      LR_Oracle.pk{1} = RSR_Oracle.gx{2} /\
      RSR_Oracle.gz{2} = RSR_Oracle.gx{2} ^ loge RSR_Oracle.gy{2});
last by rnd; wp; rnd{2}; rnd; skip => />; smt(dt_ll loggK expM).
proc.
rnd (fun t => t - loge RSR_Oracle.gy{2} * r{2})
    (fun s => loge RSR_Oracle.gy{2} * r{2} + s).
rnd{2}.
skip => />.
move=> &2 r0 _.
split; first by move=> s _; ring.
move=> _ y _.
split; first by ring.
move=> E; split.
- by rewrite {1}E expD expM expgK.
- by rewrite -expM -expD -E.
  qed.

  (* Lemma 3a: DDH1(DDH_RSR(A)) matches ghost-flagged DDH1_Flag(A) on res *)
  lemma L3a_ddh1_flag &m :
    Pr[DDH1(DDH_RSR(A)).main() @ &m : res] = Pr[DDH1_Flag(A).main() @ &m : res].
  proof.
byequiv => //.
proc.
inline DDH_RSR(A).guess.
wp.
call (_ : ={glob RSR_Oracle}).
- by sim.
by auto => />; smt().
  qed.

  (* Lemma 3b: On !Flag.bad (z <> x * y), DDH1_Flag matches Ideal_Mid on every adaptive query *)
  lemma L3b_ddh1_mid_good &m :
    Pr[DDH1_Flag(A).main() @ &m : res /\ !Flag.bad] =
    Pr[Ideal_Mid(A).main() @ &m : res /\ !Flag.bad].
  proof.
byequiv (_: ={glob A} ==> ={Flag.bad} /\ (!Flag.bad{2} => ={res})) => //; last by smt().
proc.
call (_: Flag.bad,
  ={Flag.bad} /\
  Ideal_Mid_Oracle.x{2} = Flag.x{1} /\
  (RSR_Oracle.gx = g ^ Flag.x /\
   RSR_Oracle.gy = g ^ Flag.y /\
   RSR_Oracle.gz = g ^ Flag.z /\
   (Flag.bad <=> Flag.z = Flag.x * Flag.y)){1},
  ={Flag.bad});
1: (exact A_ll);
4: (by auto => /> /#);
2,3: by move=> &hr *; proc; auto => />; smt(dt_ll).
proc.
rnd (fun t => Flag.y{1} * r{1} + t)
    (fun t => t - Flag.y{1} * r{1}).
rnd (fun t => (Flag.z{1} - Flag.x{1} * Flag.y{1}) * t +
              loge (if RSR_Oracle.b{1} then m1{1} else m0{1}))
    (fun t => (t - loge (if RSR_Oracle.b{1} then m1{1} else m0{1})) /
              (Flag.z{1} - Flag.x{1} * Flag.y{1})).
skip; progress; try (by rewrite !dt1E);
3,4: (by ring);
3: (by rewrite -expM -expD);
3: (by rewrite log_bij !logDr -!expM !loggK; ring);
by field; rewrite addrC mulNr subr_eq0 // mulrC.
  qed.

  (* Lemma 3c: Ideal_Mid matches Ideal (shifting v = w + x*u per query) *)
  lemma L3c_mid_ideal_good &m :
    Pr[Ideal_Mid(A).main() @ &m : res /\ !Flag.bad] =
    Pr[Ideal(A).main() @ &m : res /\ !Flag.bad].
  proof.
byequiv (_ : ={glob Flag, glob Ideal_Mid_Oracle, glob Ideal_Oracle, glob Ideal_Mid, glob Ideal} ==> ={res} /\ Flag.bad{1} = Flag.bad{2}) => //. proc.
have L : islossless Ideal_Mid_Oracle.enc by proc; islossless.
have R : islossless Ideal_Oracle.enc by proc; islossless.
swap{1} 9 1.
swap{2} 5 1.
seq 9 5 : (={Flag.bad}).
- call{1} (A_ll Ideal_Mid_Oracle L).
  call{2} (A_ll Ideal_Oracle R).
  by auto => />.
- rnd (fun c => if b'{1} = b'{2} then c else !c).
  skip => />.
  smt(DBool.dbool1E DBool.supp_dbool).
  qed.

  (* Lemma 4: In the Ideal game, the challenge bit b is independent of A's view, so Pr[res] = 1/2 *)
  lemma L4_ideal_half &m :
    Pr[Ideal(A).main() @ &m : res] = 1%r / 2%r.
  proof.
byphoare (_: true ==> res) => //.
proc.
swap 5 1.
seq 5 : true 1%r (1%r / 2%r) 0%r _ => //.
+ have hll : islossless Ideal_Oracle.enc by proc; auto; smt(dt_ll).
  by call (A_ll Ideal_Oracle hll); auto; smt(dt_ll).
+ rnd (pred1 b'); skip => /> &hr; rewrite dbool1E /pred1 /=; smt().
  qed.

  (* Lemma 5: The bad event z = x * y occurs with probability 1/order in both flagged games *)
  lemma L5_bad_bound &m :
    Pr[DDH1_Flag(A).main() @ &m : Flag.bad] = 1%r / order%r /\
    Pr[Ideal(A).main() @ &m : Flag.bad] = 1%r / order%r.
  proof.
split.
byphoare (_: true ==> _) => //.
proc.
seq 3 : (z = x * y) (1%r / order%r) 1%r _ 0%r => //.
- rnd (pred1 (x * y)); auto => />.
  by rewrite dt_ll /= => *; rewrite dt1E /=.
- call (A_ll RSR_Oracle _); first by islossless.
  by auto => />; rewrite DBool.dbool_ll.
- hoare; call (_: true); try proc; auto => />.
byphoare (_: true ==> _) => //.
proc.
seq 3 : (z = x * y) (1%r / order%r) 1%r _ 0%r => //.
- rnd (pred1 (x * y)); auto => />.
  by rewrite dt_ll /= => *; rewrite dt1E /=.
- call (A_ll Ideal_Oracle _); first by islossless.
  by auto => />; rewrite DBool.dbool_ll.
- hoare; call (_: true); try proc; auto => />.
  qed.

  (* Lemma 6 (Main Theorem): Tight multi-challenge IND-CPA security of ElGamal under DDH *)
  lemma L6_tight_mq_elgamal &m :
    `| Pr[MQ_CPA(A).main() @ &m : res] - 1%r / 2%r |
    <= `| Pr[DDH0(DDH_RSR(A)).main() @ &m : res] - Pr[DDH1(DDH_RSR(A)).main() @ &m : res] |
       + 1%r / order%r.
  proof.
have e1 : Pr[MQ_CPA(A).main() @ &m : res] =
  Pr[DDH0(DDH_RSR(A)).main() @ &m : res] by smt.
have e2 : Pr[DDH1(DDH_RSR(A)).main() @ &m : res] =
  Pr[DDH1_Flag(A).main() @ &m : res] by smt.
have g1 : Pr[DDH1_Flag(A).main() @ &m : res /\ !Flag.bad] =
  Pr[Ideal_Mid(A).main() @ &m : res /\ !Flag.bad] by smt.
have g2 : Pr[Ideal_Mid(A).main() @ &m : res /\ !Flag.bad] =
  Pr[Ideal(A).main() @ &m : res /\ !Flag.bad] by smt.
have half : Pr[Ideal(A).main() @ &m : res] = 1%r / 2%r by smt.
have b1 : Pr[DDH1_Flag(A).main() @ &m : Flag.bad] = 1%r / order%r by smt.
have b2 : Pr[Ideal(A).main() @ &m : Flag.bad] = 1%r / order%r by smt.
rewrite e1 e2 -half.
apply (StdOrder.RealOrder.ler_trans
  (`|Pr[DDH0(DDH_RSR(A)).main() @ &m : res] - Pr[DDH1_Flag(A).main() @ &m : res]| +
   `|Pr[DDH1_Flag(A).main() @ &m : res] - Pr[Ideal(A).main() @ &m : res]|)).
+ by apply StdOrder.RealOrder.ler_dist_add.
rewrite StdOrder.RealOrder.ler_add2l.
have hsplit : Pr[Ideal(A).main() @ &m : res] =
  Pr[Ideal(A).main() @ &m : res /\ Flag.bad] +
  Pr[Ideal(A).main() @ &m : res /\ !Flag.bad] by rewrite Pr[mu_split Flag.bad].
rewrite hsplit Pr[mu_split Flag.bad].
apply Real.upto2_abs.
+ by rewrite Pr[mu_ge0].
+ by rewrite Pr[mu_ge0].
+ have hb : Pr[DDH1_Flag(A).main() @ &m : Flag.bad] =
    Pr[DDH1_Flag(A).main() @ &m : (res /\ Flag.bad) \/ (!res /\ Flag.bad)]
    by rewrite Pr[mu_eq] /#.
  rewrite -b1 hb Pr[mu_disjoint] 1:/#.
  by rewrite StdOrder.RealOrder.ler_addl Pr[mu_ge0].
+ have hb : Pr[Ideal(A).main() @ &m : Flag.bad] =
    Pr[Ideal(A).main() @ &m : (res /\ Flag.bad) \/ (!res /\ Flag.bad)]
    by rewrite Pr[mu_eq] /#.
  rewrite -b2 hb Pr[mu_disjoint] 1:/#.
  by rewrite StdOrder.RealOrder.ler_addl Pr[mu_ge0].
by rewrite g1 g2.
  qed.

end section TightSecurity.
