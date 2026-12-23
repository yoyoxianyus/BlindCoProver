require import AllCore Distr Bool DBool DInterval List.
require BitWord Bigop.
clone import BitWord as BS.
clone import Bigop as BBS with
   type t <- BS.word,
   op Support.idm <- BS.zerow,
   op Support.( + ) <- BS.(+^)
   proof * by smt(xorwA xorwC xorw0).
op N:int.
op a : int -> word.
module PIR = {
  proc query (s:int list) = {
    return (big predT a s);
  }
  var s, s' : int list
  proc main (i:int) = {
    var r, r' : word;
    var j <- 0;
    var b;
    (s, s') <- ([], []);
    while (j < N) {
      b <$ {0,1};
      if (j = i) {
        if (b) s <- j :: s; else s' <- j :: s';
      } else {
        if (b) { s <- j :: s; s' <- j :: s'; }
      }
      j <- j + 1;
    }
    r <@ query(s);
    r' <@ query(s');
    return r +^ r';
  }
}.
equiv PIR_secure1: PIR.main ~ PIR.main : true ==> ={PIR.s}.
proof.
proc; inline PIR.query; wp; while (j{1} = j{2} /\ PIR.s{1} = PIR.s{2}); try (wp; rnd; try skip; smt); try (wp; skip); smt.
qed.
hint exact : dbool_funi.
hint exact : dbool_fu.
equiv PIR_secure2: PIR.main ~ PIR.main : true ==> ={PIR.s'}.
proof.
proc; inline PIR.query; wp.
while (={j, PIR.s'}); last first.
  wp; skip; smt.
wp.
rnd (fun b => if ((j{1} = i{1}) = (j{2} = i{2})) then b else !b); skip; smt.
qed.

type secret.
op pick : secret -> int list list -> int.
op right : int list list -> bool.
op stop : int list list -> bool.

module Session = {
  proc view(s : secret, k : int) : int list list = {
    var h : int list list;
    var i : int;
    var ans : word;
    h <- [];
    while (0 < k /\ !stop h) {
      i <- pick s h;
      if (right h) {
        ans <@ PIR.main(i);
        h <- PIR.s' :: h;
      } else {
        ans <@ PIR.main(i);
        h <- PIR.s :: h;
      }
      k <- k - 1;
    }
    return h;
  }
}.

equiv session_privacy : Session.view ~ Session.view : ={k} ==> ={res}.
proof.
proc.
while (={h} /\ ={k}).
  sp; wp; if; first by auto.
    wp; call PIR_secure2; wp; skip; smt.
    wp; call PIR_secure1; wp; skip; smt.
  wp; skip; smt.
qed.

lemma adaptive_view_identical (s1 s2 : secret) (k : int)
  (event : int list list -> bool) &m1 &m2 :
  Pr[Session.view(s1,k) @ &m1 : event res] =
  Pr[Session.view(s2,k) @ &m2 : event res].
proof. by byequiv session_privacy. qed.

lemma pir_ll : islossless PIR.main.
proof.
proc; inline *; wp; while (0 <= j) (N - j); auto; smt(dbool_ll).
qed.

lemma session_ll :
  phoare[Session.view : 0 <= k ==> true] = 1%r.
proof.
proc; while (0 <= k) k.
+ move=> z; wp; sp; if; wp; call pir_ll; auto; smt().
by auto; smt().
qed.

lemma PIR_correct &m i0 : 0 <= i0 < N => Pr [PIR.main(i0) @ &m : res = a i0] = 1%r.
proof.
move=> hi.
have hc : forall (x y : word), (x +^ y) +^ y = x by smt(@BS).
have hk : forall (x y : word), x +^ (x +^ y) = y by smt(xorwC).
have he : forall (x y z : word), x +^ (y +^ z) = y +^ (x +^ z)
  by smt(xorwA xorwC).
have hb : forall (k : int) (l : int list),
  big predT a (k :: l) = a k +^ big predT a l.
+ by move=> k l; rewrite big_cons /=.
byphoare (_ : arg = i0 ==> res = a i0) => //.
proc.
inline *.
wp.
while (i = i0 /\
       (if j <= i0 then PIR.s = PIR.s'
        else big predT a PIR.s = a i0 +^ big predT a PIR.s'))
      (N - j).
+ move=> z.
  by wp; rnd; skip; progress; smt(dbool_ll).
by wp; skip; progress; smt().
qed.
