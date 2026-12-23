(* A public script of slots. Only the local state can depend on the task.
   The visible transcript records outgoing questions and incoming replies.
   The clock, account and independent traffic are outside this interface. *)
require import AllCore List Distr DBool Bool.

type task, localstate, query, answer.
type transcript = (query * answer) list.
op start : task -> localstate.
op request : int -> transcript -> query.
op respond : query -> transcript -> bool -> answer.
op usecard : localstate -> answer -> bool.
op advance : localstate -> answer -> bool -> localstate.

module Consult = {
  proc view(target : task, slots : int) : transcript = {
    var st : localstate;
    var hist : transcript;
    var q : query;
    var a : answer;
    var coin, chosen : bool;
    hist <- [];
    st <- start target;
    while (0 < slots) {
      q <- request slots hist;
      coin <$ {0,1};
      a <- respond q hist coin;
      chosen <- usecard st a;
      st <- advance st a chosen;
      hist <- (q,a) :: hist;
      slots <- slots - 1;
    }
    return hist;
  }
}.

equiv equal_views : Consult.view ~ Consult.view : ={slots} ==> ={res}.
proof.
proc.
while (={slots,hist}).
+ wp; rnd; wp; skip => />.
by auto.
qed.

lemma no_goal_signal (u v : task) (n : int) (e : transcript -> bool) &m1 &m2 :
  Pr[Consult.view(u,n) @ &m1 : e res] =
  Pr[Consult.view(v,n) @ &m2 : e res].
proof. by byequiv equal_views. qed.

lemma total :
  phoare[Consult.view : 0 <= slots ==> true] = 1%r.
proof.
proc; while (0 <= slots) slots; auto; smt(dbool_ll).
qed.

(* If the caller uses a secret predicate to decide whether to send the
   very same public message, the presence of traffic can reveal a bit. *)
module Conditional = {
  proc sends(flag : bool) : bool = {
    var emitted : bool;
    emitted <- false;
    if (flag) { emitted <- true; }
    return emitted;
  }
}.

lemma event_distinguishes &m :
  Pr[Conditional.sends(true) @ &m : res] = 1%r /\
  Pr[Conditional.sends(false) @ &m : res] = 0%r.
proof.
split.
+ byphoare (_ : flag ==> res) => //; proc; auto; smt().
byphoare (_ : !flag ==> res) => //; hoare; proc; auto; smt().
qed.
