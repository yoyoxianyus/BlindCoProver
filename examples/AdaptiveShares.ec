require import AllCore List Distr.
require BitWord.
clone import BitWord as W.

type secret, state.
op initial : secret -> state.
op message : state -> word list -> word.
op evolve : state -> word -> state.
op right : word list -> bool.
op stop : word list -> bool.

module Shares = {
  proc view(s : secret, fuel : int) : word list = {
    var st : state;
    var hist : word list;
    var x, pad, seen : word;
    st <- initial s;
    hist <- [];
    while (0 < fuel /\ !stop hist) {
      x <- if right hist then message st hist else zerow;
      pad <$ DWord.dunifin;
      seen <- pad +^ x;
      st <- evolve st pad;
      hist <- seen :: hist;
      fuel <- fuel - 1;
    }
    return hist;
  }
}.

lemma cancel_right (a b : word) : (a +^ b) +^ b = a.
proof. by rewrite -xorwA xorwK xorw0. qed.

lemma undo_share (p a b : word) : p +^ a +^ b +^ a +^ b = p.
proof.
by rewrite -(xorwA (p +^ a) b a) (xorwC b a) !xorwA !cancel_right.
qed.

equiv mobile_privacy :
  Shares.view ~ Shares.view : ={fuel} ==> ={res}.
proof.
proc.
while (={fuel, hist}).
+ wp; rnd (fun w => w +^ x{1} +^ x{2}) (fun w => w +^ x{1} +^ x{2}).
  by wp; skip => />; smt(cancel_right undo_share DWord.dunifin_funi).
by auto.
qed.

lemma transcript_privacy (s1 s2 : secret) (k : int) (event : word list -> bool) &m1 &m2 :
  Pr[Shares.view(s1,k) @ &m1 : event res] =
  Pr[Shares.view(s2,k) @ &m2 : event res].
proof. by byequiv mobile_privacy. qed.

lemma terminates :
  phoare[Shares.view : 0 <= fuel ==> true] = 1%r.
proof.
proc; while (0 <= fuel) fuel; auto; smt(DWord.dunifin_ll).
qed.
