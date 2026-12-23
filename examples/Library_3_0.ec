require import AllCore List Distr.
require BitWord.
clone import BitWord as W.
lemma cancel_right (a b : word) : (a +^ b) +^ b = a.
proof. by rewrite -xorwA xorwK xorw0. qed.
lemma pack (p a b : word) :
  (a +^ p) +^ b = p +^ (a +^ b).
proof. by rewrite (xorwC a p) -xorwA. qed.
type keytype.
op choose : keytype -> word list -> word.
op alternate : keytype -> word list -> word.
op route : word list -> bool.
op evolve : keytype -> word -> keytype.
op publish : word list -> word -> word.
op halt : word list -> bool.

module Run = {
  proc view(hidden : keytype, fuel : int) : word list = {
    var hist : word list;
    var pad, selected, seen : word;
    hist <- [];
    while (0 < fuel /\ !halt hist) {
      selected <- choose hidden hist;
      pad <$ DWord.dunifin;
      seen <- pad +^ selected;
      hidden <- evolve hidden pad;
      hist <- publish hist seen :: seen :: hist;
      fuel <- fuel - 3;
    }
    return hist;
  }
}.
equiv private_demo : Run.view ~ Run.view : ={fuel} ==> ={res}.
proof.
proc.
while (={fuel, hist}).
+ wp; rnd (fun w => w +^ choose hidden{1} hist{1} +^ choose hidden{2} hist{2})
            (fun w => w +^ choose hidden{2} hist{2} +^ choose hidden{1} hist{1}).
  by wp; skip => />; smt(cancel_right DWord.dunifin_funi DWord.dunifin_ll).
by auto; smt(DWord.dunifin_ll).
qed.
