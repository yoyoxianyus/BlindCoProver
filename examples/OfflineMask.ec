require import AllCore List Distr DBool Bool.

type secret.
op evolve : secret -> bool -> secret.
op leftbit : secret -> bool list -> bool.
op midbit : secret -> bool list -> bool.
op lastbit : secret -> bool list -> bool.
op halt : bool list -> bool.

module Mask = {
  proc observe(s : secret, fuel : int) : bool list = {
    var hist : bool list;
    var pad, lflag, mflag, rflag : bool;
    hist <- [];
    while (0 < fuel /\ !halt hist) {
      lflag <- leftbit s hist;
      mflag <- midbit s hist;
      rflag <- lastbit s hist;
      pad <$ {0,1};
      s <- evolve s pad;
      hist <- (mflag ^^ pad) :: hist;
      fuel <- fuel - 1;
    }
    return hist;
  }
}.

equiv private_demo :
  Mask.observe ~ Mask.observe : ={fuel} ==> ={res}.
proof.
proc.
while (={fuel,hist}).
+ wp; rnd (fun b => if mflag{1} = mflag{2} then b else !b).
  by wp; skip => />; smt(dbool_funi).
by auto.
qed.

lemma transcript_event (x y : secret) k (E : bool list -> bool) &m1 &m2 :
  Pr[Mask.observe(x,k) @ &m1 : E res] = Pr[Mask.observe(y,k) @ &m2 : E res].
proof. by byequiv private_demo. qed.

lemma observe_terminates :
  phoare[Mask.observe : 0 <= fuel ==> true] = 1%r.
proof. proc; while (0 <= fuel) fuel; auto; smt(dbool_ll). qed.
