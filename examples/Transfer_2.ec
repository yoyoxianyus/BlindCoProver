require import AllCore List Distr.
require import Bool DBool.
type keytype.
op choose : keytype -> bool list -> bool.
op alternate : keytype -> bool list -> bool.
op route : bool list -> bool.
op evolve : keytype -> bool -> keytype.
op publish : bool list -> bool -> bool.
op halt : bool list -> bool.

module Run = {
  proc view(hidden : keytype, fuel : int) : bool list = {
    var hist : bool list;
    var pad, selected, seen : bool;
    hist <- [];
    while (0 < fuel /\ !halt hist) {
      selected <- choose hidden hist;
      pad <$ {0,1};
      seen <- publish hist (pad ^^ selected);
      hidden <- evolve hidden pad;
      hist <- seen :: hist;
      fuel <- fuel - 3;
    }
    return hist;
  }
}.
equiv private_demo : Run.view ~ Run.view : ={fuel} ==> ={res}.
proof.
proc.
while (={fuel, hist}).
+ wp; rnd (fun b => if selected{1} = selected{2} then b else !b).
  by wp; skip => />; smt(dbool_funi).
by auto.
qed.
