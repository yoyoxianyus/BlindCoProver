require import AllCore List Distr DBool Bool.

type secret.
op choose : secret -> bool list -> bool.
op stop : bool list -> bool.

module View = {
  proc run(s : secret, fuel : int) : bool list = {
    var hist : bool list;
    var bit, pad : bool;
    hist <- [];
    while (0 < fuel /\ !stop hist) {
      bit <- choose s hist;
      pad <$ {0,1};
      hist <- (bit ^^ pad) :: hist;
      fuel <- fuel - 1;
    }
    return hist;
  }
}.

equiv adaptive_privacy :
  View.run ~ View.run : ={fuel} ==> ={res}.
proof.
proc.
while (={fuel,hist}).
+ wp; rnd (fun b => if bit{1} = bit{2} then b else !b).
  by wp; skip => />; smt(dbool_funi).
by auto.
qed.
