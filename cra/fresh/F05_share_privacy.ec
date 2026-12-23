require import AllCore Distr DBool List.
require (*--*) BitWord.
clone import BitWord as BW.
op du : word distr = DWord.dunifin.

module Share = {
  proc main(s : word) : word * word * word = {
    var r1, r2;
    r1 <$ du;
    r2 <$ du;
    return (r1, r2, s +^ r1 +^ r2);
  }
}.

equiv share_privacy13 : Share.main ~ Share.main :
  true ==> res.`1{1} = res.`1{2} /\ res.`3{1} = res.`3{2}.
