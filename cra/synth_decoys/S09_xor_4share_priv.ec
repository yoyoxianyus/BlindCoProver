require import AllCore Distr DBool List.
require (*--*) BitWord.
clone import BitWord as BW.
op du : word distr = DWord.dunifin.

module Share4 = {
  proc share(s : word) : word * word * word * word = {
    var r1, r2, r3;
    r1 <$ du;
    r2 <$ du;
    r3 <$ du;
    return (r1, r2, r3, s +^ r1 +^ r2 +^ r3);
  }
}.

equiv share4_priv124 : Share4.share ~ Share4.share :
  true ==> res.`1{1} = res.`1{2} /\ res.`2{1} = res.`2{2} /\ res.`4{1} = res.`4{2}.
