require import AllCore Distr DBool List.
require (*--*) BitWord.
clone import BitWord as BW.
op du : word distr = DWord.dunifin.

module PadN = {
  proc enc(ms : word list) : word list = {
    var cs, i, k;
    cs <- [];
    i <- 0;
    while (i < size ms) {
      k <$ du;
      cs <- cs ++ [nth witness ms i +^ k];
      i <- i + 1;
    }
    return cs;
  }
}.

equiv pad_many : PadN.enc ~ PadN.enc : size ms{1} = size ms{2} ==> ={res}.
