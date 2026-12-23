require import AllCore Distr DBool List.
require (*--*) BitWord.
clone import BitWord as BW.
op du : word distr = DWord.dunifin.

module StreamA = {
  proc enc(xs : word list) : word list = {
    var ys, i, k, iv;
    iv <$ du;
    ys <- [iv];
    i <- 0;
    while (i < size xs) {
      k <$ du;
      ys <- ys ++ [nth witness xs i +^ k +^ iv];
      i <- i + 1;
    }
    return ys;
  }
}.

equiv stream_ind : StreamA.enc ~ StreamA.enc : size xs{1} = size xs{2} ==> ={res}.
