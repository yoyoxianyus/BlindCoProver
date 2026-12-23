require import AllCore Distr DBool.
require (*--*) DLog.
clone DLog as DL.
import DL.G DL.GP DL.FD DL.GP.ZModE.

lemma special_soundness (h a : group) (e1 e2 z1 z2 : exp) :
  e1 <> e2 =>
  g ^ z1 = a * h ^ e1 =>
  g ^ z2 = a * h ^ e2 =>
  h = g ^ ((z1 - z2) / (e1 - e2)).
