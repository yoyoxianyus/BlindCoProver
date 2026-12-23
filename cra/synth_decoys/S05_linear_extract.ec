require import AllCore Distr DBool.
require (*--*) DLog.
clone DLog as DL.
import DL.G DL.GP DL.FD DL.GP.ZModE.

lemma lin_extract (h1 h2 a : group) (c1 c2 s1 s2 : exp) :
  c1 <> c2 =>
  g ^ s1 * h1 ^ c1 = a * h2 ^ c1 =>
  g ^ s2 * h1 ^ c2 = a * h2 ^ c2 =>
  h2 / h1 = g ^ ((s1 - s2) / (c1 - c2)).
