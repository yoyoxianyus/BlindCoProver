require import AllCore Distr DBool.
require (*--*) DLog.
clone DLog as DL.
import DL.G DL.GP DL.FD DL.GP.ZModE.

op h1 : group.
op h2 : group.

op com2 (m1 m2 r : exp) : group = g ^ r * h1 ^ m1 * h2 ^ m2.

lemma com2_hom (m1 m2 r1 n1 n2 r2 : exp) :
  com2 m1 m2 r1 * com2 n1 n2 r2 = com2 (m1 + n1) (m2 + n2) (r1 + r2).
