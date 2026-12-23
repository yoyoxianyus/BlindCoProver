require import AllCore Distr DBool.
require (*--*) DLog.
clone DLog as DL.
import DL.G DL.GP DL.FD DL.GP.ZModE.

op enc (pk m : group) (y : exp) : group * group = (g ^ y, pk ^ y * m).
op dec (sk : exp) (c : group * group) : group = c.`2 / c.`1 ^ sk.
op cmul (c1 c2 : group * group) : group * group = (c1.`1 * c2.`1, c1.`2 * c2.`2).

lemma mult_hom (sk : exp) (m1 m2 : group) (y1 y2 : exp) :
  dec sk (cmul (enc (g ^ sk) m1 y1) (enc (g ^ sk) m2 y2)) = m1 * m2.
