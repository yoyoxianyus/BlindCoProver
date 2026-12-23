require import AllCore Distr DBool.
require (*--*) DLog.
clone DLog as DL.
import DL.G DL.GP DL.FD DL.GP.ZModE.

op key_enc (pk m : group) (r : exp) : group * group = (g ^ r, pk ^ r * m).
op key_dec (sk : exp) (c : group * group) : group = c.`2 / c.`1 ^ sk.
op key_shift (pk d : group) (c : group * group) (t : exp) : group * group =
  (c.`1 * g ^ t, c.`2 * pk ^ t * d).

lemma decrypt_shift (sk : exp) (m d : group) (r t : exp) :
  key_dec sk (key_shift (g ^ sk) d (key_enc (g ^ sk) m r) t) = m * d.
