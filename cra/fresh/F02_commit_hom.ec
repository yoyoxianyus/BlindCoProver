require import AllCore Distr DBool.
require (*--*) DLog.
clone DLog as DL.
import DL.G DL.GP DL.FD DL.GP.ZModE.

op commit (h : group) (m d : exp) : group = g ^ d * h ^ m.

lemma commit_hom (h : group) (m1 d1 m2 d2 : exp) :
  commit h m1 d1 * commit h m2 d2 = commit h (m1 + m2) (d1 + d2).
