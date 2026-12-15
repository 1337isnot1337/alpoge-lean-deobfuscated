/- Reading edition
Proves that for operators approximated by uniformly bounded commuting families, any vector
in the weak domain also lies in the strong domain, so the weak and strong closures agree.
-/

import P.Varieties.H.HodgePackageHarmonicTheory
import P.Varieties.C.CompletionWeakHarmonicApproximation
set_option autoImplicit false

namespace ProjectiveVarieties2.OperatorModel

theorem weak_eq_strong_closure : WeakStrongClosure := fun _ _ _ X J J' hX hBound ⟨_, hScaledNLe⟩ t hNOneLeCap ⟨_, hFirstCardLe⟩ u p =>
  harmonicBase.exists_approx_seq_of_orthogonal X u (harmonicBase.annihilator_orthogonal_of_approx X J J' hX hBound hScaledNLe t hNOneLeCap hFirstCardLe u p)

end ProjectiveVarieties2.OperatorModel
