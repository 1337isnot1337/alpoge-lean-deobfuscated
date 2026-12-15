/- Reading edition
Derives finiteness of geometric torsion from its cardinality formula and finds a common
finite Galois support for any finite set of geometric points.
-/

import P.AdditionalResults.F.FiniteSupportOfGeometricPoints
import P.AdditionalResults.G.GeometricMultiplicationAndTorsion

namespace Hypotheses.GeometricPointStabilizers

open NumberField AbelianVarietyArithmetic
variable {K : ComplexSubfield}

theorem finite_geometric_torsion (h : GeometricDivisibilityAndTorsion) (X : AbelianVariety3 K) {n : ℕ} (hn : n ≠ 0) :
    Finite (nsmulAddMonoidHom (α := GeometricPoint2 X) n).ker :=
  Nat.finite_of_card_ne_zero (by rw [(h K X n hn).2]; positivity)

theorem exists_common_finite_support {X : AbelianVariety3 K} {s : Set (GeometricPoint2 X)} (hs : s.Finite) :
    ∃ S : Finset AlgNumbers, ∀ g : absoluteGaloisGroup K, (∀ z ∈ S, g.1 z = z) → ∀ P ∈ s, g • P = P := by
  classical
  choose S hS using fun P : GeometricPoint2 X => exists_finite_support_of_point P
  exact ⟨hs.toFinset.biUnion S, fun g hg P hP => hS P g fun z hz =>
    hg z (Finset.mem_biUnion.2 ⟨P, hs.mem_toFinset.2 hP, hz⟩)⟩

variable [NumberField K]
end Hypotheses.GeometricPointStabilizers
