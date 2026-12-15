/- Reading edition
Restates multiplicativity, powers, inverses, uniqueness, and existence of specialized
values of rational functions as wrappers around general specialization lemmas, plus
nonvanishing of specialized coordinate vectors.
-/

import P.Arithmetic.H.HeightComparisonHypothesisLadder

noncomputable section
namespace ArithmeticCore.Pipeline.Localization5
open CategoryTheory AlgebraicGeometry Module IntermediateField KaehlerDifferential
open SmoothCurveData SmoothCurveData.WeightedCopyFamily SmoothCurveData.MainAssembly

namespace CurveDerivationScales
variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] {q : Spec (.of L) ⟶ X} {f g : X.functionField} {a b : L}

theorem mul (h : HasValueAt q f a) (h' : HasValueAt q g b) : HasValueAt q (f * g) (a * b) := hasValueAt_mul q h h'

theorem pow (h : HasValueAt q f a) (m : ℕ) : HasValueAt q (f ^ m) (a ^ m) := hasValueAt_pow q h m

theorem inv2 (h : HasValueAt q f a) (h' : a ≠ 0) : HasValueAt q f⁻¹ a⁻¹ := hasValueAt_inv q copy_family_assembly.placeResidueProperties h h'

theorem unique2 (h : HasValueAt q f a) (h' : HasValueAt q g b) (e : f = g) : a = b :=
  hasValueAt_unique4 q copy_family_assembly.placeResidueProperties h (e ▸ h')

theorem mem_hom_iff_intertwines (h : HasValueAt q f a) : f ∈ localRing2 (pointImage q) := mem_localRing_of_hasValueAt q h

theorem ex (h : f ∈ localRing2 (pointImage q)) : ∃ a, HasValueAt q f a := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨_, a, rfl, rfl⟩

theorem ne_zero_iff_isUnitAt2 (h : HasValueAt q f a) : a ≠ 0 ↔ IsUnitAt2 (pointImage q) f := by
  obtain ⟨φ, hφ, hPhiProp⟩ := (copy_family_assembly.placeResidueProperties X L q).1
  obtain ⟨m, rfl⟩ := (hφ _ _).1 h
  exact hPhiProp _

theorem exists_values_of_isFrame {n : ℕ} {s : Fin n → X.functionField} {u : X.functionField} (h : IsFrame2 (pointImage q) s u) :
    ∃ a : Fin n → L, (∀ i, HasValueAt q (u * s i) (a i)) ∧ ∃ i, a i ≠ 0 := by
  choose a ha using fun i => ex (h.1 i)
  obtain ⟨i, hi⟩ := h.2
  exact ⟨a, ha, i, (ne_zero_iff_isUnitAt2 (ha i)).2 hi⟩

end CurveDerivationScales
end ArithmeticCore.Pipeline.Localization5
