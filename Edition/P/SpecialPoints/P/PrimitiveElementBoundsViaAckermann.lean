/- Reading edition
Proves monotonicity of algebraic height bounds, compares Ackermann levels A 1 ≤ A 9, and
constructs a bounded primitive element whose stabilizer fixes two given algebraic numbers.
-/

import Mathlib
import P.SpecialPoints.A.AlgebraicNumberBoundStatements
import P.SpecialPoints.C.CoreQuantitativeTheoremAssembly

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.QuantitativeReduction.CoordPolynomial
open Polynomial

theorem algebraic_bound_mono2 {R R' : ℕ} (l : R ≤ R') {z : ℂ} (h : flagWeightsSatisfy R z) : flagWeightsSatisfy R' z := by
  obtain ⟨P, p0, d, c, e⟩ := h
  exact ⟨P, p0, d.trans l, fun i => (c i).trans (by exact_mod_cast l), e⟩

theorem A_one_le_A_nine (R : ℕ) : A 1 R ≤ A 9 R := by
  have h : id ≤ ack 6 := fun x => (lt_ack_right 6 x).le
  have := Function.id_le_iterate_of_id_le h 8 (A 1 R)
  simpa [A, ← Function.iterate_add_apply] using this

theorem bounded_primitive_element_holds : boundedPrimitiveElement := by
  intro R a b hR ha hb
  obtain ⟨-, -, ζ, hζ, -, -, hq, -⟩ := PureShimuraBounds2.K.everyAtom.kerFixedField R {a, b} hR (by
    rintro z (rfl | rfl)
    · exact ha
    · simpa using hb)
  refine ⟨ζ, algebraic_bound_mono2 (A_one_le_A_nine R) hζ, fun σ hσ => ?_⟩
  have fix : ∀ z ∈ ({a, b} : Set ℂ), σ z = z := fun z m => by
    obtain ⟨q, -, -, e⟩ := hq z m
    rw [← e, PureShimura2.hasTranslationInvariantSize.map_aeval_eq_aeval σ ζ q, hσ]
  exact ⟨fix a (by simp), fix b (by simp)⟩

end PureShimuraBounds2.QuantitativeReduction.CoordPolynomial
