/- Reading edition
Basic lemmas about prime-level universes. A valuation-preserving field map carries one
universe's p-adic embedding to another's, valuations below one agree with the valuation
ring, and identity translations are homomorphisms.
-/

import P.PureShimura.P.PadicTransferInputStatements
import P.PureShimura.A.AlgebraicGeneratorAndUniformReduction
import P.PureShimura.R.ReductiveStructureReductionStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.AdicBranch.A
open IntermediateField Matrix
variable {p : ℕ} [Fact p.Prime]

theorem exists_scalar_mul_integral_poly (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] :
    ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ F : Subfield ℂ, ζ ∈ F → ∀ a ∈ K, a ∈ F := by
  obtain ⟨z, hz⟩ := Field.exists_primitive_element ℚ K
  refine ⟨z, (Algebra.IsAlgebraic.isAlgebraic z).algHom K.val, fun F h a ha => ?_⟩
  have le : ℚ⟮z⟯ ≤ (F.comap K.val.toRingHom).toIntermediateField fun q => by
      show ((algebraMap ℚ K q : K) : ℂ) ∈ F
      simp := adjoin_simple_le_iff.2 h
  exact le (hz ▸ mem_top : (⟨a, ha⟩ : K) ∈ ℚ⟮z⟯)
theorem isometry_maps_padic_embedding (u u' : Upper p) (s : ℂ →+* ℂ) (h : ∀ a, u'.v.ν (s a) = u.v.ν a) (b : ℚ_[p]) : s (u.j b) = u'.j b := by
  rw [← sub_eq_zero, ← u'.v.ν.eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε e => ?_) (u'.v.ν.nonneg _)
  obtain ⟨q, hq⟩ := Padic.rat_dense p b (half_pos e)
  have : s (u.j b) - u'.j b = s (u.j (b - q)) - u'.j (b - q) := by simp
  have t := u'.v.ν.sub_le_add (s (u.j (b - q))) (u'.j (b - q))
  rw [h, (u.hj _).2, (u'.hj _).2] at t
  rw [this]; linarith
theorem valuation_lt_one_iff {u : Upper p} {w : normProduct.Place2 p} (e : ValuationCompatible u w) {x : ℂ} : w.V.valuation x < 1 ↔ u.v.ν x < 1 := by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  rw [← not_le, ← not_le, ← inv_le_one₀ ((Valuation.pos_iff _).2 h), ← inv_le_one₀ (u.v.ν.pos h), ← map_inv₀, ← map_inv₀,
    ValuationSubring.valuation_le_one_iff, e]
theorem torsion_bound_of_projection_inputs (main_of_countable_algebraicClosure : universeConstructionInputs) {u : Upper p} {w : normProduct.Place2 p} (e : ValuationCompatible u w) : IsAdicComplete (Ideal.span {(p : w.V)}) w.V := by
  obtain ⟨w', e', c⟩ := (main_of_countable_algebraicClosure.2.1 p u).2
  have : w'.V = w.V := ValuationSubring.ext _ _ fun x => (e' x).trans (e x).symm
  exact this ▸ c
theorem translate_one2 {D : Datum2} (y : Vec2 D.n ℝ) : normProduct.translateWitt (D := D) (D' := D) 1 y = y := by
  rw [normProduct.translateWitt, Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]
theorem absoluteProjectiveHeight_one_one (D : Datum2) : normProduct.IsBoundedIsogeny D D 1 1 := by
  have h : D.Hom D 1 := ⟨fun x => by simp, fun y hy => by show normProduct.translateWitt 1 y ∈ _; rwa [translate_one2]⟩
  refine ⟨one_pos, h, 1, h, mul_one _, mul_one _, fun i j => ⟨?_, ?_⟩⟩ <;> rw [one_apply] <;> split_ifs <;> simp

end PureShimura2.AdicBranch.A
