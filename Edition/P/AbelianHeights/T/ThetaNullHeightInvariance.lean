/- Reading edition
Shows logarithmic height is invariant under proportional rescaling and normalized height
is base-change invariant, giving well-definedness of theta-null height bounds.
-/

import P.AbelianHeights.T.ThetaHeightReductionStatements
import P.Arithmetic.N.NumberFieldHeightUnderExtension

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
open NumberField Module Height

namespace ThetaNullHeightBound

theorem logHeight_eq_of_proportional {K : Type} [Field K] [NumberField K] {ι : Type} [Finite ι] (j : K →+* ℂ)
    {u v : ι → K} (hu : u ≠ 0) {l : ℂ} (h : ∀ a, j (u a) = l * j (v a)) : logHeight u = logHeight v := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hu
  have hva : v a ≠ 0 := by
    intro h0
    apply ha
    apply j.injective
    rw [h a, h0]
    simp
  have hjNeZero : j (v a) ≠ 0 := (map_ne_zero j).mpr hva
  have hc : u a / v a ≠ 0 := div_ne_zero ha hva
  have hu' : u = (u a / v a) • v := by
    funext b
    apply j.injective
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_div₀, h]
    field_simp
  rw [hu', logHeight_smul_eq_logHeight v hc]

theorem normalized_logHeight_base_change {ι L F : Type} [Finite ι] [Field L] [NumberField L] [Field F] [NumberField F]
    [Algebra L F] (x : ι → L) : logHeight (algebraMap L F ∘ x) / finrank ℚ F = logHeight x / finrank ℚ L := by
  have hL : (0 : ℝ) < finrank L F := Nat.cast_pos.2 finrank_pos
  rw [ArithmeticCore.HeightUnderFieldExtension.log_height_algebra_map, ← Module.finrank_mul_finrank ℚ L F, Nat.cast_mul,
    mul_comm (finrank ℚ L : ℝ), mul_div_mul_left _ _ hL.ne']

end ThetaNullHeightBound

open ThetaNullHeightBound in
theorem theta_null_height_bound_holds : ThetaNullHeightBound := by
  intro g R W L _ _ i y hyProp ⟨κ, hκ⟩ L' _ _ i' y' ⟨κ', hκ'⟩
  let f : L →ₐ[ℚ] ℂ := i.toRatAlgHom
  let f' : L' →ₐ[ℚ] ℂ := i'.toRatAlgHom
  haveI : FiniteDimensional ℚ f.fieldRange := LinearEquiv.finiteDimensional f.equivFieldRange.toLinearEquiv
  haveI : FiniteDimensional ℚ f'.fieldRange := LinearEquiv.finiteDimensional f'.equivFieldRange.toLinearEquiv
  let F : IntermediateField ℚ ℂ := f.fieldRange ⊔ f'.fieldRange
  haveI : NumberField F := ⟨⟩
  let ρ : L →ₐ[ℚ] F := (IntermediateField.inclusion le_sup_left).comp f.equivFieldRange.toAlgHom
  let ρ' : L' →ₐ[ℚ] F := (IntermediateField.inclusion le_sup_right).comp f'.equivFieldRange.toAlgHom
  letI : Algebra L F := ρ.toRingHom.toAlgebra
  letI : Algebra L' F := ρ'.toRingHom.toAlgebra
  have hρ : ∀ x, (algebraMap L F x : ℂ) = i x := fun x => rfl
  have hCompat : ∀ x, (algebraMap L' F x : ℂ) = i' x := fun x => rfl
  have hKappaNe : κ ≠ 0 := by
    rintro rfl
    exact hyProp (by simpa using hκ)
  have hy : algebraMap L' F ∘ y' ≠ 0 := by
    intro h0
    apply hyProp
    rw [hκ']
    funext c
    have := congrArg (fun v : _ → F => (v c : ℂ)) h0
    simp only [Function.comp_apply, Pi.zero_apply, hCompat] at this
    simp [this]
  have key : ∀ c, ((algebraMap L' F ∘ y') c : ℂ) = κ / κ' * ((algebraMap L F ∘ y) c : ℂ) := by
    intro c
    have e := congrFun (hκ.symm.trans hκ') c
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul] at e
    have hKappaNeZero : κ' ≠ 0 := by
      rintro rfl
      exact hyProp (by simpa using hκ')
    simp only [Function.comp_apply, hρ, hCompat]
    rw [div_mul_eq_mul_div, eq_div_iff hKappaNeZero]
    linear_combination -e
  have eq := logHeight_eq_of_proportional F.val.toRingHom (v := algebraMap L F ∘ y) (l := κ / κ') hy key
  refine le_of_eq ?_
  rw [mul_div_assoc, mul_div_assoc, ← normalized_logHeight_base_change (F := F) y', ← normalized_logHeight_base_change (F := F) y, eq]

end ArithmeticCore.AbelianHeights2.Dual
