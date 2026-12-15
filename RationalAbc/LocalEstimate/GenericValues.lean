import RationalAbc.LocalEstimate.ShearValues

/-!
# A rational tensor is determined by almost all its values

Here “almost all” means outside a finite set. In a basis chosen by
classical choice, each coordinate of the difference has a reduced
numerator vanishing at every point of agreement. This forces zero
over an infinite field. Over 𝔽q even X^q − X vanishes everywhere.

An alternative to the scalar-extension argument for P.M28492
lines 129–147, restricted to rational functions.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Filter Polynomial TensorProduct
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W]

theorem eventually_regular (r : RatFunc K) :
    ∀ᶠ c : K in cofinite, regularAt (c : OnePoint K) r :=
  eventually_eval_ne_zero_cofinite r.denom_ne_zero

private theorem coordinate_agreement {w w' : RatFunc K ⊗[K] W} {c : K} {x : W}
    (hw : HasValue c w x) (hw' : HasValue c w' x) (φ : Module.Dual K W) :
    (extendFunctional φ (w - w')).num.eval c = 0 := by
  obtain ⟨u, hu, rfl⟩ := hw
  obtain ⟨v, hv, rfl⟩ := hw'
  let r := extendFunctional φ ((1 ⊗ₜ x + parameter c • u) - (1 ⊗ₜ x + parameter c • v))
  have hr : r = parameter c * (extendFunctional φ u - extendFunctional φ v) := by
    unfold r
    rw [add_sub_add_left_eq_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_sub]
  have div : (X - C c) ^ 1 ∣ r.num := by
    refine factor_of_regular (mul_mem (regular_polynomial c r.denom)
      (sub_mem (regular_of_functional φ hu) (regular_of_functional φ hv))) ?_
    rw [← clear_reduced, pow_one]
    exact congrArg (embedPolynomial r.denom * ·) hr |>.trans (by ring)
  rw [pow_one] at div
  exact dvd_iff_isRoot.1 div

theorem eq_of_generic_values [Infinite K] {w w' : RatFunc K ⊗[K] W}
    (agree : ∀ᶠ c : K in cofinite, ∃ x, HasValue c w x ∧ HasValue c w' x) : w = w' := by
  classical
  have zero (φ : Module.Dual K W) : extendFunctional φ (w - w') = 0 := by
    let r := extendFunctional φ (w - w')
    have hn : r.num = 0 := by
      by_contra ne
      obtain ⟨c, ⟨x, hw, hw'⟩, hc⟩ := (agree.and (eventually_eval_ne_zero_cofinite ne)).exists
      exact hc (coordinate_agreement hw hw' φ)
    have h := r.num_div_denom
    rw [hn, map_zero, zero_div] at h
    exact h.symm
  rw [← sub_eq_zero]
  let B := Module.Free.chooseBasis K W
  apply (B.baseChange (RatFunc K)).repr.injective
  ext i
  have coord (u : RatFunc K ⊗[K] W) :
      (B.baseChange (RatFunc K)).repr u i = extendFunctional (B.coord i) u := by
    induction u using TensorProduct.inductionOn with
    | add _ _ ha hb => simp [ha, hb]
    | tmul r x => rw [Module.Basis.baseChange_repr_tmul, extendFunctional_tmul]; rfl
  rw [coord, zero, map_zero]
  rfl

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame
