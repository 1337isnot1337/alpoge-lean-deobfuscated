/- Reading edition
Collects a quadratic inequality for height comparison, a Lipschitz type bound for slope
differences, and a statement controlling quantities after shearing jointly distributed
coordinates at a place of bounded depth.
-/

module
public import P.Auxiliary.F.FiberHeightLimitsAtFiniteAndInfinitePlaces

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.BoundedRoots
variable {R : GrowthScale} {S : FinitePlace2 R}

theorem quadratic_comparison_of_linear_bound {n X m hTLeL k : ℝ} (hk : 0 ≤ k) (h : (k + 1) * n ^ 2 - m - (k + 1) * hTLeL * n ≤ X *
    n) :
    n ^ 2 - m - (m / (k + 1) + (k + 2) * hTLeL * n) ≤ (X ^ 2 - k * (n * X)) / (k + 1) := by
  have hK : 0 < k + 1 := by linarith
  rw [le_div_iff₀ hK, sub_mul, sub_mul, add_mul, div_mul_cancel₀ m hK.ne']
  nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ k + 2), sq_nonneg ((k + 1) * n -
      X)]

theorem busemannSlope_sub_le_norm_mul_dist {v : S.CATZeroModel} (h : v.BoxEstimates) (x z z' : S.X) :
    v.busemannSlope x (v.ν z) - v.busemannSlope x (v.ν z') ≤ norm2 x * dist z z' := by
  have zero : ∀ p, v.busemannSlope 0 p = 0 := fun p => by
    simpa [GramCone.zero_smul'] using h.busemann_smul_shift 0 x p
  have distBound2 := h.abs_pairing_sub_le_of_volume_zero x 0 (v.ν z) (v.ν z')
  rw [zero, zero, sub_zero, sub_zero] at distBound2
  exact distBound2.trans (mul_le_mul_of_nonneg_left (h.dist_le3 z z') dist_nonneg)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntegerProcess} {z : σ → ℕ →
    ℝ} {α γ : σ} {w : σ × Fin R.n → ℝ≥0}

theorem exists_power_series_correction (hn : 0 < R.n) {𝔭 : Place2} (hNonzero : α ≠ γ) (hDataZ : R.JointBoxLaw Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (hWithinBounds3 : 𝔭.withinBounds R)
    (hw : InterlacingTails (fun j => w (α, j)) fun j => w (γ, j)) (hL : ∃ levelProfile,
        R.BoxLaw (𝔭.tripleForm (Z α) (Z γ)) levelProfile)
    (k : ℕ) (a : ℝ≥0) :
    let z₀ := S.K Z w
    let hTLeL := dist z₀ (S.truncate2 a z₀)
    let m := mass2 R.n S.κ (fun j => w (α, j)) - mass2 R.n S.κ fun j => w (γ, j)
    ∃ x : S.X, dist x (S.K (Function.update Z α (𝔭.tripleForm (Z α) (Z γ))) w) ≤ hTLeL + √(2 * m / (k + 1)) ∧
      𝔭.depth R * (norm2 z₀ ^ 2 - m) + S.D x - S.D z₀ - 𝔭.depth R * (m / (k + 1) + (k + 3) * hTLeL *
          norm2 z₀) ≤
        𝔭.depth R * (S.stageFactor 𝔭).busemannSlope x ((S.stageFactor 𝔭).ν z₀) := by
  dsimp only
  obtain ⟨F⟩ := S.exists_shearSupportWitness hDataZ hNonzero hz w (eventually_injective_int_cast k) a
  have hL' : ∃ levelProfile, R.BoxLaw (den 𝔭 • Z α + 𝔭.convolveMatrix • Z γ) levelProfile := by simpa only [sum_term_eq_triple_form] using hL
  obtain ⟨x, y, rep, fibre, lower, upper, hTail⟩ :=
      S.coprime_combination_bound hn F hDataZ hNonzero k.succ_pos (eventually_injective_int_cast k) hw
    𝔭.convolveMatrix (den 𝔭) (numerator_denominator_bounds hWithinBounds3).1 (numerator_denominator_bounds hWithinBounds3).2 (eventually_coprime_avoid_nodes hWithinBounds3 k) hL'
  have node := evaluation_height_le_slope F hWithinBounds3 rep fibre
  have distBound2 := busemannSlope_sub_le_norm_mul_dist (S.additionLawsExistIff hWithinBounds3) x (S.truncate2 a (S.K Z w)) (S.K Z w)
  rw [dist_comm] at distBound2
  have hd : 0 ≤ 𝔭.depth R := (tendsto_log_div_J hWithinBounds3).2
  push_cast at lower upper
  have hScaledLower := mul_le_mul_of_nonneg_left (quadratic_comparison_of_linear_bound (Nat.cast_nonneg k) lower) hd
  refine ⟨((k + 1 : ℕ) : ℝ≥0)⁻¹ • x, by rw [sum_term_eq_triple_form]; simpa only [Nat.cast_add,
      Nat.cast_one] using hTail, ?_⟩
  rw [S.D_smul_translate, (S.additionLawsExistIff hWithinBounds3).busemann_smul_shift]
  push_cast
  simp only [div_eq_mul_inv] at hScaledLower ⊢
  have hKSuccPos : (0 : ℝ) < k + 1 := by positivity
  set c : ℝ := ((k : ℝ) + 1)⁻¹
  have c0 : 0 ≤ c := inv_nonneg.2 hKSuccPos.le
  have one : ∀ t : ℝ, c * ((k + 1) * t) = t := fun t => by
    rw [← mul_assoc, inv_mul_cancel₀ hKSuccPos.ne', one_mul]
  have short : c * (norm2 x * dist (S.K Z w) (S.truncate2 a (S.K Z w))) ≤ norm2 (S.K Z w) *
      dist (S.K Z w) (S.truncate2 a (S.K Z w)) := by
    calc _ ≤ c * ((k + 1) * (norm2 (S.K Z w) * dist (S.K Z w) (S.truncate2 a (S.K Z w)))) := by
          exact mul_le_mul_of_nonneg_left
            (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right upper dist_nonneg) c0
      _ = _ := one _
  have e := one (S.D (S.K Z w))
  linarith [mul_le_mul_of_nonneg_left node c0, mul_le_mul_of_nonneg_left distBound2 (mul_nonneg hd c0),
    mul_le_mul_of_nonneg_left short hd]

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.BoundedRoots
