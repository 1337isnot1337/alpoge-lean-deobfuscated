/- Reading edition
Shows centered norms agree for graded families and, under depth and lower height bounds,
that replacing a coordinate by its place combination leaves the valuation of the weighted
point unchanged.
-/

module
public import P.Auxiliary.H.HeightEstimateLowerBounds
public import P.Auxiliary.P.PairSplitEquivalence

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.DepthStep2

open HeightModel

variable {R : GrowthScale} {a b c : ℕ → ℕ} (W : HeightEstimateModel R a b c)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z F : σ → IntegerProcess} {z f : σ → ℕ → ℝ} {α γ : σ}

omit [DecidableEq σ] in
theorem normFromZero_K_eq (hDataZ : StructuralData R Z) (hF : StructuralData R F) (w : σ × Fin R.n → ℝ≥0) : norm2 (W.K F w) = norm2 (W.K Z w) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, GramCone.norm_sq_eq_weighted_step_sum, GramCone.norm_sq_eq_weighted_step_sum, W.toHeightModel.gram_combination_eq_sum hF,
    W.toHeightModel.gram_combination_eq_sum hDataZ]

omit [DecidableEq σ] in
theorem height_lower_bound_of_comb (hn : 0 < R.n) (hF : ∀ δ, R.BoxLaw (F δ) (f δ)) (hi : R.UniformPrimePowerResidues F) {t : σ → ℝ}
    (ht : ∀ δ, 0 ≤ t δ ∧ t δ ≤ R.budget (f δ)) (hu : R.UniformResiduesBelowDepth F t) (w : σ × Fin R.n → ℝ≥0) (x : W.X) :
    ∑ δ, t δ * mass2 R.n W.κ (fun j => w (δ, j)) - (∑ δ, t δ) * √W.toHeightModel.topGram * dist x (W.K F w) ≤ W.D x := by
  have hAdmissible46 : StructuralData R F := ⟨fun δ => ⟨_, hF δ⟩, hi⟩
  have term : ∀ δ, t δ * mass2 R.n W.κ (fun j => w (δ, j)) -
      t δ * (√W.toHeightModel.topGram * dist x (W.K F w)) ≤ t δ * pairing2 x (W.toHeightModel.ζ 1 (F δ)) := by
    intro δ
    have hm := W.toHeightModel.gram_combination_zeta_eq_mass hAdmissible46 w δ
    have hl := GramCone.gram_sub_le_norm_mul_dist (W.toHeightModel.ζ 1 (F δ)) (W.K F w) x
    rw [W.toHeightModel.norm_zeta (hF δ) 1, NNReal.coe_one, one_mul, GramCone.inner_comm _ (W.K F w), hm,
      GramCone.inner_comm, dist_comm] at hl
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) (ht δ).1
  have hsum := Finset.sum_le_sum fun δ (_ : δ ∈ Finset.univ) => term δ
  rw [Finset.sum_sub_distrib] at hsum
  have e : (∑ δ, t δ) * √W.toHeightModel.topGram * dist x (W.K F w) =
      ∑ δ, t δ * (√W.toHeightModel.topGram * dist x (W.K F w)) := by
    rw [mul_assoc, Finset.sum_mul]
  linarith [W.sum_weighted_inner_le_height hn hF ht hu x]

theorem cycleContraction {𝔭 : Place2} (h : 𝔭.withinBounds R) (hd : 0 < 𝔭.depth R) (hDataZ : R.JointBoxLaw Z z) (hNonzero : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) {w : σ × Fin R.n → ℝ≥0}
    (hw : InterlacingTails (fun j => w (α, j)) fun j => w (γ, j)) (hL : ∃ levelProfile, R.BoxLaw (𝔭.tripleForm (Z α) (Z γ)) levelProfile)
    {s : W.X} (hs : W.K (Function.update Z α (𝔭.tripleForm (Z α) (Z γ))) w = s) (hn : norm2 s = norm2 (W.K Z w))
    {C : ℝ} (hC : 0 ≤ C) (low : ∀ x, W.D (W.K Z w) + 𝔭.depth R *
      (mass2 R.n W.κ (fun j => w (α, j)) - mass2 R.n W.κ fun j => w (γ, j)) - C * dist x s ≤ W.D x) :
    W.ν 𝔭 s = W.ν 𝔭 (W.K Z w) := by
  set N := norm2 (W.K Z w) with hN
  have hNNonneg : 0 ≤ N := dist_nonneg
  have hDistEqN : dist (W.ν 𝔭 (W.K Z w)) (W.ν 𝔭 0) = N := W.busemann 𝔭 _ h
  have key : ∀ η > 0, 𝔭.depth R * N ^ 2 ≤ 𝔭.depth R * W.busemannSlope 𝔭 s (W.ν 𝔭 (W.K Z w)) + η := by
    intro η hη
    have hpos : 0 < 1 + C + 𝔭.depth R * N := by positivity
    set ε := η / (1 + C + 𝔭.depth R * N) with hε
    have hε0 : 0 < ε := div_pos hη hpos
    obtain ⟨x, hx, hApprox⟩ := W.busemannSlope_lower_bound Z z α γ w 𝔭 hNonzero hDataZ hz h hw hL ε hε0
    rw [hs] at hx
    have hlip := W.abs_pairing_sub_le_of_volume_zero 𝔭 x s (W.ν 𝔭 (W.K Z w)) (W.ν 𝔭 0) h
    rw [W.slopeAtBase 𝔭 x h, W.slopeAtBase 𝔭 s h, hDistEqN] at hlip
    have hlo := low x
    have c1 : C * dist x s ≤ C * ε := mul_le_mul_of_nonneg_left hx hC
    have c2 : 𝔭.depth R * (dist x s * N) ≤ 𝔭.depth R * (ε * N) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx hNNonneg) hd.le
    have hDepthMulDiffLe : 𝔭.depth R * (W.busemannSlope 𝔭 x (W.ν 𝔭 (W.K Z w)) - W.busemannSlope 𝔭 s (W.ν 𝔭 (W.K Z w))) ≤
        𝔭.depth R * (dist x s * N) := mul_le_mul_of_nonneg_left (by linarith) hd.le
    have he : ε * (1 + C + 𝔭.depth R * N) = η := div_mul_cancel₀ _ hpos.ne'
    nlinarith
  have hb : N ^ 2 ≤ W.busemannSlope 𝔭 s (W.ν 𝔭 (W.K Z w)) :=
    le_of_mul_le_mul_left (le_of_forall_pos_le_add key) hd
  have hsq := W.dist_sq_le 𝔭 s (W.ν 𝔭 (W.K Z w)) h
  rw [hDistEqN, hn] at hsq
  exact (dist_le_zero.mp (by nlinarith [dist_nonneg (x := W.ν 𝔭 (W.K Z w)) (y := W.ν 𝔭 s)])).symm

theorem valuation_update_eq (hn : 0 < R.n) {𝔭 : Place2} (h : 𝔭.withinBounds R) (hd : 0 < 𝔭.depth R) (hDataZ : R.JointBoxLaw Z z)
    (hNonzero : α ≠ γ) (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i)
    (hAtomCount2 : R.budget (z α) = R.budget (z γ)) (hdt : 𝔭.depth R ≤ R.budget (z γ)) {w : σ × Fin R.n → ℝ≥0}
    (hw : InterlacingTails (fun j => w (α, j)) fun j => w (γ, j)) {levelProfile : ℕ → ℝ} (hL : R.BoxLaw (𝔭.tripleForm (Z α) (Z γ)) levelProfile)
    (hBudgetEq3 : R.budget levelProfile = R.budget (z γ) + 𝔭.depth R) {Y : IntegerProcess} {y : ℕ → ℝ} (hY : R.BoxLaw Y y) (hy : R.budget y = R.budget (z γ))
    (hF : F = Function.update (Function.update Z γ Y) α (𝔭.tripleForm (Z α) (Z γ))) (hi : R.UniformPrimePowerResidues F)
    (hu : R.UniformResiduesBelowDepth F (Function.update (Function.update (fun δ => R.budget (z δ)) γ (R.budget (z γ) - 𝔭.depth R)) α
      (R.budget (z γ) + 𝔭.depth R)))
    (hK : W.K (Function.update Z α (𝔭.tripleForm (Z α) (Z γ))) w = W.K F w) :
    W.ν 𝔭 (W.K (Function.update Z α (𝔭.tripleForm (Z α) (Z γ))) w) = W.ν 𝔭 (W.K Z w) := by
  set d := 𝔭.depth R
  set f := Function.update (Function.update z γ y) α levelProfile with hf
  set t := Function.update (Function.update (fun δ => R.budget (z δ)) γ (R.budget (z γ) - d)) α (R.budget (z γ) + d)
    with htd
  have hFs : ∀ δ, R.BoxLaw (F δ) (f δ) := by
    intro δ
    rw [hF, hf]
    by_cases ha : δ = α
    · subst ha
      simpa only [Function.update_self] using hL
    by_cases hg : δ = γ
    · subst hg
      simpa only [Function.update_of_ne ha, Function.update_self] using hY
    simpa only [Function.update_of_ne ha, Function.update_of_ne hg] using hDataZ.coordinate2 δ
  have ht : ∀ δ, 0 ≤ t δ ∧ t δ ≤ R.budget (f δ) := by
    intro δ
    have h0 := (hDataZ.2.1 γ).budget_mem_Ico.1
    by_cases ha : δ = α
    · subst ha
      simp only [htd, hf, Function.update_self, hBudgetEq3]
      constructor <;> linarith
    by_cases hg : δ = γ
    · subst hg
      simp only [htd, hf, Function.update_of_ne ha, Function.update_self, hy]
      constructor <;> linarith
    simp only [htd, hf, Function.update_of_ne ha, Function.update_of_ne hg]
    exact ⟨(hDataZ.2.1 δ).budget_mem_Ico.1, le_rfl⟩
  have hAdmissible46 : StructuralData R F := ⟨fun δ => ⟨_, hFs δ⟩, hi⟩
  refine cycleContraction W h hd hDataZ hNonzero hz hw ⟨levelProfile, hL⟩ rfl ?_ (C := (∑ δ, t δ) * √W.toHeightModel.topGram)
    (mul_nonneg (Finset.sum_nonneg fun δ _ => (ht δ).1) (Real.sqrt_nonneg _)) fun x => ?_
  · rw [hK]
    exact normFromZero_K_eq W (StructuralData.of_joint_box_law hDataZ) hAdmissible46 w
  · have hPointEstimate := height_lower_bound_of_comb W hn hFs hi ht hu w x
    have hsum := sum_update_pair_mul hNonzero (fun δ => R.budget (z δ))
      (fun δ => mass2 R.n W.κ (fun j => w (δ, j))) d hAtomCount2
    rw [← htd] at hsum
    have hKSpec := W.height_combination_eq_sum hn hDataZ w
    rw [hK]
    linarith

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.DepthStep2
