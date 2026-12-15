/- Reading edition
Proves a valuation difference inequality on valued lattices and uniqueness of the integer
whose half-open unit interval contains a point. Uses them to bound a jet discrepancy,
scaled by q − 2R, by √q times a filtration distance.
-/

module

public import P.Zeta.B.BlockFloorReparametrization
public import P.Zeta.S.ShiftedJetSpaceDimension
public import P.Zeta.S.ShiftedJetFiltrationSteps
public import P.Zeta.R.RoundedStageCeilingInvariance

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.JetComparison

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone MeasureTheory

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

namespace LowerBound2

theorem val_sub_val_inf_le_dist {L : Type*} [CompleteValuedLattice L] {S Y Z : L} (hS : S ≤ Y) :
    val S - val (S ⊓ Z) ≤ ValuedLattice.dist2 Z Y := by
  have m := ValuedLattice.val_sup_add_val_inf2 S Z
  have h1 : val (S ⊔ Z) ≤ val (Z ⊔ Y) := ValuedLattice.strict.monotone (sup_le (le_sup_right.trans' hS) le_sup_left)
  have h2 : val (Z ⊓ Y) ≤ val Z := ValuedLattice.strict.monotone inf_le_left
  unfold ValuedLattice.dist2
  linarith

theorem eq_of_mem_Ioc_sub_one {m n : ℕ} {a : ℝ} (hm : a ∈ Set.Ioc ((m : ℝ) - 1) m) (hn : a ∈ Set.Ioc ((n : ℝ) - 1) n) :
    m = n := by
  have h1 : ⌈a⌉ = (m : ℤ) := Int.ceil_eq_iff.2 ⟨by push_cast; linarith [hm.1], by push_cast; exact hm.2⟩
  have h2 : ⌈a⌉ = (n : ℤ) := Int.ceil_eq_iff.2 ⟨by push_cast; linarith [hn.1], by push_cast; exact hn.2⟩
  exact_mod_cast h1.symm.trans h2

end LowerBound2

open LowerBound2 Preliminaries in
theorem excess_mul_le_sqrt_dist (hM : M.mass2 = 1) (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b radius8 : ℕ} (hb : 1 ≤ b) (hBDvd : b ∣ 2 * radius8) {θ : ℝ} (hθ : 0 ≤ θ) (hNormEstimate : θ < b)
    (htop : ∀ x ≤ -κ * ((radius8 : ℝ) - b), c.step x = SaturatedFamily.const ⊤)
    (hbot : ∀ x > κ * ((radius8 : ℝ) - b), c.step x = SaturatedFamily.const ⊥) {z : M.F} (hz : IsIntegerStep z radius8) {q : ℕ} (hq : 2 * radius8 ≤ q) :
    ((q : ℝ) - (2 * radius8 : ℕ)) * sampledJetDimLoss g radius8 b (fun i => c.step (κ * ((i : ℝ) - radius8 - θ))) z ≤
      √(q : ℝ) * dist (shiftedJetFiltration (z.translate2 radius8) q) (composeLeft c g hg hκ b radius8 θ q) := by
  classical
  have hStepBound : ∀ n : ℕ, 2 * radius8 ≤ n → n ≤ q →
      sampledJetDimLoss g radius8 b (fun i => c.step (κ * ((i : ℝ) - radius8 - θ))) z ≤
        ValuedLattice.dist2 ((shiftedJetFiltration (z.translate2 radius8) q).step (n : ℝ)) ((composeLeft c g hg hκ b radius8 θ q).step (n : ℝ)) := by
    intro n hn hnq
    have h := val_sub_val_inf_le_dist (Z := (shiftedJetFiltration (z.translate2 radius8) q).step (n : ℝ))
      (shiftedJetSpace_le_combinedStage_step c hg hκ hb hBDvd hθ hNormEstimate htop hn hnq)
    rw [FiniteRankModel.val_eq_dim, FiniteRankModel.val_eq_dim] at h
    have hc := shiftedJetSpace_dim_diff_eq (M := M) (k := n - 2 * radius8) (q := q) (by omega)
      (sampledJetSpace g radius8 b fun i => c.step (κ * ((i : ℝ) - radius8 - θ))) (jetStepSpace z radius8)
    rw [← shiftedJetFiltration_step_natCast hz hn hnq] at hc
    unfold sampledJetDimLoss
    linarith
  have hint := Filtration2.integrable_step_dist_and_bound (shiftedJetFiltration (z.translate2 radius8) q) (composeLeft c g hg hκ b radius8 θ q)
  have hconst : ∀ n : ℕ, ∀ a ∈ Set.Ioc ((n : ℝ) - 1) n,
      ValuedLattice.dist2 ((shiftedJetFiltration (z.translate2 radius8) q).step a) ((composeLeft c g hg hκ b radius8 θ q).step a) =
        ValuedLattice.dist2 ((shiftedJetFiltration (z.translate2 radius8) q).step (n : ℝ)) ((composeLeft c g hg hκ b radius8 θ q).step (n : ℝ)) := by
    intro n a ha
    have hc : ⌈a⌉ = (n : ℤ) := Int.ceil_eq_iff.2 ⟨by push_cast; linarith [ha.1], by push_cast; exact ha.2⟩
    rw [shiftedJetFiltration_step_ceil hz q a, combinedStage_step_ceil c hg hκ b radius8 θ q a, hc, Int.cast_natCast]
  have hUnitIntervalIntegral : ∀ n : ℕ, ∫ a in Set.Ioc ((n : ℝ) - 1) n,
      ValuedLattice.dist2 ((shiftedJetFiltration (z.translate2 radius8) q).step a) ((composeLeft c g hg hκ b radius8 θ q).step a) =
        ValuedLattice.dist2 ((shiftedJetFiltration (z.translate2 radius8) q).step (n : ℝ)) ((composeLeft c g hg hκ b radius8 θ q).step (n : ℝ)) := by
    intro n
    rw [setIntegral_congr_fun measurableSet_Ioc (hconst n), setIntegral_const]
    simp [Measure.real, Real.volume_Ioc]
  have hnn : ∀ a, 0 ≤ ValuedLattice.dist2 ((shiftedJetFiltration (z.translate2 radius8) q).step a) ((composeLeft c g hg hκ b radius8 θ q).step a) :=
    fun a => sub_nonneg.2 (ValuedLattice.strict.monotone inf_le_sup)
  have hdisj : Set.Pairwise (↑(Finset.Ioc (2 * radius8) q) : Set ℕ)
      (Function.onFun Disjoint fun n : ℕ => Set.Ioc ((n : ℝ) - 1) n) := by
    intro m _ n _ hmn
    rw [Function.onFun, Set.disjoint_left]
    intro a ha hb
    exact hmn (eq_of_mem_Ioc_sub_one ha hb)
  have hsum : ∑ n ∈ Finset.Ioc (2 * radius8) q,
      ValuedLattice.dist2 ((shiftedJetFiltration (z.translate2 radius8) q).step (n : ℝ)) ((composeLeft c g hg hκ b radius8 θ q).step (n : ℝ)) ≤
        ∫ a, ValuedLattice.dist2 ((shiftedJetFiltration (z.translate2 radius8) q).step a) ((composeLeft c g hg hκ b radius8 θ q).step a) := by
    rw [← Finset.sum_congr rfl fun n _ => hUnitIntervalIntegral n,
      ← integral_biUnion_finset _ (fun n _ => measurableSet_Ioc) hdisj fun n _ => hint.1.integrableOn]
    exact setIntegral_le_integral hint.1 (ae_of_all _ hnn)
  have hcard : (((Finset.Ioc (2 * radius8) q).card : ℕ) : ℝ) = (q : ℝ) - (2 * radius8 : ℕ) := by
    rw [Nat.card_Ioc, Nat.cast_sub hq]
  have hWeightedSumBound : ((q : ℝ) - (2 * radius8 : ℕ)) * sampledJetDimLoss g radius8 b (fun i => c.step (κ * ((i : ℝ) - radius8 - θ))) z ≤
      ∑ n ∈ Finset.Ioc (2 * radius8) q,
        ValuedLattice.dist2 ((shiftedJetFiltration (z.translate2 radius8) q).step (n : ℝ)) ((composeLeft c g hg hκ b radius8 θ q).step (n : ℝ)) := by
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [Finset.mem_Ioc] at hn
    exact hStepBound n (by omega) hn.2
  have hSubMassEqQ : AuxiliaryTheory.mass2 (M.Sub (Fin q)) = q := by
    rw [FiniteRankModel.lattice_unitDim_pi, hM]
    simp
  calc _ ≤ _ := hWeightedSumBound
    _ ≤ _ := hsum
    _ ≤ √(AuxiliaryTheory.mass2 (M.Sub (Fin q))) * dist (shiftedJetFiltration (z.translate2 radius8) q) (composeLeft c g hg hκ b radius8 θ q) := hint.2
    _ = _ := by rw [hSubMassEqQ]

end ZetaTheory.Probabilistic.JetComparison
