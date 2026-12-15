/- Reading edition
Proves that a holomorphic function bounded by a weighted power of squared distance on a
dense set vanishes to order μ at the base point.
-/

import P.GeometricBounds.T.TowerVolumeArgumentCore

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.Core.VanishingFromBound
open Hyperbolic2 (ComplexVec normSq2)

variable {X : Type} [TopologicalSpace X]

private lemma sum_norm_sq_le_card_mul_norm_sq {N : ℕ} (v : ComplexVec N) : normSq2 v ≤ N * ‖v‖ ^ 2 := by
  unfold normSq2
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    _ = N * ‖v‖ ^ 2 := by simp

theorem vanishes_at_of_weighted_bound (hS : BranchedDomainBasicProperties) {N : ℕ} {U : BranchedDomain X N} (hU : U.IsFiniteCover) {D : Set X}
    (hD : U.Ω ⊆ closure D) (hDSub : D ⊆ U.Ω) {x₀ : X} (hx₀ : x₀ ∈ U.Ω) {g e : X → ℂ} (hg : U.IsRegularAlong g)
    (he : U.IsRegularAlong e) (he1 : e x₀ = 1) {Λ : X → ℝ} (hΛ : ContinuousOn Λ U.Ω) {C : ℝ} (μ : ℕ)
    (hb : ∀ w ∈ D, ‖g w‖ ^ 2 ≤ C * Real.exp (Λ w) * (normSq2 (U.p w - U.p x₀) + ‖1 - e w‖ ^ 2) ^ μ) :
    U.VanishesAt2 g x₀ μ := by
  obtain ⟨hpc, -, -, hChartProp, hRegular, hcont, -, -⟩ := hS N X U hU
  obtain ⟨O, σ, hσ, hX0Mem, hSectionEq, hdiff⟩ := (hRegular e).1 he x₀ hx₀
  set pZero := U.p x₀
  have hDiffAtP0 : DifferentiableAt ℂ (e ∘ σ) pZero := hdiff.differentiableAt (hσ.1.mem_nhds hX0Mem)
  obtain ⟨K, hK⟩ := hDiffAtP0.hasFDerivAt.isBigO_sub.bound
  have htend : Tendsto U.p (𝓝[U.Ω] x₀) (𝓝 pZero) := hpc x₀ hx₀
  have h1 : ∀ᶠ w in 𝓝[U.Ω] x₀, ‖e (σ (U.p w)) - e (σ pZero)‖ ≤ K * ‖U.p w - pZero‖ := htend.eventually hK
  have h2 : ∀ᶠ w in 𝓝[U.Ω] x₀, σ (U.p w) = w := by
    have := hChartProp O σ hσ pZero hX0Mem
    rwa [hSectionEq] at this
  have h3 : ∀ᶠ w in 𝓝[U.Ω] x₀, Λ w < Λ x₀ + 1 :=
    (hΛ x₀ hx₀).eventually (gt_mem_nhds (lt_add_one (Λ x₀)))
  set A : ℝ := max C 0 * Real.exp (Λ x₀ + 1) * (N + K ^ 2) ^ μ with hA
  have hANonneg : 0 ≤ A := by positivity
  have hloc : ∀ᶠ w in 𝓝[U.Ω] x₀, w ∈ D → ‖g w‖ ≤ Real.sqrt A * ‖U.p w - pZero‖ ^ μ := by
    filter_upwards [h1, h2, h3] with w hw1 hwEq6 hLamLt3 hwMem
    rw [hwEq6, hSectionEq, he1] at hw1
    have hOneSubLe : ‖1 - e w‖ ^ 2 ≤ K ^ 2 * ‖U.p w - pZero‖ ^ 2 := by
      rw [norm_sub_rev, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hw1 2
    have hsum : normSq2 (U.p w - pZero) + ‖1 - e w‖ ^ 2 ≤ (N + K ^ 2) * ‖U.p w - pZero‖ ^ 2 := by
      have := sum_norm_sq_le_card_mul_norm_sq (U.p w - pZero)
      nlinarith
    have hnn : 0 ≤ normSq2 (U.p w - pZero) + ‖1 - e w‖ ^ 2 :=
      add_nonneg (Finset.sum_nonneg fun i _ => by positivity) (by positivity)
    have hPowBound2 : (normSq2 (U.p w - pZero) + ‖1 - e w‖ ^ 2) ^ μ ≤ (N + K ^ 2) ^ μ * (‖U.p w - pZero‖ ^ μ) ^ 2 := by
      calc _ ≤ ((N + K ^ 2) * ‖U.p w - pZero‖ ^ 2) ^ μ := pow_le_pow_left₀ hnn hsum μ
        _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 μ]
    have hExpLe : Real.exp (Λ w) ≤ Real.exp (Λ x₀ + 1) := Real.exp_le_exp.2 hLamLt3.le
    have hsq : ‖g w‖ ^ 2 ≤ A * (‖U.p w - pZero‖ ^ μ) ^ 2 := by
      calc ‖g w‖ ^ 2 ≤ C * Real.exp (Λ w) * (normSq2 (U.p w - pZero) + ‖1 - e w‖ ^ 2) ^ μ := hb w hwMem
        _ ≤ max C 0 * Real.exp (Λ w) * (normSq2 (U.p w - pZero) + ‖1 - e w‖ ^ 2) ^ μ := by
          gcongr
          · exact le_max_left _ _
        _ ≤ max C 0 * Real.exp (Λ x₀ + 1) * ((N + K ^ 2) ^ μ * (‖U.p w - pZero‖ ^ μ) ^ 2) := by
          gcongr
        _ = A * (‖U.p w - pZero‖ ^ μ) ^ 2 := by rw [hA]; ring
    calc ‖g w‖ = Real.sqrt (‖g w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (A * (‖U.p w - pZero‖ ^ μ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt A * ‖U.p w - pZero‖ ^ μ := by
        rw [Real.sqrt_mul hANonneg, Real.sqrt_sq (by positivity)]
  obtain ⟨S, hS, hLocBound⟩ : ∃ S ∈ 𝓝[U.Ω] x₀, ∀ w ∈ S, w ∈ D → ‖g w‖ ≤ Real.sqrt A * ‖U.p w - pZero‖ ^ μ :=
    ⟨_, hloc, fun w hw => hw⟩
  obtain ⟨t, ht, hxt, htS⟩ := mem_nhdsWithin.1 hS
  refine ⟨Real.sqrt A, ?_⟩
  filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (ht.mem_nhds hxt)) self_mem_nhdsWithin] with z hz
  obtain ⟨hzt, hzMemD⟩ := hz
  have hZClosureInter : z ∈ closure (t ∩ D) := ht.inter_closure ⟨hzt, hD hzMemD⟩
  have hInterSubset : t ∩ D ⊆ U.Ω := fun w hw => hDSub hw.2
  have hNormGCont : ContinuousWithinAt (fun w => ‖g w‖) (t ∩ D) z :=
    ((hcont g hg z hzMemD).norm).mono hInterSubset
  have hBoundCont : ContinuousWithinAt (fun w => Real.sqrt A * ‖U.p w - pZero‖ ^ μ) (t ∩ D) z :=
    (((((hpc z hzMemD).sub continuousWithinAt_const).norm).pow μ).const_smul (Real.sqrt A)).mono hInterSubset
  exact ContinuousWithinAt.closure_le hZClosureInter hNormGCont hBoundCont fun w hw => hLocBound w (htS ⟨hw.1, hInterSubset hw⟩) hw.2

end ArithmeticCore.MilnorWood2.Core.VanishingFromBound
