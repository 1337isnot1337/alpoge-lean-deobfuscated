/- Reading edition
Under RepresentationHypotheses and DepthWeightBounds, builds a ChainFrame from fresh
box noise. For a ChainFrame, weightList of length ≤ K.Q, and nonzero M with |M| ≤
exp(K.Q*K.J), picks prime q ∤ M and m giving PrimeStepConditions and hasSmallPairing.
-/

import P.ExplicitBounds.C.ChainIndexWeightsAndShears
import P.ExplicitBounds.A.ApproximateMoveCompositionAndShears
import P.Auxiliary.L.LocalLawsAndBoxCouplings

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds.PrimeFrameApproximation
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone ArithmeticCore
open ArithmeticCore.G (WittCoordinateIndex)

variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : ScaleParameters d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem approxProductUniform_zero_of_supported {β : Type} [Fintype β] {V : β → IntRandomVariable} {w : β → ℝ}
    {I : Finset CoordSlot} (h : SupportedProductUniform V w I) : ApproxProductUniform V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, total_variation_self])⟩

private theorem ScaleParameters.ScaleInequalities.baseScale_add_maxLogPrime_le_step (hK : K.ScaleInequalities) :
    K.scaleSq + K.level.logPrimeUpperBound ≤ K.chainSpacing := by
  have h1 := hK.scaleWidthBound.2.2.1
  have h2 := hK.hundred_mul_div_q_pow_le hK.j_pos.le (show 13 < 60 by norm_num)
  have h3 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.j_pos.le (hK.q_pow_pos 60).le
  unfold ScaleParameters.chainSpacing
  linarith

theorem ScaleParameters.RepresentationHypotheses.nonempty_chainRealization (h : K.RepresentationHypotheses)
    (hs : DepthWeightBounds K dep τ) : Nonempty (ChainFrame K dep τ) := by
  have hN := h.numerical_bounds
  obtain ⟨leftNoise, I₁, -, hFirstSpec⟩ := exists_fresh_box_noise (∅ : Finset CoordSlot) (extendedFrameSize K dep ∘ Sum.inl)
  obtain ⟨rightNoise, I₂, hdisj, hSecondSpec⟩ := exists_fresh_box_noise I₁ (extendedFrameSize K dep ∘ Sum.inr)
  have hInlZero := box_law_add_noise leftNoise (extendedFrameSize K dep ∘ Sum.inl) 0 0 rightNoise
      (fun _ _ => 0)
    (extendedFrameSize K dep ∘ Sum.inr) (fun _ => 0) I₁ I₂ hSecondSpec hdisj (by intro b x y h; rfl) hFirstSpec.1
    (approxProductUniform_zero_of_supported hFirstSpec) (fun _ => le_rfl) (by simp [prob])
  have hElimZero : ApproxProductUniform (Sum.elim leftNoise rightNoise) (extendedFrameSize K dep) 0 := by
    convert hInlZero using 1
    all_goals first
      | (funext x ω; cases x <;> simp)
      | (funext x; cases x <;> rfl)
      | simp
  have hEndpointUniform := box_law_restrict _ _ _ hElimZero ⟨_, embed_injective hs⟩
  obtain ⟨y₀, -, hy₀, -⟩ := h.smallRepresentatives (Sum.elim leftNoise rightNoise ∘ Sum.inl)
    (extendedFrameSize K dep ∘ Sum.inl) (chainWeight K dep τ)
    (fun x => ⟨(scaleAt_mem_sizes_and_ge_base hN _).1,
      box_law_coord _ _ _ (box_law_restrict _ _ _ hElimZero ⟨Sum.inl,
          Sum.inl_injective⟩) x⟩)
    (card_indexTypes_le_pow hN hs).2.1 (total_weights_le_pow hN hs).1
  obtain ⟨yp, hypMem, hyp, -⟩ := h.smallRepresentatives (Sum.elim leftNoise rightNoise) (extendedFrameSize K dep)
    (stepWeight K dep τ)
        (fun x => ⟨(scaleAt_mem_sizes_and_ge_base hN x).1, box_law_coord _ _ _ hElimZero x⟩)
    (card_indexTypes_le_pow hN hs).1 (total_weights_le_pow hN hs).2.1
  choose Θ hΘ using fun ω => h.smallRepresentatives (Sum.elim leftNoise rightNoise ∘ endpointIndex K dep τ)
    (extendedFrameSize K dep ∘ endpointIndex K dep τ) (matchedEndpointWeight K dep τ ω)
    (fun x => ⟨(scaleAt_mem_sizes_and_ge_base hN _).1, box_law_coord _ _ _ hEndpointUniform x⟩)
    (card_indexTypes_le_pow hN hs).2.2 ((total_weights_le_pow hN hs).2.2 ω)
  have hw : ∀ x : ExtendedFrameIndex K dep × Fin n, x.1 ∉ Set.range Sum.inl →
      baseWeight2 K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ hx
    · exact absurd ⟨x, rfl⟩ hx
    · rfl
  exact ⟨{
    I := I₁
    I' := I₂
    Z := Sum.elim leftNoise rightNoise
    y₀ := y₀
    yp := yp
    Θ := Θ
    hDisjoint7 := hdisj
    leftDepends := fun x => hFirstSpec.1 x
    rightDepends := fun x => hSecondSpec.1 x
    hCoordFamily := hElimZero
    approxUniform := hEndpointUniform
    leftRepresents := hy₀
    baseRepresents := hy₀.extend_by_zero hN Sum.inl_injective (fun _ _ => rfl) hw
    stepRepresents := ⟨hypMem, hyp⟩
    extRepresents := fun ω => (hΘ ω).2.1
    extendRepresents := fun ω => (hΘ ω).2.1.extend_by_zero hN (embed_injective hs)
      (extTargetWeight_embed_and_outside ω).1 (extTargetWeight_embed_and_outside ω).2 }⟩

private theorem ChainFrame.chainStep_transition_valid (hK : K.ScaleInequalities) (hs : DepthWeightBounds K dep τ)
    (R : ChainFrame K dep τ) (β : WittCoordinateIndex dep) (i : ℕ) (hi : i + 1 ≤ chainLength2 K τ (G.WittCoordinateIndex.slot β)) :
    K.ShearConditions R.Z (extendedFrameSize K dep) (chainIndex K dep β (i + 1)) (chainIndex K dep β i)
      (stepWeight K dep τ) R.yp := by
  have hi1 : i + 1 ≤ K.Q ^ 13 + 1 := hi.trans (stepCount_bounds hs _).2.1
  have hiLe : i ≤ K.Q ^ 13 + 1 := i.le_succ.trans hi1
  refine ⟨R.hCoordFamily, fun δ => (scaleAt_mem_sizes_and_ge_base hK δ).2, (card_indexTypes_le_pow hK hs).1, ?_, ?_,
    R.stepRepresents.1, R.stepRepresents.2, ?_, (total_weights_le_pow hK hs).2.1⟩
  · intro he
    have := (chainIndex_injective_on_le hi1 hiLe he).2
    omega
  · rw [scaleAt_chainIndex β hiLe, scaleAt_chainIndex β hi1]
    have h1 := hK.baseScale_add_maxLogPrime_le_step
    have h2 := hK.scaleWidthBound.2.1
    push_cast
    linarith
  · have e1 : (fun j => stepWeight K dep τ (chainIndex K dep β (i + 1), j)) =
        depthWeight (G.WittCoordinateIndex.digitDepth β) (i + 1) := funext (stepWeight_chainIndex hs β hi)
    have e0 : (fun j => stepWeight K dep τ (chainIndex K dep β i, j)) =
        depthWeight (G.WittCoordinateIndex.digitDepth β) i := funext (stepWeight_chainIndex hs β (i.le_succ.trans hi))
    rw [e1, e0]
    exact stepProfile_succ_interlacingTails hs β i

theorem ScaleParameters.RepresentationHypotheses.exists_good_prime_and_mult (h : K.RepresentationHypotheses) (hs : DepthWeightBounds K dep τ)
    (R : ChainFrame K dep τ) (weightList : List (ι → ℝ≥0)) (M : ℤ) (hWeightListLen : weightList.length ≤ K.Q)
    (hM : M ≠ 0) (hAbsLeExp : |(M : ℝ)| ≤ Real.exp (K.Q * K.J)) :
    ∃ (q : Nat.Primes) (m : ℕ), PrimeStepConditions R q m ∧ ¬ ((q : ℕ) : ℤ) ∣ M ∧
      ∀ ω ∈ weightList, R.hasSmallPairing q ω := by
  obtain ⟨-, -, -, transfer, -⟩ := TowerApproximation2.general_approximation_statements
  have hN := h.numerical_bounds
  have hμ := hN.mu_nonneg
  have hLevelUniv := all_but_few_finset_forall K.level (Finset.univ : Finset (ChainPosition K dep)) K.μ
    (fun x P => (x.2 : ℕ) + 1 ≤ chainLength2 K τ (G.WittCoordinateIndex.slot x.1) → ∀ m : ℕ,
      m * Real.log (P : ℕ) + extendedFrameSize K dep (chainIndex K dep x.1 x.2) + K.scaleSq ≤
        extendedFrameSize K dep (chainIndex K dep x.1 ((x.2 : ℕ) + 1)) →
      m * Real.log (P : ℕ) ≤ K.J → realizesMove (A := A) (q := P) R.Z
        ((A.pl P).centeredLift ((m : ℝ≥0) • R.yp))
        (fun v => Function.update v (chainIndex K dep x.1 ((x.2 : ℕ) + 1))
          (v (chainIndex K dep x.1 ((x.2 : ℕ) + 1)) + ((P : ℕ) : ℤ) ^ m * v (chainIndex K dep x.1 x.2)))
        (K.π / (K.Q : ℝ) ^ 20) (m * K.levelLambdaDivPow 59))
    fun x _ => by
      by_cases hx : (x.2 : ℕ) + 1 ≤ chainLength2 K τ (G.WittCoordinateIndex.slot x.1)
      · exact all_but_few_mono K.level _ _ _ _
          (h.realizes_prime_power_shear (R.chainStep_transition_valid hN hs x.1 x.2 hx)) le_rfl
          fun P _ hP _ => hP
      · exact all_but_few_mono K.level 0 _ _ _
          (all_but_few_zero_of_forall K.level _ fun P _ hP => absurd hP hx) hμ fun P _ hP => hP
  have hy₀ : K.level.IsBoundedFiniteIntegerStep (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) :=
    (R.baseRepresents.1.natCast_smul hN (K.Q ^ 24)).low hN
      (by rw [mul_one]; exact Nat.pow_le_pow_right (by have := hN.Q_lower_bound; omega) (by norm_num))
  have hLevelSet := all_but_few_finset_forall K.level weightList.toFinset K.level.degreeErrorBudget
    (fun ω P => A.localBoxDefect P (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.level.η)
    fun ω _ => all_but_few_mono K.level _ _ _ _
      (transfer K.level _ _ hy₀ ((R.extRepresents ω).1.low hN (hN.one_le_q_pow_nat 60))) le_rfl
      fun P _ hP => hP.1
  have hLevelBound := all_but_few_not_dvd K.level M (K.Q * K.J) hM (by simpa [Int.cast_abs] using hAbsLeExp)
  have hLevelTrans := all_but_few_and K.level _ _ _ _ (all_but_few_and K.level _ _ _ _ hLevelUniv hLevelSet) hLevelBound
  have hU : ((Finset.univ : Finset (ChainPosition K dep)).card : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    rw [Finset.card_univ]; exact_mod_cast (card_indexTypes_le_pow hN hs).2.1
  have hQLePow : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    simpa using hN.q_pow_mono (show 1 ≤ 15 by norm_num)
  have hC : (weightList.toFinset.card : ℝ) ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by exact_mod_cast (List.toFinset_card_le weightList).trans hWeightListLen) hQLePow
  have hQJLeMu : (K.Q : ℝ) * K.J ≤ K.μ :=
    (mul_le_mul_of_nonneg_right (by simpa using hN.q_pow_mono (show 1 ≤ 20 by norm_num))
      hN.j_pos.le).trans hN.q_pow_twenty_mul_j_le_mu
  have h2 : (2 : ℝ) * K.μ ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    mul_le_mul_of_nonneg_right (by linarith [hN.hundred_le_q_real]) hμ
  have hMulMu := mul_le_mul_of_nonneg_right hU hμ
  have hMulChain := mul_le_mul hC hN.budgetBounds.2.1 hN.budgetBounds.1 (hN.q_pow_pos 15).le
  have hPowMulLe := mul_le_mul_of_nonneg_right (hN.hundred_mul_q_pow_le_real (show 15 < 60 by norm_num)) hμ
  have hPowMulNonneg : 0 ≤ (K.Q : ℝ) ^ 15 * K.μ := mul_nonneg (hN.q_pow_pos 15).le hμ
  obtain ⟨q, hq, ⟨hqShear, hqPairing⟩, hqNotDvdM, -⟩ :=
    exists_of_all_but_few K.level _ _ hLevelTrans (hN.lt_prime_card_of_le_budget (by linarith))
  have hlq : Real.log (q : ℕ) ≤ K.level.logPrimeUpperBound := (K.level.primeBounds q hq).2
  have hLogQPos : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have hGrowth := hN.baseScale_add_maxLogPrime_le_step
  have hWidthNonneg := hN.scaleWidthBound.2.1
  have hzJ := hN.scaleWidthBound.2.2.1
  have hLeJ : K.chainSpacing ≤ K.J := div_le_self hN.j_pos.le (hN.one_le_q_pow_real 13)
  set m := ⌊(K.chainSpacing - K.scaleSq) / Real.log (q : ℕ)⌋₊
  have hpos : 0 ≤ (K.chainSpacing - K.scaleSq) / Real.log (q : ℕ) :=
    div_nonneg (by linarith) hLogQPos.le
  have hhi : (m : ℝ) * Real.log (q : ℕ) ≤ K.chainSpacing - K.scaleSq :=
    (le_div_iff₀ hLogQPos).1 (Nat.floor_le hpos)
  have hlo : K.chainSpacing - K.scaleSq < ((m : ℝ) + 1) * Real.log (q : ℕ) :=
    (div_lt_iff₀ hLogQPos).1 (Nat.lt_floor_add_one _)
  have hmPos : 0 < m := Nat.floor_pos.2 ((one_le_div hLogQPos).2 (by linarith))
  refine ⟨q, m, ⟨hq, hmPos, by linarith, hhi, fun β i hi => ?_⟩, hqNotDvdM,
    fun ω hω => hqPairing ω (List.mem_toFinset.2 hω)⟩
  have hi1 : i < K.Q ^ 13 + 1 := Nat.lt_of_succ_le (hi.trans (stepCount_bounds hs _).2.1)
  have hSumLe : (m : ℝ) * Real.log (q : ℕ) + extendedFrameSize K dep (chainIndex K dep β i) + K.scaleSq ≤
      extendedFrameSize K dep (chainIndex K dep β (i + 1)) := by
    rw [scaleAt_chainIndex β hi1.le, scaleAt_chainIndex β hi1]
    push_cast
    linarith
  exact hqShear ⟨β, ⟨i, hi1⟩⟩ (Finset.mem_univ _) hi _ hSumLe (by linarith [hN.scaleWidthBound.1])

end ArithBounds.PrimeFrameApproximation
