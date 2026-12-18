/- Reading edition
Proves squared-norm bounds for stacked approximants, box sums in complete CAT(0) cone
metric spaces, and box entropies, then combines them to bound the squared norms of lifted
approximants and paired partition elements.
-/

module
public import P.Zeta.R.ReweightedShearedBoxFamily
public import P.Zeta.O.OppositeCellStability
public import P.Zeta.P.PositiveScaleStackEnergyBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.StackedAndPartitionNormBounds

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta ZetaTheory.IsAdmissibleZeta.GradedFamilies2

theorem self_pairing_le_mul_log_ratio {m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile m a) (h1 : ∀ j μ, a j μ ≤ 1) {lo hi : ℝ}
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hs : ∀ j μ, a j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) :
    crossEnergy n a a ≤ m * Real.log (hi / lo) := by
  have hL : 0 ≤ Real.log (hi / lo) := Real.log_nonneg (by rw [le_div_iff₀ hlo]; linarith)
  have key : ∀ j, ∫ μ in Set.Ioi (0 : ℝ), (a j μ : ℝ) * a j μ / μ ≤ Real.log (hi / lo) := by
    intro j
    have hg : Integrable ((Set.Icc lo hi).indicator fun μ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
      refine (IntegrableOn.integrable_indicator ?_ measurableSet_Icc).restrict
      exact (continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc lo hi) =>
        (ne_of_gt (lt_of_lt_of_le hlo hμ.1))).integrableOn_Icc
    calc ∫ μ in Set.Ioi (0 : ℝ), (a j μ : ℝ) * a j μ / μ
        ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Icc lo hi).indicator (fun μ => μ⁻¹) μ := by
          refine integral_mono_of_nonneg ?_ hg ?_
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            exact div_nonneg (mul_nonneg (a j μ).2 (a j μ).2) (le_of_lt hμ)
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            by_cases h : a j μ = 0
            · simp only [h, NNReal.coe_zero, zero_mul, zero_div]
              exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (le_trans hlo.le hx.1)) μ
            · dsimp only
              rw [Set.indicator_of_mem (show μ ∈ Set.Icc lo hi from hs j μ h)]
              have hμ0 : (0 : ℝ) < μ := hμ
              have hALeOne : (a j μ : ℝ) ≤ 1 := by exact_mod_cast h1 j μ
              rw [div_eq_mul_inv]
              calc (a j μ : ℝ) * a j μ * μ⁻¹ ≤ 1 * 1 * μ⁻¹ := by
                    gcongr
                _ = μ⁻¹ := by ring
      _ = Real.log (hi / lo) := by
          rw [setIntegral_indicator measurableSet_Icc,
            show Set.Ioi (0 : ℝ) ∩ Set.Icc lo hi = Set.Icc lo hi from
              Set.inter_eq_right.mpr fun μ hμ => lt_of_lt_of_le hlo hμ.1, integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le hlh, integral_inv_of_pos hlo (lt_of_lt_of_le hlo hlh)]
  have zero : ∀ j, m ≤ j → ∫ μ in Set.Ioi (0 : ℝ), (a j μ : ℝ) * a j μ / μ = 0 := by
    intro j hj
    simp [ha.2.2.2 j hj]
  unfold crossEnergy
  rcases le_or_gt n m with hnm | hmn
  · calc ∑ j ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (a j μ : ℝ) * a j μ / μ
        ≤ ∑ _j ∈ Finset.range n, Real.log (hi / lo) := Finset.sum_le_sum fun j _ => key j
      _ = n * Real.log (hi / lo) := by simp
      _ ≤ m * Real.log (hi / lo) := mul_le_mul_of_nonneg_right (by exact_mod_cast hnm) hL
  · rw [← Finset.sum_subset (Finset.range_mono hmn.le) fun j _ hj => zero j (by simpa using hj)]
    calc ∑ j ∈ Finset.range m, ∫ μ in Set.Ioi (0 : ℝ), (a j μ : ℝ) * a j μ / μ
        ≤ ∑ _j ∈ Finset.range m, Real.log (hi / lo) := Finset.sum_le_sum fun j _ => key j
      _ = m * Real.log (hi / lo) := by simp

theorem normFromZero_stack_sq_le {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} {m : ℕ} {lo hi : ℝ} (J : ∀ α, w.VanishingWeights sc (Q α) (st α))
    (hst : ∀ α, IsDecreasingProfile m (st α)) (h1 : ∀ α j μ, st α j μ ≤ 1)
    (hs : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) (hhi : hi ≤ 19 / 10 * lo) (hlo : 0 < lo) (hlh : lo ≤ hi)
    (he : 100 * sc.e * sc.T ≤ 1) (V : SampleDomain → Box Q) (hV : Uniform2 V) :
    norm2 ((StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y V) ^ 2 ≤ Fintype.card σ * ((m : ℝ) + 1) := by
  have hBc := (nondegenerate_family_iff (E := fun α ω => V ω α)).1 hV
  have hYMem : ∀ α, (J α).toRationalApproximantFamily.toStructuralData.Y (fun o => V o α) ∈ stabilizerSlice w.A (fun o => V o α) :=
    fun α => ⟨(J α).toRationalApproximantFamily.toStructuralData.fix _ (hBc.1 α), (J α).toRationalApproximantFamily.toStructuralData.mean _ (hBc.1 α)⟩
  have P : norm2 ((StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y V) ^ 2 =
      ∑ α, norm2 ((J α).toRationalApproximantFamily.toStructuralData.Y fun o => V o α) ^ 2 := by
    rw [← inner_self]
    simp only [← inner_self]
    exact PrimePowerApproximation.IndependentSums.gram_boxSum_of_indep hBc.2 hYMem hYMem
  have hLogRatioLe : Real.log (hi / lo) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos (lt_of_lt_of_le hlo hlh) hlo)
    have h2 : hi / lo ≤ 19 / 10 := by rw [div_le_iff₀ hlo]; linarith
    linarith
  have hNormSqLe : ∀ α, norm2 ((J α).toRationalApproximantFamily.toStructuralData.Y fun o => V o α) ^ 2 ≤ (m : ℝ) + 1 := by
    intro α
    have e1 : norm2 ((J α).toRationalApproximantFamily.toStructuralData.Y fun o => V o α) ^ 2 - crossEnergy sc.n (st α) (st α) ≤
        100 * sc.e * sc.T := (abs_le.1 (ZeroEstimates.Setup2.VanishingWeights.normSq_sub_crossEnergy_le w (J α) (hBc.1 α))).2
    have e2 := self_pairing_le_mul_log_ratio (n := sc.n) (hst α) (h1 α) hlo hlh (hs α)
    have hMLogLe : (m : ℝ) * Real.log (hi / lo) ≤ m := by
      have := mul_le_mul_of_nonneg_left hLogRatioLe (Nat.cast_nonneg (α := ℝ) m)
      linarith
    linarith
  rw [P]
  calc ∑ α, norm2 ((J α).toRationalApproximantFamily.toStructuralData.Y fun o => V o α) ^ 2 ≤ ∑ _α : σ, ((m : ℝ) + 1) :=
        Finset.sum_le_sum fun α _ => hNormSqLe α
    _ = Fintype.card σ * ((m : ℝ) + 1) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem normFromZero_box_sq_le {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (x y : X) :
    norm2 (x ⊞₂ y) ^ 2 ≤ 2 * norm2 x ^ 2 + 2 * norm2 y ^ 2 := by
  rw [normOf_box_sq]
  have h := le_abs_self (pairing2 x y)
  have h' := abs_inner_le_norm_mul_norm x y
  nlinarith [sq_nonneg (norm2 x - norm2 y)]

theorem entropy_box_eq_sum_log {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ} [∀ α, NeZero (Q α)] {B : SampleDomain → Box Q}
    (hB : Uniform2 B) : H B = ∑ α, Real.log (Q α) := by
  rw [Uniform2.H hB, Fintype.card_pi]
  simp only [ZMod.card]
  push_cast
  exact Real.log_prod fun α _ => Nat.cast_ne_zero.mpr (NeZero.ne (Q α))

theorem normFromZero_sq_lifted_and_partition (hS : BandApproximantExists) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi → 1 ≤ lo →
    ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (B' : SampleDomain → Box Q) (Z : SampleDomain → Box N), Uniform2 (pair2 B' Z) →
      norm2 ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u).Y (fun o => liftAdd (B' o) (Z o))) ^ 2 ≤
              4 * Fintype.card σ * (m + Θ + 1) ∧
        norm2 ((reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y (pair2 B' Z)) ^ 2 ≤ 4 * Fintype.card σ * (m + Θ + 1) ∧
        norm2 (partitionValue w.A.toEquivariantModel (restrictLower e Z) ⊞₂ partitionValue w.A.toEquivariantModel (restrictLower e B')) ^ 2 ≤
          4 * Fintype.card σ * (m + Θ + 1) := by
  refine ⟨2, fun c hc w sc g hR _ => ?_⟩
  intro Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ H hCS lo hi hsupp hhi hlh hOneLeLo Θ hmLeTheta hLogQLeTheta J u _ B' Z hPairNondeg
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have he : 100 * sc.e * sc.T ≤ 1 := by
    have h1 : sc.e ≤ (sc.T ^ c)⁻¹ := hR.1.1
    have h2 : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ (by linarith) hc
    have h3 : (sc.T ^ c)⁻¹ ≤ (sc.T ^ 2)⁻¹ := inv_anti₀ (by positivity) h2
    have h4 : sc.e * sc.T ≤ sc.T⁻¹ := by
      calc sc.e * sc.T ≤ (sc.T ^ 2)⁻¹ * sc.T := mul_le_mul_of_nonneg_right (h1.trans h3) hTPos.le
        _ = sc.T⁻¹ := by field_simp
    have h5 : sc.T⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hT
    linarith
  have hCardSigmaNonneg : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hThetaNonneg : 0 ≤ Θ := le_trans (Nat.cast_nonneg _) hmLeTheta
  have hlo : (0 : ℝ) < lo := by linarith
  have hX1 : Uniform2 fun o => liftAdd (B' o) (Z o) := Uniform2.comp hPairNondeg shiftAdd_isBalanced
  have hV : Uniform2 fun o => e.shearMatrix u (liftAdd (B' o) (Z o)) := Uniform2.comp hX1 (e.shear_matrix_balanced u)
  have hNormSqLe2 : norm2 ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u).Y (fun o => liftAdd (B' o) (Z o))) ^ 2 ≤
      Fintype.card σ * ((m : ℝ) + 1) :=
    normFromZero_stack_sq_le J hCS.toBoundedStep hCS.le_one hsupp hhi hlo hlh he _ hV
  have hB' : Uniform2 B' := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_fst_of_pair hPairNondeg
  have hZNondeg : Uniform2 Z := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_snd_of_pair hPairNondeg
  have hQs : ∑ α, Real.log (Q α) ≤ Fintype.card σ * Θ := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, Θ := Finset.sum_le_sum fun α _ => hLogQLeTheta α
      _ = Fintype.card σ * Θ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hLogNLe : ∀ α, Real.log (N α) ≤ Real.log (Q α) := by
    intro α
    have hNPos : (0 : ℝ) < N α := Nat.cast_pos.mpr (NeZero.pos _)
    have hOneLeTPow : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ (by linarith)
    have := hCS.alphaProductBound α
    exact Real.log_le_log hNPos (by nlinarith)
  have hSumLogLe : ∑ α, Real.log (N α) ≤ Fintype.card σ * Θ :=
    (Finset.sum_le_sum fun α _ => hLogNLe α).trans hQs
  have hNormSqLe3 : norm2 (partitionValue w.A.toEquivariantModel B') ^ 2 ≤ Fintype.card σ * Θ := by
    rw [normFromZero_partitionElement_sq hB'.1, entropy_box_eq_sum_log hB']
    exact hQs
  have hp1 := mul_nonneg hCardSigmaNonneg (Nat.cast_nonneg (α := ℝ) m)
  have hp2 := mul_nonneg hCardSigmaNonneg hThetaNonneg
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  ·
    have hsum := normFromZero_box_sq_le ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u).Y (fun o => liftAdd (B' o) (Z o)))
      ((1 : ℝ≥0) • partitionValue w.A.toEquivariantModel B')
    rw [one_smul] at hsum
    have hY : (reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y (pair2 B' Z) =
        (shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u).Y (fun o => liftAdd (B' o) (Z o)) ⊞₂
          (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel B' := rfl
    rw [hY, one_smul]
    linarith
  ·
    have hDetermined : determinedBy (restrictLower e Z) Z := fun ω ω' h => by
      funext x
      simp only [restrictLower, h]
    have hfB : determinedBy (restrictLower e B') B' := fun ω ω' h => by
      funext x
      simp only [restrictLower, h]
    have h1 : norm2 (partitionValue w.A.toEquivariantModel (restrictLower e Z)) ^ 2 ≤ Fintype.card σ * Θ := by
      rw [normFromZero_partitionElement_sq (Loc.of_determined hZNondeg.1 hDetermined)]
      exact (entropy_le_of_measurable hZNondeg.1 hDetermined).trans (by rw [entropy_box_eq_sum_log hZNondeg]; exact hSumLogLe)
    have h2 : norm2 (partitionValue w.A.toEquivariantModel (restrictLower e B')) ^ 2 ≤ Fintype.card σ * Θ := by
      rw [normFromZero_partitionElement_sq (Loc.of_determined hB'.1 hfB)]
      exact (entropy_le_of_measurable hB'.1 hfB).trans (by rw [entropy_box_eq_sum_log hB']; exact hQs)
    have h3 := normFromZero_box_sq_le (partitionValue w.A.toEquivariantModel (restrictLower e Z)) (partitionValue w.A.toEquivariantModel (restrictLower e B'))
    linarith

end ZetaTheory.IsAdmissibleZeta.StackedAndPartitionNormBounds
