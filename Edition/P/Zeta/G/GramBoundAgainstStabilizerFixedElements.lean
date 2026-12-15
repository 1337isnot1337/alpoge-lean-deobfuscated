/- Reading edition
Bounds a transformed Gram pairing against a bounded flat element fixed by a stabilizer
when approximate reductions are jointly nondegenerate with the stabilizing map.
-/

module

public import P.Zeta.J.JointLiftingToTopModulus
public import P.Zeta.F.FlatStabilizerGramEstimate
public import P.Zeta.R.ReductionAndDisjointSupportEstimates

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem gram_comm6 {X : Type*} [MetricSpace X] [MetricCone X] (x y : X) : pairing2 x y = pairing2 y x := by
  simp only [pairing2, dist_comm]
  ring

private theorem card_mul_log_top_le2 (E : ZeroDensityData2 L) (hE : E.withinBounds 7) :
    (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) ≤ E.sc.T := by
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hZPos : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.hundred_le
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.p.1.P.prop.one_lt.le
  have hP0 : (0 : ℝ) < (E.P : ℝ) := lt_of_lt_of_le one_pos hP1
  have htop : ((E.top : ℕ) : ℝ) = (E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by simp [ZeroDensityData2.top]
  rw [htop, Real.log_pow]
  have hCardMulLogPLeLogZ : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos hP0 _) E.pow_le
  have hLogZLeZ : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos hZPos).trans (by linarith)
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hZLePow : E.Z ≤ E.Z ^ 6 := by
    calc E.Z = E.Z ^ 1 := (pow_one _).symm
      _ ≤ E.Z ^ 6 := pow_le_pow_right₀ hOneLeZ (by norm_num)
  calc (Fintype.card E.w.D : ℝ) * (⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ))
        = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := by
        apply mul_le_mul hceil (hCardMulLogPLeLogZ.trans hLogZLeZ) _ (by positivity)
        exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hP1)
    _ ≤ E.Z ^ 7 := by
        nlinarith [mul_nonneg (sub_nonneg.2 hZLePow) (by linarith : (0 : ℝ) ≤ E.Z - 1),
          mul_nonneg hZPos.le (by linarith [E.hundred_le] : (0 : ℝ) ≤ E.Z - 2)]
    _ ≤ E.sc.T := hE.2.1

theorem gram_le_of_fixed_and_approx_reduction : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r : ℕ) (a : ν → GaloisWeightFamily L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) (Ê : ν → SampleDomain → ResidueVector E.w.D (E.P ^ r)) {Γ : Type} [Fintype Γ]
      (V : SampleDomain → Γ) (z : E.w.W.M.F), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (m : ℝ) ≤ E.Z →
      (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.SizeParams m (a i) (q i)) → (∀ i, E.liftStable m r (E.Z ^ k')⁻¹ (a i)) →
      (∀ i, E.AdmissibleModulus m r (q i)) → E.jointlyNondegenerate X → Uniform2 (fun ω => ((fun i => Ê i ω), V ω)) →
      (∀ i, prob (fun ω => Ê i ω ≠ E.upper_companion r (X i) ω) ≤ E.sc.τ / 8) → E.IsFlatAt z → norm2 z ≤ E.Z ^ κ → Invariant2 V z →
      pairing2 (E.S.reduce2 (E.combinedOutput a q X)) (E.S.reduce2 z) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, hKPrimeBound⟩ := dist_mapRefl_gatheredSum_of_agree (L := L) κ (k + κ + 1)
  obtain ⟨c₂, hST⟩ := FlatFixedEstimates.gram_transfer_flat_fixed_le (L := L) κ (k + 1)
  refine ⟨k', max (max c₁ c₂) 7, ?_⟩
  intro E hE ν _ _ m r a q _ X Ê Γ _ V z hν _hm hr hSizeP hWeightCondition hContextValid hX hNondegE hAgree hz hzBound hzV
  have hBoundsFirst : E.withinBounds c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have hBoundsSecond : E.withinBounds c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have hESeven : E.withinBounds 7 := hE.mono (le_max_right _ _)
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hZPos : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.hundred_le
  have hRLeCeilZPowFive : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have h5 : (r : ℝ) ≤ E.Z ^ 5 := hr.trans (pow_le_pow_right₀ hOneLeZ (by norm_num))
    exact_mod_cast h5.trans (Nat.le_ceil _)
  obtain ⟨restrictedX, hResidueAux, hres⟩ := TopModulusLifting.exists_nondegenerate_family_lift E r hRLeCeilZPowFive Ê V hNondegE
  have hQLeTop : ∀ i, q i ≤ E.top := fun i => by
    rcases (hContextValid i).2.2 with h | h
    · exact le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))) h
    · exact h.le
  have hRAtTop : ∀ i, E.AdmissibleModulus m r E.top := fun i =>
    ⟨(hContextValid i).1.trans (by exact_mod_cast hQLeTop i), (hContextValid i).2.1.trans (hQLeTop i), Or.inr rfl⟩
  have hAAtTop : ∀ i, E.SizeParams m (a i) E.top := fun i => by
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := hSizeP i
    exact ⟨h1, h2, h3, h4, h5.trans (by exact_mod_cast hQLeTop i), card_mul_log_top_le2 E hESeven⟩
  haveI : ∀ i : ν, NeZero ((fun _ : ν => E.top) i) := fun _ => E.top_neZero
  have hXs : E.jointlyNondegenerate (q := fun _ : ν => E.top) restrictedX := Locality.nondegenerate_fst_of_pair (E := fun ω i => restrictedX i ω) (E' := V) hResidueAux
  have hCompanionDiffLeEighthTau : ∀ i, prob (fun o => E.upper_companion r (X i) o ≠ E.upper_companion r (restrictedX i) o) ≤ E.sc.τ / 8 := fun i => by
    rw [hres i]
    have he : (fun o => E.upper_companion r (X i) o ≠ Ê i o) = (fun o => Ê i o ≠ E.upper_companion r (X i) o) :=
      funext fun o => propext ne_comm
    rw [he]
    exact hAgree i
  have hdist := hKPrimeBound E hBoundsFirst m r a q (fun _ => E.top) X restrictedX hν hSizeP hAAtTop hWeightCondition hContextValid hRAtTop hX hXs hCompanionDiffLeEighthTau
  have hSTAtTop := hST E hBoundsSecond m a (fun _ => E.top) restrictedX V z hν hAAtTop hResidueAux hz hzV
  have hlip := abs_inner_sub_le_norm_mul_dist (E.S.reduce2 z) (E.S.reduce2 (E.combinedOutput a q X))
    (E.S.reduce2 (E.combinedOutput a (fun _ => E.top) restrictedX))
  have hDecompNormEq : norm2 (E.S.reduce2 z) = norm2 z := ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict (S := E.S) z
  have hκ : E.Z ^ κ * (E.Z ^ (k + κ + 1))⁻¹ = (E.Z ^ (k + 1))⁻¹ := by
    rw [show k + κ + 1 = κ + (k + 1) by ring, pow_add, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hZPos.ne'), one_mul]
  have hNormMulDistLe : norm2 (E.S.reduce2 z) * dist (E.S.reduce2 (E.combinedOutput a q X)) (E.S.reduce2 (E.combinedOutput a (fun _ => E.top) restrictedX)) ≤
      (E.Z ^ (k + 1))⁻¹ := by
    rw [hDecompNormEq, ← hκ]
    exact mul_le_mul hzBound hdist dist_nonneg (by positivity)
  have hfin : 2 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    have h1 : 0 < (E.Z ^ k)⁻¹ := by positivity
    have h2 : 2 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hZPos]
      linarith [E.hundred_le]
    nlinarith
  rw [gram_comm6] at hSTAtTop ⊢
  have h3 := (abs_le.mp hlip).2
  linarith

end ZetaTheory.ZeroDensityData2

end
