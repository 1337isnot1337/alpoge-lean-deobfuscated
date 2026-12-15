/- Reading edition
Defines a smooth logarithmic band window cut between scales m·wd and m²·wd and proves its
nonnegativity, measurability, bounded support and leaf truncation bounds, ending with a
squared distance bound by an integral.
-/

module
public import P.AuxiliaryBounds.P.PrimeWeightRegimeAndThresholdSums
public import P.AuxiliaryBounds.T.TentBumpAndIteratedShaving
public import P.AuxiliaryBounds.I.IntegerApproximationMonotonicity
public import P.AuxiliaryBounds.C.CutOutDistanceIntegralBounds
public import P.ZeroEstimates.L.LogarithmicMollifierWindowEstimates
public import P.AuxiliaryBounds.S.SingleLayerConeIdentities
public import P.ZeroEstimates.C.ClampedRampPartition
public import P.ZeroEstimates.S.SampledWindowPositivityAndSupport
public import P.AuxiliaryBounds.B.BandIndicatorProfileIdentities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ZeroEstimates.LogBandWindow
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

def exists_level_mem (g : ExtendedGridPoint) (L m : ℕ) (x : ℝ) : ℤ := ⌊Real.log (x / (g.scaledLevel2 L / 2)) / ((m : ℝ) ^ 40)⁻¹⌋

def logBandWindow (g : ExtendedGridPoint) (L m : ℕ) (ℓ wd : ℝ) : ℝ → ℝ :=
  logWindowWeight (fun x => (iteratedShave (200 * ℓ) (tentBumpNN (1 / 20)) x : ℝ)) (1 / 20) ((m : ℝ) ^ 40)⁻¹
    (g.scaledLevel2 L / 2) (exists_level_mem g L m (m * wd)) (exists_level_mem g L m ((m : ℝ) ^ 2 * wd))

theorem logBandWindow_of_nonpos (g : ExtendedGridPoint) (L m : ℕ) (ℓ wd : ℝ) {μ : ℝ} (hμ : μ ≤ 0) :
    logBandWindow g L m ℓ wd μ = 0 := by
  simp [logBandWindow, logWindowWeight, not_lt.mpr hμ]

theorem has_of_modulus_eq {w : Setup2} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] {B e : ℝ} (hq : q = q') (h : w.Has2 ω S n a q B e) : w.Has2 ω S n a q' B e := by
  subst hq
  exact h

theorem nondegenerate_equiv_comp {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E : SampleDomain → Γ} (hE : Uniform2 E)
    (e : Γ ≃ Δ) : Uniform2 fun o => e (E o) := by
  obtain ⟨⟨I, hI⟩, hp⟩ := hE
  refine ⟨⟨I, fun x y hxy => by simp only [hI hxy]⟩, fun c => ?_⟩
  have h1 : (fun o => e (E o) = c) = fun o => E o = e.symm c := by
    funext o; exact propext (e.eq_symm_apply).symm
  rw [h1, hp, Fintype.card_congr e]

theorem has_reindex_equiv {w : Setup2} {ω : PrimeWeights2} {S : ℝ} {n A : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] (indexEquiv2 : σ ≃ Fin A × Fin A) {s : Nat.Primes → Fin A × Fin A → ℕ → ℝ → ℝ≥0}
    (hst : HasUniformProfileBounds ω S n s) {q : σ → ℕ} [∀ x, NeZero (q x)] {B e : ℝ}
    (h : w.Has2 ω S n s (fun p => q (indexEquiv2.symm p)) B e) :
    w.Has2 ω S n (fun P x => s P (indexEquiv2 x)) q B e := by
  intro X hX
  have hX' : Uniform2 (fun o (p : Fin A × Fin A) => X (indexEquiv2.symm p) o) :=
    nondegenerate_equiv_comp hX (Equiv.piCongrLeft' (fun x => ZMod (q x)) indexEquiv2)
  have h2 := (h (fun p => X (indexEquiv2.symm p)) hX').reindex3 hst indexEquiv2.symm
  have hV : ((fun p => lift2 (X (indexEquiv2.symm p))) ∘ indexEquiv2.symm.symm) = fun x => lift2 (X x) := by
    funext x
    have key : ∀ y, y = x → lift2 (X y) = lift2 (X x) := by rintro y rfl; rfl
    exact key _ (indexEquiv2.symm_apply_apply x)
  have ha : (fun P => s P ∘ indexEquiv2.symm.symm) = fun P x => s P (indexEquiv2 x) := by
    funext P x
    simp
  rw [hV, ha] at h2
  exact h2

theorem cutIndex_bounds_of_regime {κ : ℕ} {ω : PrimeWeights2} {g : ExtendedGridPoint} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : RegimeParams κ ω g L m h k Y ℓ S G wd) :
    0 ≤ exists_level_mem g L m (m * wd) ∧ exists_level_mem g L m (m * wd) ≤ exists_level_mem g L m ((m : ℝ) ^ 2 * wd) ∧
      g.scaledLevel2 L / 2 * Real.exp (((exists_level_mem g L m ((m : ℝ) ^ 2 * wd) : ℝ) +
        windowRadius (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
  have hGridValuePos : 0 < g.scaledLevel2 L := by
    unfold ExtendedGridPoint.scaledLevel2 ExtendedGridPoint.levelScale2
    exact mul_pos g.beta_pos (Real.exp_pos _)
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have hh₀ : 0 < ((m : ℝ) ^ 40)⁻¹ := inv_pos.mpr (by positivity)
  have hh₁ : ((m : ℝ) ^ 40)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm)
  have hOneLeMPow : (1 : ℝ) ≤ (m : ℝ) ^ (40 * κ + 2) := one_le_pow₀ hm
  have hGridValueLeWd : g.scaledLevel2 L ≤ wd := by
    have := hR.hLowerLe
    nlinarith
  have hWdPos : 0 < wd := lt_of_lt_of_le hGridValuePos hGridValueLeWd
  have hWdLeMWd : wd ≤ (m : ℝ) * wd := le_mul_of_one_le_left hWdPos.le hm
  have hMWdLeMSqWd : (m : ℝ) * wd ≤ (m : ℝ) ^ 2 * wd := by
    have : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this hWdPos.le
  have hM2 : g.scaledLevel2 L / 2 ≤ (m : ℝ) * wd := by linarith
  have hj2 : 0 < g.scaledLevel2 L / 2 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold exists_level_mem
    refine Int.floor_nonneg.mpr (div_nonneg (Real.log_nonneg ?_) hh₀.le)
    rw [le_div_iff₀ hj2]
    linarith
  · unfold exists_level_mem
    refine Int.floor_le_floor (div_le_div_of_nonneg_right ?_ hh₀.le)
    refine Real.log_le_log (div_pos (by linarith) hj2) ?_
    exact div_le_div_of_nonneg_right hMWdLeMSqWd hj2.le
  · set x := Real.log ((m : ℝ) ^ 2 * wd / (g.scaledLevel2 L / 2)) with hx
    have ha0 : 0 < (m : ℝ) ^ 2 * wd / (g.scaledLevel2 L / 2) := div_pos (by linarith) hj2
    have hfl : ((exists_level_mem g L m ((m : ℝ) ^ 2 * wd) : ℤ) : ℝ) ≤ x / ((m : ℝ) ^ 40)⁻¹ := by
      unfold exists_level_mem
      exact Int.floor_le _
    have hρ : ((windowRadius (1 / 20) ((m : ℝ) ^ 40)⁻¹ : ℕ) : ℝ) < 1 / 20 / ((m : ℝ) ^ 40)⁻¹ + 1 := by
      unfold windowRadius
      exact Nat.ceil_lt_add_one (div_nonneg (by norm_num) hh₀.le)
    have hsum : (((exists_level_mem g L m ((m : ℝ) ^ 2 * wd) : ℤ) : ℝ) +
        windowRadius (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹ ≤ x + 1 := by
      have h1 : ((exists_level_mem g L m ((m : ℝ) ^ 2 * wd) : ℤ) : ℝ) * ((m : ℝ) ^ 40)⁻¹ ≤ x := by
        have := mul_le_mul_of_nonneg_right hfl hh₀.le
        rwa [div_mul_cancel₀ _ hh₀.ne'] at this
      have h2 : ((windowRadius (1 / 20) ((m : ℝ) ^ 40)⁻¹ : ℕ) : ℝ) * ((m : ℝ) ^ 40)⁻¹ ≤
          1 / 20 + ((m : ℝ) ^ 40)⁻¹ := by
        have := mul_le_mul_of_nonneg_right hρ.le hh₀.le
        rwa [add_mul, div_mul_cancel₀ _ hh₀.ne', one_mul] at this
      have hh₂ : ((m : ℝ) ^ 40)⁻¹ ≤ 1 / 2 := by
        have hTwoLeM : (2 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
        have : (2 : ℝ) ≤ (m : ℝ) ^ 40 := le_trans hTwoLeM (le_self_pow₀ hm (by norm_num))
        rw [inv_le_comm₀ (by positivity) (by norm_num)]
        linarith
      rw [add_mul]
      linarith
    have hExpXAddOneEq : Real.exp (x + 1) = (m : ℝ) ^ 2 * wd / (g.scaledLevel2 L / 2) * Real.exp 1 := by
      rw [Real.exp_add, hx, Real.exp_log ha0]
    have he : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9
      linarith
    calc g.scaledLevel2 L / 2 * Real.exp (((exists_level_mem g L m ((m : ℝ) ^ 2 * wd) : ℝ) +
          windowRadius (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹)
        ≤ g.scaledLevel2 L / 2 * Real.exp (x + 1) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) hj2.le
      _ = (m : ℝ) ^ 2 * wd * Real.exp 1 := by rw [hExpXAddOneEq]; field_simp
      _ ≤ 4 * ((m : ℝ) ^ 2 * wd) := by nlinarith

theorem logBandWindow_measurable (g : ExtendedGridPoint) (L m : ℕ) (ℓ wd : ℝ) :
    Measurable (logBandWindow g L m ℓ wd) :=
  BandIndicatorLemmas.measurable_logWindowWeight _ _ _ _ _ _

theorem leftLeaf_mem_unit_interval (A α : ℕ) (x : ℝ) : 0 ≤ clippedAffineRamp A α x ∧ clippedAffineRamp A α x ≤ 1 := by
  unfold clippedAffineRamp
  exact ⟨le_min zero_le_one (le_max_right _ _), min_le_left _ _⟩

theorem leftLeaf_zero (A α : ℕ) : clippedAffineRamp A α 0 = 0 := by
  unfold clippedAffineRamp
  have : (A : ℝ) * 0 - α ≤ 0 := by simp
  rw [max_eq_right this, min_eq_right zero_le_one]

theorem continuous_leftLeaf (A α : ℕ) : Continuous (clippedAffineRamp A α) := by
  unfold clippedAffineRamp
  fun_prop

theorem logBandWindow_nonneg (g : ExtendedGridPoint) (L m : ℕ) {ℓ : ℝ} (hℓ : 1 ≤ 200 * ℓ) (wd μ : ℝ) :
    0 ≤ logBandWindow g L m ℓ wd μ := by
  have he := iteratedBump_isRadialMollifier (η := 1 / 20) (L := 200 * ℓ) (by norm_num) (by norm_num) hℓ
  unfold logBandWindow logWindowWeight
  split_ifs
  · exact BandIndicatorLemmas.normalized_window_nonneg he (by norm_num) _ _ _
  · exact le_rfl

theorem isDecreasing_singleLayer_leaf (g : ExtendedGridPoint) (L m h : ℕ) (ℓ wd : ℝ) (α : ℕ) :
    IsDecreasingProfile 1 (singleLayerProfile fun μ => (clippedAffineRamp (2 ^ h) α (logBandWindow g L m ℓ wd μ)).toNNReal) := by
  refine isDecreasingProfile_singleLayer ?_ ⟨1, fun μ => ?_⟩
  · exact ((continuous_leftLeaf _ _).measurable.comp (logBandWindow_measurable g L m ℓ wd)).real_toNNReal
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (leftLeaf_mem_unit_interval _ _ _).1]
    exact (leftLeaf_mem_unit_interval _ _ _).2

theorem singleLayer_leaf_le_one (g : ExtendedGridPoint) (L m h : ℕ) (ℓ wd : ℝ) (α i : ℕ) (μ : ℝ) :
    ((singleLayerProfile (fun μ => (clippedAffineRamp (2 ^ h) α (logBandWindow g L m ℓ wd μ)).toNNReal) i μ : ℝ≥0) : ℝ) ≤ 1 := by
  unfold singleLayerProfile
  split_ifs
  · rw [Real.coe_toNNReal _ (leftLeaf_mem_unit_interval _ _ _).1]
    exact (leftLeaf_mem_unit_interval _ _ _).2
  · simp

theorem logBandWindow_support_Icc (g : ExtendedGridPoint) (L m : ℕ) {ℓ : ℝ} (wd : ℝ) (hm : 1 ≤ m) (hℓ : 1 ≤ 200 * ℓ) :
    ∃ lo hi : ℝ, 0 < lo ∧ ∀ μ, logBandWindow g L m ℓ wd μ ≠ 0 → μ ∈ Set.Icc lo hi := by
  have he := iteratedBump_isRadialMollifier (η := 1 / 20) (L := 200 * ℓ) (by norm_num) (by norm_num) hℓ
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨h₀, hh₀⟩ : ∃ h₀ : ℝ, h₀ = ((m : ℝ) ^ 40)⁻¹ := ⟨_, rfl⟩
  have hh : 0 < h₀ := by rw [hh₀]; positivity
  obtain ⟨β', hβ'⟩ : ∃ β' : ℝ, β' = g.scaledLevel2 L / 2 := ⟨_, rfl⟩
  have hβ : 0 < β' := by
    rw [hβ']; unfold ExtendedGridPoint.scaledLevel2 ExtendedGridPoint.levelScale2; have := g.beta_pos; positivity
  obtain ⟨j₁, hj₁⟩ : ∃ j₁ : ℤ, j₁ = exists_level_mem g L m (m * wd) := ⟨_, rfl⟩
  obtain ⟨j₂, hj₂⟩ : ∃ j₂ : ℤ, j₂ = exists_level_mem g L m ((m : ℝ) ^ 2 * wd) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ, ρ = windowRadius (1 / 20) ((m : ℝ) ^ 40)⁻¹ := ⟨_, rfl⟩
  refine ⟨β' * Real.exp (((j₁ : ℝ) - ρ) * h₀), β' * Real.exp (((j₂ : ℝ) + ρ) * h₀),
    by positivity, fun μ hμ => ?_⟩
  unfold logBandWindow logWindowWeight at hμ
  rw [← hh₀, ← hβ', ← hj₁, ← hj₂] at hμ
  split_ifs at hμ with hpos
  · obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.log (μ / β') / h₀ := ⟨_, rfl⟩
    rw [← hx] at hμ
    have ht : ¬ (⌊x⌋ < j₁ - ρ ∨ j₂ + ρ ≤ ⌊x⌋) := fun hc =>
      hμ (BandIndicatorLemmas.ten_pow_five_le_T2 he (by norm_num) (by norm_num) hh (by rw [hh₀, ← hρ]; exact hc))
    push Not at ht
    obtain ⟨h1, h2⟩ := ht
    have hx1 : (j₁ : ℝ) - ρ ≤ x := by
      have := Int.floor_le x
      have hJSubRhoLeFloor : ((j₁ - ρ : ℤ) : ℝ) ≤ (⌊x⌋ : ℝ) := by exact_mod_cast h1
      push_cast at hJSubRhoLeFloor
      linarith
    have hx2 : x ≤ (j₂ : ℝ) + ρ := by
      have := Int.lt_floor_add_one x
      have h2' : ((⌊x⌋ + 1 : ℤ) : ℝ) ≤ ((j₂ + ρ : ℤ) : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr h2
      push_cast at h2'
      linarith
    have hμβ : μ = β' * Real.exp (x * h₀) := by
      have hXMulHEqLog : x * h₀ = Real.log (μ / β') := by rw [hx]; field_simp
      rw [hXMulHEqLog, Real.exp_log (div_pos hpos hβ)]
      field_simp
    rw [hμβ]
    exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx1 hh.le)) hβ.le,
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx2 hh.le)) hβ.le⟩
  · exact absurd rfl hμ

theorem measurable_bandIndicatorProfile (g : ExtendedGridPoint) (i₀ i₁ i : ℕ) : Measurable (g.bandIndicatorProfile i₀ i₁ i) := by
  unfold ExtendedGridPoint.bandIndicatorProfile
  split_ifs
  · exact Finset.measurable_sum _ fun j _ =>
      measurable_const.indicator (by unfold ExtendedGridPoint.windowBand; exact measurableSet_Ioc)
  · exact measurable_const

theorem bandIndicatorProfile_le_upper (g : ExtendedGridPoint) (i₀ i₁ i : ℕ) (μ : ℝ) : ((g.bandIndicatorProfile i₀ i₁ i μ : ℝ≥0) : ℝ) ≤ i₁ := by
  unfold ExtendedGridPoint.bandIndicatorProfile
  split_ifs
  · have hle : ∀ j ∈ Finset.Ico i₀ i₁, (g.windowBand j).indicator (1 : ℝ → ℝ≥0) μ ≤ 1 := fun j _ => by
      unfold Set.indicator
      split_ifs <;> simp
    have h1 := Finset.sum_le_card_nsmul _ _ _ hle
    have h2 : ((((Finset.Ico i₀ i₁).card • (1 : ℝ≥0)) : ℝ≥0) : ℝ) ≤ i₁ := by
      simp only [Nat.card_Ico, nsmul_eq_mul, mul_one, NNReal.coe_natCast]
      exact_mod_cast Nat.sub_le _ _
    exact (NNReal.coe_le_coe.mpr h1).trans h2
  · simp

theorem bandIndicatorProfile_ne_zero (g : ExtendedGridPoint) (i₀ i₁ i : ℕ) (μ : ℝ) (h : g.bandIndicatorProfile i₀ i₁ i μ ≠ 0) :
    i = 0 ∧ μ ∈ Set.Icc g.β (g.β * Real.exp (i₁ * g.η)) := by
  unfold ExtendedGridPoint.bandIndicatorProfile at h
  split_ifs at h with hi
  · refine ⟨hi, ?_⟩
    obtain ⟨j, hj, hSummandNeZero⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hmem := Set.mem_of_indicator_ne_zero hSummandNeZero
    unfold ExtendedGridPoint.windowBand at hmem
    obtain ⟨h1, h2⟩ := hmem
    have hj' := Finset.mem_Ico.mp hj
    have hβ := g.beta_pos
    have hη := g.eta_pos
    constructor
    · have : g.β ≤ g.β * Real.exp (j * g.η) := by
        have : 1 ≤ Real.exp (j * g.η) := Real.one_le_exp (by positivity)
        nlinarith
      linarith
    · refine h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hβ.le)
      have : ((j : ℝ) + 1) ≤ i₁ := by exact_mod_cast hj'.2
      nlinarith
  · exact absurd rfl h

theorem subspaceDistSq_le_leaf_integral (p : ℕ) [Fact p.Prime] (g : ExtendedGridPoint) (L m h : ℕ) {ℓ : ℝ} (wd : ℝ)
    (hm : 1 ≤ m) (hℓ : 1 ≤ 200 * ℓ) (α i₀ i₁ : ℕ) :
    Cone.logDistanceSq2 p 1 (singleLayerProfile fun μ => (clippedAffineRamp (2 ^ h) α (logBandWindow g L m ℓ wd μ)).toNNReal) (g.bandIndicatorProfile i₀ i₁) ≤
      ∫ μ in Set.Ioi (0 : ℝ), (clippedAffineRamp (2 ^ h) α (logBandWindow g L m ℓ wd μ) - g.bandIndicatorProfile i₀ i₁ 0 μ) ^ 2 / μ := by
  obtain ⟨lo, hi, hlo, hsupp⟩ := logBandWindow_support_Icc g L m wd hm hℓ
  have hβ := g.beta_pos
  have hst := isDecreasing_singleLayer_leaf g L m h ℓ wd α
  have key := subspaceDistSq_le_integral_sum p 1 (lo := min lo g.β) (hi := max hi (g.β * Real.exp (i₁ * g.η)))
    (C := 1 + i₁) (lt_min hlo hβ) hst.1 (fun i => measurable_bandIndicatorProfile g i₀ i₁ i)
    (fun i μ => ⟨(singleLayer_leaf_le_one g L m h ℓ wd α i μ).trans (by have : (0 : ℝ) ≤ i₁ := (by positivity); linarith),
      (bandIndicatorProfile_le_upper g i₀ i₁ i μ).trans (by linarith)⟩) ?_
  · refine key.trans (le_of_eq ?_)
    rw [Finset.sum_range_one]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun μ _ => ?_
    simp only [singleLayerProfile, ite_true, Real.coe_toNNReal _ (leftLeaf_mem_unit_interval _ _ _).1]
  · intro i μ hNonzero
    rcases hNonzero with hNonzero | hNonzero
    · unfold singleLayerProfile at hNonzero
      split_ifs at hNonzero with hProdNonneg25
      · have hφ : logBandWindow g L m ℓ wd μ ≠ 0 := by
          intro h0
          apply hNonzero
          show (clippedAffineRamp (2 ^ h) α (logBandWindow g L m ℓ wd μ)).toNNReal = 0
          rw [h0, leftLeaf_zero]
          simp
        obtain ⟨h1, h2⟩ := hsupp μ hφ
        exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_left _ _)⟩
      · exact absurd rfl hNonzero
    · obtain ⟨_, h1, h2⟩ := bandIndicatorProfile_ne_zero g i₀ i₁ i μ hNonzero
      exact ⟨(min_le_right _ _).trans h1, h2.trans (le_max_right _ _)⟩

end ZeroEstimates.LogBandWindow
