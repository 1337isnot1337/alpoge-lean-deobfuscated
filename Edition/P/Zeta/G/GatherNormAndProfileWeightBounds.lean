/- Reading edition
Establishes upper bounds for squared norms of reduced family gathers and single-variable
uniformizations, logarithmic integrals of grid-supported bounded functions, Galois
automorphism counts, and level-set profile weights in powers of the scale parameter.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.N.NormBoundsForGatheredProfiles
public import P.Zeta.S.SliceRestrictionAndDigitInvariance
public import P.ZeroEstimates.F.FiltrationReductionMetricEstimates

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.NormWeightBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem norm_from_zero_restrict (E : ZeroDensityData2 L) (y : E.w.W.M.F) : norm2 (E.S.reduce2 y) = norm2 y :=
  (ZeroEstimates.Field.ReductionData6.degree_reduce E.S.res y).2

theorem nondegenerate_component5 (E : ZeroDensityData2 L) {ι : Type} [Fintype ι] [DecidableEq ι] {q : ι → ℕ}
    [∀ z, NeZero (q z)] {X : ∀ z, SampleDomain → ResidueVector E.w.D (q z)} (h : E.jointlyNondegenerate X) (z : ι) : Uniform2 (X z) :=
  (nondegenerate_family_iff.mp h).1 z

theorem norm_sq_family_gather_le : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → GaloisWeightFamily L) (q : ι → ℕ) [∀ z, NeZero (q z)]
      (X : ∀ z, SampleDomain → ResidueVector E.w.D (q z)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (∀ z, E.SizeParams m (a z) (q z)) →
      E.jointlyNondegenerate X → norm2 (E.S.reduce2 (E.combinedOutput a q X)) ^ 2 ≤ E.Z ^ (2 * κ + 8) := by
  intro κ
  obtain ⟨c, hc⟩ := norm_sum_gather_le (L := L) κ
  refine ⟨c, fun E hE ι _ _ m a q _ X hcard hQ hX => ?_⟩
  have h1 := hc E hE m a q X hcard hQ (nondegenerate_component5 E hX)
  have hDataZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  rw [norm_from_zero_restrict]
  have h0 : 0 ≤ norm2 (E.combinedOutput a q X) := dist_nonneg
  calc norm2 (E.combinedOutput a q X) ^ 2 ≤ (E.Z ^ (κ + 1)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = E.Z ^ (2 * κ + 2) := by rw [← pow_mul]; ring_nf
    _ ≤ E.Z ^ (2 * κ + 8) := pow_le_pow_right₀ hDataZ (by omega)

theorem norm_sq_uniformization_le (E : ZeroDensityData2 L) {q : ℕ} [NeZero q] (X : SampleDomain → ResidueVector E.w.D q) (hX : Uniform2 X)
    (hq : q ≤ E.top) : norm2 (E.S.stepFiber X) ^ 2 ≤ E.Z ^ 8 := by
  show norm2 (E.S.reduce2 (partitionValue E.w.W X)) ^ 2 ≤ E.Z ^ 8
  rw [norm_from_zero_restrict, norm_partition_sq_eq_log_card E X hX]
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hFiveLeP : 5 ≤ E.P := E.primeBound
  have hP1 : (1 : ℝ) < (E.P : ℝ) := by exact_mod_cast (by omega : 1 < E.P)
  have hQCastPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hcard : (Fintype.card (ResidueVector E.w.D q) : ℝ) = (q : ℝ) ^ Fintype.card E.w.D := by
    simp [ResidueVector, ZMod.card]
  set d := Fintype.card E.w.D
  set N := ⌈E.Z ^ 5⌉₊
  have hqt : (q : ℝ) ≤ (E.P : ℝ) ^ N := by
    have : q ≤ E.P ^ N := hq
    exact_mod_cast this
  have hlq : Real.log q ≤ N * Real.log E.P := by
    rw [← Real.log_pow]; exact Real.log_le_log hQCastPos hqt
  have hdP : (d : ℝ) * Real.log E.P ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by linarith) _) E.pow_le
  have hLogPNonneg : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1.le
  have hLogZLe : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hN : (N : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hDCastNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  rw [hcard, Real.log_pow]
  have hLogZNonneg : 0 ≤ Real.log E.Z := Real.log_nonneg (by linarith)
  calc (d : ℝ) * Real.log q ≤ d * (N * Real.log E.P) := mul_le_mul_of_nonneg_left hlq hDCastNonneg
    _ = N * (d * Real.log E.P) := by ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := by
        apply mul_le_mul hN (hdP.trans hLogZLe) (mul_nonneg hDCastNonneg hLogPNonneg) (by positivity)
    _ ≤ E.Z ^ 8 := by
        have hZFifthAddOneLeSeventh : E.Z ^ 5 + 1 ≤ E.Z ^ 7 := by
          have h5 : 1 ≤ E.Z ^ 5 := one_le_pow₀ (by linarith)
          have h7 : E.Z ^ 7 = E.Z ^ 5 * E.Z ^ 2 := by ring
          have h2 : (2 : ℝ) ≤ E.Z ^ 2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ E.Z ^ 5 by positivity)]
        calc (E.Z ^ 5 + 1) * E.Z ≤ E.Z ^ 7 * E.Z := mul_le_mul_of_nonneg_right hZFifthAddOneLeSeventh (by linarith)
          _ = E.Z ^ 8 := by ring

theorem log_integral_supported_le (g : ExtendedGridPoint) (a : ℝ → ℝ≥0) (h1 : ∀ μ, a μ ≤ 1)
    (h0 : ∀ μ, (∀ i < g.K, μ ∉ g.schemeTensor i) → a μ = 0) :
    ∫ μ in Set.Ioi (0 : ℝ), (a μ : ℝ) / μ ≤ g.K * g.η := by
  set B := g.β * Real.exp (g.K * g.η) with hSumEq17
  have hβ := g.betaPos
  have hB : g.β ≤ B := le_mul_of_one_le_right hβ.le (Real.one_le_exp (by have := g.etaPos; positivity))
  have hsupp : ∀ μ, μ ∉ Set.Ioc g.β B → a μ = 0 := by
    intro μ hμ
    apply h0
    intro i hi hmem
    apply hμ
    obtain ⟨hl, hr⟩ := hmem
    refine ⟨lt_of_le_of_lt ?_ hl, le_trans hr ?_⟩
    · exact le_mul_of_one_le_right hβ.le (Real.one_le_exp (by have := g.etaPos; positivity))
    · apply mul_le_mul_of_nonneg_left _ hβ.le
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_right _ g.etaPos.le
      exact_mod_cast hi
  have hg : Integrable ((Set.Ioc g.β B).indicator fun μ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
    refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioc).restrict
    exact ((continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc g.β B) =>
      (ne_of_gt (by linarith [hμ.1]))).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  calc ∫ μ in Set.Ioi (0 : ℝ), (a μ : ℝ) / μ
      ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc g.β B).indicator (fun μ => μ⁻¹) μ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => ?_) hg
          (Filter.Eventually.of_forall fun μ => ?_)
        · by_cases hμ : μ ∈ Set.Ioc g.β B
          · exact div_nonneg (by positivity) (by linarith [hμ.1])
          · simp [hsupp μ hμ]
        · by_cases hμ : μ ∈ Set.Ioc g.β B
          · rw [Set.indicator_of_mem hμ]
            show (a μ : ℝ) / μ ≤ μ⁻¹
            rw [div_eq_mul_inv]
            have : 0 < μ := by linarith [hμ.1]
            calc (a μ : ℝ) * μ⁻¹ ≤ 1 * μ⁻¹ :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast h1 μ) (by positivity)
              _ = μ⁻¹ := one_mul _
          · simp [hsupp μ hμ, hμ]
    _ = ∫ μ in Set.Ioc g.β B, μ⁻¹ := by
        rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          Set.inter_eq_left.mpr (show Set.Ioc g.β B ⊆ Set.Ioi (0 : ℝ) from fun μ hμ => lt_trans hβ hμ.1)]
    _ = Real.log (B / g.β) := by
        rw [← intervalIntegral.integral_of_le hB, integral_inv_of_pos hβ (lt_of_lt_of_le hβ hB)]
    _ = g.K * g.η := by
        rw [show B / g.β = Real.exp (g.K * g.η) by rw [hSumEq17]; field_simp, Real.log_exp]

theorem card_galois_group_le (E : ZeroDensityData2 L) : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ E.Z := by
  rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, Module.finrank_eq_card_basis E.w.b]
  have hFiveLeP : 5 ≤ E.P := E.primeBound
  have h2 : (Fintype.card E.w.D : ℝ) ≤ (2 : ℝ) ^ Fintype.card E.w.D := by
    exact_mod_cast (Nat.lt_two_pow_self).le
  have h3 : (2 : ℝ) ^ Fintype.card E.w.D ≤ (E.P : ℝ) ^ Fintype.card E.w.D :=
    pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (by omega : 2 ≤ E.P)) _
  exact h2.trans (h3.trans E.pow_le)

theorem profile_weight_levelSet_le (E : ZeroDensityData2 L) {m : ℕ} {f : DepthProfile L} (hf : ∀ τ j, f τ j ≤ m) (hm : (m : ℝ) ≤ E.Z) :
    totalWeightSum m (E.weightLevelSet f) ≤ E.Z ^ 4 := by
  have hon := SliceDecomposition.hMapLevels E hf
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hKEtaLeZ : (E.g.K : ℝ) * E.g.η ≤ E.Z := by
    have h1 := E.scaled_bound_le
    have h2 := Real.add_one_le_exp ((E.g.K : ℝ) * E.g.η)
    linarith
  have hWeightLevelBound : ∀ τ, totalWeight5 m (E.weightLevelSet f τ) ≤ m * E.Z := by
    intro τ
    obtain ⟨-, hT, h1⟩ := hon τ
    unfold totalWeight5
    calc ∑ k ∈ Finset.range m, ∫ μ in Set.Ioi (0 : ℝ), (E.weightLevelSet f τ k μ : ℝ) / μ
        ≤ ∑ _k ∈ Finset.range m, E.Z :=
          Finset.sum_le_sum fun k _ => (log_integral_supported_le E.g (E.weightLevelSet f τ k) (h1 k) (hT.2 k)).trans hKEtaLeZ
      _ = m * E.Z := by simp
  have hd := card_galois_group_le E
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  unfold totalWeightSum
  calc ∑ τ, totalWeight5 m (E.weightLevelSet f τ) ≤ ∑ automorphism2 : L ≃ₐ[ℚ] L, (m : ℝ) * E.Z :=
        Finset.sum_le_sum fun τ _ => hWeightLevelBound τ
    _ = (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (m * E.Z) := by simp
    _ ≤ E.Z * (E.Z * E.Z) :=
        mul_le_mul hd (mul_le_mul_of_nonneg_right hm (by linarith)) (by positivity) (by linarith)
    _ = E.Z ^ 3 := by ring
    _ ≤ E.Z ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)

end ZetaTheory.ZeroDensityData2.NormWeightBounds

end
