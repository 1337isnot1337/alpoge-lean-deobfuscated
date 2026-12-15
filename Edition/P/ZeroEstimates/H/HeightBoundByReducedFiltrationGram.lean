/- Reading edition
Combines step-decomposition bounds for translated integer-step filtrations with a
telescoping relative-distance estimate to bound the height of a lifted subobject by a
reduced centered Gram pairing.
-/

module
public import P.ZeroEstimates.L.LocalPlaceAndReductionStructures
public import P.Auxiliary.F.FiltrationSupportAndDensity
import P.ZeroEstimates.S.ShiftedLiftIntersectionGrowthRate
import P.ZeroEstimates.F.FiltrationReductionMetricEstimates
import P.Auxiliary.L.LatticeGrowthRateViaShifts
import P.Auxiliary.I.IntegerStepFiltrations
import P.Auxiliary.L.LocalHeightsUnderMatrixOperations
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.Auxiliary.B.BoundedStepProfilesAndIntegrals

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field.IntegralModelData
open AuxiliaryTheory MetricCone
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : IntegralModelData 𝔽 O M P 𝔓} {ι : O →+* algClosureZMod P} {R : FiniteRankModel.{0} (algClosureZMod P)}

theorem tensor_pow_neg_inf_unit {T : AuxiliaryTheory.Closed2} {U : T.Sub Unit} (hU : T.isIntegralSaturated U) {t : ℝ} (ht : 0 ≤ t) :
    T.scale2 (-t) U ⊓ T.o = U := by
  have hOriginMem2 : T.o ∈ T.C Unit := by simpa [AuxiliaryTheory.Closed2.pow_unit] using (AuxiliaryTheory.Closed2.base_pow_mem_closed (T := T) (ι := Unit))
  have h1 : T.scale2 (-t) (T.scale2 t T.o) = T.o := by
    rw [← AuxiliaryTheory.Closed2.shift_add5 _ _ hOriginMem2, neg_add_cancel, AuxiliaryTheory.Closed2.shift_zero hOriginMem2]
  have h2 : T.scale2 (-t) (T.scale2 t U) = U := by
    rw [← AuxiliaryTheory.Closed2.shift_add5 _ _ hU.1, neg_add_cancel, AuxiliaryTheory.Closed2.shift_zero hU.1]
  have hp : U ⊓ T.scale2 t T.o = T.scale2 t U := by
    simpa [AuxiliaryTheory.Closed2.pow_unit] using hU.2.2 t ht
  calc T.scale2 (-t) U ⊓ T.o = T.scale2 (-t) U ⊓ T.scale2 (-t) (T.scale2 t T.o) := by rw [h1]
    _ = T.scale2 (-t) (U ⊓ T.scale2 t T.o) := (AuxiliaryTheory.Closed2.shift_inf _ hU.1 (T.tensorPow_mem t _ hOriginMem2)).symm
    _ = U := by rw [hp, h2]

theorem unit_mem_closed {T : AuxiliaryTheory.Closed2} : T.o ∈ T.C Unit := by
  simpa [AuxiliaryTheory.Closed2.pow_unit] using (AuxiliaryTheory.Closed2.base_pow_mem_closed (T := T) (ι := Unit))

theorem tensor_pow_inf_le_inf_join_shifted_unit {T : AuxiliaryTheory.Closed2} {S U n : T.Sub Unit} (hS : T.isIntegralSaturated S) (hU : T.isIntegralSaturated U) (hn : n ∈ T.C Unit)
    {b N : ℝ} (hbN : b ≤ N) (affine_height_linear_forms_le_add_const : n ≤ T.scale2 (1 - b) T.o ⊔ T.scale2 (-N) U) :
    T.scale2 b (n ⊓ T.scale2 (-b) S) ≤ S ⊓ T.joinShiftedUnit 1 U := by
  have hOriginMem2 := unit_mem_closed (T := T)
  have hSo : S ≤ T.o := by simpa [AuxiliaryTheory.Closed2.pow_unit] using hS.2.1
  have hmem : T.scale2 (1 - b) T.o ⊔ T.scale2 (-N) U ∈ T.C Unit :=
    (T.C Unit).sup_mem (T.tensorPow_mem _ _ hOriginMem2) (T.tensorPow_mem _ _ hU.1)
  have e1 : T.scale2 b (n ⊓ T.scale2 (-b) S) = T.scale2 b n ⊓ S := by
    rw [AuxiliaryTheory.Closed2.shift_inf _ hn (T.tensorPow_mem _ _ hS.1), ← AuxiliaryTheory.Closed2.shift_add5 _ _ hS.1, add_neg_cancel,
      AuxiliaryTheory.Closed2.shift_zero hS.1]
  have e2 : T.scale2 b (T.scale2 (1 - b) T.o ⊔ T.scale2 (-N) U) = T.scale2 1 T.o ⊔ T.scale2 (-(N - b)) U := by
    rw [AuxiliaryTheory.Closed2.shift_sup _ (T.tensorPow_mem _ _ hOriginMem2) (T.tensorPow_mem _ _ hU.1), ← AuxiliaryTheory.Closed2.shift_add5 _ _ hOriginMem2,
      ← AuxiliaryTheory.Closed2.shift_add5 _ _ hU.1]
    congr 2 <;> ring
  have h1 : T.scale2 b n ≤ T.scale2 1 T.o ⊔ T.scale2 (-(N - b)) U := by
    rw [← e2]; exact (AuxiliaryTheory.Closed2.shift_le_shift_iff b hn hmem).2 affine_height_linear_forms_le_add_const
  have h2 : (T.scale2 1 T.o ⊔ T.scale2 (-(N - b)) U) ⊓ T.o = T.scale2 1 T.o ⊔ U := by
    rw [sup_inf_assoc_of_le _ (T.pow_le_pow_of_le 1 zero_le_one _ hOriginMem2), tensor_pow_neg_inf_unit hU (by linarith)]
  rw [e1]
  refine le_inf inf_le_right ?_
  calc T.scale2 b n ⊓ S ≤ (T.scale2 1 T.o ⊔ T.scale2 (-(N - b)) U) ⊓ T.o := inf_le_inf h1 hSo
    _ = T.scale2 1 T.o ⊔ U := h2
    _ = T.joinShiftedUnit 1 U := by simp [AuxiliaryTheory.Closed2.joinShiftedUnit, AuxiliaryTheory.Closed2.pow_unit, sup_comm]

theorem rel_inf_le_sum_growth_rate {T : AuxiliaryTheory.Closed2} {S n : T.Sub Unit} (hS : T.isIntegralSaturated S) (hn : n ∈ T.C Unit) (hon : T.o ≤ n)
    {N : ℕ} {U : ℕ → T.Sub Unit} (hU : ∀ b, T.isIntegralSaturated (U b))
    (affine_height_linear_forms_le_add_const : ∀ b : ℕ, 1 ≤ b → b ≤ N → n ≤ T.scale2 (1 - (b : ℝ)) T.o ⊔ T.scale2 (-(N : ℝ)) (U b)) :
    ∀ m : ℕ, m ≤ N → T.rel (n ⊓ T.scale2 (-(m : ℝ)) S) S ≤
      ∑ b ∈ Finset.Icc 1 m, ENNReal.ofReal (T.growthRate (T.joinShiftedUnit 1 S ⊓ T.joinShiftedUnit 1 (U b))) := by
  have hOriginMem2 := unit_mem_closed (T := T)
  have hSo : S ≤ T.o := by simpa [AuxiliaryTheory.Closed2.pow_unit] using hS.2.1
  intro m
  induction m with
  | zero =>
    intro _
    have : n ⊓ T.scale2 (-((0 : ℕ) : ℝ)) S = S := by
      rw [Nat.cast_zero, neg_zero, AuxiliaryTheory.Closed2.shift_zero hS.1]; exact inf_eq_right.2 (hSo.trans hon)
    rw [this, MeasuredSystem.rel_self]; exact bot_le
  | succ m ih =>
    intro hm
    have hmN : m ≤ N := Nat.le_of_succ_le hm
    have a1 : T.scale2 (-(m : ℝ)) S ≤ T.scale2 (-((m + 1 : ℕ) : ℝ)) S :=
      AuxiliaryTheory.Closed2.shift_antitone (by push_cast; linarith) hS.1
    have a2 : T.scale2 (-((m + 1 : ℕ) : ℝ)) S ⊓ T.scale2 (-(m : ℝ)) T.o = T.scale2 (-(m : ℝ)) S := by
      have : T.scale2 (-((m + 1 : ℕ) : ℝ)) S = T.scale2 (-(m : ℝ)) (T.scale2 (-1) S) := by
        rw [← AuxiliaryTheory.Closed2.shift_add5 _ _ hS.1]; congr 1; push_cast; ring
      rw [this, ← AuxiliaryTheory.Closed2.shift_inf _ (T.tensorPow_mem _ _ hS.1) hOriginMem2, tensor_pow_neg_inf_unit hS zero_le_one]
    have hTensorPowInfEq : (n ⊓ T.scale2 (-((m + 1 : ℕ) : ℝ)) S) ⊓ (n ⊓ T.scale2 (-(m : ℝ)) S) =
        (n ⊓ T.scale2 (-((m + 1 : ℕ) : ℝ)) S) ⊓ T.scale2 (-(m : ℝ)) T.o := by
      rw [inf_eq_right.2 (inf_le_inf_left n a1), inf_assoc, a2]
    have hXC : n ⊓ T.scale2 (-((m + 1 : ℕ) : ℝ)) S ∈ T.C Unit := (T.C Unit).inf_mem hn (T.tensorPow_mem _ _ hS.1)
    have hle : T.scale2 ((m + 1 : ℕ) : ℝ) (n ⊓ T.scale2 (-((m + 1 : ℕ) : ℝ)) S) ≤
        T.joinShiftedUnit 1 S ⊓ T.joinShiftedUnit 1 (U (m + 1)) :=
      (tensor_pow_inf_le_inf_join_shifted_unit hS (hU _) hn (by exact_mod_cast hm) (affine_height_linear_forms_le_add_const (m + 1) (by omega) hm)).trans
        (inf_le_inf_right _ (by simp only [AuxiliaryTheory.Closed2.joinShiftedUnit]; exact le_sup_left))
    have hwo : T.joinShiftedUnit 1 S ⊓ T.joinShiftedUnit 1 (U (m + 1)) ≤ T.o.pow Unit := by
      rw [AuxiliaryTheory.Closed2.pow_unit]
      exact inf_le_left.trans (sup_le hSo (by simpa [AuxiliaryTheory.Closed2.pow_unit] using T.pow_le_pow_of_le 1 zero_le_one _ hOriginMem2))
    have hfin := AuxiliaryTheory.RelShift.rel_tensor_pow_ne_top hwo zero_le_one
    have hStepDistLe : T.rel (n ⊓ T.scale2 (-((m + 1 : ℕ) : ℝ)) S) (n ⊓ T.scale2 (-(m : ℝ)) S) ≤
        ENNReal.ofReal (T.growthRate (T.joinShiftedUnit 1 S ⊓ T.joinShiftedUnit 1 (U (m + 1)))) := by
      rw [MeasuredSystem.rel_eq_of_inf_eq _ hTensorPowInfEq, ← AuxiliaryTheory.Closed2.rel_tensor_self ((m + 1 : ℕ) : ℝ) hXC (T.tensorPow_mem _ _ hOriginMem2),
        ← AuxiliaryTheory.Closed2.shift_add5 _ _ hOriginMem2]
      have e : ((m + 1 : ℕ) : ℝ) + -(m : ℝ) = 1 := by push_cast; ring
      rw [e, AuxiliaryTheory.Closed2.growthRate, ENNReal.ofReal_toReal hfin]
      simpa [AuxiliaryTheory.Closed2.pow_unit] using MeasuredSystem.rel_mono_left _ hle (T.scale2 1 T.o)
    calc T.rel (n ⊓ T.scale2 (-((m + 1 : ℕ) : ℝ)) S) S
        ≤ T.rel (n ⊓ T.scale2 (-((m + 1 : ℕ) : ℝ)) S) (n ⊓ T.scale2 (-(m : ℝ)) S) +
            T.rel (n ⊓ T.scale2 (-(m : ℝ)) S) S := MeasuredSystem.rel_triangle _ _ _ _
      _ ≤ ENNReal.ofReal (T.growthRate (T.joinShiftedUnit 1 S ⊓ T.joinShiftedUnit 1 (U (m + 1)))) +
            ∑ b ∈ Finset.Icc 1 m, ENNReal.ofReal (T.growthRate (T.joinShiftedUnit 1 S ⊓ T.joinShiftedUnit 1 (U b))) :=
          add_le_add hStepDistLe (ih hmN)
      _ = ∑ b ∈ Finset.Icc 1 (m + 1), ENNReal.ofReal (T.growthRate (T.joinShiftedUnit 1 S ⊓ T.joinShiftedUnit 1 (U b))) := by
          rw [Finset.sum_Icc_succ_top (by omega), add_comm]

theorem height_at_le_sum_growth_rate_inf {T : AuxiliaryTheory.Closed2} {S n : T.Sub Unit} (hS : T.isIntegralSaturated S) (hn : n ∈ T.L Unit) (hon : T.o ≤ n)
    {N : ℕ} (hnN : n ≤ T.scale2 (-(N : ℝ)) T.o) {U : ℕ → T.Sub Unit} (hU : ∀ b, T.isIntegralSaturated (U b))
    (affine_height_linear_forms_le_add_const : ∀ b : ℕ, 1 ≤ b → b ≤ N → n ≤ T.scale2 (1 - (b : ℝ)) T.o ⊔ T.scale2 (-(N : ℝ)) (U b)) :
    T.heightAt S n ≤ ∑ b ∈ Finset.Icc 1 N, T.growthRate (T.joinShiftedUnit 1 S ⊓ T.joinShiftedUnit 1 (U b)) := by
  rw [AuxiliaryTheory.Closed2.heightAt_eq_of_le hS hn hnN, AuxiliaryTheory.Closed2.pow_unit, AuxiliaryTheory.Closed2.stepIndex]
  have hch := rel_inf_le_sum_growth_rate hS (T.closure3 Unit hn) hon hU affine_height_linear_forms_le_add_const N le_rfl
  have hnn : ∀ b, 0 ≤ T.growthRate (T.joinShiftedUnit 1 S ⊓ T.joinShiftedUnit 1 (U b)) := fun b => ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => hnn b)] at hch
  have h1 := ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg (fun b _ => hnn b)) hch
  linarith [ENNReal.toReal_nonneg (a := T.rel S (n ⊓ T.scale2 (-(N : ℝ)) S))]

theorem lubMap_translate_step_bounds {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : AuxiliaryTheory.IndexSet 𝔏) {z : Filtration2 𝔏}
    (hz : (Set.range z.step).Finite) (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) {N : ℕ}
    (hR : Filtration2.SupportedIn z N) :
    v.T.o ≤ (v.lubMap (z.translate2 N)).pt.1 ∧
    (v.lubMap (z.translate2 N)).pt.1 ≤ v.T.scale2 (-((2 * N : ℕ) : ℝ)) v.T.o ∧
    ∀ b : ℕ, 1 ≤ b → b ≤ 2 * N → (v.lubMap (z.translate2 N)).pt.1 ≤
      v.T.scale2 (1 - (b : ℝ)) v.T.o ⊔ v.T.scale2 (-((2 * N : ℕ) : ℝ)) (v.placeImage ((z.translate2 N).step b)) := by
  have hOriginMem2 : v.T.o ∈ v.T.C Unit := unit_mem_closed
  have hfin : (Set.range (z.translate2 N).step).Finite := by
    refine hz.subset ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨a - N, by simp⟩
  have hTranslatedFiniteResult := v.lubMapSpec (z.translate2 N) hfin
  have hFrobeniusMem : ∀ S, v.placeImage S ∈ v.T.C Unit := fun S => (v.pure S).1
  have hFrobeniusLiftLeOrigin : ∀ S, v.placeImage S ≤ v.T.o := fun S => by
    simpa [AuxiliaryTheory.Closed2.pow_unit] using (v.pure S).2.1
  have hTensorFrobeniusLe : ∀ β S, v.T.scale2 (-β) (v.placeImage S) ≤ v.T.scale2 (-β) v.T.o := fun β S =>
    (AuxiliaryTheory.Closed2.shift_le_shift_iff _ (hFrobeniusMem S) hOriginMem2).2 (hFrobeniusLiftLeOrigin S)
  have hTensorStepEqBot : ∀ β : ℝ, ((2 * N : ℕ) : ℝ) < β → v.T.scale2 (-β) (v.placeImage ((z.translate2 N).step β)) = ⊥ := by
    intro β hβ
    have : (z.translate2 N).step β = ⊥ := by
      simp only [Filtration2.step_translate]; exact hR.high _ (by push_cast at hβ; linarith)
    rw [this, v.lift_bot, AuxiliaryTheory.Closed2.shift_bot]
  refine ⟨?_, ?_, ?_⟩
  · apply hTranslatedFiniteResult.1
    refine ⟨0, ?_⟩
    have : (z.translate2 N).step 0 = ⊤ := by
      simp only [Filtration2.step_translate, zero_sub]; exact hR.low _ le_rfl
    dsimp only
    rw [this, v.lift_top2, neg_zero]
    exact AuxiliaryTheory.Closed2.shift_zero hOriginMem2
  · apply hTranslatedFiniteResult.2
    rintro _ ⟨β, rfl⟩
    dsimp only
    by_cases hβ : ((2 * N : ℕ) : ℝ) < β
    · rw [hTensorStepEqBot β hβ]; exact bot_le
    · push Not at hβ
      exact (hTensorFrobeniusLe β _).trans (AuxiliaryTheory.Closed2.shift_antitone (by linarith) hOriginMem2)
  · intro b hb1 hb2
    have hFrobeniusStepMem := hFrobeniusMem ((z.translate2 N).step b)
    apply hTranslatedFiniteResult.2
    rintro _ ⟨β, rfl⟩
    dsimp only
    by_cases hβ : ((2 * N : ℕ) : ℝ) < β
    · rw [hTensorStepEqBot β hβ]; exact bot_le
    · push Not at hβ
      by_cases hBetaLeSubOne : β ≤ (b : ℝ) - 1
      · exact ((hTensorFrobeniusLe β _).trans (AuxiliaryTheory.Closed2.shift_antitone (by linarith) hOriginMem2)).trans le_sup_left
      · push Not at hBetaLeSubOne
        refine le_sup_of_le_right ?_
        have hStepDistLe : (z.translate2 N).step β ≤ (z.translate2 N).step b := by
          simp only [Filtration2.step_translate]
          rw [hzi (β - N)]
          apply z.anti
          have : ((b : ℤ) - N) ≤ ⌈β - N⌉ := by
            rw [Int.le_ceil_iff]; push_cast; linarith
          exact_mod_cast this
        calc v.T.scale2 (-β) (v.placeImage ((z.translate2 N).step β))
            ≤ v.T.scale2 (-β) (v.placeImage ((z.translate2 N).step b)) :=
              (AuxiliaryTheory.Closed2.shift_le_shift_iff _ (hFrobeniusMem _) hFrobeniusStepMem).2 (v.placeImage.monotone hStepDistLe)
          _ ≤ v.T.scale2 (-((2 * N : ℕ) : ℝ)) (v.placeImage ((z.translate2 N).step b)) :=
              AuxiliaryTheory.Closed2.shift_antitone (by linarith) hFrobeniusStepMem

theorem sum_icc_eq_sum_range_reverse (N : ℕ) (f : ℕ → ℝ) :
    ∑ b ∈ Finset.Icc 1 N, f b = ∑ i ∈ Finset.range N, f (N - i) := by
  apply Finset.sum_nbij' (fun b => N - b) (fun i => N - i)
  · intro b hb; simp only [Finset.mem_Icc, Finset.mem_range] at *; omega
  · intro i hi; simp only [Finset.mem_Icc, Finset.mem_range] at *; omega
  · intro b hb; simp only [Finset.mem_Icc] at *; omega
  · intro i hi; simp only [Finset.mem_range] at *; omega
  · intro b hb; simp only [Finset.mem_Icc] at hb; congr 1; omega

theorem heightAt_lift_le_gram_reduced (Z : ReductionData6 B ι R) (S : M.Sub Unit) {z : M.F} (hz : (Set.range z.step).Finite)
    (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) :
    B.T.heightAt (B.placeImage S) (B.stageFactor.nu2 z).pt.1 ≤ pairing2 (Filtration2.indicator2 (Z.red S)) (Z.restrictValue z).center2 := by
  obtain ⟨radius, hRadiusBound⟩ := Filtration2.exists_bound_of_finite_range hz
  set N : ℕ := ⌈(radius : ℝ)⌉₊ with hNEq3
  have hRadiusLeN : (radius : ℝ) ≤ N := Nat.le_ceil _
  have hR : Filtration2.SupportedIn z N := ⟨fun a ha => hRadiusBound.low a (by linarith), fun a ha => hRadiusBound.high a (by linarith)⟩
  obtain ⟨h1, h2, h3⟩ := lubMap_translate_step_bounds B.stageFactor hz hzi hR
  have hpure := B.pure2 S
  have hLubMapResult := height_at_le_sum_growth_rate_inf hpure.1 (B.stageFactor.lubMap (z.translate2 N)).pt.2 h1 h2
    (U := fun b => B.placeImage ((z.translate2 N).step b)) (fun b => (B.pure2 _).1) h3
  simp only [growth_rate_inf_frobenius_lifts_eq_dim Z] at hLubMapResult
  have hnz : (B.stageFactor.lubMap z).pt.1 ∈ B.T.L Unit := (B.stageFactor.lubMap z).pt.2
  have e2 : (B.stageFactor.nu2 z).pt.1 = B.T.scale2 (-(-z.mean2)) (B.stageFactor.lubMap z).pt.1 := by
    rw [neg_neg]; exact B.stageFactor.center_pt z
  have hna : (B.stageFactor.lubMap (z.translate2 N)).pt.1 = B.T.scale2 (-(N : ℝ)) (B.stageFactor.lubMap z).pt.1 :=
    B.stageFactor.map_shift z N
  have hHeightAtNegShift := AuxiliaryTheory.Closed2.heightAt_shift hpure.1 hnz (-z.mean2)
  have hHeightAtShiftN := AuxiliaryTheory.Closed2.heightAt_shift hpure.1 hnz (N : ℝ)
  rw [hna, hHeightAtShiftN] at hLubMapResult
  have hRedBot : Z.red (⊥ : M.Sub Unit) = ⊥ :=
    (FiniteRankModel.eq_of_le_of_dim_le bot_le (by rw [Z.dim_red, FiniteRankModel.dim_bot, FiniteRankModel.dim_bot])).symm
  have hIS : LocalModels.IntegralFiltration.HasIntegerSteps (Z.restrictValue z) := by
    intro a; rw [ReductionData6.step_reduce, ReductionData6.step_reduce, hzi a]
  have hReducedSupportedIn : Filtration2.SupportedIn (Z.restrictValue z) N :=
    ⟨fun a ha => by rw [ReductionData6.step_reduce, hR.low a ha, Z.red_top],
     fun a ha => by rw [ReductionData6.step_reduce, hR.high a ha, hRedBot]⟩
  have hip := LocalModels.IntegralFiltration.HasIntegerSteps.inner_indicator_add_eq_step_sum hIS hReducedSupportedIn (Z.red S)
  have hsum : ∑ b ∈ Finset.Icc 1 (2 * N), FiniteRankModel.size2 (M := R)
      (Z.red S ⊓ Z.red ((z.translate2 N).step b)) =
      ∑ i ∈ Finset.range (2 * N), AuxiliaryTheory.val (Z.red S ⊓ (Z.restrictValue z).step (N - i)) := by
    rw [sum_icc_eq_sum_range_reverse]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : i ≤ 2 * N := by simp only [Finset.mem_range] at hi; omega
    have hc : ((2 * N - i : ℕ) : ℝ) - N = N - i := by rw [Nat.cast_sub hi']; push_cast; ring
    rw [FiniteRankModel.val_eq_dim, ReductionData6.step_reduce, Filtration2.step_translate, hc]
  have hReducedGramEq : pairing2 (Filtration2.indicator2 (Z.red S)) (Z.restrictValue z).center2 =
      pairing2 (Filtration2.indicator2 (Z.red S)) (Z.restrictValue z) + (-(Z.restrictValue z).mean2) * (Filtration2.indicator2 (Z.red S)).mean2 :=
    Filtration2.inner_translate_right _ _ _
  have hValRedEq : AuxiliaryTheory.val (Z.red S) = FiniteRankModel.size2 S := by rw [FiniteRankModel.val_eq_dim, Z.dim_red]
  rw [Filtration2.degree_indicator, hValRedEq, (Z.degree_reduce z).1] at hReducedGramEq
  have hFrobeniusStageEq : B.T.heightAt (B.placeImage S) (B.stageFactor.nu2 z).pt.1 =
      B.T.heightAt (B.placeImage S) (B.stageFactor.lubMap z).pt.1 + -z.mean2 * B.T.growthRate (B.placeImage S) := by
    rw [e2]; exact hHeightAtNegShift
  rw [hFrobeniusStageEq, hReducedGramEq, hpure.2]
  rw [hpure.2] at hLubMapResult
  rw [hValRedEq] at hip
  linarith

end ZeroEstimates.Field.IntegralModelData
