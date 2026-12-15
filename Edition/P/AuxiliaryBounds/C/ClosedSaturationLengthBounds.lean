/- Reading edition
For saturated subobjects, proves tensor power meet and join inequalities, bounds relative
length by sums of growth rates of joins, and controls local pairings by Gram values of
reductions.
-/

module

public import P.AuxiliaryBounds.F.FrobeniusLiftIntersectionDimension
import P.Auxiliary.L.LatticeGrowthRateViaShifts
import P.Auxiliary.I.IntegerStepFiltrations
import P.Auxiliary.L.LocalHeightsUnderMatrixOperations
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.Auxiliary.B.BoundedStepProfilesAndIntegrals

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal ENNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone

namespace Closed2
variable {T : AuxiliaryTheory.Closed2}

theorem tensorPow_neg_inf_o_eq {U : T.Sub Unit} (hU : T.isIntegralSaturated U) {t : ℝ} (ht : 0 ≤ t) : T.scale2 (-t) U ⊓ T.o = U := by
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

theorem origin_mem_closed : T.o ∈ T.C Unit := by
  simpa [AuxiliaryTheory.Closed2.pow_unit] using (AuxiliaryTheory.Closed2.base_pow_mem_closed (T := T) (ι := Unit))

theorem tensorPow_inf_le_join {S U n : T.Sub Unit} (hS : T.isIntegralSaturated S) (hU : T.isIntegralSaturated U) (hn : n ∈ T.C Unit) {b N : ℝ}
    (hBLeN2 : b ≤ N) (affine_height_linear_forms_le_add_const : n ≤ T.scale2 (1 - b) T.o ⊔ T.scale2 (-N) U) :
    T.scale2 b (n ⊓ T.scale2 (-b) S) ≤ S ⊓ T.joinShiftedUnit 1 U := by
  have hOriginMem2 := origin_mem_closed (T := T)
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
    rw [sup_inf_assoc_of_le _ (T.pow_le_pow_of_le 1 zero_le_one _ hOriginMem2), tensorPow_neg_inf_o_eq hU (by linarith)]
  rw [e1]
  refine le_inf inf_le_right ?_
  calc T.scale2 b n ⊓ S ≤ (T.scale2 1 T.o ⊔ T.scale2 (-(N - b)) U) ⊓ T.o := inf_le_inf h1 hSo
    _ = T.scale2 1 T.o ⊔ U := h2
    _ = T.joinShiftedUnit 1 U := by simp [AuxiliaryTheory.Closed2.joinShiftedUnit, AuxiliaryTheory.Closed2.pow_unit, sup_comm]

theorem rel_le_sum_of_layers {S n : T.Sub Unit} (hS : T.isIntegralSaturated S) (hn : n ∈ T.C Unit) (hon : T.o ≤ n) {N : ℕ}
    {U : ℕ → T.Sub Unit} (hU : ∀ b, T.isIntegralSaturated (U b))
    (affine_height_linear_forms_le_add_const : ∀ b : ℕ, 1 ≤ b → b ≤ N → n ≤ T.scale2 (1 - (b : ℝ)) T.o ⊔ T.scale2 (-(N : ℝ)) (U b)) :
    ∀ m : ℕ, m ≤ N → T.rel (n ⊓ T.scale2 (-(m : ℝ)) S) S ≤
      ∑ b ∈ Finset.Icc 1 m, ENNReal.ofReal (T.growthRate (T.joinShiftedUnit 1 S ⊓ T.joinShiftedUnit 1 (U b))) := by
  have hOriginMem2 := origin_mem_closed (T := T)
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
      rw [this, ← AuxiliaryTheory.Closed2.shift_inf _ (T.tensorPow_mem _ _ hS.1) hOriginMem2, tensorPow_neg_inf_o_eq hS zero_le_one]
    have hTensorPowInfEq : (n ⊓ T.scale2 (-((m + 1 : ℕ) : ℝ)) S) ⊓ (n ⊓ T.scale2 (-(m : ℝ)) S) =
        (n ⊓ T.scale2 (-((m + 1 : ℕ) : ℝ)) S) ⊓ T.scale2 (-(m : ℝ)) T.o := by
      rw [inf_eq_right.2 (inf_le_inf_left n a1), inf_assoc, a2]
    have hXC : n ⊓ T.scale2 (-((m + 1 : ℕ) : ℝ)) S ∈ T.C Unit := (T.C Unit).inf_mem hn (T.tensorPow_mem _ _ hS.1)
    have hle : T.scale2 ((m + 1 : ℕ) : ℝ) (n ⊓ T.scale2 (-((m + 1 : ℕ) : ℝ)) S) ≤ T.joinShiftedUnit 1 S ⊓ T.joinShiftedUnit 1 (U (m + 1)) :=
      (tensorPow_inf_le_join hS (hU _) hn (by exact_mod_cast hm) (affine_height_linear_forms_le_add_const (m + 1) (by omega) hm)).trans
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

theorem lengthDefect_le_sum {S n : T.Sub Unit} (hS : T.isIntegralSaturated S) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) {N : ℕ}
    (hnN : n ≤ T.scale2 (-(N : ℝ)) T.o) {U : ℕ → T.Sub Unit} (hU : ∀ b, T.isIntegralSaturated (U b))
    (affine_height_linear_forms_le_add_const : ∀ b : ℕ, 1 ≤ b → b ≤ N → n ≤ T.scale2 (1 - (b : ℝ)) T.o ⊔ T.scale2 (-(N : ℝ)) (U b)) :
    T.heightAt S n ≤ ∑ b ∈ Finset.Icc 1 N, T.growthRate (T.joinShiftedUnit 1 S ⊓ T.joinShiftedUnit 1 (U b)) := by
  rw [AuxiliaryTheory.Closed2.heightAt_eq_of_le hS hn hnN, AuxiliaryTheory.Closed2.pow_unit, AuxiliaryTheory.Closed2.stepIndex]
  have hch := rel_le_sum_of_layers hS (T.closure3 Unit hn) hon hU affine_height_linear_forms_le_add_const N le_rfl
  have hnn : ∀ b, 0 ≤ T.growthRate (T.joinShiftedUnit 1 S ⊓ T.joinShiftedUnit 1 (U b)) := fun b => ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => hnn b)] at hch
  have h1 := ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg (fun b _ => hnn b)) hch
  linarith [ENNReal.toReal_nonneg (a := T.rel S (n ⊓ T.scale2 (-(N : ℝ)) S))]

end Closed2

section Arith
variable {A : ArithmeticModel}

theorem lubMap_translate_bounds (P : Nat.Primes) {z : A.M.F} (hz : (Set.range z.step).Finite)
    (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) {R : ℕ} (hR : Filtration2.SupportedIn z R) :
    (A.pl P).T.o ≤ ((A.pl P).lubMap (z.translate2 R)).pt.1 ∧
    ((A.pl P).lubMap (z.translate2 R)).pt.1 ≤ (A.pl P).T.scale2 (-((2 * R : ℕ) : ℝ)) (A.pl P).T.o ∧
    ∀ b : ℕ, 1 ≤ b → b ≤ 2 * R → ((A.pl P).lubMap (z.translate2 R)).pt.1 ≤
      (A.pl P).T.scale2 (1 - (b : ℝ)) (A.pl P).T.o ⊔
        (A.pl P).T.scale2 (-((2 * R : ℕ) : ℝ)) (A.placeImage P ((z.translate2 R).step b)) := by
  have hOriginMem2 : (A.pl P).T.o ∈ (A.pl P).T.C Unit := Closed2.origin_mem_closed
  have hfin : (Set.range (z.translate2 R).step).Finite := by
    refine hz.subset ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨a - R, by simp⟩
  have hPlSpec := (A.pl P).lubMapSpec (z.translate2 R) hfin
  have hFrobeniusMem : ∀ S, (A.pl P).placeImage S ∈ (A.pl P).T.C Unit := fun S => ((A.pl P).pure S).1
  have hFrobLeO : ∀ S, (A.pl P).placeImage S ≤ (A.pl P).T.o := fun S => by
    simpa [AuxiliaryTheory.Closed2.pow_unit] using ((A.pl P).pure S).2.1
  have hTensorPowLe : ∀ β S, (A.pl P).T.scale2 (-β) ((A.pl P).placeImage S) ≤ (A.pl P).T.scale2 (-β) (A.pl P).T.o := fun β S =>
    (AuxiliaryTheory.Closed2.shift_le_shift_iff _ (hFrobeniusMem S) hOriginMem2).2 (hFrobLeO S)
  have hTensorBot : ∀ β : ℝ, ((2 * R : ℕ) : ℝ) < β → (A.pl P).T.scale2 (-β) ((A.pl P).placeImage ((z.translate2 R).step β)) = ⊥ := by
    intro β hβ
    have : (z.translate2 R).step β = ⊥ := by
      simp only [Filtration2.step_translate]; exact hR.high _ (by push_cast at hβ; linarith)
    rw [this, (A.pl P).lift_bot, AuxiliaryTheory.Closed2.shift_bot]
  refine ⟨?_, ?_, ?_⟩
  · apply hPlSpec.1
    refine ⟨0, ?_⟩
    have : (z.translate2 R).step 0 = ⊤ := by
      simp only [Filtration2.step_translate, zero_sub]; exact hR.low _ le_rfl
    dsimp only
    rw [this, (A.pl P).lift_top2, neg_zero]
    exact AuxiliaryTheory.Closed2.shift_zero hOriginMem2
  · apply hPlSpec.2
    rintro _ ⟨β, rfl⟩
    dsimp only
    by_cases hβ : ((2 * R : ℕ) : ℝ) < β
    · rw [hTensorBot β hβ]; exact bot_le
    · push_neg at hβ
      exact (hTensorPowLe β _).trans (AuxiliaryTheory.Closed2.shift_antitone (by linarith) hOriginMem2)
  · intro b hb1 hb2
    rw [ArithmeticModel.embeddingEq]
    have hFrobStepMem := hFrobeniusMem ((z.translate2 R).step b)
    apply hPlSpec.2
    rintro _ ⟨β, rfl⟩
    dsimp only
    by_cases hβ : ((2 * R : ℕ) : ℝ) < β
    · rw [hTensorBot β hβ]; exact bot_le
    · push_neg at hβ
      by_cases hBetaLeB2 : β ≤ (b : ℝ) - 1
      · exact ((hTensorPowLe β _).trans (AuxiliaryTheory.Closed2.shift_antitone (by linarith) hOriginMem2)).trans le_sup_left
      · push_neg at hBetaLeB2
        refine le_sup_of_le_right ?_
        have hStepDistLe : (z.translate2 R).step β ≤ (z.translate2 R).step b := by
          simp only [Filtration2.step_translate]
          rw [hzi (β - R)]
          apply z.anti
          have : ((b : ℤ) - R) ≤ ⌈β - R⌉ := by
            rw [Int.le_ceil_iff]; push_cast; linarith
          exact_mod_cast this
        calc (A.pl P).T.scale2 (-β) ((A.pl P).placeImage ((z.translate2 R).step β))
            ≤ (A.pl P).T.scale2 (-β) ((A.pl P).placeImage ((z.translate2 R).step b)) :=
              (AuxiliaryTheory.Closed2.shift_le_shift_iff _ (hFrobeniusMem _) hFrobStepMem).2 ((A.pl P).placeImage.monotone hStepDistLe)
          _ ≤ (A.pl P).T.scale2 (-((2 * R : ℕ) : ℝ)) ((A.pl P).placeImage ((z.translate2 R).step b)) :=
              AuxiliaryTheory.Closed2.shift_antitone (by linarith) hFrobStepMem

theorem sum_Icc_eq_sum_range_rev (N : ℕ) (f : ℕ → ℝ) :
    ∑ b ∈ Finset.Icc 1 N, f b = ∑ i ∈ Finset.range N, f (N - i) := by
  apply Finset.sum_nbij' (fun b => N - b) (fun i => N - i)
  · intro b hb; simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at *; omega
  · intro i hi; simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at *; omega
  · intro b hb; simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at *; omega
  · intro i hi; simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at *; omega
  · intro b hb; simp only [Finset.mem_Icc] at hb; congr 1; omega

theorem pairing_le_gram_reduce (hW : LiftIntersectionMatchesReductionDim A) (P : Nat.Primes) (S : A.M.Sub Unit) {z : A.M.F}
    (hz : (Set.range z.step).Finite) (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) :
    A.localHeight P S ((A.pl P).nu2 z) ≤ pairing2 (Filtration2.indicator2 (A.red P S)) (A.restrictValue P z).center2 := by
  obtain ⟨radius18, hSizePos2⟩ := Filtration2.exists_bound_of_finite_range hz
  set R : ℕ := ⌈(radius18 : ℝ)⌉₊ with hRDef
  have hRadiusLe : (radius18 : ℝ) ≤ R := Nat.le_ceil _
  have hR : Filtration2.SupportedIn z R := ⟨fun a ha => hSizePos2.low a (by linarith), fun a ha => hSizePos2.high a (by linarith)⟩
  obtain ⟨h1, h2, h3⟩ := lubMap_translate_bounds P hz hzi hR
  have hpure := A.pure2 P S
  have hClosedSpec := Closed2.lengthDefect_le_sum hpure.1 ((A.pl P).lubMap (z.translate2 R)).pt.2 h1 h2
    (U := fun b => A.placeImage P ((z.translate2 R).step b)) (fun b => (A.pure2 P _).1) h3
  simp only [hW P S] at hClosedSpec
  have hnz := ((A.pl P).lubMap z).pt.2
  have e2 : ((A.pl P).nu2 z).pt.1 = (A.pl P).T.scale2 (-(-z.mean2)) ((A.pl P).lubMap z).pt.1 := by
    rw [neg_neg]; exact (A.pl P).center_pt z
  have hHeightAtNegShift := AuxiliaryTheory.Closed2.heightAt_shift hpure.1 hnz (-z.mean2)
  have hClosedEq := AuxiliaryTheory.Closed2.heightAt_shift hpure.1 hnz (R : ℝ)
  rw [(A.pl P).map_shift z R, hClosedEq] at hClosedSpec
  have hRedBot : A.red P (⊥ : A.M.Sub Unit) = ⊥ :=
    (FiniteRankModel.eq_of_le_of_dim_le bot_le (by rw [A.dim_red, FiniteRankModel.dim_bot, FiniteRankModel.dim_bot])).symm
  have hIS : LocalModels.IntegralFiltration.HasIntegerSteps (A.restrictValue P z) := by
    intro a; rw [ArithmeticModel.step_reduce, ArithmeticModel.step_reduce, hzi a]
  have hRedSupported : Filtration2.SupportedIn (A.restrictValue P z) R :=
    ⟨fun a ha => by rw [ArithmeticModel.step_reduce, hR.low a ha, A.reduction_top P],
     fun a ha => by rw [ArithmeticModel.step_reduce, hR.high a ha, hRedBot]⟩
  have hip := LocalModels.IntegralFiltration.HasIntegerSteps.inner_indicator_add_eq_step_sum hIS hRedSupported (A.red P S)
  have hsum : ∑ b ∈ Finset.Icc 1 (2 * R), FiniteRankModel.size2 (M := (A.res P).M)
      (A.red P S ⊓ A.red P ((z.translate2 R).step b)) =
      ∑ i ∈ Finset.range (2 * R), val (A.red P S ⊓ (A.restrictValue P z).step (R - i)) := by
    rw [sum_Icc_eq_sum_range_rev]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : i ≤ 2 * R := by simp only [Finset.mem_range] at hi; omega
    have hc : ((2 * R - i : ℕ) : ℝ) - R = R - i := by rw [Nat.cast_sub hi']; push_cast; ring
    rw [FiniteRankModel.val_eq_dim, ArithmeticModel.step_reduce, Filtration2.step_translate, hc]
  have hGramEq : pairing2 (Filtration2.indicator2 (A.red P S)) (A.restrictValue P z).center2 =
      pairing2 (Filtration2.indicator2 (A.red P S)) (A.restrictValue P z) + (-(A.restrictValue P z).mean2) * (Filtration2.indicator2 (A.red P S)).mean2 :=
    Filtration2.inner_translate_right _ _ _
  have hValRed : val (A.red P S) = FiniteRankModel.size2 S := by rw [FiniteRankModel.val_eq_dim, A.dim_red]
  rw [Filtration2.degree_indicator, hValRed, ArithmeticModel.degree_reduce] at hGramEq
  have hEvalEq : A.localHeight P S ((A.pl P).nu2 z) =
      (A.pl P).T.heightAt (A.placeImage P S) ((A.pl P).lubMap z).pt.1 + -z.mean2 * (A.pl P).T.growthRate (A.placeImage P S) := by
    rw [← hHeightAtNegShift, ← e2]; rfl
  rw [hEvalEq, hGramEq, hpure.2]
  rw [hpure.2] at hClosedSpec
  rw [hValRed] at hip
  linarith

theorem localPairing_le_gram_reduce (hW : LiftIntersectionMatchesReductionDim A) (P : Nat.Primes) {y z : A.M.F} (hy : (Set.range y.step).Finite)
    (hz : (Set.range z.step).Finite) (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) :
    (A.pl P).b y ((A.pl P).nu2 z) ≤ pairing2 (A.restrictValue P y) (A.restrictValue P z).center2 := by
  have hnNonneg : (A.pl P).volume3 ((A.pl P).nu2 z) = 0 := ((A.pl P).center_properties z z).2.1
  rw [ArithmeticModel.b_eq_integral_localHeight P hy hnNonneg]
  obtain ⟨radius18, hSizePos2⟩ := Filtration2.exists_bound_of_finite_range hy
  have hR : (0 : ℝ) ≤ radius18 := radius18.2
  have hStepTop : (A.restrictValue P y).step (-(radius18 : ℝ)) = ⊤ := by
    rw [ArithmeticModel.step_reduce, hSizePos2.low _ le_rfl, A.reduction_top P]
  have hRedBot : A.red P (⊥ : A.M.Sub Unit) = ⊥ :=
    (FiniteRankModel.eq_of_le_of_dim_le bot_le (by rw [A.dim_red, FiniteRankModel.dim_bot, FiniteRankModel.dim_bot])).symm
  have hStepBot : ∀ a > (radius18 : ℝ), (A.restrictValue P y).step a = ⊥ := fun a ha => by
    rw [ArithmeticModel.step_reduce, hSizePos2.high a ha, hRedBot]
  have hMass4 : mass2 ((A.res P).M.Sub Unit) = 1 := by rw [FiniteRankModel.lattice_unitDim_eq]; exact (A.res P).mass
  rw [Filtration2.inner_eq_integral_of_step_bounds hR hStepTop hStepBot, Filtration2.degree_truncation hMass4, mul_zero, zero_add]
  have hOutsideZero : ∀ a ∉ Set.Ioc (-(radius18 : ℝ)) radius18, A.localHeight P (y.step a) ((A.pl P).nu2 z) = 0 := by
    intro a ha
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ha
    rcases ha with ha | ha
    · rw [hSizePos2.low a ha]; exact ArithmeticModel.localHeight_top_of_volume_zero P hnNonneg
    · rw [hSizePos2.high a ha]; exact ArithmeticModel.localHeight_bot P _
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hOutsideZero,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hfi : MeasureTheory.Integrable fun a => A.localHeight P (y.step a) ((A.pl P).nu2 z) :=
    Filtration2.integrable_step_of_finite_range hy (fun S => A.localHeight P S ((A.pl P).nu2 z)) (ArithmeticModel.localHeight_bot P _) (ArithmeticModel.localHeight_top_of_volume_zero P hnNonneg)
  refine intervalIntegral.integral_mono_on (by linarith) hfi.intervalIntegrable
    (Filtration2.intervalIntegrable_inner_indicator (A.restrictValue P y) _ _ _) (fun a _ => ?_)
  rw [ArithmeticModel.step_reduce]
  exact pairing_le_gram_reduce hW P _ hz hzi

theorem pairing_bound_of_dimension_identity {A : ArithmeticModel} (h : LiftIntersectionMatchesReductionDim A) : PlaceBoundByCenteredReduction A := by
  intro P y z hz hzi
  have hnNonneg : (A.pl P).volume3 ((A.pl P).nu2 z) = 0 := ((A.pl P).center_properties z z).2.1
  have hMass4 : mass2 ((A.res P).M.Sub Unit) = 1 := by rw [FiniteRankModel.lattice_unitDim_eq]; exact (A.res P).mass
  have hValUnit : mass2 (A.M.Sub Unit) = 1 := PrimeCoordinates.mass_sub_eq_one A
  have hf : Continuous fun y : A.M.F => (A.pl P).b y ((A.pl P).nu2 z) := by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (dist ((A.pl P).nu2 z) ImportedChain.o))
      fun y y' => ?_).continuous
    have h4 := ((A.pl P).center_properties y y').2.2.2.2 _ ImportedChain.o hnNonneg (A.pl P).height_origin
    rw [(A.pl P).busemann_origin, (A.pl P).busemann_origin, sub_zero, sub_zero] at h4
    rw [Real.dist_eq, Real.coe_toNNReal _ dist_nonneg, mul_comm]
    exact h4.trans (mul_le_mul_of_nonneg_right (Filtration2.dist_truncation_le hValUnit y y') dist_nonneg)
  have hg : Continuous fun y : A.M.F => pairing2 (A.restrictValue P y).center2 (A.restrictValue P z).center2 := by
    have hc : Continuous fun y : A.M.F => (A.restrictValue P y).center2 :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun y y' => by
        rw [NNReal.coe_one, one_mul]
        exact (Filtration2.dist_truncation_le hMass4 _ _).trans (PrimeCoordinates.lipschitz_reduce P y y')).continuous
    unfold MetricCone.pairing2 MetricCone.norm2
    fun_prop
  have hClosedSet : IsClosed {y : A.M.F | (A.pl P).b y ((A.pl P).nu2 z) ≤ pairing2 (A.restrictValue P y).center2 (A.restrictValue P z).center2} :=
    isClosed_le hf hg
  have hsub : {y : A.M.F | (Set.range y.step).Finite} ⊆
      {y : A.M.F | (A.pl P).b y ((A.pl P).nu2 z) ≤ pairing2 (A.restrictValue P y).center2 (A.restrictValue P z).center2} := by
    intro y hy
    have e : pairing2 (A.restrictValue P y).center2 (A.restrictValue P z).center2 = pairing2 (A.restrictValue P y) (A.restrictValue P z).center2 := by
      rw [Filtration2.inner_truncation hMass4]
      have := Filtration2.inner_translate_right (A.restrictValue P y) (A.restrictValue P z) (-(A.restrictValue P z).mean2)
      change _ = pairing2 (A.restrictValue P y) ((A.restrictValue P z).translate2 (-(A.restrictValue P z).mean2))
      rw [this]; ring
    simp only [Set.mem_setOf_eq, e]
    exact localPairing_le_gram_reduce h P hy hz hzi
  have hd : closure {y : A.M.F | (Set.range y.step).Finite} = Set.univ := Filtration2.dense_finite_range.closure_eq
  exact hClosedSet.closure_subset_iff.2 hsub (hd ▸ Set.mem_univ y)

end Arith

end ZeroEstimates
