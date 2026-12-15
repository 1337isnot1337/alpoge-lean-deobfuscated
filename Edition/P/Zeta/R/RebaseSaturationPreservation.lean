/- Reading edition
Compares shifted powers of the base and of a bounded level Λ in both directions. It shows
the relation value is constant along sandwiched pairs, and concludes that meeting with Λ
preserves saturation and growth rate.
-/

module
public import P.Zeta.R.RebasedClosedLatticeTheory
import P.Auxiliary.S.ShiftCalculusOnClosedSubobjects
import P.Auxiliary.S.SaturatedSubmoduleGrowthRates
import P.Auxiliary.R.RelativeHeightCalculusInMeasuredSystems

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv.LatticeRebase

open AuxiliaryTheory ZetaTheory.ScalarExtensionEquiv

variable {T : Closed2} {ι : Type} [Fintype ι]

namespace RebaseSaturation

theorem origin_mem_C2 : T.o ∈ T.C Unit := by
  have h := T.closure3 Unit (T.base_mem_closed Unit)
  rwa [AuxiliaryTheory.Closed2.pow_unit] at h

theorem shift_base_pow_le_shift_pow {Λ : T.Sub Unit} (hΛ : Λ ∈ T.C Unit) {E : ℝ} (hb : T.Bounded2 Λ E) (a : ℝ) :
    T.scale2 (a + E) (T.o.pow ι) ≤ T.scale2 a (Λ.pow ι) := by
  have hPowMem4 : T.o.pow ι ∈ T.C ι := T.closure3 ι (T.base_mem_closed ι)
  have hPowMem5 : Λ.pow ι ∈ T.C ι := AuxiliaryTheory.Closed2.pow_mem_scaled_span hΛ
  rw [AuxiliaryTheory.Closed2.shift_add5 a E hPowMem4]
  refine (AuxiliaryTheory.Closed2.shift_le_shift_iff a (T.tensorPow_mem E _ hPowMem4) hPowMem5).mpr ?_
  rw [AuxiliaryTheory.Closed2.shift_pow E origin_mem_C2]
  exact AuxiliaryTheory.SubmoduleModel.Sub.pow_mono hb.1

theorem shift_pow_le_shift_base_pow {Λ : T.Sub Unit} (hΛ : Λ ∈ T.C Unit) {E : ℝ} (hb : T.Bounded2 Λ E) (a : ℝ) :
    T.scale2 a (Λ.pow ι) ≤ T.scale2 (a + -E) (T.o.pow ι) := by
  have hPowMem4 : T.o.pow ι ∈ T.C ι := T.closure3 ι (T.base_mem_closed ι)
  have hPowMem5 : Λ.pow ι ∈ T.C ι := AuxiliaryTheory.Closed2.pow_mem_scaled_span hΛ
  rw [AuxiliaryTheory.Closed2.shift_add5 a (-E) hPowMem4]
  refine (AuxiliaryTheory.Closed2.shift_le_shift_iff a hPowMem5 (T.tensorPow_mem (-E) _ hPowMem4)).mpr ?_
  rw [AuxiliaryTheory.Closed2.shift_pow (-E) origin_mem_C2]
  exact AuxiliaryTheory.SubmoduleModel.Sub.pow_mono hb.2

theorem rel_shift_toReal_eq_of_sandwich {A B : T.Sub ι} (hA : A ∈ T.C ι) (hB : B ∈ T.C ι) {c : ℝ} (hc : 0 ≤ c)
    (hBA : B ≤ A) (hAB : T.scale2 c A ≤ B) (hfA : T.rel A (T.scale2 c A) ≠ ∞) (hfB : T.rel B (T.scale2 c B) ≠ ∞) :
    (T.rel B (T.scale2 c B)).toReal = (T.rel A (T.scale2 c A)).toReal := by
  have hTensorPowLe : T.scale2 c B ≤ T.scale2 c A := (AuxiliaryTheory.Closed2.shift_le_shift_iff c hB hA).mpr hBA
  have hBUpper : T.scale2 c B ≤ B := T.pow_le_pow_of_le c hc B hB
  have hAUpper : T.scale2 c A ≤ A := T.pow_le_pow_of_le c hc A hA
  have hAB' : T.rel A B ≠ ∞ := ne_top_of_le_ne_top hfA (MeasuredSystem2.rel_anti_right _ A hAB)
  have hRelBA : T.rel B A = 0 := T.rel_eq_zero_of_le hBA
  have hRelPowB : T.rel (T.scale2 c B) B = 0 := T.rel_eq_zero_of_le hBUpper
  have hRelPowA : T.rel (T.scale2 c A) A = 0 := T.rel_eq_zero_of_le hAUpper
  have hRelPowBA : T.rel (T.scale2 c B) (T.scale2 c A) = 0 := T.rel_eq_zero_of_le hTensorPowLe
  have r1 : T.rel (T.scale2 c A) (T.scale2 c B) = T.rel A B := AuxiliaryTheory.Closed2.rel_tensor_self c hA hB
  have e1 := AuxiliaryTheory.Closed2.stepIndex_add (S := A) (S' := B) (U := T.scale2 c B) hAB' (by rw [hRelBA]; exact ENNReal.zero_ne_top)
    hfB (by rw [hRelPowB]; exact ENNReal.zero_ne_top)
  have e2 := AuxiliaryTheory.Closed2.stepIndex_add (S := A) (S' := T.scale2 c A) (U := T.scale2 c B) hfA
    (by rw [hRelPowA]; exact ENNReal.zero_ne_top) (by rw [r1]; exact hAB') (by rw [hRelPowBA]; exact ENNReal.zero_ne_top)
  simp only [AuxiliaryTheory.Closed2.stepIndex, hRelBA, hRelPowB, hRelPowA, hRelPowBA, r1, ENNReal.toReal_zero, sub_zero] at e1 e2
  linarith

end RebaseSaturation

open RebaseSaturation

variable {Λ : T.Sub Unit}

theorem saturated_inf_shift_and_growthRate (h : IsBoundedLattice T Λ) {E : ℝ} (hE : 0 ≤ E) (hb : T.Bounded2 Λ E) {S : T.Sub ι}
    (hS : T.isIntegralSaturated S) :
    (T.absorb_shift Λ h).isIntegralSaturated (Λ.pow ι ⊓ T.scale2 (-E) S) ∧ (T.absorb_shift Λ h).growthRate (Λ.pow ι ⊓ T.scale2 (-E) S) = T.growthRate S := by
  obtain ⟨hSC, hSo, hSt⟩ := hS
  have hPowMemC : T.o.pow ι ∈ T.C ι := T.closure3 ι (T.base_mem_closed ι)
  have hLambdaMem : Λ ∈ T.C Unit := T.closure3 Unit h.1
  have hQ : Λ.pow ι ∈ T.C ι := AuxiliaryTheory.Closed2.pow_mem_scaled_span hLambdaMem
  have hTensorNegESMem : T.scale2 (-E) S ∈ T.C ι := T.tensorPow_mem (-E) S hSC
  have hX : Λ.pow ι ⊓ T.scale2 (-E) S ∈ T.C ι := (T.C ι).inf_mem hQ hTensorNegESMem
  have hpure : (T.absorb_shift Λ h).isIntegralSaturated (Λ.pow ι ⊓ T.scale2 (-E) S) := by
    refine ⟨hX, inf_le_left, fun t ht => ?_⟩
    show Λ.pow ι ⊓ T.scale2 (-E) S ⊓ T.scale2 t (Λ.pow ι) = T.scale2 t (Λ.pow ι ⊓ T.scale2 (-E) S)
    have key := congrArg (T.scale2 (-E)) (hSt t ht)
    rw [AuxiliaryTheory.Closed2.shift_inf (-E) hSC (T.tensorPow_mem t _ hPowMemC), ← AuxiliaryTheory.Closed2.shift_add5 (-E) t hPowMemC,
      ← AuxiliaryTheory.Closed2.shift_add5 (-E) t hSC, show -E + t = t + -E by ring] at key
    have hTensorLambdaLeSelf : T.scale2 t (Λ.pow ι) ≤ Λ.pow ι := T.pow_le_pow_of_le t ht _ hQ
    have hTensorLambdaLeShifted : T.scale2 t (Λ.pow ι) ≤ T.scale2 (t + -E) (T.o.pow ι) := shift_pow_le_shift_base_pow hLambdaMem hb t
    rw [AuxiliaryTheory.Closed2.shift_inf t hQ hTensorNegESMem, ← AuxiliaryTheory.Closed2.shift_add5 t (-E) hSC, ← key]
    apply le_antisymm
    · exact le_inf inf_le_right (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans hTensorLambdaLeShifted))
    · exact le_inf (le_inf (inf_le_left.trans hTensorLambdaLeSelf) (inf_le_right.trans inf_le_left)) inf_le_left
  refine ⟨hpure, ?_⟩
  set c : ℝ := 2 * E + 1 with hcDef3
  have hc : 0 ≤ c := by rw [hcDef3]; linarith
  have hcpos : 0 < c := by rw [hcDef3]; linarith
  have hRelInfEq : T.rel (Λ.pow ι ⊓ T.scale2 (-E) S) (T.scale2 c (Λ.pow ι ⊓ T.scale2 (-E) S)) =
      ENNReal.ofReal (c * (T.absorb_shift Λ h).growthRate (Λ.pow ι ⊓ T.scale2 (-E) S)) :=
    AuxiliaryTheory.Closed2.isIntegralSaturated.rel_tensor_self hpure hc
  have hRelSEq : T.rel S (T.scale2 c S) = ENNReal.ofReal (c * T.growthRate S) :=
    AuxiliaryTheory.Closed2.isIntegralSaturated.rel_tensor_self ⟨hSC, hSo, hSt⟩ hc
  have hRelTensorNegEEq : T.rel (T.scale2 (-E) S) (T.scale2 c (T.scale2 (-E) S)) = T.rel S (T.scale2 c S) := by
    rw [← AuxiliaryTheory.Closed2.shift_add5 c (-E) hSC, add_comm c (-E), AuxiliaryTheory.Closed2.shift_add5 (-E) c hSC,
      AuxiliaryTheory.Closed2.rel_tensor_self (-E) hSC (T.tensorPow_mem c S hSC)]
  have hsq : T.scale2 c (T.scale2 (-E) S) ≤ Λ.pow ι ⊓ T.scale2 (-E) S := by
    refine le_inf ?_ (T.pow_le_pow_of_le c hc _ hTensorNegESMem)
    rw [← AuxiliaryTheory.Closed2.shift_add5 c (-E) hSC]
    calc T.scale2 (c + -E) S ≤ T.scale2 (c + -E) (T.o.pow ι) := (AuxiliaryTheory.Closed2.shift_le_shift_iff _ hSC hPowMemC).mpr hSo
      _ ≤ T.scale2 (0 + E) (T.o.pow ι) := AuxiliaryTheory.Closed2.shift_antitone (by rw [hcDef3]; linarith) hPowMemC
      _ ≤ T.scale2 0 (Λ.pow ι) := shift_base_pow_le_shift_pow hLambdaMem hb 0
      _ = Λ.pow ι := AuxiliaryTheory.Closed2.shift_zero hQ
  have heq := rel_shift_toReal_eq_of_sandwich hTensorNegESMem hX hc inf_le_right hsq
    (by rw [hRelTensorNegEEq, hRelSEq]; exact ENNReal.ofReal_ne_top) (by rw [hRelInfEq]; exact ENNReal.ofReal_ne_top)
  rw [hRelInfEq, hRelTensorNegEEq, hRelSEq] at heq
  have h0 : 0 ≤ (T.absorb_shift Λ h).growthRate (Λ.pow ι ⊓ T.scale2 (-E) S) := ENNReal.toReal_nonneg
  have h1 : 0 ≤ T.growthRate S := ENNReal.toReal_nonneg
  rw [ENNReal.toReal_ofReal (mul_nonneg hc h0), ENNReal.toReal_ofReal (mul_nonneg hc h1)] at heq
  exact mul_left_cancel₀ hcpos.ne' heq

end ZetaTheory.ScalarExtensionEquiv.LatticeRebase
