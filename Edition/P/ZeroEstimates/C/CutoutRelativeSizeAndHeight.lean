/- Reading edition
Computes relative sizes of cutouts against tensor powers using dimension and identifies
height with the finite relative size of a cutout against the original realization.
-/

module
public import P.ZeroEstimates.S.SlopeEstimateDataAndMatrices
import P.Auxiliary.S.SaturatedShiftStepIndex
import P.Auxiliary.R.RelativeSizeCalculusDimension

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroEstimates.Field.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.LocalModels

variable {𝔽 : Type} [Field 𝔽] {M : FiniteRankModel.{0} 𝔽} {T : Closed2} (b : DimensionRealization M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem cut_out_in_weight_mem_class (hn : n ∈ T.L Unit) (S : M.Sub ι) : cut2 b n E S ∈ T.C ι :=
  (T.C ι).inf_mem (Closed2.pow_mem_scaled_span (T.closure3 Unit hn)) (T.tensorPow_mem _ _ (b.pure S).1.1)

theorem tensorPow_comm {T : Closed2} {ι : Type} [Fintype ι] {X : T.Sub ι} (hX : X ∈ T.C ι) (s t : ℝ) :
    T.scale2 t (T.scale2 s X) = T.scale2 s (T.scale2 t X) := by
  rw [← Closed2.shift_add5 _ _ hX, ← Closed2.shift_add5 _ _ hX, add_comm]

theorem pow_le_tensorPow_base_pow {T : Closed2} {ι : Type} [Fintype ι] {n : T.Sub Unit} {E : ℝ}
    (hNLeTensorPow : n ≤ T.scale2 (-E) T.o) : n.pow ι ≤ T.scale2 (-E) (T.o.pow ι) := by
  have hOriginMem3 : T.o ∈ T.C Unit := T.closure3 Unit AuxiliaryTheory.BaseLattice.base_mem_unit
  rw [Closed2.shift_pow _ hOriginMem3]
  exact SubmoduleModel.Sub.pow_mono hNLeTensorPow

theorem realization_le_cutout {𝔽 : Type} [Field 𝔽] {M : FiniteRankModel.{0} 𝔽} {T : Closed2} (b : DimensionRealization M T) {n : T.Sub Unit}
    {E : ℝ} {ι : Type} [Fintype ι] (hE : 0 ≤ E) (hon : T.o ≤ n) (S : M.Sub ι) : b.placeImage S ≤ cut2 b n E S := by
  have hB := (b.pure S).1
  refine le_inf (hB.2.1.trans (SubmoduleModel.Sub.pow_mono hon)) ?_
  have h := Closed2.shift_antitone (show -E ≤ 0 by linarith) hB.1
  rwa [Closed2.shift_zero hB.1] at h

theorem rel_cutout_realization_ne_top {𝔽 : Type} [Field 𝔽] {M : FiniteRankModel.{0} 𝔽} {T : Closed2} (b : DimensionRealization M T)
    {n : T.Sub Unit} {E : ℝ} {ι : Type} [Fintype ι] (S : M.Sub ι) : T.rel (cut2 b n E S) (b.placeImage S) ≠ ⊤ := by
  have h := MeasuredSystem.rel_mono_left _ (inf_le_right : cut2 b n E S ≤ T.scale2 (-E) (b.placeImage S)) (b.placeImage S)
  rw [AuxiliaryTheory.BaseLattice.rel_shift_self (b.pure S).1] at h
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h

theorem cutout_inf_tensorPow_eq (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (hNLeTensorPow : n ≤ T.scale2 (-E) T.o)
    (S : M.Sub ι) {t : ℝ} (ht : 0 ≤ t) :
    cut2 b n E S ⊓ T.scale2 t (n.pow ι) = T.scale2 t (cut2 b n E S) := by
  clear hE hon
  have hB := (b.pure S).1
  have hBC : b.placeImage S ∈ T.C ι := hB.1
  have hNPowMem : n.pow ι ∈ T.C ι := Closed2.pow_mem_scaled_span (T.closure3 Unit hn)
  have hOriginMem3 : T.o.pow ι ∈ T.C ι := Closed2.base_pow_mem_closed
  have hTensorLiftMem : T.scale2 (-E) (b.placeImage S) ∈ T.C ι := T.tensorPow_mem _ _ hBC
  have hnt : T.scale2 t (n.pow ι) ≤ T.scale2 (-E) (T.scale2 t (T.o.pow ι)) := by
    rw [← tensorPow_comm hOriginMem3]
    exact (Closed2.shift_le_shift_iff t hNPowMem (T.tensorPow_mem _ _ hOriginMem3)).2 (pow_le_tensorPow_base_pow hNLeTensorPow)
  have hTensorLiftInf : T.scale2 (-E) (T.scale2 t (b.placeImage S)) = T.scale2 (-E) (b.placeImage S) ⊓ T.scale2 (-E) (T.scale2 t (T.o.pow ι)) := by
    rw [← hB.2.2 t ht, Closed2.shift_inf _ hBC (T.tensorPow_mem _ _ hOriginMem3)]
  have hmono : T.scale2 (-E) (T.scale2 t (b.placeImage S)) ≤ T.scale2 (-E) (b.placeImage S) :=
    (Closed2.shift_le_shift_iff (-E) (T.tensorPow_mem _ _ hBC) hBC).2 (T.pow_le_pow_of_le t ht _ hBC)
  rw [cut2, Closed2.shift_inf t hNPowMem hTensorLiftMem, tensorPow_comm hBC]
  apply le_antisymm
  · refine le_inf inf_le_right ?_
    rw [hTensorLiftInf]
    exact le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans hnt)
  · exact le_inf (le_inf (inf_le_left.trans (T.pow_le_pow_of_le t ht _ hNPowMem)) (inf_le_right.trans hmono)) inf_le_left

theorem rel_cutout_tensorPow_pow (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (hNLeTensorPow : n ≤ T.scale2 (-E) T.o)
    (S : M.Sub ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel (cut2 b n E S) (T.scale2 t (n.pow ι)) = ENNReal.ofReal (t * FiniteRankModel.size2 S) := by
  have hB := (b.pure S).1
  have hBC : b.placeImage S ∈ T.C ι := hB.1
  have hX : cut2 b n E S ∈ T.C ι := cut_out_in_weight_mem_class b hn S
  have hBX : b.placeImage S ≤ cut2 b n E S := realization_le_cutout b hE hon S
  have hfin := rel_cutout_realization_ne_top b (n := n) (E := E) S
  have hTensorCutLe : T.scale2 t (cut2 b n E S) ≤ cut2 b n E S := T.pow_le_pow_of_le t ht _ hX
  have hBt : T.scale2 t (b.placeImage S) ≤ b.placeImage S := T.pow_le_pow_of_le t ht _ hBC
  have hTensorLe : T.scale2 t (b.placeImage S) ≤ T.scale2 t (cut2 b n E S) := (Closed2.shift_le_shift_iff t hBC hX).2 hBX
  have e1 := T.rel_add hBt hBX
  have e2 := T.rel_add hTensorLe hTensorCutLe
  rw [Closed2.rel_tensor_self t hX hBC, e1] at e2
  have hRelTensorEq : T.rel (cut2 b n E S) (T.scale2 t (n.pow ι)) = T.rel (cut2 b n E S) (T.scale2 t (cut2 b n E S)) := by
    apply MeasuredSystem.rel_eq_of_inf_eq
    rw [cutout_inf_tensorPow_eq b hE hn hon hNLeTensorPow S ht, inf_eq_right.2 hTensorCutLe]
  rw [hRelTensorEq, ← (b.pure S).2, ← AuxiliaryTheory.BaseLattice.rel_self_shift hB t]
  rw [add_comm (T.rel (cut2 b n E S) (T.scale2 t (cut2 b n E S)))] at e2
  exact ((ENNReal.add_right_inj hfin).1 e2).symm

theorem heightAt_eq_rel_cutout (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (hNLeTensorPow : n ≤ T.scale2 (-E) T.o)
    (S : M.Sub ι) :
    T.rel (cut2 b n E S) (b.placeImage S) ≠ ⊤ ∧ T.heightAt (b.placeImage S) n = (T.rel (cut2 b n E S) (b.placeImage S)).toReal := by
  refine ⟨rel_cutout_realization_ne_top b S, ?_⟩
  rw [Closed2.heightAt_eq_of_le (b.pure S).1 hn hNLeTensorPow]
  exact AuxiliaryTheory.BaseLattice.stepIndex_of_ge (realization_le_cutout b hE hon S)

end ZeroEstimates.Field.SlopeEstimates
