/- Reading edition
Computes heights in the rebased lattice. The height of the meet of Λ's power with a
shifted saturated subobject equals the original height minus the height at Λ.
-/

module
public import P.Zeta.R.RebaseSaturationPreservation
import P.Auxiliary.H.HeightFunctionsOnClosedSystems
import P.Auxiliary.S.SaturatedShiftStepIndex
import P.Auxiliary.S.ShiftCalculusOnClosedSubobjects
import P.Auxiliary.R.RelativeHeightCalculusInMeasuredSystems

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv.LatticeRebase

open AuxiliaryTheory ZetaTheory.ScalarExtensionEquiv ZetaTheory.ScalarExtensionEquiv.Closed2

variable {T : Closed2} {Λ : T.Sub Unit} {ι : Type} [Fintype ι]

theorem heightAt_inf_shift_eq_sub (h : IsBoundedLattice T Λ) {E : ℝ} (hE : 0 ≤ E) (hb : T.Bounded2 Λ E) {S : T.Sub ι}
    (hS : T.isIntegralSaturated S) {n : T.Sub Unit} (hn : n ∈ T.L Unit) :
    (T.absorb_shift Λ h).heightAt (Λ.pow ι ⊓ T.scale2 (-E) S) n = T.heightAt S n - T.heightAt S Λ := by
  set X := Λ.pow ι ⊓ T.scale2 (-E) S
  have hSC : S ∈ T.C ι := hS.1
  have hXC : X ∈ T.C ι :=
    (T.C ι).inf_mem (AuxiliaryTheory.Closed2.pow_mem_scaled_span (T.closure3 Unit h.1)) (T.tensorPow_mem (-E) S hSC)
  have hXLeNegEShift : X ≤ T.scale2 (-E) S := inf_le_right
  have hShiftLeX : T.scale2 E S ≤ X := by
    refine le_inf ?_ (AuxiliaryTheory.Closed2.shift_antitone (by linarith) hSC)
    calc T.scale2 E S = S ⊓ T.scale2 E (T.o.pow ι) := (hS.2.2 E hE).symm
      _ ≤ T.scale2 E (T.o.pow ι) := inf_le_right
      _ = (T.scale2 E T.o).pow ι := AuxiliaryTheory.Closed2.shift_pow E (T.closure3 Unit BaseLattice.base_mem_unit)
      _ ≤ Λ.pow ι := AuxiliaryTheory.SubmoduleModel.Sub.pow_mono hb.1
  have hLowerShiftComparison : ∀ φ : ℝ, T.scale2 (-(φ + -E)) S ≤ T.scale2 (-φ) X := fun φ => by
    have := (AuxiliaryTheory.Closed2.shift_le_shift_iff (-φ) (T.tensorPow_mem E S hSC) hXC).2 hShiftLeX
    rwa [← AuxiliaryTheory.Closed2.shift_add5 _ _ hSC, show -φ + E = -(φ + -E) by ring] at this
  have hUpperShiftComparison : ∀ φ : ℝ, T.scale2 (-φ) X ≤ T.scale2 (-(φ + E)) S := fun φ => by
    have := (AuxiliaryTheory.Closed2.shift_le_shift_iff (-φ) hXC (T.tensorPow_mem (-E) S hSC)).2 hXLeNegEShift
    rwa [← AuxiliaryTheory.Closed2.shift_add5 _ _ hSC, show -φ + -E = -(φ + E) by ring] at this
  have hRelInfShiftSNeTop : ∀ ψ : ℝ, T.rel (n.pow ι ⊓ T.scale2 (-ψ) S) S ≠ ∞ := fun ψ =>
    BaseLattice.rel_ne_top_of_le_shift hS inf_le_right
  have hRelSInfShiftNeTop : ∀ ψ : ℝ, T.rel S (n.pow ι ⊓ T.scale2 (-ψ) S) ≠ ∞ := fun ψ =>
    BaseLattice.rel_inf_shift_ne_top hS hn (-ψ)
  have hRelXSNeTop : T.rel X S ≠ ∞ := BaseLattice.rel_ne_top_of_le_shift hS hXLeNegEShift
  have hRelSXNeTop : T.rel S X ≠ ∞ := BaseLattice.rel_inf_shift_ne_top hS h.1 (-E)
  have key : ∀ ψ : ℝ, T.stepIndex (n.pow ι ⊓ T.scale2 (-ψ) S) X =
      T.stepIndex (n.pow ι ⊓ T.scale2 (-ψ) S) S + T.stepIndex S X := fun ψ =>
    AuxiliaryTheory.Closed2.stepIndex_add (hRelInfShiftSNeTop ψ) (hRelSInfShiftNeTop ψ) hRelSXNeTop hRelXSNeTop
  have lo : ∀ φ : ℝ, T.stepIndex (n.pow ι ⊓ T.scale2 (-(φ + -E)) S) X ≤ T.stepIndex (n.pow ι ⊓ T.scale2 (-φ) X) X :=
    fun φ => BaseLattice.stepIndex_mono (inf_le_inf_left _ (hLowerShiftComparison φ))
      (BaseLattice.rel_ne_top_trans hRelXSNeTop (hRelSInfShiftNeTop _))
      (ne_top_of_le_ne_top (BaseLattice.rel_ne_top_trans (hRelInfShiftSNeTop (φ + E)) hRelSXNeTop)
        (MeasuredSystem2.rel_mono_left _ (inf_le_inf_left _ (hUpperShiftComparison φ)) X))
  have hi : ∀ φ : ℝ, T.stepIndex (n.pow ι ⊓ T.scale2 (-φ) X) X ≤ T.stepIndex (n.pow ι ⊓ T.scale2 (-(φ + E)) S) X :=
    fun φ => BaseLattice.stepIndex_mono (inf_le_inf_left _ (hUpperShiftComparison φ))
      (ne_top_of_le_ne_top (BaseLattice.rel_ne_top_trans hRelXSNeTop (hRelSInfShiftNeTop (φ + -E)))
        (MeasuredSystem2.rel_anti_right _ X (inf_le_inf_left _ (hLowerShiftComparison φ))))
      (BaseLattice.rel_ne_top_trans (hRelInfShiftSNeTop _) hRelSXNeTop)
  have hΛ : T.heightAt S Λ = T.stepIndex X S := AuxiliaryTheory.Closed2.heightAt_eq_of_le hS h.1 hb.2
  have hStepIndexNegSwap : T.stepIndex S X = -T.stepIndex X S := by
    rw [AuxiliaryTheory.Closed2.stepIndex, AuxiliaryTheory.Closed2.stepIndex]; ring
  have tb := AuxiliaryTheory.Closed2.tendsto_heightAt hS hn
  have shift : ∀ c : ℝ, Tendsto (fun φ : ℝ => T.stepIndex (n.pow ι ⊓ T.scale2 (-(φ + c)) S) X) atTop
      (𝓝 (T.heightAt S n - T.heightAt S Λ)) := fun c => by
    have h1 : Tendsto (fun φ : ℝ => φ + c) atTop atTop := tendsto_atTop_add_const_right _ c tendsto_id
    have h2 := (tb.comp h1).add_const (T.stepIndex S X)
    rw [hStepIndexNegSwap, ← hΛ, ← sub_eq_add_neg] at h2
    refine h2.congr fun φ => ?_
    simp only [Function.comp_apply]
    rw [key (φ + c), hStepIndexNegSwap, hΛ]
  have tX := tendsto_of_tendsto_of_tendsto_of_le_of_le (shift (-E)) (shift E) lo hi
  have hClosedStep := AuxiliaryTheory.Closed2.tendsto_heightAt (T := T.absorb_shift Λ h) (saturated_inf_shift_and_growthRate h hE hb hS).1 hn
  exact tendsto_nhds_unique hClosedStep tX

end ZetaTheory.ScalarExtensionEquiv.LatticeRebase
