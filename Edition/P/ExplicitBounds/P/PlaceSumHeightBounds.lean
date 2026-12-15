/- Reading edition
Proves that weighted sums of logarithmic place values over infinite and finite places,
choosing one element per place from a finite family, are bounded by the sum of logarithmic
heights.
-/

import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

section

noncomputable section

namespace ArithBounds.IdealPrimes

open NumberField Module Height

theorem finite_support_log_finite_place {F φ : Type} [Field F] [NumberField F] [Finite φ]
    (x : φ → F)
    (hx : ∀ f, x f ≠ 0) (b : FinitePlace F → φ) :
    (Function.support fun w : FinitePlace F => Real.log (w (x (b w)))).Finite :=
  (Set.finite_iUnion fun f ↦ FinitePlace.hasFiniteMulSupport (hx f)).subset
    fun w hw ↦ Set.mem_iUnion.2 ⟨b w, fun h ↦ hw (by simp [h])⟩

private theorem posLog_support_finite {F : Type} [Field F] [NumberField F]
    (x : F) : (Function.support fun w : FinitePlace F ↦ Real.posLog (w x)).Finite := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact (FinitePlace.hasFiniteMulSupport hx).subset fun w hw h ↦ hw (by simp [h])

private theorem posLog_le_sum_posLog {Φ : Type} [Fintype Φ] (r : Φ → ℝ) (f : Φ) :
    Real.posLog (r f) ≤ ∑ g, Real.posLog (r g) :=
  Finset.single_le_sum (fun _ _ ↦ Real.posLog_nonneg) (Finset.mem_univ f)

theorem posLog_place_sum_le_logHeight (F : Type) [Field F] [NumberField F] (Φ : Type)
    [Fintype Φ]
    (v : Φ → F) (a : InfinitePlace F → Φ) (b : FinitePlace F → Φ) :
    (Function.support fun w : FinitePlace F => Real.posLog (w (v (b w)))).Finite ∧
      ∑ w : InfinitePlace F, w.mult * Real.posLog (w (v (a w))) +
        ∑ᶠ w : FinitePlace F, Real.posLog (w (v (b w))) ≤ ∑ f, logHeight₁ (v f) := by
  classical
  have hfin : (⋃ f, Function.support fun w : FinitePlace F ↦ Real.posLog (w (v f))).Finite :=
    Set.finite_iUnion fun f ↦ posLog_support_finite (v f)
  set S := hfin.toFinset
  have hS (f : Φ) : (Function.support fun w : FinitePlace F ↦ Real.posLog (w (v f))) ⊆ S :=
    fun w hw ↦ hfin.mem_toFinset.2 (Set.mem_iUnion.2 ⟨f, hw⟩)
  have hb : (Function.support fun w : FinitePlace F ↦ Real.posLog (w (v (b w)))) ⊆ S :=
    fun w hw ↦ hS (b w) hw
  refine ⟨S.finite_toSet.subset hb, ?_⟩
  simp_rw [NumberField.logHeight₁_eq]
  rw [finsum_eq_finsetSum_of_support_subset _ hb, Finset.sum_add_distrib]
  simp_rw [finsum_eq_finsetSum_of_support_subset _ (hS _)]
  gcongr ?_ + ?_
  · rw [Finset.sum_comm]
    gcongr with w
    rw [← Finset.mul_sum]
    gcongr
    exact posLog_le_sum_posLog (fun g ↦ w (v g)) (a w)
  · rw [Finset.sum_comm]
    gcongr with w
    exact posLog_le_sum_posLog (fun g ↦ w (v g)) (b w)

theorem log_place_sum_le_logHeight {F Φ : Type} [Field F] [NumberField F] [Fintype Φ]
    (v : Φ → F)
    (hWitness : ∀ g, v g ≠ 0) (a : InfinitePlace F → Φ) (b : FinitePlace F → Φ) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (v (a w))) +
      ∑ᶠ w : FinitePlace F, Real.log (w (v (b w))) ≤ ∑ g, logHeight₁ (v g) := by
  obtain ⟨hfin, hle⟩ := posLog_place_sum_le_logHeight F Φ v a b
  refine le_trans (add_le_add ?_ ?_) hle
  · gcongr with w
    exact le_max_right _ _
  · exact finsum_le_finsum (finite_support_log_finite_place v hWitness b) hfin fun w ↦ le_max_right _ _

theorem log_height_nat_cast_le_finrank_mul_log (F : Type) [Field F] [NumberField F] (m : ℕ) (hm : m ≠ 0) :
    logHeight₁ (m : F) ≤ finrank ℚ F * Real.log m := by
  have hfin (w : FinitePlace F) : Real.posLog (w (m : F)) = 0 := by
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg w _)]
    exact IsNonarchimedean.apply_natCast_le_one (f := ⇑w) (by simp) (map_one w)
      fun x y ↦ map_add_le_max w x y
  rw [NumberField.logHeight₁_eq, finsum_eq_zero_of_forall_eq_zero hfin, add_zero]
  simp only [InfinitePlace.map_natCast, Real.log_of_nat_eq_posLog, ← Finset.sum_mul, ← Nat.cast_sum,
    InfinitePlace.sum_mult_eq, le_refl]

end ArithBounds.IdealPrimes
