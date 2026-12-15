/- Reading edition
Expresses the logarithmic height of a nonzero finite tuple as the sum over all places of
logarithms of maximum coordinate norms.
-/

module
public import P.Arithmetic.L.LogarithmicPlaceProductFormula
public import Mathlib.NumberTheory.Height.NumberField

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.ProductFormulaProperties
open NumberField Module ArithmeticCore.Complete2

variable {F : Type} [Field F] [NumberField F]

private lemma iSup_pow_eq_pow_iSup {ι : Type} [Finite ι] [Nonempty ι] {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (n : ℕ) :
    ⨆ i, f i ^ n = (⨆ i, f i) ^ n := by
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := f)
  refine le_antisymm (ciSup_le fun i ↦ pow_le_pow_left₀ (hf i) (Finite.le_ciSup_of_le i le_rfl) n) ?_
  rw [← hj]
  exact Finite.le_ciSup_of_le j le_rfl

private lemma hasFiniteMulSupport_iSup_place {ι : Type} [Finite ι] {x : ι → F} (hx : x ≠ 0) :
    (fun v : FinitePlace F ↦ ⨆ i, v (x i)).HasFiniteMulSupport := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i₀⟩
  have : Nonempty {j // x j ≠ 0} := ⟨⟨i₀, hi₀⟩⟩
  have H : (fun v : FinitePlace F ↦ ⨆ j : {j // x j ≠ 0}, v (x j)).HasFiniteMulSupport :=
    .iSup fun j ↦ FinitePlace.hasFiniteMulSupport j.2
  convert H using 2 with v
  refine le_antisymm (ciSup_le fun j ↦ ?_) (ciSup_le fun j ↦ Finite.le_ciSup_of_le j.1 le_rfl)
  by_cases h : x j = 0
  · rw [h, map_zero]
    exact Real.iSup_nonneg_of_nonnegHomClass ..
  · exact Finite.le_ciSup_of_le ⟨j, h⟩ le_rfl

theorem log_height_eq_finsum_log_sup_norm {ι : Type} [Fintype ι] {x : ι → F} (hx : x ≠ 0) :
    Height.logHeight x = ∑ᶠ w : IndexSet F, Real.log (⨆ i, w.norm (x i)) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i₀⟩
  have hfin (v : FinitePlace F) : 0 < ⨆ i, v (x i) :=
    (FinitePlace.pos_iff.mpr hi₀).trans_le (Finite.le_ciSup_of_le i₀ le_rfl)
  have H := Height.mulHeight_ne_zero x
  rw [NumberField.mulHeight_eq hx] at H
  rw [finsum_places_eq_sum_add_finsum]
  · simp only [IndexSet.norm]
    rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx,
      Real.log_mul (left_ne_zero_of_mul H) (right_ne_zero_of_mul H), Real.log_finprod hfin,
      Real.log_prod fun v _ ↦ (pow_pos ((v.pos_iff.mpr hi₀).trans_le (Finite.le_ciSup_of_le i₀ le_rfl)) _).ne']
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [iSup_pow_eq_pow_iSup (fun i ↦ apply_nonneg v (x i)) v.mult]
  · refine (hasFiniteMulSupport_iSup_place hx).subset fun v hWitness ↦ ?_
    simp only [Function.mem_support, Function.mem_mulSupport] at hWitness ⊢
    exact fun h ↦ hWitness (by simp [IndexSet.norm, h])
end ArithmeticCore.Complete2.ProductFormulaProperties
