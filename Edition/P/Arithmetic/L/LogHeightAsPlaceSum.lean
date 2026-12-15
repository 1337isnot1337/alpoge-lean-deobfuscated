/- Reading edition
P.M31142 · Why zero coordinates can be dropped from the height calculation

Each nonzero coordinate has norm 1 at all but finitely many finite places.
A zero coordinate has norm 0 everywhere. Since the finite tuple is nonzero,
we can take the maximum over just its nonzero coordinates without changing it.
This maximum is positive and differs from 1 at only finitely many places, so its
logarithm has finite support (source lines 20–32, 36–39 and 50–52).

At each infinite place, taking the maximum commutes with raising the norms to
the place multiplicity (lines 13–18 and 43–49). Taking logs of the height product
then sums the signed logarithms of the local maxima (lines 34–49).

For (0,6,12) over ℚ the maxima are 12 at infinity, 1/2 at 2, 1/3 at 3 and 1
elsewhere. The logarithmic height is log 12 − log 2 − log 3 = log 2.
-/

module
public import P.Arithmetic.L.LogarithmicPlaceProductFormula
public import Mathlib.NumberTheory.Height.NumberField

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.ProductFormulaProperties
open NumberField Module ArithmeticCore.Complete2

variable {F : Type} [Field F] [NumberField F]

private lemma iSup_pow_eq_pow_iSup {ι : Type} [Finite ι] [Nonempty ι] {f : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) (n : ℕ) :
    ⨆ i, f i ^ n = (⨆ i, f i) ^ n := by
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := f)
  refine le_antisymm (ciSup_le fun i ↦ pow_le_pow_left₀ (hf i) (Finite.le_ciSup_of_le i le_rfl) n) ?_
  rw [← hj]
  exact Finite.le_ciSup_of_le j le_rfl

private lemma hasFiniteMulSupport_max_coordinate_norm {ι : Type} [Finite ι] {x : ι → F} (hx : x ≠ 0) :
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
      Real.log_prod fun v _ ↦
        (pow_pos ((v.pos_iff.mpr hi₀).trans_le (Finite.le_ciSup_of_le i₀ le_rfl)) _).ne']
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [iSup_pow_eq_pow_iSup (fun i ↦ apply_nonneg v (x i)) v.mult]
  · refine (hasFiniteMulSupport_max_coordinate_norm hx).subset fun v hLogMaxNeZero ↦ ?_
    simp only [Function.mem_support, Function.mem_mulSupport] at hLogMaxNeZero ⊢
    exact fun h ↦ hLogMaxNeZero (by simp [IndexSet.norm, h])
end ArithmeticCore.Complete2.ProductFormulaProperties
