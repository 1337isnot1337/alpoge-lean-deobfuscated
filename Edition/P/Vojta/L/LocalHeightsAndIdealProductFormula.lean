/- Reading edition
Bounds infinite absolute values by heights, establishes a finite product formula, and
expresses ideal norms through finite-place maxima of generators.
-/

import P.AdditionalResults.A.AbcAndUniformHeightStatements
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

section

noncomputable section
namespace ArithmeticCore.V.QuotientAndDeterminantSizeBounds.PeriodEstimates
open NumberField Module StatementData Height

variable {F : Type} [Field F] [NumberField F]

theorem log_place_le_logHeight (v : InfinitePlace F) (x : F) : Real.log (v x) ≤ logHeight₁ x := by
  classical
  rw [NumberField.logHeight₁_eq]
  have h0 : Real.log (v x) ≤ Real.posLog (v x) := by
    rw [Real.posLog_apply]; exact le_max_right _ _
  have h1 : Real.posLog (v x) ≤ v.mult * Real.posLog (v x) :=
    le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
  have h2 : (v.mult : ℝ) * Real.posLog (v x) ≤ ∑ v' : InfinitePlace F, v'.mult * Real.posLog (v' x) :=
    Finset.single_le_sum (f := fun v' : InfinitePlace F => (v'.mult : ℝ) * Real.posLog (v' x))
      (fun v' _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ v)
  have h3 : 0 ≤ ∑ᶠ w : FinitePlace F, Real.posLog (w x) := finsum_nonneg fun _ => Real.posLog_nonneg
  linarith

theorem place_le_exp_height (v : InfinitePlace F) (x : F) : v x ≤ Real.exp (finrank ℚ F * ht x) := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have he : (finrank ℚ F : ℝ) * ht x = logHeight₁ x := by
    unfold ht; field_simp
  rw [he]
  rcases (apply_nonneg v x).eq_or_lt with h | h
  · rw [← h]; exact (Real.exp_pos _).le
  · calc v x = Real.exp (Real.log (v x)) := (Real.exp_log h).symm
      _ ≤ _ := Real.exp_le_exp.mpr (log_place_le_logHeight v x)

theorem place_inv_le_exp_height (v : InfinitePlace F) (x : F) : v x⁻¹ ≤ Real.exp (finrank ℚ F * ht x) := by
  have h : ht x⁻¹ = ht x := by unfold ht; rw [logHeight₁_inv]
  simpa [h] using place_le_exp_height v x⁻¹

theorem exists_finset_forall_eq_one_outside {ι : Type} [Finite ι] (x : ι → F) (hx : ∀ i, x i ≠ 0) :
    ∃ S : Finset (FinitePlace F), ∀ w ∉ S, ∀ i, w (x i) = 1 := by
  have hfin : (⋃ i, Function.mulSupport fun w : FinitePlace F => w (x i)).Finite :=
    Set.finite_iUnion fun i => FinitePlace.hasFiniteMulSupport (hx i)
  refine ⟨hfin.toFinset, fun w hw i => ?_⟩
  by_contra h
  exact hw (hfin.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨i, h⟩))

theorem product_formula_of_finite_support {x : F} (hx : x ≠ 0) (S : Finset (FinitePlace F)) (hS : ∀ w ∉ S, w x = 1) :
    ∑ v : InfinitePlace F, v.mult * Real.log (v x) + ∑ w ∈ S, Real.log (w x) = 0 := by
  have h := NumberField.prod_abs_eq_one hx
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := S) (fun w hw => by
      by_contra h'; exact hw (hS w h'))] at h
  have hpi : ∀ v : InfinitePlace F, 0 < v x := fun v => InfinitePlace.pos_iff.mpr hx
  have hpf : ∀ w : FinitePlace F, 0 < w x := fun w => FinitePlace.pos_iff.mpr hx
  have h' := congrArg Real.log h
  rw [Real.log_one, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ (hpi v).ne')
    (Finset.prod_ne_zero_iff.mpr fun w _ => (hpf w).ne'),
    Real.log_prod (fun v _ => pow_ne_zero _ (hpi v).ne'), Real.log_prod (fun w _ => (hpf w).ne')] at h'
  simpa [Real.log_pow] using h'

theorem finite_place_integer_le_one3 (w : FinitePlace F) (x : 𝓞 F) : w (x : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one (K := F) (v := FinitePlace.maximalIdeal w) x

theorem log_abs_norm_span_eq_neg_sum_log_sup {ι : Type} [Finite ι] (x : ι → 𝓞 F) (i₀ : ι) (h₀ : x i₀ ≠ 0)
    (S : Finset (FinitePlace F)) (hS : ∀ w ∉ S, w (x i₀ : F) = 1) :
    Real.log (Ideal.absNorm (Ideal.span (Set.range x))) = - ∑ w ∈ S, Real.log (⨆ i, w (x i : F)) := by
  have : Nonempty ι := ⟨i₀⟩
  have hx : x ≠ 0 := fun h => h₀ (by simp [h])
  have h := NumberField.absNorm_mul_finprod_finitePlace_eq_one hx
  have hCoordLeSup : ∀ w : FinitePlace F, w (x i₀ : F) ≤ ⨆ i, w (x i : F) := fun w =>
    le_ciSup (f := fun i => w (x i : F)) (Set.finite_range fun i => w (x i : F)).bddAbove i₀
  have hSupLeOne : ∀ w : FinitePlace F, (⨆ i, w (x i : F)) ≤ 1 := fun w =>
    ciSup_le fun i => finite_place_integer_le_one3 w (x i)
  have hSupPos : ∀ w : FinitePlace F, 0 < ⨆ i, w (x i : F) := fun w =>
    lt_of_lt_of_le (FinitePlace.pos_iff.mpr (by exact_mod_cast h₀)) (hCoordLeSup w)
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := S) (fun w hw => by
      by_contra h'
      have h1 := hCoordLeSup w
      rw [hS w h'] at h1
      exact hw (le_antisymm (hSupLeOne w) h1))] at h
  have hN : (Ideal.absNorm (Ideal.span (Set.range x)) : ℝ) = (∏ w ∈ S, ⨆ i, w (x i : F))⁻¹ :=
    eq_inv_of_mul_eq_one_left h
  rw [hN, Real.log_inv, Real.log_prod (fun w _ => (hSupPos w).ne')]

theorem exists_scaled_eq_of_mul_eq {R ι : Type} [CommRing R] (a b : R) (u v : ι → R)
    (h : ∀ j, a * u j = b * v j) :
    Ideal.span {a} * Ideal.span (Set.range u) = Ideal.span {b} * Ideal.span (Set.range v) := by
  rw [Ideal.span_mul_span', Ideal.span_mul_span']
  congr 1
  ext r
  simp only [Set.mem_mul, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · rintro ⟨_, rfl, _, ⟨j, rfl⟩, rfl⟩; exact ⟨b, rfl, v j, ⟨j, rfl⟩, (h j).symm⟩
  · rintro ⟨_, rfl, _, ⟨j, rfl⟩, rfl⟩; exact ⟨a, rfl, u j, ⟨j, rfl⟩, h j⟩

end ArithmeticCore.V.QuotientAndDeterminantSizeBounds.PeriodEstimates
