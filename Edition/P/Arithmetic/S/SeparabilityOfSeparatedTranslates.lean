/- Reading edition
Bounds distances between complex roots to show that sufficiently separated integer
translates are pairwise coprime and their product remains separable over ℚ.
-/

module
public import P.Arithmetic.S.SeparatedTranslateProductConditions

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2
open Polynomial

namespace SeparatedTranslateProductSeparable

theorem separable_comp_X_add_C {K : Type*} [Field K] {g : K[X]} (hg : g.Separable) (c : K) :
    (g.comp (X + C c)).Separable := by
  obtain ⟨a, b, h⟩ := (separable_def' g).1 hg
  refine (separable_def' _).2 ⟨a.comp (X + C c), b.comp (X + C c), ?_⟩
  rw [derivative_comp, derivative_add, derivative_X, derivative_C, add_zero, one_mul]
  have h' := congrArg (fun p => p.comp (X + C c)) h
  simpa [add_comp, mul_comp] using h'

theorem map_translate_product_rat (f : ℤ[X]) (S : Finset ℤ) :
    (shiftedProduct f S).map (Int.castRingHom ℚ) =
      ∏ s ∈ S, (f.map (Int.castRingHom ℚ)).comp (X + C (s : ℚ)) := by
  simp [shiftedProduct, Polynomial.map_prod, Polynomial.map_comp]

theorem add_mem_roots_of_aeval_translate_eq_zero {g : ℚ[X]} (hg : g ≠ 0) {c : ℚ} {z : ℂ}
    (hz : aeval z (g.comp (X + C c)) = 0) : z + (c : ℂ) ∈ (g.map (algebraMap ℚ ℂ)).roots := by
  rw [mem_roots_map hg, ← aeval_def]
  simpa [aeval_comp] using hz

def rootDistanceSum (g : ℚ[X]) : ℝ :=
  ∑ α ∈ (g.map (algebraMap ℚ ℂ)).roots.toFinset, ∑ β ∈ (g.map (algebraMap ℚ ℂ)).roots.toFinset, ‖β - α‖

theorem root_distance_le_sum {g : ℚ[X]} {α β : ℂ} (hα : α ∈ (g.map (algebraMap ℚ ℂ)).roots)
    (hβ : β ∈ (g.map (algebraMap ℚ ℂ)).roots) : ‖β - α‖ ≤ rootDistanceSum g := by
  classical
  unfold rootDistanceSum
  calc ‖β - α‖ ≤ ∑ β' ∈ (g.map (algebraMap ℚ ℂ)).roots.toFinset, ‖β' - α‖ :=
        Finset.single_le_sum (f := fun β' => ‖β' - α‖) (fun _ _ => norm_nonneg _)
          (Multiset.mem_toFinset.2 hβ)
    _ ≤ _ := Finset.single_le_sum
        (f := fun α' => ∑ β' ∈ (g.map (algebraMap ℚ ℂ)).roots.toFinset, ‖β' - α'‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Multiset.mem_toFinset.2 hα)

theorem coprime_translates_of_distance_gt {g : ℚ[X]} (hg : g ≠ 0) {s t : ℤ} (hst : rootDistanceSum g < |(s : ℝ) - t|) :
    IsCoprime (g.comp (X + C (s : ℚ))) (g.comp (X + C (t : ℚ))) := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ]
  intro z
  by_contra h
  push Not at h
  have hle := root_distance_le_sum (add_mem_roots_of_aeval_translate_eq_zero hg h.1) (add_mem_roots_of_aeval_translate_eq_zero hg h.2)
  have e : (z + (((t : ℚ)) : ℂ)) - (z + (((s : ℚ)) : ℂ)) = ((t - s : ℤ) : ℂ) := by push_cast; ring
  rw [e, Complex.norm_intCast, Int.cast_sub, abs_sub_comm] at hle
  linarith

end SeparatedTranslateProductSeparable

theorem separated_translate_product_separable : SeparatedTranslateProductSeparable := by
  unfold SeparatedTranslateProductSeparable
  intro f hf
  refine ⟨⌈SeparatedTranslateProductSeparable.rootDistanceSum (f.map (Int.castRingHom ℚ))⌉₊, fun S hS => ?_⟩
  rw [SeparatedTranslateProductSeparable.map_translate_product_rat]
  refine separable_prod' (fun s hs t ht hNonzero => ?_)
    (fun s _ => SeparatedTranslateProductSeparable.separable_comp_X_add_C hf _)
  refine SeparatedTranslateProductSeparable.coprime_translates_of_distance_gt hf.ne_zero ?_
  have h := hS s hs t ht hNonzero
  have h' : ((⌈SeparatedTranslateProductSeparable.rootDistanceSum (f.map (Int.castRingHom ℚ))⌉₊ : ℕ) : ℝ) < |(s : ℝ) - t| := by
    exact_mod_cast h
  exact (Nat.le_ceil _).trans_lt h'

end ArithmeticCore.PolynomialValues2
