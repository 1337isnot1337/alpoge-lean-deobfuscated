/- Reading edition
Defines the subalgebra of valuation-bounded functions, finds a common small scalar below
finitely many nonzero ones, and shows near-zero products in a bounded subring force one
factor to be divisible by a uniformizer.
-/

import Mathlib

set_option autoImplicit false

namespace PureShimura2.AsympMonotone.T
open MvPolynomial

variable {k : Type*} [Field k] (V : ValuationSubring k)
def boundedFunctions (T : Type*) : Subalgebra k (T → k) where
  carrier := {f | ∃ c, ∀ t, V.valuation (f t) ≤ V.valuation c}
  mul_mem' := fun ⟨c, h⟩ ⟨c', h'⟩ => ⟨c * c', fun t => by
    rw [Pi.mul_apply, map_mul, map_mul]; exact mul_le_mul' (h t) (h' t)⟩
  add_mem' := fun ⟨c, h⟩ ⟨c', h'⟩ => (le_total (V.valuation c) (V.valuation c')).elim
    (fun l => ⟨c', fun t => V.valuation.map_add_le ((h t).trans l) (h' t)⟩)
    fun l => ⟨c, fun t => V.valuation.map_add_le (h t) ((h' t).trans l)⟩
  algebraMap_mem' c := ⟨c, fun _ => le_rfl⟩

theorem small {ι : Type*} [Finite ι] (c : ι → k) (h : ∀ i, c i ≠ 0) : ∃ d, d ≠ 0 ∧ ∀ i, V.valuation d ≤ V.valuation (c i) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨1, one_ne_zero, fun i => isEmptyElim i⟩
  obtain ⟨i, hi⟩ := Finite.exists_min fun i => V.valuation (c i)
  exact ⟨c i, h i, hi⟩

theorem exists_small_product_split [IsAlgClosed k] {L : Type*} [CommRing L] [IsDomain L] [Algebra k L] (B : Subring L)
    (hV : ∀ c ∈ V, algebraMap k L c ∈ B) (den : ∀ y : L, ∃ c : k, c ≠ 0 ∧ c • y ∈ B)
    (hBounded16 : ∀ W : Submodule k L, W.FG → ∀ l : L →ₗ[k] k, ∃ c, ∀ y ∈ W, y ∈ B → V.valuation (l y) ≤ V.valuation c)
    (W : Submodule k L) (hW : W.FG) {π : k} (hPiNe5 : π ≠ 0) : ∃ ε : k, ε ≠ 0 ∧ ∀ a ∈ W, ∀ b ∈ W, a ∈ B → b ∈ B → ∀ η : k,
      V.valuation η < V.valuation ε → (∃ c ∈ B, a * b = η • c) → π⁻¹ • a ∈ B ∨ π⁻¹ • b ∈ B := by
  classical
  haveI := Module.Finite.iff_fg.mpr hW
  set u := Module.finBasis k W
  set ι := Fin (Module.finrank k W)
  choose l hl using fun i => (u.coord i).exists_extend
  have hBasisExpansion : ∀ a ∈ W, ∑ i, l i a • (u i : L) = a := fun a ha => by
    have := congrArg W.subtype (u.sum_repr ⟨a, ha⟩)
    rw [map_sum] at this
    exact (Finset.sum_congr rfl fun i _ => congrArg (· • (u i : L)) (LinearMap.congr_fun (hl i) ⟨a, ha⟩)).trans this
  let q : (L →ₗ[k] k) → MvPolynomial (ι ⊕ ι) k := fun f => ∑ i, ∑ j, C (f (u i * u j)) * (X (.inl i) * X (.inr j))
  have hq : ∀ f (x : ι ⊕ ι → k), aeval x (q f) = f ((∑ i, x (.inl i) • (u i : L)) * ∑ j, x (.inr j) • (u j : L)) := fun f x => by
    simp only [q, map_sum, map_mul, aeval_C, aeval_X, Finset.sum_mul_sum, smul_mul_smul_comm, map_smul, smul_eq_mul,
      Algebra.algebraMap_self, RingHom.id_apply, mul_comm]
  have li := Fintype.linearIndependent_iff.mp (u.linearIndependent.map' W.subtype W.ker_subtype)
  let T := {x : L × L // (x.1 ∈ W ∧ x.1 ∈ B) ∧ x.2 ∈ W ∧ x.2 ∈ B}
  let pt : T → ι ⊕ ι → k := fun t => Sum.elim (l · t.1.1) (l · t.1.2)
  have hEvalMem : ∀ r : MvPolynomial (ι ⊕ ι) k, (fun t => aeval (pt t) r) ∈ boundedFunctions V T := fun r => by
    induction r using MvPolynomial.induction_on with
    | C a => exact ⟨a, fun t => by simp⟩
    | add r s hr hs => simp only [map_add]; exact add_mem hr hs
    | mul_X r i hr =>
      have : (fun t => pt t i) ∈ boundedFunctions V T := by
        rcases i with i | i <;> obtain ⟨c, hc⟩ := hBounded16 W hW (l i)
        exacts [⟨c, fun t => hc _ t.2.1.1 t.2.1.2⟩, ⟨c, fun t => hc _ t.2.2.1 t.2.2.2⟩]
      simp only [map_mul, aeval_X]; exact mul_mem hr this
  have key : ∀ r ∈ Ideal.span (Set.range q), ∃ c, c ≠ 0 ∧ ∀ (t : T) (η : k), (∃ y ∈ B, t.1.1 * t.1.2 = η • y) →
      V.valuation (c * aeval (pt t) r) ≤ V.valuation η := fun r hr => by
    have inv : ∀ c : k, ∃ d, d ≠ 0 ∧ V.valuation d * V.valuation c ≤ 1 := fun c => by
      by_cases h : c = 0
      · exact ⟨1, one_ne_zero, by simp [h]⟩
      · exact ⟨c⁻¹, inv_ne_zero h, by rw [← map_mul, inv_mul_cancel₀ h, map_one]⟩
    induction hr using Submodule.span_induction with
    | mem r hr =>
      obtain ⟨f, rfl⟩ := hr
      obtain ⟨c, hc⟩ := hBounded16 _ (hW.mul hW) f
      obtain ⟨d, d0, hd⟩ := inv c
      refine ⟨d, d0, fun t η ⟨y, hYMem, e⟩ => ?_⟩
      have m := Submodule.mul_mem_mul t.2.1.1 t.2.2.1
      rw [hq]
      simp only [pt, Sum.elim_inl, Sum.elim_inr, hBasisExpansion _ t.2.1.1, hBasisExpansion _ t.2.2.1]
      rw [e] at m ⊢
      by_cases hEtaZero2 : η = 0
      · simp [hEtaZero2]
      rw [map_smul, smul_eq_mul, mul_left_comm, map_mul, map_mul]
      exact mul_le_of_le_one_right' ((mul_le_mul' le_rfl (hc y ((Submodule.smul_mem_iff _ hEtaZero2).mp m) hYMem)).trans hd)
    | zero => exact ⟨1, one_ne_zero, by simp⟩
    | add r s _ _ hr hs =>
      obtain ⟨c, c0, hc⟩ := hr
      obtain ⟨c', hOtherCoeffNonzero, hc'⟩ := hs
      obtain ⟨d, d0, hd⟩ := small V ![c, c'] (by simp [Fin.forall_fin_two, c0, hOtherCoeffNonzero])
      refine ⟨d, d0, fun t η h => ?_⟩
      rw [map_add, mul_add]
      refine V.valuation.map_add_le (le_trans ?_ (hc t η h)) (le_trans ?_ (hc' t η h)) <;> rw [map_mul, map_mul]
      exacts [mul_le_mul' (hd 0) le_rfl, mul_le_mul' (hd 1) le_rfl]
    | smul r s _ hs =>
      obtain ⟨c, c0, hc⟩ := hs
      obtain ⟨c', hc'⟩ := hEvalMem r
      obtain ⟨d, d0, hd⟩ := inv c'
      refine ⟨d * c, mul_ne_zero d0 c0, fun t η h => ?_⟩
      rw [smul_eq_mul, map_mul (aeval _), mul_mul_mul_comm, map_mul, map_mul _ d]
      exact (mul_le_of_le_one_left' ((mul_le_mul' le_rfl (hc' t)).trans hd)).trans (hc t η h)
  have hCoordProductPowMemSpan : ∀ x : ι × ι, ∃ N : ℕ, (X (.inl x.1) * X (.inr x.2)) ^ N ∈ Ideal.span (Set.range q) := fun x => by
    refine (vanishingIdeal_zeroLocus_eq_radical (K := k) (Ideal.span (Set.range q))).le fun y hy => ?_
    have z := (Module.forall_dual_apply_eq_zero_iff k _).mp fun f => (hq f y).symm.trans (hy _ (Ideal.subset_span ⟨f, rfl⟩))
    rcases mul_eq_zero.mp z with z | z
    · simp [li (fun i => y (.inl i)) z x.1]
    · simp [li (fun i => y (.inr i)) z x.2]
  choose N hN using hCoordProductPowMemSpan
  choose c c0 hc using fun x => key _ (hN x)
  choose d d0 hd using fun i => den (u i)
  have hExistsValuationLe : ∀ a ∈ W, π⁻¹ • a ∉ B → ∃ i, V.valuation (π * d i) ≤ V.valuation (l i a) := fun a ha n => by
    by_contra h
    refine n ?_
    rw [← hBasisExpansion a ha, Finset.smul_sum]
    refine sum_mem fun i _ => ?_
    have := mul_mem (hV (l i a / (π * d i)) ((V.valuation_le_one_iff _).mp (by
      rw [map_div₀]; exact div_le_one_of_le₀ (not_le.mp fun e => h ⟨i, e⟩).le zero_le'))) (hd i)
    rw [← Algebra.smul_def, smul_smul] at this
    rw [smul_smul]
    convert this using 2
    field_simp [d0 i]
  obtain ⟨ε, ε0, hε⟩ := small V (fun x : ι × ι => c x * (π * d x.1 * (π * d x.2)) ^ N x) fun x => by simp [c0, d0, hPiNe5]
  refine ⟨ε, ε0, fun a hAMem b hBMem hScaledIndicator hBoundA η lt h => by_contra fun n => ?_⟩
  obtain ⟨i, hi⟩ := hExistsValuationLe a hAMem fun e => n (.inl e)
  obtain ⟨j, hj⟩ := hExistsValuationLe b hBMem fun e => n (.inr e)
  refine lt.not_ge ((hε (i, j)).trans (le_trans ?_ (hc (i, j) ⟨(a, b), ⟨hAMem, hScaledIndicator⟩, hBMem, hBoundA⟩ η h)))
  rw [map_mul, map_mul _ (c _), map_pow, map_pow, map_pow, map_mul, map_mul (aeval _), aeval_X, aeval_X, map_mul _ (pt _ _)]
  exact mul_le_mul' le_rfl (pow_le_pow_left' (mul_le_mul' hi hj) _)

end PureShimura2.AsympMonotone.T
