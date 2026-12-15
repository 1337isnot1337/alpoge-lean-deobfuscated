/- Reading edition
Homogenizes chart polynomials using a chosen coordinate and bounds coefficient heights
while preserving the differential evaluation formula in normalized coordinates.
-/

module
public import P.Consequences.C.ChangingEquationsForLogarithmicForms

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.NormalizedFormTransfer
open MvPolynomial NumberField Module Height

namespace ChartHomogenization

variable {F : Type} [Field F] [NumberField F] {r : ℕ}

def box (r d : ℕ) : Finset (Fin (r + 1) →₀ ℕ) :=
  (Fintype.piFinset fun _ : Fin (r + 1) => Finset.range (d + 1)).map Finsupp.equivFunOnFinite.symm.toEmbedding

theorem card_box2 (r d : ℕ) : (box r d).card = (d + 1) ^ (r + 1) := by
  simp [box, Fintype.card_piFinset]

theorem support_subset_box {q : MvPolynomial (Fin (r + 1)) F} {d : ℕ} (hq : q.totalDegree ≤ d) :
    q.support ⊆ box r d := by
  intro α hα
  rw [box, Finset.mem_map_equiv]
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
  exact (Finsupp.le_degree i α).trans ((le_totalDegree hα).trans hq)

def homogenizeOn (S : Finset (Fin (r + 1) →₀ ℕ)) (b : Fin (r + 1)) (d : ℕ) (q : MvPolynomial (Fin (r + 1)) F) :
    MvPolynomial (Fin (r + 1)) F :=
  ∑ α ∈ S, monomial (α + Finsupp.single b (d - α.degree)) (q.coeff α)

theorem degree_le_total_degree_of_mem {q : MvPolynomial (Fin (r + 1)) F} {α : Fin (r + 1) →₀ ℕ} (h : α ∈ q.support) :
    α.degree ≤ q.totalDegree :=
  le_totalDegree h

theorem homogenize_on_is_homogeneous (S : Finset (Fin (r + 1) →₀ ℕ)) (b : Fin (r + 1)) {d : ℕ}
    {q : MvPolynomial (Fin (r + 1)) F} (hq : q.totalDegree ≤ d) : (homogenizeOn S b d q).IsHomogeneous d := by
  refine IsHomogeneous.sum _ _ _ fun α _ => ?_
  by_cases h0 : q.coeff α = 0
  · rw [h0, monomial_zero]; exact isHomogeneous_zero _ _ _
  · have hα := (degree_le_total_degree_of_mem (mem_support_iff.mpr h0)).trans hq
    refine isHomogeneous_monomial _ ?_
    rw [map_add, Finsupp.degree_single]
    omega

theorem eq_sum_monomial_of_support_subset {S : Finset (Fin (r + 1) →₀ ℕ)} {q : MvPolynomial (Fin (r + 1)) F} (hS : q.support ⊆ S) :
    q = ∑ α ∈ S, monomial α (q.coeff α) := by
  conv_lhs => rw [q.as_sum]
  exact Finset.sum_subset hS fun α _ h => by rw [notMem_support_iff.mp h, monomial_zero]

theorem prod_div_pow_eq_div_pow_degree {L : Type} [Field L] (x : Fin (r + 1) → L) (u : L) (α : Fin (r + 1) →₀ ℕ) :
    (α.prod fun i k => (x i / u) ^ k) = (α.prod fun i k => x i ^ k) / u ^ α.degree := by
  simp only [Finsupp.prod, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.degree]
  rfl

theorem aeval_homogenize_on {S : Finset (Fin (r + 1) →₀ ℕ)} (b : Fin (r + 1)) {d : ℕ}
    {q : MvPolynomial (Fin (r + 1)) F} (hq : q.totalDegree ≤ d) (hS : q.support ⊆ S) {L : Type} [Field L]
    [Algebra F L] (x : Fin (r + 1) → L) (hx : x b ≠ 0) :
    aeval x (homogenizeOn S b d q) = x b ^ d * aeval (fun j => x j / x b) q := by
  conv_rhs => rw [eq_sum_monomial_of_support_subset hS]
  rw [homogenizeOn, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  by_cases h0 : q.coeff α = 0
  · simp [h0]
  have hα := (degree_le_total_degree_of_mem (mem_support_iff.mpr h0)).trans hq
  rw [aeval_monomial, aeval_monomial, prod_div_pow_eq_div_pow_degree,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (h := fun i k => x i ^ k) (pow_zero _)]
  conv_rhs => rw [show x b ^ d = x b ^ (d - α.degree) * x b ^ α.degree by rw [← pow_add, Nat.sub_add_cancel hα]]
  field_simp

theorem coeff_height_sum_monomial_le {ι τ : Type} (T : Finset ι) (g : ι → τ →₀ ℕ) (a : ι → F) :
    coeffHeight2 (∑ i ∈ T, monomial (g i) (a i)) ≤ finrank ℚ F * T.card + ∑ i ∈ T, logHeight₁ (a i) := by
  classical
  set P := ∑ i ∈ T, monomial (g i) (a i)
  have hcoeff : ∀ γ, P.coeff γ = ∑ i ∈ T with g i = γ, a i := fun γ => by
    simp only [P, coeff_sum, coeff_monomial]
    rw [Finset.sum_filter]
  have hsupp : P.support ⊆ T.image g := by
    intro γ hγ
    by_contra hn
    refine mem_support_iff.mp hγ ?_
    rw [hcoeff, Finset.sum_eq_zero]
    intro i hi
    exact absurd (Finset.mem_image.mpr ⟨i, (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩) hn
  have hmaps : (T : Set ι).MapsTo g (T.image g) := fun i hi => Finset.mem_image_of_mem g hi
  calc coeffHeight2 P = ∑ γ ∈ P.support, logHeight₁ (P.coeff γ) := rfl
    _ ≤ ∑ γ ∈ T.image g, logHeight₁ (P.coeff γ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsupp fun _ _ _ => zero_le_logHeight₁ _
    _ ≤ ∑ γ ∈ T.image g, ((finrank ℚ F : ℝ) * (T.filter fun i => g i = γ).card +
          ∑ i ∈ T with g i = γ, logHeight₁ (a i)) := Finset.sum_le_sum fun γ _ => by
        rw [hcoeff]
        have h1 := logHeight₁_sum_le (K := F) {i ∈ T | g i = γ} a
        rw [totalWeight_eq_finrank] at h1
        have h2 : Real.log (T.filter fun i => g i = γ).card ≤ (T.filter fun i => g i = γ).card :=
          Real.log_le_self (Nat.cast_nonneg _)
        have hw : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
        nlinarith
    _ = finrank ℚ F * T.card + ∑ i ∈ T, logHeight₁ (a i) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to hmaps,
          Finset.card_eq_sum_card_fiberwise hmaps]
        push_cast
        rfl

theorem sum_log_height_coeff_le {τ : Type} (p : MvPolynomial τ F) (S : Finset (τ →₀ ℕ)) :
    ∑ α ∈ S, logHeight₁ (p.coeff α) ≤ coeffHeight2 p := by
  classical
  have h : coeffHeight2 p = ∑ α ∈ S ∪ p.support, logHeight₁ (p.coeff α) :=
    Finset.sum_subset Finset.subset_union_right fun α _ hα => by rw [notMem_support_iff.mp hα, logHeight₁_zero]
  rw [h]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => zero_le_logHeight₁ _

theorem monomial_mul_X {τ : Type} (s : τ →₀ ℕ) (a : F) (j : τ) :
    monomial s a * X j = monomial (s + Finsupp.single j 1) a := by
  rw [X, monomial_mul, mul_one]

end ChartHomogenization

open ChartHomogenization in
theorem exists_homogeneous_chart_forms {k : Type} [Field k] [NumberField k] {r p : ℕ}
    (c : Fin p → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (d : ℕ) (s : ℝ) (hs0 : 0 ≤ s)
    (hd : ∀ i b l, (c i b l).totalDegree ≤ d) (hs : ∀ i b l, coeffHeight2 (c i b l) ≤ s) :
    ∃ c' : Fin p → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k,
      (∀ i b l, (c' i b l).IsHomogeneous (d + 1)) ∧
      (∀ i b l, coeffHeight2 (c' i b l) ≤ (r + 2) * (d + 2) ^ (r + 1) * (s + Module.finrank ℚ k)) ∧
      ∀ (L : Type) [Field L] [Algebra k L] (x y : Fin (r + 1) → L) i b, x b ≠ 0 →
        logValue2 (d + 1) (c' i b) ∅ b x y =
          ∑ l, aeval (fun j => x j / x b) (c i b l) * ((y l * x b - x l * y b) / x b ^ 2) := by
  classical
  set S := box r d
  have hS : ∀ i b l, (c i b l).support ⊆ S := fun i b l => support_subset_box (hd i b l)
  let h : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k → MvPolynomial (Fin (r + 1)) k := fun b q => homogenizeOn S b d q
  refine ⟨fun i b l => h b (c i b l) * X b - if l = b then ∑ j, h b (c i b j) * X j else 0, ?_, ?_, ?_⟩
  · intro i b l
    refine IsHomogeneous.sub ((homogenize_on_is_homogeneous S b (hd i b l)).mul (isHomogeneous_X k b)) ?_
    split_ifs
    · exact IsHomogeneous.sum _ _ _ fun j _ => (homogenize_on_is_homogeneous S b (hd i b j)).mul (isHomogeneous_X k j)
    · exact isHomogeneous_zero _ _ _
  · intro i b l
    let g : Option (Fin (r + 1)) × (Fin (r + 1) →₀ ℕ) → Fin (r + 1) →₀ ℕ :=
      fun t => t.2 + Finsupp.single b (d - t.2.degree) + Finsupp.single (t.1.elim b id) 1
    let a : Option (Fin (r + 1)) × (Fin (r + 1) →₀ ℕ) → k :=
      fun t => t.1.elim ((c i b l).coeff t.2) fun j => if l = b then -(c i b j).coeff t.2 else 0
    have hrep : (h b (c i b l) * X b - if l = b then ∑ j, h b (c i b j) * X j else 0) =
        ∑ t ∈ (Finset.univ : Finset (Option (Fin (r + 1)))) ×ˢ S, monomial (g t) (a t) := by
      rw [Finset.sum_product, Fintype.sum_option]
      by_cases hl : l = b
      · simp [hl, h, homogenizeOn, Finset.sum_mul, monomial_mul_X, g, a, sub_eq_add_neg, Finset.sum_neg_distrib]
      · simp [hl, h, homogenizeOn, Finset.sum_mul, monomial_mul_X, g, a]
    refine (congrArg coeffHeight2 hrep).le.trans ((coeff_height_sum_monomial_le _ g a).trans ?_)
    have hcard : ((Finset.univ : Finset (Option (Fin (r + 1)))) ×ˢ S).card = (r + 2) * (d + 1) ^ (r + 1) := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_option, Fintype.card_fin, card_box2] <;> ring
    have hsum : ∑ t ∈ (Finset.univ : Finset (Option (Fin (r + 1)))) ×ˢ S, logHeight₁ (a t) ≤ (r + 2) * s := by
      rw [Finset.sum_product, Fintype.sum_option]
      have h1 : ∑ α ∈ S, logHeight₁ (a (none, α)) ≤ s := (sum_log_height_coeff_le _ S).trans (hs i b l)
      have h2 : ∀ j, ∑ α ∈ S, logHeight₁ (a (some j, α)) ≤ s := fun j => by
        by_cases hl : l = b
        · simp only [a, Option.elim, hl, if_true, logHeight₁_neg]
          exact (sum_log_height_coeff_le _ S).trans (hs i b j)
        · simp [a, hl, hs0]
      have h3 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h2 j
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
      push_cast at h3 ⊢
      nlinarith
    rw [hcard]
    push_cast
    have hw : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
    have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hK1 : (1 : ℝ) ≤ ((d : ℝ) + 2) ^ (r + 1) := one_le_pow₀ (by linarith)
    have hK2 : ((d : ℝ) + 1) ^ (r + 1) ≤ ((d : ℝ) + 2) ^ (r + 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
    have hr : (0 : ℝ) ≤ (r : ℝ) + 2 := by positivity
    nlinarith [mul_nonneg (mul_nonneg hr (sub_nonneg.2 hK1)) hs0, mul_nonneg (mul_nonneg hr (sub_nonneg.2 hK2)) hw]
  · intro L _ _ x y i b hxb
    have hAevalHomog : ∀ l, aeval x (h b (c i b l)) = x b ^ d * aeval (fun j => x j / x b) (c i b l) :=
      fun l => aeval_homogenize_on b (hd i b l) (hS i b l) x hxb
    have hnum : ∑ l, aeval x (h b (c i b l) * X b - if l = b then ∑ j, h b (c i b j) * X j else 0) * y l =
        x b ^ (d + 1) * ∑ l, aeval (fun j => x j / x b) (c i b l) * y l -
          x b ^ d * (∑ j, aeval (fun j => x j / x b) (c i b j) * x j) * y b := by
      simp only [map_sub, map_mul, aeval_X, apply_ite (aeval x), map_sum, map_zero, hAevalHomog, sub_mul,
        Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
      congr 1 <;> simp only [Finset.mul_sum, Finset.sum_mul] <;> exact Finset.sum_congr rfl fun _ _ => by ring
    have hr : ∑ l, aeval (fun j => x j / x b) (c i b l) * ((y l * x b - x l * y b) / x b ^ 2) =
        (x b * ∑ l, aeval (fun j => x j / x b) (c i b l) * y l -
          y b * ∑ l, aeval (fun j => x j / x b) (c i b l) * x l) / x b ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun l _ => by ring
    simp only [logValue2, Finset.notMem_empty, if_false, mul_one]
    rw [hnum, hr]
    field_simp
    ring

end ArithmeticResults.LogCotangent2.NormalizedFormTransfer
