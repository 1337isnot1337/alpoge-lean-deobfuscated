/- Reading edition
Combines regular state reduction and the descent alternatives with growth and height
estimates to establish the recursive step for a lifted growth function.
-/

module
public import P.Vojta.Q.QuantitativeDescentImplications

public section

namespace ArithmeticCore.V.Vojta.QuantitativeMatrixDescent
open StatementData NumberField Height MvPolynomial Module

variable {G : ℕ → ℕ}

private theorem two_mul_add_two_le_growth (hG : Good G) (b : ℕ) : 2 * b + 2 ≤ G b := by
  have h : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG.2 b]

private theorem self_le_iterate8 (hG : Good G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (show b ≤ G b by have := two_mul_add_two_le_growth hG b; omega).trans (ih _)

private theorem iterate_le_iterate_of_le_of_le4 (hG : Good G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (hb.trans (self_le_iterate8 hG m b'))

private theorem iterate_le_iterated_lift_of_le_twice_add_two {G' : ℕ → ℕ} (hIndexJ : IteratedLift 1 G G') {n b : ℕ} (hn : n ≤ 2 * b + 2) :
    G^[n] b ≤ G' b := by
  have hIterate2 : G^[1] b ≤ G^[99] b := iterate_le_iterate_of_le_of_le4 hIndexJ.1 (by norm_num) le_rfl
  have h1 : 2 * b + 2 ≤ G^[1] b := two_mul_add_two_le_growth hIndexJ.1 b
  exact (iterate_le_iterate_of_le_of_le4 hIndexJ.1 (hn.trans (h1.trans hIterate2)) le_rfl).trans (hIndexJ.2 b)

private theorem bounded_mono105 {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem sum_product_state_size_mono {σ : Type} {S : SumProductState σ} {g g' : ℕ} (h : g ≤ g') (hS : S.Size2 g) :
    S.Size2 g' :=
  ⟨hS.1.trans h, fun j => bounded_mono105 h (hS.2.1 j), fun i => bounded_mono105 h (hS.2.2 i)⟩

private theorem exceptional_mono {σ F : Type} [CommRing F] {t : σ → F} {e e' : ℕ} (h : e ≤ e')
    (hE : Exceptional2 e t) : Exceptional2 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := hE
  exact ⟨H, hH, bounded_mono105 h hb, hz⟩

private theorem is_exceptional_point_mono {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F]
    [NumberField F] {x : ι → F} {v : σ → ι → F} {g g' : ℕ} (h : g ≤ g') (hV : IsExceptionalPoint g x v) :
    IsExceptionalPoint g' x v := by
  obtain ⟨a, b, ha, hb, hlt⟩ := hV
  refine ⟨a, b, ha, hb, lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ ?_) hlt⟩
  · exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  · exact Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _

private theorem ht_nonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem le_mul_of_one_le_mul_of_mul_le2 {R r h s : ℝ} (hR : 1 ≤ R * r) (hr : 0 ≤ r) (hh : 0 ≤ h)
    (hs : R * h ≤ s) : h ≤ r * s :=
  calc h ≤ R * r * h := le_mul_of_one_le_left hh hR
    _ = r * (R * h) := by ring
    _ ≤ r * s := mul_le_mul_of_nonneg_left hs hr

theorem depthIndex : RecursiveStepOfRegularDescent := by
  intro G G' hIndexJ next step g σ ν _ _ _ _ ρ S hcard hρ hS F _ _ g' r hg' hr x v c hWittDegree hApprox hV hdisc hc
  have hG := hIndexJ.1
  have hCardSplit : Fintype.card σ ≤ g := by rw [Fintype.card_sum] at hcard; omega
  have hgg' : g ≤ g' := by omega
  have hdNonneg : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| :=
    add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
  have hr0 : 0 < r := by
    by_contra h
    nlinarith [(Nat.cast_nonneg g' : (0 : ℝ) ≤ g')]
  have hRStep : 1 ≤ (G' g' : ℝ) * r := hr.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (self_le_iterate8 hG 1 g').trans (iterate_le_iterated_lift_of_le_twice_add_two hIndexJ (by omega))) hr0.le)
  have fiberSumTensor : ∀ y : F, (G' g' : ℝ) * ht y ≤ ∑ l, ht (x l) → ht y ≤ r * ∑ l, ht (x l) :=
    fun y hy => le_mul_of_one_le_mul_of_mul_le2 hRStep hr0.le (ht_nonneg y) hy
  have hStep17 : G (G^[2 * g + 1] g') ≤ G' g' := by
    rw [← Function.iterate_succ_apply' G]
    exact iterate_le_iterated_lift_of_le_twice_add_two hIndexJ (by omega)
  have hStepBound13 : ((G (G^[2 * g + 1] g') : ℕ) : ℝ) ≤ G' g' := by exact_mod_cast hStep17
  have hfin : ∀ k ≤ g, G^[2 * k] g + finrank ℚ F ≤ G^[2 * g + 1] g' := by
    intro k hk
    have h1 : G^[2 * k] g ≤ G^[2 * g] g' := iterate_le_iterate_of_le_of_le4 hG (by omega) hgg'
    have h2 : g' ≤ G^[2 * g] g' := self_le_iterate8 hG _ _
    have h3 := two_mul_add_two_le_growth hG (G^[2 * g] g')
    rw [Function.iterate_succ_apply']
    omega
  have hr₁ : 1 ≤ ((G^[2 * g + 1] g' : ℕ) : ℝ) * r :=
    hr.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast self_le_iterate8 hG _ g') hr0.le)
  have round : ∀ k (S : SumProductState σ) (c : S.γ → F), k ≤ g → S.Size2 (G^[2 * k] g) →
      S.FieldInequalityAt c (x ∘ .inl) → (∀ j, (G' g' : ℝ) * ht (c j) ≤ ∑ l, ht (x l)) →
      (Exceptional2 (G' g) (x ∘ .inl) ∨ ∃ (S' : SumProductState σ) (c' : S'.γ → F), S'.Size2 (G' g) ∧
          S'.FieldInequalityAt c' (x ∘ .inl) ∧ (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card) ∨
        ∃ (S' : SumProductState σ) (c' : S'.γ → F), S'.Size2 (G^[2 * (k + 1)] g) ∧ S'.FieldInequalityAt c' (x ∘ .inl) ∧
          (∀ j, (G' g' : ℝ) * ht (c' j) ≤ ∑ l, ht (x l)) ∧ S'.T = S.T ∧ S'.U.card < S.U.card := by
    intro k S c hk hS hApprox hc
    have hgk : g ≤ G^[2 * k] g := self_le_iterate8 hG _ _
    have hGrowth5 : G^[2 * k] g ≤ G (G^[2 * k] g) := self_le_iterate8 hG 1 _
    have huBound : G (G^[2 * k] g) ≤ G' g := by
      rw [← Function.iterate_succ_apply' G]
      exact iterate_le_iterated_lift_of_le_twice_add_two hIndexJ (by omega)
    have hPowerAux7 : G (G (G^[2 * k] g)) = G^[2 * (k + 1)] g := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
    have hIterLe10 : G^[2 * (k + 1)] g ≤ G' g := iterate_le_iterated_lift_of_le_twice_add_two hIndexJ (by omega)
    have hnext := next (G (G^[2 * k] g)) σ F S c (x ∘ .inl) (hCardSplit.trans (hgk.trans hGrowth5))
      (sum_product_state_size_mono hGrowth5 hS) hApprox
    rcases step (G^[2 * k] g) σ ν ρ S (hcard.trans hgk) (fun i => bounded_mono105 hgk (hρ i)) hS F
        (G^[2 * g + 1] g') r (hfin k hk) hr₁ x v c hWittDegree hApprox (is_exceptional_point_mono hgk hV)
        ((mul_le_mul_of_nonneg_right hStepBound13 hdNonneg).trans hdisc)
        (fun j => (mul_le_mul_of_nonneg_right hStepBound13 (ht_nonneg _)).trans (hc j)) with
      hx | hx | hx
    · exact Or.inl (Or.inl (exceptional_mono huBound hx))
    · obtain ⟨S', c', hS', hCoordRelation4, hc', hT | ⟨hT, hU⟩⟩ := hnext.1 hx
      · refine Or.inl (Or.inr ⟨S', c', sum_product_state_size_mono (hPowerAux7 ▸ hIterLe10) hS', hCoordRelation4, fun j' => ?_, hT⟩)
        obtain ⟨j, hj⟩ := hc' j'
        rw [hj]
        exact fiberSumTensor _ (hc j)
      · refine Or.inr ⟨S', c', hPowerAux7 ▸ hS', hCoordRelation4, fun j' => ?_, hT, hU⟩
        obtain ⟨j, hj⟩ := hc' j'
        rw [hj]
        exact hc j
    · obtain ⟨S', c', hS', hCoordRelation4, hc', hT⟩ := hnext.2 _ hx
      refine Or.inl (Or.inr ⟨S', c', sum_product_state_size_mono (hPowerAux7 ▸ hIterLe10) hS', hCoordRelation4, fun j' => ?_, hT⟩)
      rcases hc' j' with ⟨j, hj⟩ | hj
      · rw [hj]
        exact fiberSumTensor _ (hc j)
      · exact hj
  have key : ∀ m k (S : SumProductState σ) (c : S.γ → F), S.U.card ≤ m → k + m ≤ g →
      S.Size2 (G^[2 * k] g) → S.FieldInequalityAt c (x ∘ .inl) → (∀ j, (G' g' : ℝ) * ht (c j) ≤ ∑ l, ht (x l)) →
      Exceptional2 (G' g) (x ∘ .inl) ∨ ∃ (S' : SumProductState σ) (c' : S'.γ → F), S'.Size2 (G' g) ∧
        S'.FieldInequalityAt c' (x ∘ .inl) ∧ (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card := by
    intro m
    induction m with
    | zero =>
      intro k S c hU hk hS hApprox hc
      rcases round k S c (by omega) hS hApprox hc with h | ⟨_, _, _, _, _, _, hU'⟩
      · exact h
      · omega
    | succ m ih =>
      intro k S c hU hk hS hApprox hc
      rcases round k S c (by omega) hS hApprox hc with h | ⟨S', c', hS', hCoordRelation4, hc', hT, hU'⟩
      · exact h
      · rw [← hT]
        exact ih (k + 1) S' c' (by omega) (by omega) hS' hCoordRelation4 hc'
  have hU : S.U.card ≤ g := (Finset.card_le_univ _).trans hS.1
  exact key _ 0 S c le_rfl (by omega) (by simpa using hS) hApprox hc

end ArithmeticCore.V.Vojta.QuantitativeMatrixDescent
