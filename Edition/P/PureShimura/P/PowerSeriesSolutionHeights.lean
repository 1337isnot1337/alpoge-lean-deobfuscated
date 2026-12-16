/- Reading edition
Develops height-controlled algebraic numbers and polynomials with bounded coefficient
sizes, then bounds denominators and conjugates of power series coefficients solving an
algebraic equation with bounded data.
-/

import Mathlib
set_option autoImplicit false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence.PowerSeriesSolutionHeights
open Finset

def Z (B : ℝ) (x : ℂ) : Prop := IsIntegral ℤ x ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ x‖ ≤ B
def HasBoundedDenominator3 (B : ℝ) (x : ℂ) : Prop := ∃ d, d ≠ 0 ∧ Z B d ∧ Z B (d * x)
variable {A B E : ℝ} {x y : ℂ} {α β : Type}
theorem Z.height_bound_nonneg (h : Z B x) : 0 ≤ B := (norm_nonneg _).trans (h.2 (.refl _))
theorem Z.mono (h : Z A x) (l : A ≤ B) : Z B x := ⟨h.1, fun σ => (h.2 σ).trans l⟩
theorem HasBoundedDenominator3.mono (h : HasBoundedDenominator3 A x) (l : A ≤ B) : HasBoundedDenominator3 B x := h.imp fun _ k => ⟨k.1, k.2.1.mono l, k.2.2.mono l⟩
theorem Z.bound_zero_zero : Z 0 0 := ⟨isIntegral_zero, by simp⟩
theorem Z.bound_one_one : Z 1 1 := ⟨isIntegral_one, by simp⟩
theorem Z.add (h : Z A x) (k : Z B y) : Z (A + B) (x + y) :=
  ⟨h.1.add k.1, fun σ => by rw [map_add]; exact norm_add_le_of_le (h.2 σ) (k.2 σ)⟩
theorem Z.mul (h : Z A x) (k : Z B y) : Z (A * B) (x * y) :=
  ⟨h.1.mul k.1, fun σ => by rw [map_mul]; exact norm_mul_le_of_le (h.2 σ) (k.2 σ)⟩
theorem Z.sum2 {s : Finset α} {b : α → ℝ} {f : α → ℂ} (h : ∀ i ∈ s, Z (b i) (f i)) : Z (∑ i ∈ s, b i) (∑ i ∈ s, f i) :=
  ⟨.sum _ fun i k => (h i k).1, fun σ => by rw [map_sum]; exact norm_sum_le_of_le _ fun i k => (h i k).2 σ⟩

theorem den (s : Finset α) {f : α → ℂ} (h : ∀ i ∈ s, HasBoundedDenominator3 B (f i)) :
    ∃ D, D ≠ 0 ∧ Z (B ^ s.card) D ∧ ∀ i ∈ s, Z (B ^ s.card) (D * f i) := by
  induction s using cons_induction with
  | empty => exact ⟨1, one_ne_zero, by simpa using Z.bound_one_one, by simp⟩
  | cons a s _ ih =>
    obtain ⟨D, D_one_pos, D1, D2⟩ := ih fun i k => h i (mem_cons_of_mem k)
    obtain ⟨d, d0, d1, d2⟩ := h a (mem_cons_self _ _)
    rw [card_cons, pow_succ]
    refine ⟨D * d, mul_ne_zero D_one_pos d0, D1.mul d1, fun i k => ?_⟩
    rcases mem_cons.1 k with rfl | k
    · exact mul_assoc D d _ ▸ D1.mul d2
    · exact mul_right_comm D _ d ▸ (D2 i k).mul d1

section
open MvPolynomial
def HasBoundedCoeffs2 (E : ℝ) (Q : MvPolynomial α ℂ) : Prop := ∃ R : MvPolynomial α ℝ, (∀ μ, Z (R.coeff μ) (Q.coeff μ)) ∧ eval (fun _ => 1) R ≤ E
variable {P Q : MvPolynomial α ℂ}
theorem coeff_le_eval_one2 {R : MvPolynomial α ℝ} (h : ∀ μ, 0 ≤ R.coeff μ) (μ) : R.coeff μ ≤ eval (fun _ => 1) R := by
  rw [eval_eq]
  simp only [one_pow, prod_const_one, mul_one]
  by_cases k : μ ∈ R.support
  · exact single_le_sum (fun i _ => h i) k
  · exact (notMem_support_iff.1 k).trans_le (sum_nonneg fun i _ => h i)
theorem HasBoundedCoeffs2.co (h : HasBoundedCoeffs2 E Q) (μ) : Z E (Q.coeff μ) := h.elim fun _ k => (k.1 μ).mono ((coeff_le_eval_one2 (fun i => (k.1 i).height_bound_nonneg) μ).trans k.2)
theorem HasBoundedCoeffs2.mono (h : HasBoundedCoeffs2 A Q) (l : A ≤ B) : HasBoundedCoeffs2 B Q := h.imp fun _ k => ⟨k.1, k.2.trans l⟩
theorem HasBoundedCoeffs2.degree_le_of_bounded_shear (h : Z E x) (μ : α →₀ ℕ) : HasBoundedCoeffs2 E (monomial μ x) := by
  classical
  refine ⟨monomial μ E, fun ν => ?_, by simp [eval_monomial, Finsupp.prod]⟩
  rw [coeff_monomial, coeff_monomial]
  split_ifs
  exacts [h, Z.bound_zero_zero]
theorem HasBoundedCoeffs2.add (h : HasBoundedCoeffs2 A P) (k : HasBoundedCoeffs2 B Q) : HasBoundedCoeffs2 (A + B) (P + Q) := by
  obtain ⟨R, r, r'⟩ := h
  obtain ⟨S, s, s'⟩ := k
  exact ⟨R + S, fun μ => by simpa using (r μ).add (s μ), by rw [map_add]; exact add_le_add r' s'⟩
theorem HasBoundedCoeffs2.mul (h : HasBoundedCoeffs2 A P) (k : HasBoundedCoeffs2 B Q) : HasBoundedCoeffs2 (A * B) (P * Q) := by
  classical
  have a := (h.co 0).height_bound_nonneg
  obtain ⟨R, r, r'⟩ := h
  obtain ⟨S, s, s'⟩ := k
  exact ⟨R * S, fun μ => by rw [coeff_mul, coeff_mul]; exact Z.sum2 fun i _ => (r _).mul (s _), by
    rw [map_mul]; exact mul_le_mul r' s' ((s 0).height_bound_nonneg.trans (coeff_le_eval_one2 (fun i => (s i).height_bound_nonneg) 0)) a⟩
theorem HasBoundedCoeffs2.sum2 {s : Finset β} {f : β → MvPolynomial α ℂ} (h : ∀ i ∈ s, HasBoundedCoeffs2 E (f i)) : HasBoundedCoeffs2 (s.card * E) (∑ i ∈ s, f i) := by
  induction s using cons_induction with
  | empty => simpa using HasBoundedCoeffs2.degree_le_of_bounded_shear Z.bound_zero_zero 0
  | cons a s _ ih =>
    rw [sum_cons, card_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
    exact (h a (mem_cons_self _ _)).add (ih fun i k => h i (mem_cons_of_mem k))
theorem HasBoundedCoeffs2.finset_prod10 (s : Finset β) {b : β → ℝ} {f : β → MvPolynomial α ℂ} (h : ∀ i, HasBoundedCoeffs2 (b i) (f i)) : HasBoundedCoeffs2 (∏ i ∈ s, b i) (∏ i ∈ s, f i) := by
  induction s using cons_induction with
  | empty => exact HasBoundedCoeffs2.degree_le_of_bounded_shear Z.bound_one_one 0
  | cons a s _ ih => rw [prod_cons, prod_cons]; exact (h a).mul ih
theorem HasBoundedCoeffs2.pow (h : HasBoundedCoeffs2 E Q) (n : ℕ) : HasBoundedCoeffs2 (E ^ n) (Q ^ n) := by simpa using HasBoundedCoeffs2.finset_prod10 (range n) fun _ => h

theorem HasBoundedCoeffs2.sub2 [Fintype α] {g : α → MvPolynomial β ℂ} {D : ℂ} (hD : Z E D) (hg : ∀ o, HasBoundedCoeffs2 E (C D * g o)) (hP : ∀ μ, Z A (P.coeff μ)) :
    HasBoundedCoeffs2 (P.support.card * (A * E ^ P.totalDegree)) (C D ^ P.totalDegree * aeval g P) := by
  rw [aeval_def, eval₂_eq', mul_sum]
  refine HasBoundedCoeffs2.sum2 fun μ a => ?_
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le ((Finsupp.sum_fintype μ (fun _ e => e) fun _ => rfl).symm.trans_le (le_totalDegree a))
  convert (HasBoundedCoeffs2.degree_le_of_bounded_shear (hP μ) 0).mul ((HasBoundedCoeffs2.finset_prod10 univ fun o => (hg o).pow (μ o)).mul ((HasBoundedCoeffs2.degree_le_of_bounded_shear hD 0).pow k)) using 1
  · rw [prod_pow_eq_pow_sum, e, pow_add]
  · simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, e, pow_add, monomial_zero', algebraMap_eq]
    ring
end

section
open MvPowerSeries
variable (m : MonomialOrder α)
def Lower (a : α →₀ ℕ) (c : ℂ) (f : MvPowerSeries α ℂ) : Prop := coeff a f = c ∧ ∀ μ, m.toSyn μ < m.toSyn a → coeff μ f = 0
variable {m} {a b : α →₀ ℕ} {f g : MvPowerSeries α ℂ}
theorem Lower.degree_le_of_bounded_shear (a : α →₀ ℕ) : Lower m a 1 (monomial a 1) :=
  ⟨coeff_monomial_same _ _, fun _ h => coeff_monomial_ne (fun e => h.ne (congrArg _ e)) _⟩
theorem Lower.mul (h : Lower m a x f) (k : Lower m b y g) : Lower m (a + b) (x * y) (f * g) := by
  classical
  have z : ∀ q : (α →₀ ℕ) × (α →₀ ℕ), m.toSyn (q.1 + q.2) ≤ m.toSyn (a + b) → q ≠ (a, b) → coeff q.1 f * coeff q.2 g = 0 := fun q l n => by
    by_contra c
    have l1 := not_lt.1 (mt (h.2 _) (left_ne_zero_of_mul c))
    have hLe := not_lt.1 (mt (k.2 _) (right_ne_zero_of_mul c))
    rw [map_add, map_add] at l
    exact n (Prod.ext (m.toSyn.injective (le_antisymm (le_of_add_le_add_right ((add_le_add le_rfl hLe).trans l)) l1))
      (m.toSyn.injective (le_antisymm (le_of_add_le_add_left ((add_le_add l1 le_rfl).trans l)) hLe)))
  refine ⟨?_, fun μ l => ?_⟩
  · rw [coeff_mul, sum_eq_single_of_mem (a, b) (mem_antidiagonal.2 rfl) fun q e => z q (congrArg _ (mem_antidiagonal.1 e)).le, h.1, k.1]
  · rw [coeff_mul]
    refine sum_eq_zero fun q e => z q (mem_antidiagonal.1 e ▸ l.le) ?_
    rintro rfl
    exact l.ne' (congrArg _ (mem_antidiagonal.1 e))
theorem Lower.pow (h : Lower m a x f) (n : ℕ) : Lower m (n • a) (x ^ n) (f ^ n) := by
  induction n with
  | zero => simpa using Lower.degree_le_of_bounded_shear 0
  | succ n ih => rw [succ_nsmul, pow_succ, pow_succ]; exact ih.mul h

theorem exists_root_of_pow_eq [Fintype α] (h : Lower m a x f) {Q : MvPolynomial (Option α) ℂ} (hQNeZero8 : Q ≠ 0)
    (e : MvPolynomial.aeval (fun o : Option α => o.elim f X) Q = 0) :
    ∃ F : Polynomial ℂ, F ≠ 0 ∧ F.eval x = 0 ∧ ∀ j, F.coeff j = 0 ∨ ∃ μ, F.coeff j = Q.coeff μ := by
  classical
  let w := fun μ : Option α →₀ ℕ => μ none • a + μ.some
  obtain ⟨μ₀, m0, m1⟩ := exists_min_image Q.support (fun μ => m.toSyn (w μ)) (MvPolynomial.support_nonempty.2 hQNeZero8)
  let T := Q.support.filter fun μ => w μ = w μ₀
  have c : ∀ μ ∈ T, (∑ μ ∈ T, Polynomial.monomial (μ none) (Q.coeff μ)).coeff (μ none) = Q.coeff μ := fun μ k => by
    rw [Polynomial.finset_sum_coeff, sum_eq_single_of_mem μ k fun ν k' n => ?_, Polynomial.coeff_monomial_same]
    refine Polynomial.coeff_monomial_of_ne _ fun e => n (Finsupp.ext fun o => ?_)
    have : ν none • a + ν.some = μ none • a + μ.some := (mem_filter.1 k').2.trans (mem_filter.1 k).2.symm
    rw [e] at this
    cases o
    exacts [e.symm, DFunLike.congr_fun (add_left_cancel this) _]
  refine ⟨∑ μ ∈ T, Polynomial.monomial (μ none) (Q.coeff μ), fun z => MvPolynomial.mem_support_iff.1 m0 ?_, ?_, fun j => ?_⟩
  · rw [← c μ₀ (mem_filter.2 ⟨m0, rfl⟩), z, Polynomial.coeff_zero]
  · have := congrArg (coeff (w μ₀)) e
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', map_sum, map_zero] at this
    rw [← this, Polynomial.eval_finset_sum, sum_filter]
    refine sum_congr rfl fun μ k => ?_
    have l := (h.pow (μ none)).mul (Lower.degree_le_of_bounded_shear μ.some)
    rw [Fintype.prod_option, ← Algebra.smul_def, map_smul, smul_eq_mul, Polynomial.eval_monomial,
      show ∏ i, (some i).elim f X ^ μ (some i) = monomial μ.some 1 by
        rw [monomial_one_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _]; rfl]
    split_ifs with i
    · rw [← i]; exact congrArg _ (l.1.trans (mul_one _)).symm
    · exact (mul_eq_zero_of_right _ (l.2 _ ((m1 μ k).lt_of_ne' fun e => i (m.toSyn.injective e)))).symm
  · by_cases k : ∃ μ ∈ T, μ none = j
    · obtain ⟨μ, k, rfl⟩ := k
      exact .inr ⟨μ, c μ k⟩
    · rw [Polynomial.finset_sum_coeff]
      exact .inl (sum_eq_zero fun μ i => Polynomial.coeff_monomial_of_ne _ fun e => k ⟨μ, i, e.symm⟩)
end

open MvPolynomial in
theorem exists_power_series_correction [Fintype α] (m : MonomialOrder α) (ν : α →₀ ℕ) (s : Finset (α →₀ ℕ)) (hs : ∀ μ, μ ∈ s ↔ m.toSyn μ < m.toSyn ν)
    {τ : α → ℂ} {φ : MvPowerSeries α ℂ} {P : MvPolynomial (Option α) ℂ} (P0 : P ≠ 0) (hP : ∀ μ, Z A (P.coeff μ))
    (hτ : ∀ i, HasBoundedDenominator3 B (τ i)) (hφ : ∀ μ ∈ s, HasBoundedDenominator3 B (φ.coeff μ))
    (e : aeval (fun o : Option α => o.elim φ fun i => .C (τ i) + .X i) P = 0) : ∃ F : Polynomial ℂ, F ≠ 0 ∧ F.eval (φ.coeff ν) = 0 ∧
      ∀ j, Z (P.support.card * (A * ((s.card + 2) * B ^ (Fintype.card α + s.card)) ^ P.totalDegree)) (F.coeff j) := by
  classical
  obtain ⟨D, D_one_pos, D1, D2⟩ := den (B := B) (univ.disjSum s) (f := Sum.elim τ fun μ => φ.coeff μ) (by
    rintro (i | μ) k
    exacts [hτ i, hφ μ (inr_mem_disjSum.1 k)])
  rw [card_disjSum, card_univ] at D1 D2
  let p : MvPolynomial α ℂ := ∑ μ ∈ s, monomial μ (φ.coeff μ)
  have pc : ∀ μ, p.coeff μ = if μ ∈ s then φ.coeff μ else 0 := fun μ => by simp [p, coeff_sum, coeff_monomial]
  let g := fun o : Option α => o.elim (X none + rename some p) fun i => C (τ i) + X (some i)
  have n := D1.height_bound_nonneg
  have n' : (0 : ℝ) ≤ s.card * B ^ (Fintype.card α + s.card) := mul_nonneg s.card.cast_nonneg n
  have hMonomial : ∀ o : Option α, HasBoundedCoeffs2 _ (C D * X o) := fun o => C_mul_X_eq_monomial (s := o) (a := D) ▸ HasBoundedCoeffs2.degree_le_of_bounded_shear D1 _
  have b := HasBoundedCoeffs2.sub2 (E := (s.card + 2) * B ^ (Fintype.card α + s.card)) (g := g) (D1.mono (by linarith)) (by
    rintro (_ | i)
    · show HasBoundedCoeffs2 _ (C D * (X none + rename some (∑ μ ∈ s, monomial μ (φ.coeff μ))))
      rw [mul_add, map_sum, mul_sum]
      exact ((hMonomial _).add (HasBoundedCoeffs2.sum2 fun μ k => by
        rw [rename_monomial, C_mul_monomial]; exact HasBoundedCoeffs2.degree_le_of_bounded_shear (D2 (.inr μ) (inr_mem_disjSum.2 k)) _)).mono (by linarith)
    · show HasBoundedCoeffs2 _ (C D * (C (τ i) + X (some i)))
      rw [mul_add, ← map_mul]
      exact ((HasBoundedCoeffs2.degree_le_of_bounded_shear (D2 (.inl i) (inl_mem_disjSum.2 (mem_univ i))) 0).add (hMonomial _)).mono (by linarith)) hP
  have inj : (aeval fun o : Option α => o.elim (X none - aeval (fun i => X (some i) - C (τ i)) p) fun i => X (some i) - C (τ i)).comp
      (aeval g) = AlgHom.id ℂ (MvPolynomial (Option α) ℂ) := algHom_ext (by
    rintro (_ | i) <;> simp [g, Function.comp_def, bind₁_rename])
  have hAevalX : ∀ q : MvPolynomial α ℂ, aeval MvPowerSeries.X q = (q : MvPowerSeries α ℂ) := fun q => by
    induction q using MvPolynomial.induction_on with
    | C a => rw [aeval_C, coe_C]; rfl
    | add a b ha hb => rw [map_add, ha, hb, MvPolynomial.coe_add]
    | mul_X a i ha => rw [map_mul, ha, aeval_X, MvPolynomial.coe_mul, coe_X]
  obtain ⟨F, hFirstFamily, pairedRowProduct, BinaryField⟩ := exists_root_of_pow_eq (m := m) (a := ν) (x := φ.coeff ν) (f := φ - p) (Q := C D ^ P.totalDegree * aeval g P)
    ⟨by rw [map_sub, coeff_coe, pc, if_neg fun k => lt_irrefl _ ((hs ν).1 k), sub_zero],
      fun μ k => by rw [map_sub, coeff_coe, pc, if_pos ((hs μ).2 k), sub_self]⟩
    (mul_ne_zero (pow_ne_zero _ (C_ne_zero.2 D_one_pos)) fun z => P0 ((DFunLike.congr_fun inj P).symm.trans (by
      rw [AlgHom.comp_apply, z, map_zero]))) (by
      rw [map_mul, ← AlgHom.comp_apply (aeval _) (aeval g), comp_aeval]
      refine mul_eq_zero_of_right _ (.trans (congrArg (aeval · P) (funext ?_)) e)
      rintro (_ | i)
      · show aeval _ (X none + rename some p) = φ
        rw [map_add, aeval_X, aeval_rename]
        exact (congrArg _ (hAevalX p)).trans (sub_add_cancel φ p)
      · show aeval _ (C (τ i) + X (some i)) = _
        rw [map_add, aeval_X, aeval_C]; rfl)
  refine ⟨F, hFirstFamily, pairedRowProduct, fun j => ?_⟩
  rcases BinaryField j with k | ⟨μ, k⟩ <;> rw [k]
  exacts [Z.bound_zero_zero.mono (b.co 0).height_bound_nonneg, b.co μ]

theorem discriminant_estimates_le_bound {X : ℝ} (h : 2 ≤ X) {n S d N M c : ℕ} (hn : n ≤ X) (hS : S ≤ (n + 1) ^ d) :
    2 * (S * (X.exp * ((N + 2) * (X ^ c).exp ^ M) ^ n)) ≤ (X ^ (d + N + M + 3 + (c + 1))).exp := by
  have a : (S : ℝ) ≤ (d * X).exp := by
    rw [Real.exp_nat_mul]
    exact (by exact_mod_cast hS : (S : ℝ) ≤ (n + 1) ^ d).trans (pow_le_pow_left₀ (by positivity) ((Real.add_one_le_exp _).trans (by gcongr)) d)
  have b : (N + 2 : ℝ) ≤ (N + 1 : ℝ).exp := by linarith [Real.add_one_le_exp (N + 1 : ℝ)]
  have b' : (2 : ℝ) ≤ (1 : ℝ).exp := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have k : ((d + N + M + 3 : ℕ) : ℝ) ≤ X ^ (d + N + M + 3) :=
    (by exact_mod_cast Nat.lt_two_pow_self.le : _ ≤ (2 : ℝ) ^ _).trans (by gcongr)
  have o : 1 ≤ X ^ c := one_le_pow₀ (by linarith)
  calc _ ≤ (1 : ℝ).exp * ((d * X).exp * (X.exp * ((N + 1 : ℝ).exp * (X ^ c).exp ^ M) ^ n)) := by gcongr
    _ = (1 + (d * X + (X + n * (N + 1 + M * X ^ c)))).exp := by simp only [Real.exp_add, Real.exp_nat_mul]
    _ ≤ (X ^ c * X + (d * (X ^ c * X) + (X ^ c * X + X * ((N + 1) * X ^ c + M * X ^ c)))).exp := by
      gcongr <;> nlinarith [N.cast_nonneg (α := ℝ)]
    _ = (((d + N + M + 3 : ℕ) : ℝ) * X ^ (c + 1)).exp := by push_cast; ring_nf
    _ ≤ _ := by rw [pow_add X _ (c + 1)]; gcongr

theorem power_series_coeff_height_bound (lead : ∀ (B : ℝ) (F : Polynomial ℂ) (a : ℂ), F ≠ 0 → F.eval a = 0 → (∀ j, Z B (F.coeff j)) → HasBoundedDenominator3 (2 * B) a) (d J : ℕ)
    (cs : ∀ P : MvPolynomial (Option (Fin d)) ℂ, P.support.card ≤ (P.totalDegree + 1) ^ Fintype.card (Option (Fin d))) :
    ∃ c : ℕ, ∀ (X : ℝ) (τ : Fin d → ℂ) (φ : MvPowerSeries (Fin d) ℂ) (P : MvPolynomial (Option (Fin d)) ℂ),
      2 ≤ X → P ≠ 0 → (P.totalDegree : ℝ) ≤ X → (∀ μ, Z X.exp (P.coeff μ)) → (∀ i, HasBoundedDenominator3 X.exp (τ i)) →
      MvPolynomial.aeval (fun o : Option _ => o.elim φ fun i => .C (τ i) + .X i) P = 0 →
      ∀ ν : _ →₀ ℕ, ν.degree ≤ J → HasBoundedDenominator3 (X ^ c).exp (φ.coeff ν) := by
  let S := fun (ν : Fin d →₀ ℕ) (c : ℕ) => ∀ (X : ℝ) (τ : Fin d → ℂ) (φ : MvPowerSeries (Fin d) ℂ) (P : MvPolynomial (Option (Fin d)) ℂ),
    2 ≤ X → P ≠ 0 → (P.totalDegree : ℝ) ≤ X → (∀ μ, Z X.exp (P.coeff μ)) → (∀ i, HasBoundedDenominator3 X.exp (τ i)) →
    MvPolynomial.aeval (fun o : Option _ => o.elim φ fun i => .C (τ i) + .X i) P = 0 → HasBoundedDenominator3 (X ^ c).exp (φ.coeff ν)
  have un : ∀ s : Finset (Fin d →₀ ℕ), (∀ ν ∈ s, ∃ c, S ν c) → ∃ c, ∀ ν ∈ s, S ν (c + 1) := fun s h => by
    choose! c hc using h
    exact ⟨s.sup c, fun ν k X τ φ P a b e f g i => (hc ν k X τ φ P a b e f g i).mono (Real.exp_le_exp.2
      (pow_le_pow_right₀ (by linarith) ((le_sup k).trans (Nat.le_succ _))))⟩
  let m : MonomialOrder (Fin d) := .degLex
  have all : ∀ ν, ∃ c, S ν c := fun ν => by
    induction ν using (InvImage.wf m.toSyn wellFounded_lt).induction with
    | _ ν ih =>
      have f : {μ | m.toSyn μ < m.toSyn ν}.Finite := (Finsupp.finite_of_degree_le ν.degree).subset fun μ k =>
        Finsupp.DegLex.monotone_degree (MonomialOrder.degLex_lt_iff.1 k).le
      obtain ⟨c, hc⟩ := un f.toFinset fun μ k => ih μ (f.mem_toFinset.1 k)
      refine ⟨Fintype.card (Option (Fin d)) + f.toFinset.card + (Fintype.card (Fin d) + f.toFinset.card) + 3 + (c + 1 + 1),
        fun X τ φ P a b e g i j => ?_⟩
      obtain ⟨F, hFirstFamily, pairedRowProduct, BinaryField⟩ := exists_power_series_correction m ν _ (fun _ => f.mem_toFinset) b g (fun l => (i l).mono (Real.exp_le_exp.2
        (le_self_pow₀ (by linarith) c.succ_ne_zero))) (fun μ k => hc μ k X τ φ P a b e g i j) j
      exact (lead _ F _ hFirstFamily pairedRowProduct BinaryField).mono (discriminant_estimates_le_bound a e (cs P))
  obtain ⟨c, hc⟩ := un (Finsupp.finite_of_degree_le J).toFinset fun ν _ => all ν
  exact ⟨c + 1, fun X τ φ P a b e f g i ν k => hc ν ((Set.Finite.mem_toFinset _).2 k) X τ φ P a b e f g i⟩
end PureShimura2.TangentSymplecticCorrespondence.PowerSeriesSolutionHeights
