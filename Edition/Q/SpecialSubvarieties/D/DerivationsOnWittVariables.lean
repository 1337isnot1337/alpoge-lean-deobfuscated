/- Reading edition
Analyzes derivations of polynomial rings in Witt coordinate variables satisfying a
recursive relation, showing kernel elements have vanishing partial derivatives and such
elements are not irreducible over perfect fields.
-/

module
public import Q.SpecialSubvarieties.I.IsolateVariableAndCoeffDerivation

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace WittAuxiliary
open MvPolynomial
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p]

namespace WeightedPoly

theorem derivation_mem_supported {σ : Type*} {δ : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)}
    {s : Set σ} (h : ∀ u ∈ s, δ (X u) ∈ supported k s) {f : MvPolynomial σ k}
    (hf : f ∈ supported k s) : δ f ∈ supported k s := by
  rw [supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    exact h u hu
  | algebraMap r => rw [Derivation.map_algebraMap]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)
def level2 (i : Fin n) (j : ℕ) : Set (V n) := {v | v.1 ≠ i ∨ v.2 < j}

def IsFreeOfCopy (i : Fin n) (f : MvPolynomial (V n) k) : Prop := ∀ l, pderiv (i, l) f = 0

theorem supported_lowerSet_mono {i : Fin n} {j j' : ℕ} (h : j ≤ j') :
    supported k (level2 i j) ≤ supported k (level2 i j') := by
  exact supported_mono fun v (hWitness : v.1 ≠ i ∨ v.2 < j) =>
    (hWitness.imp id fun h' => lt_of_lt_of_le h' h : v.1 ≠ i ∨ v.2 < j')
theorem X_mem_lowerSet_of_lt {i : Fin n} {l j : ℕ} (h : l < j) :
    (X (i, l) : MvPolynomial (V n) k) ∈ supported k (level2 i j) := by
  exact X_mem_supported.mpr (Or.inr h)
theorem pderiv_eq_zero_of_lowerSet {i : Fin n} {j l : ℕ} {f : MvPolynomial (V n) k} (hf : f ∈ supported k (level2 i j))
    (hl : j ≤ l) : pderiv (i, l) f = 0 := by
  refine pderiv_eq_zero_of_notMem_vars fun hWitness => ?_
  rcases (mem_supported.mp hf) (Finset.mem_coe.mpr hWitness) with h1 | h1
  · exact h1 rfl
  · exact absurd h1 (not_lt.mpr hl)
theorem pderiv_mem_lowerSet {i : Fin n} {j : ℕ} (l : ℕ) {f : MvPolynomial (V n) k}
    (hf : f ∈ supported k (level2 i j)) : pderiv (i, l) f ∈ supported k (level2 i j) := by
  refine derivation_mem_supported (fun u _ => ?_) hf
  rcases eq_or_ne u (i, l) with rfl | hu
  · rw [pderiv_X_self]; exact one_mem _
  · rw [pderiv_X_of_ne hu]; exact zero_mem _

private theorem lowerVars_succ_diff_singleton (i : Fin n) (j : ℕ) : level2 i (j + 1) \ {(i, j)} = level2 i j := by
  ext ⟨a, b⟩
  simp only [level2, Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  by_cases ha : a = i <;> simp [ha] <;> omega

private theorem polyDerivation_eq_zero_of_coeffs (δ : Derivation k (MvPolynomial (V n) k) (MvPolynomial (V n) k))
    (P : (MvPolynomial (V n) k)[X]) (h : ∀ r, δ (P.coeff r) = 0) : coeffDerivation δ P = 0 :=
  Polynomial.ext fun r => by rw [coeffDerivation_coeff, h, Polynomial.coeff_zero]

section Main
variable (i : Fin n) (D : Derivation k (MvPolynomial (V n) k) (MvPolynomial (V n) k))

theorem derivation_X_recursion (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0)
    (j : ℕ) (hj : 1 ≤ j) : D (X (i, j)) =
      -∑ l ∈ Finset.range j,
        (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) := by
  have h := hrec j hj
  simp only [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul] at h
  exact eq_neg_of_add_eq_zero_right h
theorem derivation_X_mem_lowerSet (h0 : D (X (i, 0)) = 1)
    (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0)
    (j : ℕ) : D (X (i, j)) ∈ supported k (level2 i j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [h0]; exact one_mem _
    · rw [derivation_X_recursion i D hrec j hj]
      refine neg_mem (sum_mem fun l hl => mul_mem (pow_mem (X_mem_lowerSet_of_lt
        (Finset.mem_range.mp hl)) _) ?_)
      exact supported_lowerSet_mono (Finset.mem_range.mp hl).le (ih l (Finset.mem_range.mp hl))
theorem derivation_X_succ_eq (h0 : D (X (i, 0)) = 1)
    (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0)
    (j : ℕ) : ∃ hLowerPos ∈ supported k (level2 i j),
      D (X (i, j + 1)) = -((X (i, j) : MvPolynomial (V n) k) ^ (p - 1) * D (X (i, j))) + hLowerPos := by
  refine ⟨-∑ l ∈ Finset.range j,
    (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j + 1 - l) - 1) * D (X (i, l)), ?_, ?_⟩
  · refine neg_mem (sum_mem fun l hl => mul_mem (pow_mem (X_mem_lowerSet_of_lt
      (Finset.mem_range.mp hl)) _) ?_)
    exact supported_lowerSet_mono (Finset.mem_range.mp hl).le (derivation_X_mem_lowerSet i D h0 hrec l)
  · rw [derivation_X_recursion i D hrec (j + 1) (by omega), Finset.sum_range_succ, Nat.add_sub_cancel_left,
      pow_one]
    ring
theorem D_mem_eliminationSpace (hNonzero : ∀ v : V n, v.1 ≠ i → D (X v) = 0) (h0 : D (X (i, 0)) = 1)
    (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0)
    {j : ℕ} {f : MvPolynomial (V n) k} (hf : f ∈ supported k (level2 i j)) :
    D f ∈ supported k (level2 i j) := by
  refine derivation_mem_supported (fun u hu => ?_) hf
  obtain ⟨a, b⟩ := u
  by_cases ha : a = i
  · rcases (hu : a ≠ i ∨ b < j) with hu | hu
    · exact absurd ha hu
    · rw [ha]; exact supported_lowerSet_mono hu.le (derivation_X_mem_lowerSet i D h0 hrec b)
  · rw [hNonzero _ ha]; exact zero_mem _
theorem eq_zero_of_mul_natCast_not_dvd {x : MvPolynomial (V n) k} {m : ℕ} (hm : ¬ p ∣ m)
    (h : x * (m : MvPolynomial (V n) k) = 0) : x = 0 := by
  rcases mul_eq_zero.mp h with h | h
  · exact h
  · exact absurd ((CharP.cast_eq_zero_iff (MvPolynomial (V n) k) p m).mp h) hm
theorem derivation_triangular_induction (hNonzero : ∀ v : V n, v.1 ≠ i → D (X v) = 0) (h0 : D (X (i, 0)) = 1)
    (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0) :
    ∀ j, ∀ f b : MvPolynomial (V n) k, f ∈ supported k (level2 i j) → b ∈ supported k (level2 i j) →
      IsFreeOfCopy i b → D f = b * D (X (i, j)) → b = 0 ∧ IsFreeOfCopy i f := by
  intro j
  induction j with
  | zero =>
    intro f b hf _ _ hfb
    have h1 : Set.EqOn D (0 : Derivation k _ _) (X '' level2 i 0) := by
      rintro _ ⟨u, hu, rfl⟩
      rcases (hu : u.1 ≠ i ∨ u.2 < 0) with hu | hu
      · simpa using hNonzero u hu
      · exact absurd hu (Nat.not_lt_zero _)
    have hD : D f = 0 := by simpa using Derivation.eqOn_adjoin h1 hf
    rw [h0, mul_one] at hfb
    exact ⟨hfb.symm.trans hD, fun l => pderiv_eq_zero_of_lowerSet hf (Nat.zero_le l)⟩
  | succ j ih =>
    have hWitness : ((i, j) : V n) ∉ level2 i j := fun h => h.elim (fun h => h rfl) (lt_irrefl j)
    have hDescend : ∀ g ∈ supported k (level2 i (j + 1)),
        CoeffsIn (supported k (level2 i j)) (doubleLowerThreshold (i, j) g) := by
      intro g hg
      have := isolateVar_coeffsIn (v := ((i, j) : V n)) hg
      rwa [lowerVars_succ_diff_singleton] at this
    have hpd : ∀ g : MvPolynomial (V n) k, ∀ l, pderiv (i, l) g =
        (coeffDerivation (pderiv (i, l)) (doubleLowerThreshold (i, j) g)).eval (X (i, j)) +
          (Polynomial.derivative (doubleLowerThreshold (i, j) g)).eval (X (i, j)) * pderiv (i, l) (X (i, j)) := by
      intro g l
      conv_lhs => rw [← eval_isolateVar ((i, j) : V n) g]
      exact derivation_eval_chain_rule _ _ _
    have hE : ∀ g ∈ supported k (level2 i (j + 1)), IsFreeOfCopy i g → ∀ r,
        IsFreeOfCopy i ((doubleLowerThreshold (i, j) g).coeff r) ∧
          (doubleLowerThreshold (i, j) g).coeff (r + 1) * ((r + 1 : ℕ) : MvPolynomial (V n) k) = 0 := by
      intro g hg hc
      have hG := hDescend g hg
      have hDerivZero : Polynomial.derivative (doubleLowerThreshold (i, j) g) = 0 := by
        apply eq_zero_of_eval_X_eq_zero hWitness hG.derivative2
        have h1 := hpd g j
        rw [hc j, polyDerivation_eq_zero_of_coeffs _ _ (fun r => pderiv_eq_zero_of_lowerSet (hG r) le_rfl), pderiv_X_self,
          Polynomial.eval_zero, zero_add, mul_one] at h1
        exact h1.symm
      intro r
      refine ⟨fun l => ?_, ?_⟩
      · rcases lt_or_ge l j with hl | hl
        · have h1 := hpd g l
          rw [hc l, pderiv_X_of_ne (by simp; omega), mul_zero, add_zero] at h1
          have h2 := eq_zero_of_eval_X_eq_zero hWitness (fun r => by rw [coeffDerivation_coeff]; exact pderiv_mem_lowerSet l (hG r))
            h1.symm
          simpa [coeffDerivation_coeff] using congrArg (Polynomial.coeff · r) h2
        · exact pderiv_eq_zero_of_lowerSet (hG r) hl
      · simpa [Polynomial.coeff_derivative] using congrArg (Polynomial.coeff · r) hDerivZero
    have hF : ∀ g : MvPolynomial (V n) k, (∀ r, IsFreeOfCopy i ((doubleLowerThreshold (i, j) g).coeff r)) →
        Polynomial.derivative (doubleLowerThreshold (i, j) g) = 0 → IsFreeOfCopy i g := by
      intro g hc hd l
      rw [hpd g l, polyDerivation_eq_zero_of_coeffs _ _ (fun r => hc r l), hd]
      simp
    intro f b hf hb hbc hfb
    have hS := hDescend f hf
    have hB := hDescend b hb
    have hc : D (X (i, j)) ∈ supported k (level2 i j) := derivation_X_mem_lowerSet i D h0 hrec j
    obtain ⟨hLowerPos, hr0, hc1⟩ := derivation_X_succ_eq i D h0 hrec j
    have hDerivCoeffs : CoeffsIn (supported k (level2 i j)) (coeffDerivation D (doubleLowerThreshold (i, j) f)) := fun r => by
      rw [coeffDerivation_coeff]; exact D_mem_eliminationSpace i D hNonzero h0 hrec (hS r)
    have hDerivEq := derivation_eval_chain_rule D (doubleLowerThreshold (i, j) f) (X (i, j))
    rw [eval_isolateVar] at hDerivEq
    have hEb := hE b hb hbc
    have hp2 := (Fact.out : p.Prime).two_le
    have hbZero : b = 0 := by
      have hQ := eq_zero_of_eval_X_eq_zero hWitness (((hDerivCoeffs.add (hS.derivative2.mul (CoeffsIn.C hc))).sub2
        (hB.mul (CoeffsIn.C hr0))).add ((hB.mul (CoeffsIn.X_pow2 (p - 1))).mul (CoeffsIn.C hc))) (by
          simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, eval_isolateVar]
          rw [hfb, hc1] at hDerivEq
          linear_combination -hDerivEq)
      have hSliceZero : doubleLowerThreshold (i, j) b = 0 := by
        refine Polynomial.ext fun r => ?_
        rw [Polynomial.coeff_zero]
        by_cases hr : p ∣ r
        · have hm : ¬ p ∣ r + (p - 1) := fun h => by
            have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right hr).mp h)
            omega
          have hCoeffZero : (doubleLowerThreshold (i, j) b).coeff (r + (p - 1)) = 0 := by
            obtain ⟨m', hm'⟩ : ∃ m', r + (p - 1) = m' + 1 := ⟨r + (p - 2), by omega⟩
            have := (hEb m').2
            rw [← hm'] at this
            exact eq_zero_of_mul_natCast_not_dvd hm this
          have hcast : ((r + (p - 1) + 1 : ℕ) : MvPolynomial (V n) k) = 0 := by
            rw [CharP.cast_eq_zero_iff _ p, add_assoc, Nat.sub_add_cancel (by omega)]
            exact dvd_add hr dvd_rfl
          have h1 := congrArg (Polynomial.coeff · (r + (p - 1))) hQ
          simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_mul_C, coeffDerivation_coeff,
            Polynomial.coeff_derivative, Polynomial.coeff_mul_X_pow, Polynomial.coeff_zero,
            hCoeffZero] at h1
          rw [← Nat.cast_succ, hcast] at h1
          have := ih _ _ (hS _) (neg_mem (hB r))
            (fun l => by rw [map_neg, (hEb r).1 l, neg_zero]) (by linear_combination h1)
          exact neg_eq_zero.mp this.1
        · obtain ⟨m', rfl⟩ : ∃ m', r = m' + 1 :=
            ⟨r - 1, by have : r ≠ 0 := fun h => hr (h ▸ dvd_zero p); omega⟩
          exact eq_zero_of_mul_natCast_not_dvd hr (hEb m').2
      rw [← eval_isolateVar ((i, j) : V n) b, hSliceZero, Polynomial.eval_zero]
    subst hbZero
    rw [zero_mul] at hfb
    rw [hfb] at hDerivEq
    have hQProp := eq_zero_of_eval_X_eq_zero hWitness (hDerivCoeffs.add (hS.derivative2.mul (CoeffsIn.C hc))) (by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      exact hDerivEq.symm)
    have key : ∀ m, IsFreeOfCopy i ((doubleLowerThreshold (i, j) f).coeff (m + 1)) →
        IsFreeOfCopy i ((doubleLowerThreshold (i, j) f).coeff m) ∧
          (doubleLowerThreshold (i, j) f).coeff (m + 1) * ((m + 1 : ℕ) : MvPolynomial (V n) k) = 0 := by
      intro m hm
      have h1 := congrArg (Polynomial.coeff · m) hQProp
      simp only [Polynomial.coeff_add, Polynomial.coeff_mul_C, coeffDerivation_coeff,
        Polynomial.coeff_derivative, Polynomial.coeff_zero] at h1
      rw [← Nat.cast_succ] at h1
      have := ih _ (-((doubleLowerThreshold (i, j) f).coeff (m + 1) * ((m + 1 : ℕ) : MvPolynomial (V n) k)))
        (hS m) (neg_mem (mul_mem (hS _) (natCast_mem _ _)))
        (fun l => by rw [map_neg, Derivation.leibniz, Derivation.map_natCast, hm l]; simp)
        (by linear_combination h1)
      exact ⟨this.2, neg_eq_zero.mp this.1⟩
    have hDegreeInduct : ∀ t m, (doubleLowerThreshold (i, j) f).natDegree < m + t →
        IsFreeOfCopy i ((doubleLowerThreshold (i, j) f).coeff m) := by
      intro t
      induction t with
      | zero =>
        intro m hm
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        exact fun l => map_zero _
      | succ t ih4 => intro m hm; exact (key m (ih4 (m + 1) (by omega))).1
    have hCoeffMem : ∀ m, IsFreeOfCopy i ((doubleLowerThreshold (i, j) f).coeff m) := fun m =>
      hDegreeInduct ((doubleLowerThreshold (i, j) f).natDegree + 1) m (by omega)
    refine ⟨rfl, hF f hCoeffMem ?_⟩
    refine Polynomial.ext fun m => ?_
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, ← Nat.cast_succ]
    exact (key m (hCoeffMem (m + 1))).2
end Main
end WeightedPoly

open WeightedPoly in
theorem pderiv_eq_zero_of_derivation_eq_zero (i : Fin n)
    (D : Derivation k (MvPolynomial (V n) k) (MvPolynomial (V n) k))
    (hNonzero : ∀ v : V n, v.1 ≠ i → D (X v) = 0) (h0 : D (X (i, 0)) = 1)
    (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0)
    {F : MvPolynomial (V n) k} (hF : D F = 0) (j : ℕ) : pderiv (i, j) F = 0 := by
  have hmem : F ∈ supported k (level2 i (F.vars.sup (fun v => v.2) + 1)) := by
    rw [mem_supported]
    intro v hWitness
    show v.1 ≠ i ∨ v.2 < _
    exact Or.inr (Nat.lt_succ_of_le (Finset.le_sup (f := fun v : V n => v.2)
      (Finset.mem_coe.mp hWitness)))
  exact (derivation_triangular_induction i D hNonzero h0 hrec _ F 0 hmem (zero_mem _) (fun l => map_zero _)
    (by rw [hF, zero_mul])).2 j
theorem not_irreducible_of_pderiv_eq_zero {σ : Type*} [PerfectRing k p] {F : MvPolynomial σ k}
    (h : ∀ v, pderiv v F = 0) : ¬ Irreducible F := by
  classical
  have hdvd : ∀ m ∈ F.support, ∀ v, p ∣ m v := by
    intro m hm v
    rcases Nat.eq_zero_or_pos (m v) with h0 | hpos
    · rw [h0]; exact dvd_zero p
    · have h1 := coeff_pderiv (i := v) F (m - Finsupp.single v 1)
      rw [h v, coeff_zero_poly, Finsupp.sub_add_single_one_cancel hpos.ne', Finsupp.tsub_apply,
        Finsupp.single_eq_same, ← Nat.cast_add_one, Nat.sub_add_cancel hpos] at h1
      exact (CharP.cast_eq_zero_iff k p _).mp
        ((mul_eq_zero.mp h1.symm).resolve_left (mem_support_iff.mp hm))
  have hG : (∑ m ∈ F.support, monomial (Finsupp.mapRange (· / p) (Nat.zero_div p) m)
      ((frobeniusEquiv k p).symm (F.coeff m))) ^ p = F := by
    rw [sum_pow_char]
    conv_rhs => rw [F.as_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hs : p • Finsupp.mapRange (· / p) (Nat.zero_div p) m = m :=
      Finsupp.ext fun v => by simp [Nat.mul_div_cancel' (hdvd m hm v)]
    rw [monomial_pow, frobeniusEquiv_symm_pow_p, hs]
  rw [← hG]
  exact not_irreducible_pow (Fact.out : p.Prime).one_lt.ne'
end WittAuxiliary
