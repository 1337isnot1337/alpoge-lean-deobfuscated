import RationalAbc.RecursiveGrid.CoefficientDerivation
import RationalAbc.Elimination.FrobeniusObstruction
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Tactic.LinearCombination

/-!
# From a Witt derivation to all partial derivatives in one slot

Project 11, Q.M56470. Reading of Alpöge–Anonymous–Claude.
Assume D kills the other slots, sends Xᵢ₀ to 1 and satisfies the Witt
recurrence hrec. The set earlierDigits i j includes every other slot
and only digits below j in slot i. For f, b supported there, if all
slot-i partials of b vanish and D f = b D Xᵢⱼ, then b = 0 and all
slot-i partials of f vanish. At the induction step, the partial test
kills Bᵣ for p ∤ r. Comparing at p m + p − 1 lets us apply induction
with −Bₚₘ to kill Bₚₘ. Descending through the coefficients handles f.
-/

open RationalAbcReading.WeightedCount.Support

set_option linter.unusedSectionVars false

noncomputable section
namespace RationalAbcReading.Preliminary.GridShift
open MvPolynomial
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p]

namespace SlotDerivation

theorem derivation_preserves_support {σ : Type*} {δ : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)}
    {s : Set σ} (h : ∀ u ∈ s, δ (X u) ∈ supported k s) {f : MvPolynomial σ k}
    (hf : f ∈ supported k s) : δ f ∈ supported k s := by
  rw [supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨u, hu, rfl⟩ := hx; exact h u hu
  | algebraMap r => rw [Derivation.map_algebraMap]; exact Subalgebra.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ hx' hy) (Subalgebra.mul_mem _ hy' hx)

def earlierDigits (i : Fin n) (j : ℕ) : Set (Digit n) := {v | v.1 ≠ i ∨ v.2 < j}

def SlotPartialsZero (i : Fin n) (f : MvPolynomial (Digit n) k) : Prop := ∀ l, pderiv (i, l) f = 0

theorem earlierDigits_mono {i : Fin n} {j j' : ℕ} (h : j ≤ j') :
    supported k (earlierDigits i j) ≤ supported k (earlierDigits i j') :=
  supported_mono fun v hv => by
    rcases hv with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (by omega)

theorem earlierDigit_mem {i : Fin n} {l j : ℕ} (h : l < j) :
    (X (i, l) : MvPolynomial (Digit n) k) ∈ supported k (earlierDigits i j) :=
  X_mem_supported.mpr (Or.inr h)

theorem partial_outside {i : Fin n} {j l : ℕ} {f : MvPolynomial (Digit n) k} (hf : f ∈ supported k (earlierDigits i j))
    (hl : j ≤ l) : pderiv (i, l) f = 0 := by
  have := derivation_eqOn_supported (D₁ := pderiv (i, l)) (D₂ := 0) (s := earlierDigits i j)
    (fun u hu => by
      have hu' : u ≠ (i, l) := by
        rintro rfl
        simp [earlierDigits] at hu
        omega
      simp [pderiv_X, hu']) hf
  simpa using this

theorem partial_mem {i : Fin n} {j : ℕ} (l : ℕ) {f : MvPolynomial (Digit n) k}
    (hf : f ∈ supported k (earlierDigits i j)) : pderiv (i, l) f ∈ supported k (earlierDigits i j) :=
  derivation_preserves_support (fun u _ => by
    rw [pderiv_X, Pi.single_apply]
    split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _) hf

section Main
variable (i : Fin n) (D : Derivation k (MvPolynomial (Digit n) k) (MvPolynomial (Digit n) k))

theorem derivative_recurrence (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (Digit n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0)
    (j : ℕ) (hj : 1 ≤ j) : D (X (i, j)) =
      -∑ l ∈ Finset.range j, (X (i, l) : MvPolynomial (Digit n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) := by
  have := hrec j hj
  simp only [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul] at this
  rw [eq_neg_iff_add_eq_zero, add_comm]
  exact this

theorem derivative_mem_earlier (h0 : D (X (i, 0)) = 1)
    (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (Digit n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0)
    (j : ℕ) : D (X (i, j)) ∈ supported k (earlierDigits i j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [h0]; exact Subalgebra.one_mem _
    · rw [derivative_recurrence i D hrec j hj]
      refine Subalgebra.neg_mem _ (Subalgebra.sum_mem _ fun l hl => ?_)
      have hl : l < j := Finset.mem_range.mp hl
      exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (earlierDigit_mem hl) _) (earlierDigits_mono hl.le (ih l hl))

theorem next_derivative (h0 : D (X (i, 0)) = 1)
    (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (Digit n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0)
    (j : ℕ) : ∃ remainder ∈ supported k (earlierDigits i j),
      D (X (i, j + 1)) = -((X (i, j) : MvPolynomial (Digit n) k) ^ (p - 1) * D (X (i, j))) + remainder := by
  refine ⟨-∑ l ∈ Finset.range j,
    (X (i, l) : MvPolynomial (Digit n) k) ^ (p ^ (j + 1 - l) - 1) * D (X (i, l)), ?_, ?_⟩
  · refine Subalgebra.neg_mem _ (Subalgebra.sum_mem _ fun l hl => ?_)
    have hl : l < j := Finset.mem_range.mp hl
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (earlierDigit_mem hl) _)
      (earlierDigits_mono hl.le (derivative_mem_earlier i D h0 hrec l))
  · rw [derivative_recurrence i D hrec (j + 1) (by omega), Finset.sum_range_succ, show j + 1 - j = 1 by omega,
      pow_one]
    ring

theorem derivation_preserves_earlier (hother : ∀ v : Digit n, v.1 ≠ i → D (X v) = 0) (h0 : D (X (i, 0)) = 1)
    (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (Digit n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0)
    {j : ℕ} {f : MvPolynomial (Digit n) k} (hf : f ∈ supported k (earlierDigits i j)) :
    D f ∈ supported k (earlierDigits i j) := by
  refine derivation_preserves_support (fun u hu => ?_) hf
  by_cases h1 : u.1 = i
  · obtain ⟨a, b⟩ := u
    simp only at h1
    subst h1
    have hb : b < j := by simpa [earlierDigits] using hu
    exact earlierDigits_mono hb.le (derivative_mem_earlier a D h0 hrec b)
  · rw [hother u h1]; exact Subalgebra.zero_mem _

theorem cancel_natCast {x : MvPolynomial (Digit n) k} {m : ℕ} (hm : ¬ p ∣ m)
    (h : x * (m : MvPolynomial (Digit n) k) = 0) : x = 0 := by
  have hcastNe : (m : MvPolynomial (Digit n) k) ≠ 0 := by
    rw [← map_natCast (C : k →+* MvPolynomial (Digit n) k), Ne, C_eq_zero,
      CharP.cast_eq_zero_iff k p]
    exact hm
  exact (mul_eq_zero.mp h).resolve_right hcastNe

set_option maxHeartbeats 800000 in
theorem coefficient_obstruction (hother : ∀ v : Digit n, v.1 ≠ i → D (X v) = 0) (h0 : D (X (i, 0)) = 1)
    (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (Digit n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0) :
    ∀ j, ∀ f b : MvPolynomial (Digit n) k, f ∈ supported k (earlierDigits i j) → b ∈ supported k (earlierDigits i j) →
      SlotPartialsZero i b → D f = b * D (X (i, j)) → b = 0 ∧ SlotPartialsZero i f := by
  intro j
  induction j with
  | zero =>
    intro f b hf hb _ hD
    have hD0 : D f = 0 := by
      have := derivation_eqOn_supported (D₁ := D) (D₂ := 0) (s := earlierDigits i 0)
        (fun u hu => by
          have hu' : u.1 ≠ i := by simpa [earlierDigits] using hu
          simp [hother u hu']) hf
      simpa using this
    rw [hD0, h0, mul_one] at hD
    exact ⟨hD.symm, fun l => partial_outside hf (Nat.zero_le l)⟩
  | succ j ih =>
    intro f b hf hb hbc hD
    have hv : ((i, j) : Digit n) ∉ earlierDigits i j := by simp [earlierDigits]
    have herase : earlierDigits i (j + 1) \ {((i, j) : Digit n)} = earlierDigits i j := by
      ext ⟨a, c⟩
      by_cases ha : a = i
      · subst ha; simp [earlierDigits]; omega
      · simp [earlierDigits, ha]
    have hP : CoefficientsIn (supported k (earlierDigits i j)) (singleVariable (i, j) f) := by
      have := coefficients_outside_variable (k := k) (v := ((i, j) : Digit n)) hf
      rwa [herase] at this
    have hB : CoefficientsIn (supported k (earlierDigits i j)) (singleVariable (i, j) b) := by
      have := coefficients_outside_variable (k := k) (v := ((i, j) : Digit n)) hb
      rwa [herase] at this
    have hfP : f = (singleVariable (i, j) f).eval (X (i, j)) := (eval_singleVariable _ f).symm
    have hbEval : b = (singleVariable (i, j) b).eval (X (i, j)) := (eval_singleVariable _ b).symm
    set P := singleVariable (k := k) ((i, j) : Digit n) f with hPdef
    set B := singleVariable (k := k) ((i, j) : Digit n) b with hBdef
    set leadingDerivative := D (X (i, j)) with hLeading
    have hcj : leadingDerivative ∈ supported k (earlierDigits i j) := derivative_mem_earlier i D h0 hrec j
    obtain ⟨remainder, hr0, hc⟩ := next_derivative i D h0 hrec j
    rw [← hLeading] at hc
    have hBc : ∀ r l, pderiv (i, l) (B.coeff r) = 0 := by
      intro r l
      by_cases hl : j ≤ l
      · exact partial_outside (hB r) hl
      · have hne' : ((i, j) : Digit n) ≠ (i, l) := by
          intro h; simp at h; omega
        have h1 := derive_eval (pderiv (i, l)) B (X (i, j))
        rw [← hbEval, hbc l, pderiv_X, Pi.single_apply, if_neg hne', mul_zero, add_zero] at h1
        have h2 := zero_of_eval_zero hv (fun r => by rw [coeff_deriveCoefficients]; exact partial_mem l (hB r)) h1.symm
        have h3 := Polynomial.ext_iff.mp h2 r
        rwa [coeff_deriveCoefficients, Polynomial.coeff_zero] at h3
    have hBcoeff : ∀ r, ¬ p ∣ r → B.coeff r = 0 := by
      have h1 := derive_eval (pderiv ((i, j) : Digit n)) B (X (i, j))
      rw [← hbEval, hbc j, pderiv_X_self, mul_one] at h1
      have hdc : deriveCoefficients (pderiv ((i, j) : Digit n)) B = 0 := by
        refine Polynomial.ext fun r => ?_; rw [coeff_deriveCoefficients, Polynomial.coeff_zero]; exact partial_outside (hB r) le_rfl
      rw [hdc, Polynomial.eval_zero, zero_add] at h1
      have h2 := zero_of_eval_zero hv hB.derivative h1.symm
      intro r hr
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 :=
        ⟨r - 1, by
          have : r ≠ 0 := by rintro rfl; exact hr (dvd_zero p)
          omega⟩
      have h3 := Polynomial.ext_iff.mp h2 r'
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at h3
      exact cancel_natCast hr (by push_cast; exact h3)
    have hQ : (deriveCoefficients D P + Polynomial.C leadingDerivative * Polynomial.derivative P -
        B * (Polynomial.C remainder - Polynomial.X ^ (p - 1) * Polynomial.C leadingDerivative)).eval (X (i, j)) = 0 := by
      have h1 := derive_eval D P (X (i, j))
      rw [← hfP, ← hLeading] at h1
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [← hbEval]
      have h2 : D f = b * (-((X (i, j) : MvPolynomial (Digit n) k) ^ (p - 1) * leadingDerivative) + remainder) := by
        rw [hD, hc]
      rw [h1] at h2
      linear_combination h2
    have hDcoeff : CoefficientsIn (supported k (earlierDigits i j)) (deriveCoefficients D P) := fun r => by
      rw [coeff_deriveCoefficients]; exact derivation_preserves_earlier i D hother h0 hrec (hP r)
    have hPolyZero := zero_of_eval_zero hv
      ((hDcoeff.add ((CoefficientsIn.C hcj).mul hP.derivative)).sub
        (hB.mul ((CoefficientsIn.C hr0).sub ((CoefficientsIn.X_pow _).mul (CoefficientsIn.C hcj))))) hQ
    have hE : ∀ r, D (P.coeff r) + leadingDerivative * (P.coeff (r + 1) * ((r : MvPolynomial (Digit n) k) + 1)) -
        (B.coeff r * remainder - (if p - 1 ≤ r then B.coeff (r - (p - 1)) else 0) * leadingDerivative) = 0 := by
      intro r
      have h1 := Polynomial.ext_iff.mp hPolyZero r
      rw [Polynomial.coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_add, coeff_deriveCoefficients,
        Polynomial.coeff_C_mul, Polynomial.coeff_derivative, mul_sub, Polynomial.coeff_sub,
        Polynomial.coeff_mul_C, ← mul_assoc B, Polynomial.coeff_mul_C,
        Polynomial.coeff_mul_X_pow'] at h1
      linear_combination h1
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hB0 : B = 0 := by
      refine Polynomial.ext fun r => ?_
      rw [Polynomial.coeff_zero]
      by_cases hr : p ∣ r
      · obtain ⟨m, rfl⟩ := hr
        have e := hE (p * m + (p - 1))
        have hnd : ¬ p ∣ p * m + (p - 1) := by
          intro h
          have h' := (Nat.dvd_add_right (dvd_mul_right p m)).mp h
          have := Nat.le_of_dvd (by omega) h'
          omega
        have hcast : ((p * m + (p - 1) : ℕ) : MvPolynomial (Digit n) k) + 1 = 0 := by
          have := (CharP.cast_eq_zero_iff (MvPolynomial (Digit n) k) p (p * m + (p - 1) + 1)).mpr
            ⟨m + 1, by rw [Nat.mul_succ]; omega⟩
          rwa [Nat.cast_succ] at this
        rw [hBcoeff _ hnd, if_pos (by omega), show p * m + (p - 1) - (p - 1) = p * m by omega,
          hcast] at e
        have hBlock : D (P.coeff (p * m + (p - 1))) = (-B.coeff (p * m)) * leadingDerivative := by
          linear_combination e
        have := ih _ _ (hP _) (Subalgebra.neg_mem _ (hB _))
          (fun l => by rw [map_neg, hBc, neg_zero]) hBlock
        exact neg_eq_zero.mp this.1
      · exact hBcoeff r hr
    have hbZero : b = 0 := by rw [hbEval, hB0, Polynomial.eval_zero]
    have hrecCoeff : ∀ r, D (P.coeff r) = (-(P.coeff (r + 1) * ((r : MvPolynomial (Digit n) k) + 1))) * leadingDerivative := by
      intro r
      have e := hE r
      rw [hB0] at e
      simp only [Polynomial.coeff_zero, ite_self] at e
      linear_combination e
    have hconst : ∀ d r, P.natDegree ≤ r + d →
        SlotPartialsZero i (P.coeff r) ∧ P.coeff (r + 1) * ((r : MvPolynomial (Digit n) k) + 1) = 0 := by
      intro d
      induction d with
      | zero =>
        intro r hr
        have hz : P.coeff (r + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        refine ⟨(ih _ 0 (hP r) (Subalgebra.zero_mem _) (fun l => map_zero _)
          (by rw [hrecCoeff r, hz]; ring)).2, by rw [hz, zero_mul]⟩
      | succ d ihDegree =>
        intro r hr
        have h1 := (ihDegree (r + 1) (by omega)).1
        have := ih _ _ (hP r) (Subalgebra.neg_mem _ (Subalgebra.mul_mem _ (hP _)
          (Subalgebra.add_mem _ (Subalgebra.natCast_mem _ r) (Subalgebra.one_mem _))))
          (fun l => by simp [h1 l]) (hrecCoeff r)
        exact ⟨this.2, neg_eq_zero.mp this.1⟩
    refine ⟨hbZero, fun l => ?_⟩
    have h1 := derive_eval (pderiv (i, l)) P (X (i, j))
    rw [← hfP] at h1
    rw [h1]
    have hdc : deriveCoefficients (pderiv (i, l)) P = 0 := by
      refine Polynomial.ext fun r => ?_; rw [coeff_deriveCoefficients, Polynomial.coeff_zero]
      exact (hconst P.natDegree r (by omega)).1 l
    have hderivZero : Polynomial.derivative P = 0 := by
      refine Polynomial.ext fun r => ?_; rw [Polynomial.coeff_derivative, Polynomial.coeff_zero]
      exact (hconst P.natDegree r (by omega)).2
    rw [hdc, hderivZero]
    simp

end Main
end SlotDerivation

open SlotDerivation in
theorem slot_partials_zero (i : Fin n)
    (D : Derivation k (MvPolynomial (Digit n) k) (MvPolynomial (Digit n) k))
    (hother : ∀ v : Digit n, v.1 ≠ i → D (X v) = 0) (h0 : D (X (i, 0)) = 1)
    (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (Digit n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0)
    {F : MvPolynomial (Digit n) k} (hF : D F = 0) (j : ℕ) : pderiv (i, j) F = 0 := by
  have hF' : F ∈ supported k (earlierDigits i (F.vars.sup fun v => v.2 + 1)) := by
    rw [mem_supported]
    intro v hv
    exact Or.inr (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (Finset.le_sup (f := fun v : Digit n => v.2 + 1) (Finset.mem_coe.mp hv)))
  have := coefficient_obstruction i D hother h0 hrec _ F 0 hF' (Subalgebra.zero_mem _) (fun l => map_zero _)
    (by rw [hF, zero_mul])
  exact this.2 j

theorem not_irreducible_of_zero_partials {σ : Type*} [PerfectRing k p] {F : MvPolynomial σ k}
    (h : ∀ v, pderiv v F = 0) : ¬ Irreducible F := by
  classical
  have hdvd : ∀ m ∈ F.support, ∀ v, p ∣ m v := by
    intro m hm v
    rcases Nat.eq_zero_or_pos (m v) with h0 | hpos
    · rw [h0]; exact dvd_zero p
    have h1 := coeff_pderiv (i := v) F (m - Finsupp.single v 1)
    rw [h v, zero_coefficient] at h1
    have hm' : m - Finsupp.single v 1 + Finsupp.single v 1 = m := by
      ext u
      by_cases hu : u = v
      · subst hu; simp; omega
      · simp [Ne.symm hu]
    rw [hm'] at h1
    have hc : AddMonoidAlgebra.coeff F m ≠ 0 := mem_support_iff.mp hm
    have h2 : (((m - Finsupp.single v 1 : σ →₀ ℕ) v : ℕ) : k) + 1 = 0 := by
      rcases mul_eq_zero.mp h1.symm with h2 | h2
      · exact absurd h2 hc
      · exact h2
    have e : ((m - Finsupp.single v 1 : σ →₀ ℕ) v) + 1 = m v := by simp; omega
    have h3 : ((m v : ℕ) : k) = 0 := by rw [← e]; push_cast; exact h2
    exact (CharP.cast_eq_zero_iff k p _).mp h3
  set G : MvPolynomial σ k := ∑ m ∈ F.support,
    monomial (Finsupp.mapRange (fun x => x / p) (Nat.zero_div p) m)
      ((frobeniusEquiv k p).symm (AddMonoidAlgebra.coeff F m)) with hGdef
  have hG : G ^ p = F := by
    rw [hGdef, sum_pow_char]
    conv_rhs => rw [← support_sum_monomial_coeff F]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmm : p • Finsupp.mapRange (fun x => x / p) (Nat.zero_div p) m = m := by
      ext v; simp [Nat.mul_div_cancel' (hdvd m hm v)]
    have hfr := frobenius_apply_frobeniusEquiv_symm k p (AddMonoidAlgebra.coeff F m)
    rw [frobenius_def] at hfr
    rw [monomial_pow, hmm, hfr]
  intro hirr
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [← hG] at hirr
  rcases hirr.isUnit_or_isUnit (a := G ^ (p - 1)) (b := G)
    (by rw [← pow_succ]; congr 1; omega) with hu | hu
  · exact hirr.not_isUnit (by
      have : IsUnit G := (isUnit_pow_iff (by omega)).mp hu
      exact this.pow p)
  · exact hirr.not_isUnit (hu.pow p)

end RationalAbcReading.Preliminary.GridShift
