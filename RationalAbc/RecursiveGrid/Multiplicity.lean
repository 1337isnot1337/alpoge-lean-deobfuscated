import RationalAbc.RecursiveGrid.Grading
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Linarith

/-!
# Extracting factors of large multiplicity

Project 11, Q.M28478. Reading of Alpöge–Anonymous–Claude.
Whenever F^a divides the current polynomial and 2a ≥ s, put F^a in U
and one copy of F in H. The bound s deg H ≤ 2 deg U gives deg H ≤ 2M.
The remaining factors have multiplicity strictly less than s/2.
-/

open RationalAbcReading.WeightedCount.Support

noncomputable section
namespace RationalAbcReading.Preliminary.GridShift
open MvPolynomial
open scoped Polynomial ENNReal

variable {σ α k : Type*} [Field k] {w rk : σ → ℕ}
  {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}

namespace Multiplicity

theorem weightedDegree_one (w : σ → ℕ) : weightedTotalDegree w (1 : MvPolynomial σ k) = 0 :=
  Nat.le_zero.1 ((upperWeight_iff_totalDegree 0 _).1 (by simpa using (UpperWeight.C (w := w) 0 (1 : k))))

theorem weightedDegree_pow (w : σ → ℕ) {F : MvPolynomial σ k} (hF : F ≠ 0) (a : ℕ) :
    weightedTotalDegree w (F ^ a) = a * weightedTotalDegree w F := by
  induction a with
  | zero =>
    rw [pow_zero, zero_mul, weightedDegree_one]
  | succ n ih => rw [pow_succ, weightedDegree_mul (pow_ne_zero _ hF) hF, ih]; ring

theorem extract_large_powers (w : σ → ℕ) {s : ℕ} (hs : 0 < s) (P : MvPolynomial σ k) (hP : P ≠ 0) :
    ∃ H U P₁ : MvPolynomial σ k, ∃ r : ℕ, H ≠ 0 ∧ P = U * P₁ ∧ U ∣ H ^ r ∧
      s * weightedTotalDegree w H ≤ 2 * weightedTotalDegree w U ∧
      ∀ (F : MvPolynomial σ k) (a : ℕ), Irreducible F → F ^ a ∣ P₁ → 2 * a < s := by
  induction P using (wellFounded_dvdNotUnit (α := MvPolynomial σ k)).induction with
  | _ P ih =>
  by_cases hsmall : ∀ (F : MvPolynomial σ k) (a : ℕ), Irreducible F → F ^ a ∣ P → 2 * a < s
  · exact ⟨1, 1, P, 0, one_ne_zero, (one_mul P).symm, dvd_refl _, by simp only [weightedDegree_one]; omega, hsmall⟩
  push Not at hsmall
  obtain ⟨F, a, hF, ⟨Q, hQ⟩, ha⟩ := hsmall
  have hapos : a ≠ 0 := by omega
  have hpow : F ^ a ≠ 0 := pow_ne_zero _ hF.ne_zero
  have hQne : Q ≠ 0 := by
    rintro rfl; rw [mul_zero] at hQ; exact hP hQ
  have hlt : DvdNotUnit Q P :=
    ⟨hQne, F ^ a, fun hu => hF.not_isUnit ((isUnit_pow_iff hapos).1 hu), by rw [hQ, mul_comm]⟩
  obtain ⟨H', U', P₁, r', hHne, hQe, hU', hdegree, hremaining⟩ := ih Q hlt hQne
  have hUne : U' ≠ 0 := left_ne_zero_of_mul (hQe ▸ hQne)
  refine ⟨F * H', F ^ a * U', P₁, a + r', mul_ne_zero hF.ne_zero hHne, by rw [hQ, hQe, mul_assoc],
    ?_, ?_, hremaining⟩
  · rw [mul_pow]
    exact mul_dvd_mul (pow_dvd_pow _ (by omega)) (hU'.trans (pow_dvd_pow _ (by omega)))
  · rw [weightedDegree_mul hF.ne_zero hHne, weightedDegree_mul hpow hUne, weightedDegree_pow w hF.ne_zero]
    have h1 := Nat.mul_le_mul_right (weightedTotalDegree w F) ha
    nlinarith

end Multiplicity

theorem split_large_powers (w : σ → ℕ) {P : MvPolynomial σ k} {N s M : ℕ} (hP : P ≠ 0) (hN : UpperWeight w N P) (hs : 0 < s)
    (hM : N ≤ M * s) : ∃ H U P₁ : MvPolynomial σ k, ∃ r : ℕ, H ≠ 0 ∧ UpperWeight w (2 * M) H ∧ P = U * P₁ ∧
      U ∣ H ^ r ∧ ∀ (F : MvPolynomial σ k) (a : ℕ), Irreducible F → F ^ a ∣ P₁ → 2 * a < s := by
  obtain ⟨H, U, P₁, r, hH, hPe, hU, hdegree, hremaining⟩ := Multiplicity.extract_large_powers w hs P hP
  refine ⟨H, U, P₁, r, hH, ?_, hPe, hU, hremaining⟩
  have hUne : U ≠ 0 := left_ne_zero_of_mul (hPe ▸ hP)
  have hP1 : P₁ ≠ 0 := right_ne_zero_of_mul (hPe ▸ hP)
  rw [upperWeight_iff_totalDegree] at hN ⊢
  rw [hPe, weightedDegree_mul hUne hP1] at hN
  have h2 : s * weightedTotalDegree w H ≤ s * (2 * M) := by nlinarith
  exact Nat.le_of_mul_le_mul_left h2 hs

end RationalAbcReading.Preliminary.GridShift
