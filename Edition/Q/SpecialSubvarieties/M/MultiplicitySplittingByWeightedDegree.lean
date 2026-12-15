/- Reading edition
Q.M28478 (project-zilber-pink) · Splitting off high-multiplicity irreducible factors

Over `[Field k]` with an arbitrary weight `w : σ → ℕ` (no positivity needed). As in Q.M32042 and
Q.M18194, `WeightedDegeneration w N P` (`w821299`) means `weightedTotalDegree w P ≤ N`.

In `WittAuxiliary.Factorization3` (`w071471`):
· `weightedTotalDegree_one` (`w899930`, source lines 16–18): `weightedTotalDegree w 1 = 0`.
· `weightedTotalDegree_pow` (`w863627`, 19–23): for `F ≠ 0` and `a : ℕ` (including `a = 0`),
  `weightedTotalDegree w (F ^ a) = a * weightedTotalDegree w F` via `weightedTotalDegree_mul`.
· `gen` (24–53): for `0 < s` and `P ≠ 0`, produces `H, U, P₁ : MvPolynomial σ k` and `r : ℕ`
  such that `H ≠ 0`, `P = U * P₁`, `U ∣ H ^ r`,
  `s * weightedTotalDegree w H ≤ 2 * weightedTotalDegree w U`, and every irreducible `F` and
  `a : ℕ` with `F ^ a ∣ P₁` satisfies the strict inequality `2 * a < s`. Proved by well-founded
  induction on `DvdNotUnit`: if some irreducible `F` divides `P` to a power `a` with `s ≤ 2 * a`
  (forcing `0 < a` since `0 < s`), strip `F ^ a` into `U` and a single copy of `F` into `H`, then
  recurse on the cofactor `Q` (33–49); otherwise return `H = 1`, `U = 1`, `P₁ = P`, `r = 0`
  (50–53).

Main theorem `WittAuxiliary.split` (source lines 56–65): assumes `P ≠ 0`,
`WeightedDegeneration w N P`, `0 < s` and `N ≤ M * s` (M and N may be 0; M = 0 forces N = 0). It
applies `Factorization3.gen`, bounds `weightedTotalDegree w U ≤ N ≤ M * s` via
`WeightedDegeneration.of_dvd3` on `U ∣ P`, and cancels `0 < s` from
`s * weightedTotalDegree w H ≤ s * (2 * M)` to obtain `WeightedDegeneration w (2 * M) H`.
-/

module
public import Q.SpecialSubvarieties.W.WeightedDegreeOrderAndWeightFiltrations

@[expose] public section

noncomputable section
namespace WittAuxiliary
open MvPolynomial
open scoped Polynomial ENNReal

variable {σ α k : Type*} [Field k] {w rk : σ → ℕ}
  {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}

namespace Factorization3

theorem weightedTotalDegree_one (w : σ → ℕ) : weightedTotalDegree w (1 : MvPolynomial σ k) = 0 := by
  have h : WeightedDegeneration w 0 (1 : MvPolynomial σ k) := by simpa using WeightedDegeneration.C (w := w) 0 (1 : k)
  exact Nat.le_zero.mp ((weighted_degree_iff_total 0 _).1 h)
theorem weightedTotalDegree_pow (w : σ → ℕ) {F : MvPolynomial σ k} (hF : F ≠ 0) (a : ℕ) :
    weightedTotalDegree w (F ^ a) = a * weightedTotalDegree w F := by
  induction a with
  | zero => rw [pow_zero, zero_mul]; exact weightedTotalDegree_one w
  | succ n ih => rw [pow_succ, weightedTotalDegree_mul (pow_ne_zero n hF) hF, ih]; ring
theorem gen (w : σ → ℕ) {s : ℕ} (hs : 0 < s) (P : MvPolynomial σ k) (hP : P ≠ 0) :
    ∃ H U P₁ : MvPolynomial σ k, ∃ r : ℕ, H ≠ 0 ∧ P = U * P₁ ∧ U ∣ H ^ r ∧
      s * weightedTotalDegree w H ≤ 2 * weightedTotalDegree w U ∧
      ∀ (F : MvPolynomial σ k) (a : ℕ), Irreducible F → F ^ a ∣ P₁ → 2 * a < s := by
  classical
  revert hP
  induction P using (wellFounded_dvdNotUnit (α := MvPolynomial σ k)).induction with
  | h P ih =>
  intro hP
  by_cases hPowerFactor2 : ∃ (F : MvPolynomial σ k) (a : ℕ), Irreducible F ∧ F ^ a ∣ P ∧ s ≤ 2 * a
  ·
    obtain ⟨F, a, hF, ⟨Q, rfl⟩, hsa⟩ := hPowerFactor2
    have ha : 0 < a := by omega
    have hF0 : F ≠ 0 := hF.ne_zero
    have hQ : Q ≠ 0 := right_ne_zero_of_mul hP
    have hlt : DvdNotUnit Q (F ^ a * Q) :=
      ⟨hQ, F ^ a, fun hu => hF.not_isUnit (isUnit_of_dvd_unit (dvd_pow_self F ha.ne') hu),
        mul_comm _ _⟩
    obtain ⟨H, U, P₁, r, hH, hQe, hU, hScaledDegLe, hP₁⟩ := ih Q hlt hQ
    have hUNeZero : U ≠ 0 := left_ne_zero_of_mul (hQe ▸ hQ)
    refine ⟨F * H, F ^ a * U, P₁, a + r, mul_ne_zero hF0 hH, by rw [hQe]; ring, ?_, ?_, hP₁⟩
    · rw [mul_pow]
      exact mul_dvd_mul (pow_dvd_pow F (Nat.le_add_right a r))
        (hU.trans (pow_dvd_pow H (Nat.le_add_left r a)))
    · rw [weightedTotalDegree_mul hF0 hH, weightedTotalDegree_mul (pow_ne_zero a hF0) hUNeZero, weightedTotalDegree_pow w hF0]
      nlinarith [Nat.mul_le_mul_right (weightedTotalDegree w F) hsa]
  ·
    push_neg at hPowerFactor2
    refine ⟨1, 1, P, 0, one_ne_zero, (one_mul P).symm, one_dvd _, ?_, hPowerFactor2⟩
    simp [weightedTotalDegree_one]
end Factorization3

theorem split (w : σ → ℕ) {P : MvPolynomial σ k} {N s M : ℕ} (hP : P ≠ 0) (hN : WeightedDegeneration w N P)
    (hs : 0 < s) (hM : N ≤ M * s) : ∃ H U P₁ : MvPolynomial σ k, ∃ r : ℕ, H ≠ 0 ∧
      WeightedDegeneration w (2 * M) H ∧ P = U * P₁ ∧ U ∣ H ^ r ∧
      ∀ (F : MvPolynomial σ k) (a : ℕ), Irreducible F → F ^ a ∣ P₁ → 2 * a < s := by
  obtain ⟨H, U, P₁, r, hH, hPe, hU, hScaledDegLe, hP₁⟩ := Factorization3.gen w hs P hP
  refine ⟨H, U, P₁, r, hH, ?_, hPe, hU, hP₁⟩
  have hUle : weightedTotalDegree w U ≤ N := (weighted_degree_iff_total N U).1 (hN.of_dvd3 hP ⟨P₁, hPe⟩)
  rw [weighted_degree_iff_total]
  have h2 : s * weightedTotalDegree w H ≤ s * (2 * M) := by nlinarith
  exact Nat.le_of_mul_le_mul_left h2 hs
end WittAuxiliary
