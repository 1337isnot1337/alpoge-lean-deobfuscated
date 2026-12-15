import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Two decompositions of a binary form

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M42316.

Fix a nonzero homogeneous form h of degree δ. The second stage tests the
same polynomial (Y(X + Y))^G' against two ideals. First write it as
h q₁ + Y^G q₂. The involution (X,Y) ↦ (−X,X + Y) exchanges Y and X + Y
while fixing their product, so the same argument gives the other test.

Both identities control the degrees of the cofactors. This is needed
when lifting them back to Witt coordinates.
-/

open MvPolynomial

noncomputable section

namespace RationalAbcReading.Membership

variable {K : Type} [Field K]

-- Project 11 · P.M42316 · lines 12–44
-- Split off the only monomial without a factor Y. At degree zero the remainder vanishes.
theorem split_off_Y {n : ℕ} {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous n) :
    ∃ (c : K) (r : MvPolynomial (Fin 2) K), r.IsHomogeneous (n - 1) ∧ (n = 0 → r = 0) ∧
      F = C c * X 0 ^ n + X 1 * r := by
  have key : ∀ s : Finset (Fin 2 →₀ ℕ), (∀ d ∈ s, d.degree = n) →
      ∃ (c : K) (r : MvPolynomial (Fin 2) K), r.IsHomogeneous (n - 1) ∧ (n = 0 → r = 0) ∧
        ∑ d ∈ s, monomial d (F.coeff d) = C c * X 0 ^ n + X 1 * r := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨0, 0, isHomogeneous_zero _ _ _, fun _ => rfl, by simp⟩
    | insert d s hd ih =>
      intro hs
      obtain ⟨c, r, hr, hr0, e⟩ := ih fun d' hd' => hs d' (Finset.mem_insert_of_mem hd')
      have hdn : d 0 + d 1 = n := by
        have := hs d (Finset.mem_insert_self _ _)
        rwa [Finsupp.degree_eq_sum, Fin.sum_univ_two] at this
      have hm : ∀ a : K, monomial d a = C a * X 0 ^ d 0 * X 1 ^ d 1 := fun a => by
        rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, mul_assoc]
      rw [Finset.sum_insert hd, e, hm]
      rcases Nat.eq_zero_or_eq_succ_pred (d 1) with h1 | h1
      · refine ⟨F.coeff d + c, r, hr, hr0, ?_⟩
        rw [h1, add_zero] at hdn
        rw [h1, hdn, map_add]; ring
      · obtain ⟨k, hk⟩ : ∃ k, d 1 = k + 1 := ⟨_, h1⟩
        refine ⟨c, C (F.coeff d) * X 0 ^ d 0 * X 1 ^ k + r, IsHomogeneous.add ?_ hr, fun h => by omega, ?_⟩
        · have := ((isHomogeneous_C (Fin 2) (F.coeff d)).mul (isHomogeneous_X_pow (0 : Fin 2) (d 0))).mul
            (isHomogeneous_X_pow (1 : Fin 2) k)
          convert this using 1
          omega
        · rw [hk]; ring
  obtain ⟨c, r, hr, hr0, e⟩ := key F.support fun d hd => by
    rw [Finsupp.degree_eq_weight_one]
    exact hF (mem_support_iff.1 hd)
  exact ⟨c, r, hr, hr0, by rw [← e]; exact F.as_sum⟩

-- Project 11 · P.M42316 · lines 46–68
-- If h has a nonzero pure X term, remove one more power of Y at each step.
-- The leading coefficient determines the correction to the quotient.
theorem divide_mod_Y_pow {d N : ℕ} {a : K} (ha : a ≠ 0) {s F : MvPolynomial (Fin 2) K} (hs : s.IsHomogeneous (d - 1))
    (hs0 : d = 0 → s = 0) (hF : F.IsHomogeneous N) (k : ℕ) (hk : d + k ≤ N) :
    ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous (N - d) ∧ q₂.IsHomogeneous (N - k) ∧
      F = (C a * X 0 ^ d + X 1 * s) * q₁ + X 1 ^ k * q₂ := by
  induction k with
  | zero => exact ⟨0, F, isHomogeneous_zero _ _ _, hF, by simp⟩
  | succ k ih =>
    obtain ⟨q₁, q₂, h₁, h₂, e⟩ := ih (by omega)
    obtain ⟨c, r, hr, -, e₂⟩ := split_off_Y h₂
    obtain ⟨t, ht⟩ : ∃ t, N - k = t + d := ⟨N - k - d, by omega⟩
    have hX : (C (c / a) * X 0 ^ t : MvPolynomial (Fin 2) K).IsHomogeneous t := by
      simpa using (isHomogeneous_C (Fin 2) (c / a)).mul (isHomogeneous_X_pow (0 : Fin 2) t)
    refine ⟨q₁ + X 1 ^ k * (C (c / a) * X 0 ^ t), r - C (c / a) * X 0 ^ t * s, h₁.add ?_,
      IsHomogeneous.sub hr ?_, ?_⟩
    · convert (isHomogeneous_X_pow (1 : Fin 2) k).mul hX using 1
      omega
    · rcases Nat.eq_zero_or_pos d with hd | hd
      · rw [hs0 hd, mul_zero]; exact isHomogeneous_zero _ _ _
      · convert hX.mul hs using 1
        omega
    · have hc : (C c : MvPolynomial (Fin 2) K) = C a * C (c / a) := by
        rw [← map_mul, mul_div_cancel₀ _ ha]
      rw [e, e₂, hc, ht]; ring

-- Project 11 · P.M42316 · lines 70–97
-- The extra factor Y^δ allows h itself to be divisible by Y. Cancel one
-- copy and recurse on the smaller form, or apply division directly.
theorem decompose_Y_multiple {δ M : ℕ} {h F : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (hF : F.IsHomogeneous M) {G : ℕ} (hG : G ≤ M) :
    ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous M ∧ q₂.IsHomogeneous (M + δ - G) ∧
      X 1 ^ δ * F = h * q₁ + X 1 ^ G * q₂ := by
  induction δ generalizing h G with
  | zero =>
    obtain ⟨c, r, hr, hr0, e⟩ := split_off_Y hh
    have hc : c ≠ 0 := by
      rintro rfl
      exact h0 (by rw [e, hr0 rfl]; simp)
    obtain ⟨q₁, q₂, h₁, h₂, e'⟩ := divide_mod_Y_pow hc hr hr0 hF G (by omega)
    exact ⟨q₁, q₂, h₁, h₂, by rw [pow_zero, one_mul, e, ← e']⟩
  | succ δ ih =>
    have hProduct := (isHomogeneous_X_pow (1 : Fin 2) (δ + 1)).mul hF
    obtain ⟨c, r, hr, hr0, e⟩ := split_off_Y hh
    by_cases hc : c = 0
    · have hFactor : h = X 1 * r := by rw [e, hc]; simp
      have hr' : r ≠ 0 := by
        rintro rfl
        exact h0 (by rw [hFactor, mul_zero])
      rcases G with _ | G
      · exact ⟨0, X 1 ^ (δ + 1) * F, isHomogeneous_zero _ _ _, by simpa [add_comm] using hProduct, by simp⟩
      · obtain ⟨q₁, q₂, h₁, h₂, e'⟩ := ih hr' hr (G := G) (by omega)
        refine ⟨q₁, q₂, h₁, by convert h₂ using 1; omega, ?_⟩
        rw [hFactor]
        linear_combination X 1 * e'
    · obtain ⟨q₁, q₂, h₁, h₂, e'⟩ := divide_mod_Y_pow hc hr hr0 hProduct G (by omega)
      exact ⟨q₁, q₂, by convert h₁ using 1; omega, by convert h₂ using 1; omega, by rw [e', ← e]⟩

-- Project 11 · P.M42316 · lines 99–108
-- Set F = Y^(G′ − δ) (X + Y)^G′. The bound δ + G ≤ 2G′ gives G ≤ deg F.
theorem decompose_with_Y {h : MvPolynomial (Fin 2) K} {δ G G' : ℕ} (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (h1 : δ ≤ G') (h2 : δ + G ≤ 2 * G') :
    ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous (2 * G' - δ) ∧ q₂.IsHomogeneous (2 * G' - G) ∧
      (X 1 * (X 0 + X 1)) ^ G' = h * q₁ + X 1 ^ G * q₂ := by
  have hl : (X 0 + X 1 : MvPolynomial (Fin 2) K).IsHomogeneous 1 :=
    (isHomogeneous_X K 0).add (isHomogeneous_X K 1)
  have hF := (isHomogeneous_X_pow (R := K) (1 : Fin 2) (G' - δ)).mul (hl.pow G')
  obtain ⟨q₁, q₂, h₁, h₂, e⟩ := decompose_Y_multiple h0 hh hF (G := G) (by omega)
  refine ⟨q₁, q₂, by convert h₁ using 1; omega, by convert h₂ using 1; omega, ?_⟩
  rw [← e, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' h1, mul_pow]

-- Project 11 · P.M42316 · lines 110–124
-- This linear involution exchanges the two factors and preserves homogeneity.
variable (K) in
def swap_factors : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K := aeval ![-X 0, X 0 + X 1]

theorem swap_factors_twice (f : MvPolynomial (Fin 2) K) : swap_factors K (swap_factors K f) = f := by
  have : (swap_factors K).comp (swap_factors K) = AlgHom.id K _ := algHom_ext fun i => by
    fin_cases i <;> simp [swap_factors]
  exact DFunLike.congr_fun this f

theorem swap_factors_homogeneous {f : MvPolynomial (Fin 2) K} {n : ℕ} (hf : f.IsHomogeneous n) :
    (swap_factors K f).IsHomogeneous n := by
  have := hf.aeval (![-X 0, X 0 + X 1] : Fin 2 → MvPolynomial (Fin 2) K) (n := 1) fun i => by
    fin_cases i
    · exact (isHomogeneous_X K 0).neg
    · exact (isHomogeneous_X K 0).add (isHomogeneous_X K 1)
  simpa [swap_factors] using this

-- Project 11 · P.M42316 · lines 126–137
-- Apply the first identity to the transformed certificate, then transform back.
theorem decompose_with_X_add_Y {h : MvPolynomial (Fin 2) K} {δ G G' : ℕ} (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (h1 : δ ≤ G') (h2 : δ + G ≤ 2 * G') :
    ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous (2 * G' - δ) ∧ q₂.IsHomogeneous (2 * G' - G) ∧
      (X 1 * (X 0 + X 1)) ^ G' = h * q₁ + (X 0 + X 1) ^ G * q₂ := by
  have hSwap : swap_factors K h ≠ 0 := fun e => h0 (by rw [← swap_factors_twice h, e, map_zero])
  obtain ⟨q₁, q₂, h₁, h₂, e⟩ := decompose_with_Y hSwap (swap_factors_homogeneous hh) h1 h2
  refine ⟨swap_factors K q₁, swap_factors K q₂, swap_factors_homogeneous h₁, swap_factors_homogeneous h₂, ?_⟩
  have hb : swap_factors K (X 1) = X 0 + X 1 := by simp [swap_factors]
  have hc : swap_factors K (X 0 + X 1) = X 1 := by simp [swap_factors]
  have := congrArg (swap_factors K) e
  rw [map_pow, map_mul, hc, hb, map_add, map_mul, map_mul, map_pow, hb, swap_factors_twice] at this
  rw [← this, mul_comm]

end RationalAbcReading.Membership
