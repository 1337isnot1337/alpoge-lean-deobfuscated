/- Reading edition
Uses reflected Bézout identities for coprime polynomials to bound the height of an input
in terms of the projective height of its evaluations.
-/

module
public import P.Consequences.R.RationalDistanceHeightReductions
public import P.Consequences.D.DegreeBoundedPolynomialBezout
public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.NumberTheory.Height.MvPolynomial

@[expose] public section

noncomputable section

namespace ArithmeticResults.HomogeneousMap

open NumberField Module Polynomial StatementData ArithmeticCore.V.Vojta

variable {K : Type} [Field K]

private theorem reflect_bezout_eq_X_pow {A B u v : K[X]} {m n : ℕ} (hA : A.natDegree ≤ n)
    (hB : B.natDegree ≤ n) (hu : u.natDegree ≤ m) (hWitness : v.natDegree ≤ m)
    (h : u * A + v * B = 1) :
    u.reflect m * A.reflect n + v.reflect m * B.reflect n = X ^ (m + n) := by
  rw [← reflect_mul _ _ hu hA, ← reflect_mul _ _ hWitness hB, ← reflect_add, h, reflect_one]

private theorem coprime_of_bezout_X_pow {a b c d : K[X]} {m : ℕ}
    (h : c * a + d * b = X ^ m) (h0 : a.coeff 0 ≠ 0 ∨ b.coeff 0 ≠ 0) : IsCoprime a b := by
  rcases h0 with ha | hb
  · obtain ⟨s, t, hst⟩ := irreducible_X.coprime_pow_of_not_dvd (a := a) m (by rwa [X_dvd_iff])
    exact ⟨s + t * c, t * d, by linear_combination hst + t * h⟩
  · obtain ⟨s, t, hst⟩ := irreducible_X.coprime_pow_of_not_dvd (a := b) m (by rwa [X_dvd_iff])
    exact ⟨t * c, s + t * d, by linear_combination hst + t * h⟩

private theorem exists_bounded_dual_bezout {A B : K[X]} {n : ℕ} (hAB : IsCoprime A B) (hn : 1 ≤ n)
    (hmax : max A.natDegree B.natDegree = n) :
    (∃ r s : K[X], r.natDegree ≤ n - 1 ∧ s.natDegree ≤ n - 1 ∧
      r * A + s * B = X ^ (n - 1 + n)) ∧
      ∃ u v : K[X], u.natDegree ≤ n - 1 ∧ v.natDegree ≤ n - 1 ∧ u * A + v * B = 1 := by
  have hBezoutAux := ArithmeticResults.AuxiliaryLemmas.exists_bezout_natDegree_le_pred
  have hA : A.natDegree ≤ n := hmax ▸ le_max_left _ _
  have hB : B.natDegree ≤ n := hmax ▸ le_max_right _ _
  obtain ⟨u, v, huv, hu, hWitness⟩ := hBezoutAux K A B n hAB hn hmax
  have hlead : A.coeff n ≠ 0 ∨ B.coeff n ≠ 0 := by
    rcases le_total A.natDegree B.natDegree with h | h
    · right
      rw [← show B.natDegree = n by omega, Ne, ← leadingCoeff, leadingCoeff_eq_zero]
      rintro rfl
      simp only [natDegree_zero] at *
      omega
    · left
      rw [← show A.natDegree = n by omega, Ne, ← leadingCoeff, leadingCoeff_eq_zero]
      rintro rfl
      simp only [natDegree_zero] at *
      omega
  have hZeroTerm : A.coeff 0 ≠ 0 ∨ B.coeff 0 ≠ 0 := by
    by_contra! h
    exact not_isUnit_X (hAB.isUnit_of_dvd' (X_dvd_iff.2 h.1) (X_dvd_iff.2 h.2))
  have hcop : IsCoprime (A.reflect n) (B.reflect n) :=
    coprime_of_bezout_X_pow (reflect_bezout_eq_X_pow hA hB hu hWitness huv)
      (by simpa [coeff_reflect] using hlead)
  have hMaximal : max (A.reflect n).natDegree (B.reflect n).natDegree = n := by
    refine le_antisymm (max_le ?_ ?_) ?_
    · exact natDegree_reflect_le.trans (by omega)
    · exact natDegree_reflect_le.trans (by omega)
    · rcases hZeroTerm with h | h
      · exact le_max_of_le_left (le_natDegree_of_ne_zero (by simpa [coeff_reflect] using h))
      · exact le_max_of_le_right (le_natDegree_of_ne_zero (by simpa [coeff_reflect] using h))
  obtain ⟨u', v', huv', hu', hv'⟩ := hBezoutAux K _ _ n hcop hn hMaximal
  refine ⟨⟨u'.reflect (n - 1), v'.reflect (n - 1), natDegree_reflect_le.trans (by omega),
    natDegree_reflect_le.trans (by omega), ?_⟩, u, v, hu, hWitness, huv⟩
  simpa using reflect_bezout_eq_X_pow ((le_max_left _ _).trans hMaximal.le)
    ((le_max_right _ _).trans hMaximal.le) hu' hv' huv'

section NumberField

variable {F : Type} [Field F] [NumberField F]

private theorem polynomial_bound_one (g : ℕ) : PolynomialHeightBound g (1 : F[X]) :=
  ⟨by simp, fun k ↦ by rw [coeff_one]; split_ifs <;> simp⟩

private theorem polynomial_bound_X_pow {g m : ℕ} (hm : m ≤ g) : PolynomialHeightBound g (X ^ m : F[X]) :=
  ⟨by simpa using hm, fun k ↦ by rw [coeff_X_pow]; split_ifs <;> simp⟩

open Height in
private theorem height_lower_bound_of_dual_bezout (hF : BivariateFamilyHeightBound) {A B r s u v : F[X]} {n : ℕ} {b : ℝ}
    (hb : 0 ≤ b) (hrs : r * A + s * B = X ^ (n - 1 + n)) (huv : u * A + v * B = 1)
    (hr : r.natDegree ≤ n - 1) (hs : s.natDegree ≤ n - 1) (hu : u.natDegree ≤ n - 1)
    (hWitness : v.natDegree ≤ n - 1) (computable_bound_principle : ∀ k, ht (r.coeff k) ≤ b) (hsb : ∀ k, ht (s.coeff k) ≤ b)
    (hUpperBound7 : ∀ k, ht (u.coeff k) ≤ b) (hvb : ∀ k, ht (v.coeff k) ≤ b) (w : F) :
    n * logHeight ![w, 1] ≤ logHeight ![A.eval w, B.eval w] +
      finrank ℚ F * (Real.log 2 + ((n : ℝ) + 1) ^ 2 * (1 + 4 * b)) := by
  let q : Fin 2 × Fin 2 → MvPolynomial (Fin 2) F := fun a ↦
    ![![r.homogenize (n - 1), s.homogenize (n - 1)],
      ![u.homogenize (n - 1), v.homogenize (n - 1)]] a.1 a.2
  have hq : ∀ a, (q a).IsHomogeneous (n - 1) := by
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> exact isHomogeneous_homogenize _
  have hhom (P : F[X]) (hP : ∀ k, ht (P.coeff k) ≤ b) (m : Fin 2 →₀ ℕ) :
      ht ((P.homogenize (n - 1)).coeff m) ≤ b := by
    rw [coeff_homogenize]
    split_ifs <;> simp [hb, hP]
  have hcoeff : ∀ a m, ht ((q a).coeff m) ≤ b := by
    rintro ⟨i, j⟩ m
    fin_cases i <;> fin_cases j
    exacts [hhom r computable_bound_principle m, hhom s hsb m, hhom u hUpperBound7 m, hhom v hvb m]
  have hM := hF F (Fin 2 × Fin 2) q n b hb
    (fun a ↦ (hq a).totalDegree_le.trans (Nat.sub_le n 1)) hcoeff
  have key := logHeight_eval_ge (N := n) hq (fun j ↦ MvPolynomial.C (![A.eval w, B.eval w] j))
    (x := ![w, 1]) fun k ↦ by
      fin_cases k
      · simpa [q, Fin.sum_univ_two, eval_homogenize hr, eval_homogenize hs] using
          congrArg (eval w) hrs
      · simpa [q, Fin.sum_univ_two, eval_homogenize hu, eval_homogenize hWitness] using
          congrArg (eval w) huv
  simp only [MvPolynomial.eval_C] at key
  have hlog : Real.log (Nat.card (Fin 2) ^ totalWeight F * max (mulHeightBound q) 1) =
      finrank ℚ F * Real.log 2 + Real.log (max (mulHeightBound q) 1) := by
    rw [Real.log_mul (by simp) (one_pos.trans_le (le_max_right _ _)).ne', Real.log_pow,
      totalWeight_eq_finrank]
    simp
  simp only [Fintype.card_prod, Fintype.card_fin] at hM
  push_cast at hM
  nlinarith

end NumberField

theorem derive_projective_height_lower_bound : RationalFunctionHeightLowerBoundReduction := by
  intro G G' hL hF hC g F _ _ A B hA hB hAB w hw
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hng : max A.natDegree B.natDegree ≤ g := max_le hA.1 hB.1
  obtain ⟨n, hn⟩ : ∃ n, max A.natDegree B.natDegree = n := ⟨_, rfl⟩
  rw [hn] at hng ⊢
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simpa using add_nonneg (ht_nonneg (B.eval w / A.eval w)) (Nat.cast_nonneg (G' g))
  obtain ⟨⟨r₀, s₀, hr₀, hs₀, hScaleComparison3⟩, u₀, v₀, hAux4, hv₀, hDualBezout⟩ := exists_bounded_dual_bezout hAB hpos hn
  have hA' := hA.mono (show g ≤ 2 * g + 1 by omega)
  have hB' := hB.mono (show g ≤ 2 * g + 1 by omega)
  obtain ⟨r, s, hr, hs, computable_bound_principle, hsb, hrs⟩ := hC (2 * g + 1) (n - 1) F A B _ (by omega) hA' hB'
    (polynomial_bound_X_pow (by omega)) ⟨r₀, s₀, hr₀, hs₀, hScaleComparison3⟩
  obtain ⟨u, v, hu, hWitness, hUpperBound7, hvb, huv⟩ := hC (2 * g + 1) (n - 1) F A B 1 (by omega) hA' hB'
    (polynomial_bound_one _) ⟨u₀, v₀, hAux4, hv₀, hDualBezout⟩
  have key := height_lower_bound_of_dual_bezout hF (Nat.cast_nonneg (G (2 * g + 1))) hrs huv hr hs hu hWitness
    computable_bound_principle.2 hsb.2 hUpperBound7.2 hvb.2 w
  have hEstimate20 : 1 + (g + 1) ^ 2 * (1 + 4 * G (2 * g + 1)) ≤ G' g := by
    have h := hL.1
    have hc {k : ℕ} (hk : 2 ≤ k) : 1000 ≤ G^[k] g := h.up (h.thousand_le_iterate g) hk
    have hg2 : g ≤ G^[2] g := h.le_growth_iterate 2 g
    have h2g : 2 * g + 1 ≤ G^[4] g :=
      h.val_add_le (h.val_prod_le_add (by linarith [hc le_rfl]) hg2) (by linarith [hc (k := 3) (by norm_num)])
    have hG : 1 + 4 * G (2 * g + 1) ≤ G^[7] g :=
      h.val_add_le (by linarith [hc (k := 6) (by norm_num)])
        (h.val_prod_le_add (by linarith [hc (k := 5) (by norm_num)]) (h.growth_le_step h2g))
    have hsq : (g + 1) ^ 2 ≤ G^[7] g :=
      h.up (h.twice_pow_le (h.val_add_le hg2 (by linarith [hc le_rfl]))
        (by linarith [hc (k := 3) (by norm_num)])) (by norm_num)
    exact hL.le (h.val_add_le (by linarith [hc (k := 8) (by norm_num)]) (h.val_prod_le_add hsq hG)) (by norm_num)
  have hK : Real.log 2 + ((n : ℝ) + 1) ^ 2 * (1 + 4 * (G (2 * g + 1) : ℝ)) ≤ G' g := by
    have hLogTwoLeOne : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hn' : ((n : ℝ) + 1) ^ 2 ≤ ((g : ℝ) + 1) ^ 2 := by gcongr
    have : (1 + ((g : ℝ) + 1) ^ 2 * (1 + 4 * (G (2 * g + 1) : ℝ))) ≤ G' g := by
      exact_mod_cast hEstimate20
    nlinarith [Nat.cast_nonneg (α := ℝ) (G (2 * g + 1))]
  rw [ht, ht, Height.logHeight₁_div_eq_logHeight, Height.logHeight_swap,
    Height.logHeight₁_eq_logHeight]
  rw [mul_div_assoc', div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  nlinarith

end ArithmeticResults.HomogeneousMap
