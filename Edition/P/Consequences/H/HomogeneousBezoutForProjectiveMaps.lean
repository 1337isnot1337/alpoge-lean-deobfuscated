/- Reading edition
Dehomogenizes projective coordinate forms, obtains degree-bounded Bézout coefficients, and
homogenizes them to represent powers of the coordinate variables with controlled heights.
-/

module

public import P.Consequences.P.ProjectiveOrbitPrimitivePrimeReductions
public import P.Consequences.D.DegreeBoundedPolynomialBezout
public import Mathlib.Algebra.Polynomial.Homogenize

@[expose] public section

noncomputable section

namespace ArithmeticResults.HomogeneousMap

open MvPolynomial ProjectiveDynamics SquarefreeHomogeneousForm ArithmeticCore.V.Vojta

variable {F : Type} [Field F]

private lemma coprime_forms_of_coordinate_one {d : ℕ} (f : ProjectiveDynamics F d) {c : Fin 2 → Polynomial F}
    {k : Fin 2} (hc : c k = 1) : IsCoprime (aeval c (f.form 0)) (aeval c (f.form 1)) := by
  refine (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed F (AlgebraicClosure F) _ _).2
    fun a => ?_
  by_contra! h
  have h0 := f.onlyTrivialZero (fun i => Polynomial.aeval a (c i)) fun e => by
    fin_cases e
    · simpa [comp_aeval_apply] using h.1
    · simpa [comp_aeval_apply] using h.2
  simpa [hc] using congrFun h0 k

open Polynomial in
private theorem exists_bezout_degree_le_pred {A B : F[X]} {n : ℕ} (hA : A.natDegree ≤ n)
    (hB : B.natDegree ≤ n) (h : IsCoprime A B) :
    ∃ u v : F[X], u.natDegree ≤ n - 1 ∧ v.natDegree ≤ n - 1 ∧ u * A + v * B = 1 := by
  rcases Nat.eq_zero_or_pos (max A.natDegree B.natDegree) with h0 | hn
  · have hNonneg : A.natDegree = 0 := Nat.eq_zero_of_le_zero (h0 ▸ le_max_left _ _)
    have hB0 : B.natDegree = 0 := Nat.eq_zero_of_le_zero (h0 ▸ le_max_right _ _)
    obtain ⟨u₀, v₀, huv⟩ := h
    rw [eq_C_of_natDegree_eq_zero hNonneg, eq_C_of_natDegree_eq_zero hB0] at huv ⊢
    refine ⟨C (u₀.coeff 0), C (v₀.coeff 0), by simp, by simp, ?_⟩
    have h₀ := congr_arg (coeff · 0) huv
    simp only [Polynomial.coeff_add, Polynomial.coeff_mul_C, Polynomial.coeff_one_zero] at h₀
    rw [← Polynomial.C_mul, ← Polynomial.C_mul, ← Polynomial.C_add, h₀, Polynomial.C_1]
  · obtain ⟨u, v, huv, hu, hWitness⟩ := ArithmeticResults.AuxiliaryLemmas.exists_bezout_natDegree_le_pred F A B _ h hn rfl
    have := max_le hA hB
    exact ⟨u, v, hu.trans (by omega), hWitness.trans (by omega), huv⟩

variable [NumberField F]

private theorem bounded_polynomial_one2 (g : ℕ) : PolynomialHeightBound g (1 : Polynomial F) :=
  ⟨by simp, fun k => by rw [Polynomial.coeff_one]; split_ifs <;> simp⟩

private theorem BivariatePolynomialBound.swap_variables {b : ℕ} {P : MvPolynomial (Fin 2) F}
    (h : BivariatePolynomialBound b P) : BivariatePolynomialBound b (rename (Equiv.swap 0 1) P) := by
  refine ⟨(totalDegree_rename_le _ P).trans h.1, fun m => ?_⟩
  by_cases hm : ∃ u : Fin 2 →₀ ℕ, u.mapDomain (Equiv.swap (0 : Fin 2) 1) = m
  · obtain ⟨u, rfl⟩ := hm
    rw [coeff_rename_mapDomain _ (Equiv.injective _)]
    exact h.2 u
  · rw [coeff_rename_eq_zero _ _ _ fun u hu => (hm ⟨u, hu⟩).elim, ht_zero]
    exact Nat.cast_nonneg b

private theorem bounded_homogenize {b n : ℕ} {u : Polynomial F} (hn : n ≤ b)
    (hu : PolynomialHeightBound b u) : BivariatePolynomialBound b (u.homogenize n) := by
  refine ⟨(Polynomial.isHomogeneous_homogenize u).totalDegree_le.trans hn, fun m => ?_⟩
  rw [Polynomial.coeff_homogenize]
  split_ifs
  · exact hu.2 _
  · rw [ht_zero]
    exact Nat.cast_nonneg b

private theorem exists_bounded_bezout_X_one {G : ℕ → ℕ} (hG : Good G) (hD : DehomogenizationHeightBound)
    (hC : BoundedDegreeBezoutSolutions G) {g d : ℕ} (f : ProjectiveDynamics F d) (hf : ProjectiveMapHeightBound g f) :
    ∃ q : Fin 2 → MvPolynomial (Fin 2) F,
      (∀ j, (q j).IsHomogeneous (d - 1) ∧ BivariatePolynomialBound (G g) (q j)) ∧
        ∑ j, q j * f.form j = X 1 ^ (d - 1 + d) := by
  have hA := hD g d F (f.form 0) (f.homogeneous 0) (hf.2 0)
  have hB := hD g d F (f.form 1) (f.homogeneous 1) (hf.2 1)
  obtain ⟨u₀, v₀, hAux4, hv₀, h₀⟩ := exists_bezout_degree_le_pred
    (natDegree_dehomogenize_one_le (f.homogeneous 0)) (natDegree_dehomogenize_one_le (f.homogeneous 1))
    (coprime_forms_of_coordinate_one f (c := ![Polynomial.X, 1]) (k := 1) rfl)
  obtain ⟨u, v, hu, hWitness, hUpperBound7, hvb, huv⟩ :=
    hC g (d - 1) F _ _ 1 (by have := hf.1; omega) hA hB (bounded_polynomial_one2 g) ⟨u₀, v₀, hAux4, hv₀, h₀⟩
  have hn : d - 1 ≤ G g := by have := hf.1; have := hG.lowerTail g; omega
  refine ⟨![u.homogenize (d - 1), v.homogenize (d - 1)], fun j => ?_, ?_⟩
  · fin_cases j
    · exact ⟨Polynomial.isHomogeneous_homogenize u, bounded_homogenize hn hUpperBound7⟩
    · exact ⟨Polynomial.isHomogeneous_homogenize v, bounded_homogenize hn hvb⟩
  have h₁ : (X 1 : MvPolynomial (Fin 2) F) ^ (d - 1 + d) =
      (u * dehomogenize4 (f.form 0) + v * dehomogenize4 (f.form 1)).homogenize (d - 1 + d) := by
    rw [huv, Polynomial.homogenize_one]
  rw [h₁, eq_comm]
  refine Polynomial.homogenize_eq_of_isHomogeneous ?_ ?_
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ((Polynomial.isHomogeneous_homogenize u).mul (f.homogeneous 0)).add
      ((Polynomial.isHomogeneous_homogenize v).mul (f.homogeneous 1))
  · simp [Fin.sum_univ_two, Polynomial.aeval_homogenize_X_one _ hu,
      Polynomial.aeval_homogenize_X_one _ hWitness, dehomogenize4]

theorem derive_homogeneous_bezout_bounds : HomogeneousBezoutReduction := by
  intro G G' hL hD hC g F _ _ d f _ hf
  have hG (b : ℕ) : G b ≤ G' b := hL.le (i := 1) le_rfl (by norm_num)
  have hσ (P : MvPolynomial (Fin 2) F) :
      rename (Equiv.swap 0 1) (rename (Equiv.swap 0 1) P) = P := by
    rw [rename_rename]
    convert rename_id_apply P
    ext i
    simp
  let f' : ProjectiveDynamics F d :=
    ⟨fun e => rename (Equiv.swap 0 1) (f.form e), fun e => (f.homogeneous e).rename_isHomogeneous,
      fun x hx => by
        have h := f.onlyTrivialZero (x ∘ Equiv.swap 0 1) fun e => by simpa [aeval_rename] using hx e
        funext i
        simpa using congrFun h (Equiv.swap 0 1 i)⟩
  obtain ⟨q₁, hq₁, h₁⟩ := exists_bounded_bezout_X_one hL.1 hD hC f hf
  obtain ⟨q₀, hq₀, h₀⟩ := exists_bounded_bezout_X_one hL.1 hD hC f'
    ⟨hf.1, fun e => (hf.2 e).swap_variables⟩
  refine ⟨fun a => ![fun j => rename (Equiv.swap 0 1) (q₀ j), q₁] a.1 a.2, ?_, fun k => ?_⟩
  · rintro ⟨k, j⟩
    fin_cases k
    · exact ⟨(hq₀ j).1.rename_isHomogeneous, (hq₀ j).2.swap_variables.mono (hG g)⟩
    · exact ⟨(hq₁ j).1, (hq₁ j).2.mono (hG g)⟩
  · fin_cases k
    · simpa [map_sum, hσ, f'] using congrArg (rename (Equiv.swap 0 1)) h₀
    · simpa using h₁

end ArithmeticResults.HomogeneousMap
