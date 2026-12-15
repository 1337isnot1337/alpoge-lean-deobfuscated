/- Reading edition
Shows that integer bivariate polynomials with bounded degree and coefficients form a
finite set, builds a nonzero polynomial vanishing on exceptional points, and bounds four
rational points by their total numerator-denominator size.
-/

module
public import P.Consequences.Q.QualitativeConsequencesOfExplicitBounds

@[expose] public section

namespace ArithmeticResults.HomogeneousMap

open ArithmeticCore.V.Vojta AuxiliaryLemmas MvPolynomial

private theorem fin_two_finsupp_eq_singles (m : Fin 2 →₀ ℕ) :
    m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
  ext i
  fin_cases i <;> simp

private theorem exponent_le_of_mem_support {e : ℕ} {H : MvPolynomial (Fin 2) ℤ}
    (hH : Bounded2 e H) {m : Fin 2 →₀ ℕ} (hm : m ∈ H.support) (i : Fin 2) : m i ≤ e := by
  have h := (le_totalDegree hm).trans hH.1
  have hsum : m.sum (fun _ k => k) = m 0 + m 1 := by
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  fin_cases i <;> simp <;> omega

private theorem coeff_natAbs_le_of_bounded {e : ℕ} {H : MvPolynomial (Fin 2) ℤ} (hH : Bounded2 e H)
    (m : Fin 2 →₀ ℕ) : (H.coeff m).natAbs ≤ 2 ^ e := by
  by_cases hm : m ∈ H.support
  · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
      hm).trans hH.2
  · simp [notMem_support_iff.mp hm]

private theorem finite_bounded_bivariate_polynomials (e : ℕ) :
    {H : MvPolynomial (Fin 2) ℤ | Bounded2 e H}.Finite := by
  let f : MvPolynomial (Fin 2) ℤ → Fin (e + 1) → Fin (e + 1) → ℤ :=
    fun H i j => H.coeff (Finsupp.single 0 (i : ℕ) + Finsupp.single 1 (j : ℕ))
  refine Set.Finite.of_finite_image (f := f) ?_ ?_
  · refine (Set.Finite.pi fun _ => Set.Finite.pi fun _ =>
      Set.finite_Icc (-2 ^ e : ℤ) (2 ^ e)).subset ?_
    rintro _ ⟨H, hH, rfl⟩ i - j -
    have h : |H.coeff (Finsupp.single 0 (i : ℕ) + Finsupp.single 1 (j : ℕ))| ≤ 2 ^ e := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast coeff_natAbs_le_of_bounded hH _
    exact abs_le.mp h
  · intro H₁ h₁ H₂ h₂ h
    ext m
    by_cases hm : m 0 ≤ e ∧ m 1 ≤ e
    · rw [fin_two_finsupp_eq_singles m]
      exact congrFun (congrFun h ⟨m 0, by omega⟩) ⟨m 1, by omega⟩
    · have hZeroTerm (H : MvPolynomial (Fin 2) ℤ) (hH : Bounded2 e H) : H.coeff m = 0 := by
        by_contra hc
        have hm' := mem_support_iff.mpr hc
        exact hm ⟨exponent_le_of_mem_support hH hm' 0, exponent_le_of_mem_support hH hm' 1⟩
      rw [hZeroTerm _ h₁, hZeroTerm _ h₂]

private theorem exists_poly_vanishing_on_exceptional (e : ℕ) (K : Type) [Field K] [CharZero K] :
    ∃ Q : MvPolynomial (Fin 2) K, Q ≠ 0 ∧ ∀ t : Fin 2 → K, Exceptional2 e t → eval t Q = 0 := by
  let s := (finite_bounded_bivariate_polynomials e).toFinset.filter (· ≠ 0)
  refine ⟨map (Int.castRingHom K) (∏ H ∈ s, H), fun hQ => ?_, ?_⟩
  · have hProdBound : ∏ H ∈ s, H = 0 :=
      map_injective _ (RingHom.injective_int _) (hQ.trans (map_zero _).symm)
    exact Finset.prod_ne_zero_iff.mpr (fun H hH => (Finset.mem_filter.mp hH).2) hProdBound
  · rintro t ⟨H, hHNonneg, hErrorBound, hHeightBound2⟩
    rw [eval_map, ← algebraMap_int_eq, ← aeval_def, map_prod]
    exact Finset.prod_eq_zero
      (Finset.mem_filter.mpr ⟨(finite_bounded_bivariate_polynomials e).mem_toFinset.mpr hErrorBound, hHNonneg⟩) hHeightBound2

private def rationalPointsSize (P : Fin 4 → ℚ × ℚ) : ℕ :=
  ∑ i, ((P i).1.num.natAbs + (P i).1.den + (P i).2.num.natAbs + (P i).2.den)

private theorem coords_bounded_by_size (P : Fin 4 → ℚ × ℚ) (i : Fin 4) :
    RatHeightBound (rationalPointsSize P) (P i).1 ∧ RatHeightBound (rationalPointsSize P) (P i).2 := by
  have h := Finset.single_le_sum
    (f := fun i => (P i).1.num.natAbs + (P i).1.den + (P i).2.num.natAbs + (P i).2.den)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  simp only [RatHeightBound, rationalPointsSize] at h ⊢
  omega

theorem derived_bounds_from_exceptional : FourPointBoundConsequences := by
  refine ⟨fun B => ⟨fun h P hP => ?_, fun h P hP hl => ?_⟩, fun b h => ?_⟩
  · obtain ⟨Q, hQ, hz⟩ := exists_poly_vanishing_on_exceptional (B (rationalPointsSize P)) ℚ
    exact ⟨Q, hQ, fun x y hxy => hz _ (h _ P hP (coords_bounded_by_size P) x y hxy)⟩
  · obtain ⟨Q, hQ, hz⟩ := exists_poly_vanishing_on_exceptional (B (rationalPointsSize P)) ℝ
    exact ⟨Q, hQ, fun x y hxy => hz _ (h _ P hP hl (coords_bounded_by_size P) x y hxy)⟩
  · obtain ⟨Q, hQ, hz⟩ := exists_poly_vanishing_on_exceptional b ℝ
    exact ⟨Q, hQ, fun x y h₁ h₂ h₃ h₄ => hz _ (h x y h₁ h₂ h₃ h₄)⟩

end ArithmeticResults.HomogeneousMap
