/- Reading edition
Lifts rational polynomials with integral coefficients to integer polynomials and descends
power series divisibility to derive a valuation bound from prescribed vanishing.
-/

module
public import P.Consequences.A.AuxiliaryPolynomialHeightCriteria

@[expose] public section

namespace ArithmeticResults

open IsDedekindDomain PowerSeries

private theorem map_aeval_eq_aeval_comp {σ A A' : Type} [CommRing A] [CommRing A'] [Algebra ℤ A]
    [Algebra ℤ A'] (f : A →+* A') (g : σ → A) (F : MvPolynomial σ ℤ) :
    f (MvPolynomial.aeval g F) = MvPolynomial.aeval (f ∘ g) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem aeval_sub_aeval_mem {σ A : Type} [CommRing A] [Algebra ℤ A] (I : Ideal A) (g g' : σ → A)
    (h : ∀ i, g i - g' i ∈ I) (F : MvPolynomial σ ℤ) :
    MvPolynomial.aeval g F - MvPolynomial.aeval g' F ∈ I := by
  rw [← Ideal.Quotient.eq, map_aeval_eq_aeval_comp, map_aeval_eq_aeval_comp]
  have hg : (Ideal.Quotient.mk I) ∘ g = (Ideal.Quotient.mk I) ∘ g' :=
    funext fun i => Ideal.Quotient.eq.mpr (h i)
  rw [hg]

private theorem exists_int_polynomial_of_int_coeffs {σ : Type} {B : MvPolynomial σ ℚ}
    (hB : ∀ m, ∃ z : ℤ, B.coeff m = z) :
    ∃ F : MvPolynomial σ ℤ, MvPolynomial.map (Int.castRingHom ℚ) F = B := by
  classical
  choose z hz using hB
  refine ⟨∑ m ∈ B.support, MvPolynomial.monomial m (z m), ?_⟩
  ext m
  simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
  by_cases hm : m ∈ B.support
  · rw [Finset.sum_eq_single m (fun b _ hb => by simp [MvPolynomial.coeff_monomial, hb])
      (fun h => absurd hm h)]
    simp [hz]
  · rw [Finset.sum_eq_zero (fun b hb => by
      simp only [MvPolynomial.coeff_monomial]
      exact ite_eq_right_iff.mpr fun h => absurd (h ▸ hb) hm)]
    simp [MvPolynomial.notMem_support_iff.mp hm]

private theorem pow_X_dvd_of_map_subtype {A : Type} [CommRing A] (O : Subring A) (M : ℕ) (G : O⟦X⟧)
    (h : (PowerSeries.X : A⟦X⟧) ^ M ∣ PowerSeries.map O.subtype G) :
    (PowerSeries.X : O⟦X⟧) ^ M ∣ G := by
  rw [PowerSeries.X_pow_dvd_iff] at h ⊢
  intro m hm
  have := h m hm
  rw [PowerSeries.coeff_map] at this
  exact Subtype.val_injective (by simpa using this)

theorem valuation_bound_of_series_vanishing : LocalEvaluationOfFormalVanishing := by
  intro L _ _ w B H M j₀ φ x y hB hdvd hφ hx hy
  obtain ⟨F, rfl⟩ := exists_int_polynomial_of_int_coeffs (fun m => (hB m).imp fun z hz => hz.1)
  have hcast : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (g : Fin 2 → A),
      MvPolynomial.aeval g (MvPolynomial.map (Int.castRingHom ℚ) F) =
        MvPolynomial.aeval g F := by
    intro A _ _ g
    rw [← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap]
  rw [hcast] at hdvd ⊢
  set v := w.valuation L
  set O := v.integer
  set t := x - j₀
  have htMem : t ∈ O := le_of_lt hx
  let tInO : O := ⟨t, htMem⟩
  let phiO : O⟦X⟧ := PowerSeries.mk fun n => ⟨PowerSeries.coeff n φ, hφ n⟩
  have hPhiOMap : PowerSeries.map O.subtype phiO = φ := by
    ext n
    simp [phiO]
  set P := PowerSeries.trunc M phiO with hP
  have hTruncEval : (PowerSeries.trunc M φ).eval t = O.subtype (P.eval tInO) := by
    rw [← hPhiOMap, PowerSeries.trunc_map, Polynomial.eval_map, ← hP]
    exact Polynomial.eval₂_at_apply O.subtype tInO
  obtain ⟨c, hc1, hc⟩ : ∃ c : L, v c ≤ 1 ∧ y - j₀ - (PowerSeries.trunc M φ).eval t = t ^ M * c := by
    by_cases hPowZero3 : t ^ M = 0
    · have h0 := hy M
      rw [← map_pow, hPowZero3, map_zero, le_zero_iff, _root_.map_eq_zero] at h0
      exact ⟨0, by simp, by simp [h0]⟩
    · refine ⟨(y - j₀ - (PowerSeries.trunc M φ).eval t) / t ^ M, ?_, by field_simp⟩
      have hpos : 0 < v t ^ M := by
        rw [← map_pow]
        exact (Valuation.pos_iff v).mpr hPowZero3
      rw [map_div₀, map_pow, div_le_one₀ hpos]
      exact hy M
  let cInO : O := ⟨c, hc1⟩
  let j0InO : O := (j₀ : O)
  let xInO : O := j0InO + tInO
  let yInO : O := j0InO + P.eval tInO + tInO ^ M * cInO
  have hxCoe : (xInO : L) = x := by simp [xInO, j0InO, tInO, t]
  have hyCoe : (yInO : L) = y := by
    have e1 : (yInO : L) = (j₀ : L) + O.subtype (P.eval tInO) + t ^ M * c := by
      simp [yInO, j0InO, cInO, tInO]
    rw [e1, ← hTruncEval]
    linear_combination -hc
  have hAevalEq : MvPolynomial.aeval ![x, y] F = O.subtype (MvPolynomial.aeval ![xInO, yInO] F) := by
    rw [map_aeval_eq_aeval_comp]
    congr 1
    ext i
    fin_cases i
    · simp [hxCoe]
    · simp [hyCoe]
  set I : Ideal O := Ideal.span {tInO ^ M}
  have h1 : MvPolynomial.aeval ![xInO, yInO] F - MvPolynomial.aeval ![xInO, j0InO + P.eval tInO] F ∈ I := by
    apply aeval_sub_aeval_mem
    intro i
    fin_cases i
    · change xInO - xInO ∈ I
      rw [sub_self]
      exact I.zero_mem
    · change yInO - (j0InO + P.eval tInO) ∈ I
      rw [add_sub_cancel_left]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have h2 : MvPolynomial.aeval ![xInO, j0InO + P.eval tInO] F ∈ I := by
    let g : Fin 2 → Polynomial O := ![Polynomial.C j0InO + Polynomial.X, Polynomial.C j0InO + P]
    let pairSeries : Fin 2 → O⟦X⟧ := ![PowerSeries.C j0InO + PowerSeries.X, PowerSeries.C j0InO + phiO]
    have hG : (PowerSeries.X : O⟦X⟧) ^ M ∣ MvPolynomial.aeval pairSeries F := by
      apply pow_X_dvd_of_map_subtype
      have hMapComp : (PowerSeries.map O.subtype) ∘ pairSeries =
          ![PowerSeries.C (j₀ : L) + PowerSeries.X, PowerSeries.C (j₀ : L) + φ] := by
        ext i : 1
        fin_cases i
        · simp [pairSeries, j0InO]
        · simp [pairSeries, j0InO, hPhiOMap]
      rw [map_aeval_eq_aeval_comp (PowerSeries.map O.subtype), hMapComp]
      convert hdvd using 3 <;>
      exact Algebra.algebra_ext _ _ fun r => (eq_intCast _ r).trans (eq_intCast _ r).symm
    have hXPowDvd : (PowerSeries.X : O⟦X⟧) ^ M ∣ (P : O⟦X⟧) - phiO := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro m hm
      rw [map_sub, PowerSeries.coeff_coe_trunc_of_lt hm, sub_self]
    have hsub := aeval_sub_aeval_mem (Ideal.span {(PowerSeries.X : O⟦X⟧) ^ M})
      (Polynomial.coeToPowerSeries.ringHom ∘ g) pairSeries (by
        intro i
        rw [Ideal.mem_span_singleton]
        fin_cases i
        · simp [g, pairSeries]
        · simpa [g, pairSeries] using hXPowDvd) F
    rw [← map_aeval_eq_aeval_comp, Ideal.mem_span_singleton] at hsub
    have hR : (PowerSeries.X : O⟦X⟧) ^ M ∣ ((MvPolynomial.aeval g F : Polynomial O) : O⟦X⟧) := by
      have := dvd_add hsub hG
      rwa [sub_add_cancel, Polynomial.coeToPowerSeries.ringHom_apply] at this
    obtain ⟨R', hR'⟩ : (Polynomial.X : Polynomial O) ^ M ∣ MvPolynomial.aeval g F := by
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      rw [PowerSeries.X_pow_dvd_iff] at hR
      simpa [Polynomial.coeff_coe] using hR d hd
    have hEvalAeval : Polynomial.eval tInO (MvPolynomial.aeval g F) =
        MvPolynomial.aeval ![xInO, j0InO + P.eval tInO] F := by
      rw [← Polynomial.coe_evalRingHom, map_aeval_eq_aeval_comp (Polynomial.evalRingHom tInO)]
      congr 1
      ext i : 1
      fin_cases i
      · simp [g, xInO, add_comm]
      · simp [g]
    rw [← hEvalAeval, hR', Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  have h3 : MvPolynomial.aeval ![xInO, yInO] F ∈ I := by
    simpa using I.add_mem h1 h2
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp h3
  rw [hAevalEq, ← hd, map_mul, map_mul, map_pow, map_pow]
  exact mul_le_of_le_one_left' (show v (d : L) ≤ 1 from d.2)

end ArithmeticResults
