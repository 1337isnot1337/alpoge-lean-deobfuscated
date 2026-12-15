/- Reading edition
Derives a divisibility condition relating g(k) and the discriminant of g when a related
polynomial takes a nonzero perfect power value.
-/

module

public import P.Consequences.H.HeightBoundsAndRationalDistanceReductions

@[expose] public section

namespace ArithmeticResults

open Polynomial

private theorem dvd_discr_of_dvd_eval_and_deriv {g : ℤ[X]} (hg : g.Monic) (hNatDegree10 : 0 < g.natDegree)
    {d k : ℤ} (h₁ : d ∣ g.eval k) (h₂ : d ∣ g.derivative.eval k) : d ∣ g.discr := by
  obtain ⟨a, b, -, -, hab⟩ := exists_mul_add_mul_eq_C_resultant g g.derivative le_rfl
    (natDegree_derivative_le g) (Or.inl hNatDegree10.ne')
  have hres := resultant_deriv (natDegree_pos_iff_degree_pos.mp hNatDegree10)
  have hEval := congrArg (eval k) hab
  simp only [eval_add, eval_mul, eval_C] at hEval
  have hd : d ∣ resultant g g.derivative g.natDegree (g.natDegree - 1) :=
    hEval ▸ dvd_add (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_left h₂ _)
  rw [hres, hg.leadingCoeff, mul_one] at hd
  exact ((isUnit_neg_one.pow _).dvd_mul_left).mp hd

theorem discr_condition_of_power_eval : PowerValueGivesPowerfulPart := by
  intro r f g k y hg hNatDegree10 _ hfr hgf hfg hfy hEvalEq p hp hpg hNotDvd
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hNotDvdDeriv : ¬ (p : ℤ) ∣ g.derivative.eval k := fun h =>
    hNotDvd (dvd_discr_of_dvd_eval_and_deriv hg (by omega) hpg h)
  obtain ⟨φ, hFactorMem, hFactorDvd⟩ :
      ∃ φ ∈ UniqueFactorizationMonoid.factors g, (p : ℤ) ∣ φ.eval k := by
    have h := eval_dvd (x := k) (UniqueFactorizationMonoid.factors_prod hg.ne_zero).symm.dvd
    rw [eval_multiset_prod] at h
    obtain ⟨a, ha, hpa⟩ := hp'.exists_mem_multiset_dvd (hpg.trans h)
    obtain ⟨φ, hφ, rfl⟩ := Multiset.mem_map.mp ha
    exact ⟨φ, hφ, hpa⟩
  have hIrred := UniqueFactorizationMonoid.irreducible_of_factor φ hFactorMem
  obtain ⟨ψ, rfl⟩ := UniqueFactorizationMonoid.dvd_of_mem_factors hFactorMem
  have hNotDvdPsi : ¬ (p : ℤ) ∣ ψ.eval k := fun h => hNotDvdDeriv <| by
    rw [derivative_mul, eval_add, eval_mul, eval_mul]
    exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_left hFactorDvd _)
  have hφψ : IsRelPrime φ ψ :=
    hIrred.isRelPrime_iff_not_dvd.mpr fun h => hNotDvdPsi (hFactorDvd.trans (eval_dvd h))
  have hFNe : f ≠ 0 := by rintro rfl; simp at hEvalEq
  obtain ⟨u, h, hPowDvd, rfl⟩ := WfDvdMonoid.max_power_factor hFNe hIrred
  have hDvdPow : h ∣ ψ ^ r := by
    rw [mul_pow] at hfg
    exact ((hIrred.isRelPrime_iff_not_dvd.mpr hPowDvd).symm.pow_right).dvd_of_dvd_mul_left
      ((dvd_mul_left h _).trans hfg)
  have hPsiDvd : ψ ∣ h := (hφψ.symm.pow_right (n := u)).dvd_of_dvd_mul_left
    ((dvd_mul_left ψ φ).trans hgf)
  have hHNe : h ≠ 0 := by rintro rfl; simp at hEvalEq
  have hPhiNe : φ ≠ 0 := hIrred.ne_zero
  have hPsiNe : ψ ≠ 0 := by rintro rfl; simp at hNatDegree10
  have hDegPos4 : 0 < φ.natDegree := by
    by_contra! h0
    have hlc := hg.leadingCoeff
    rw [leadingCoeff_mul, leadingCoeff, Nat.le_zero.mp h0] at hlc
    exact hIrred.not_isUnit (by
      rw [eq_C_of_natDegree_eq_zero (Nat.le_zero.mp h0), isUnit_C]
      exact .of_mul_eq_one _ hlc)
  have hu : 1 ≤ u := by
    by_contra! hu0
    obtain rfl : u = 0 := by omega
    exact hPowDvd (by simpa using (dvd_mul_right φ ψ).trans hgf)
  have hDegLe := natDegree_le_of_dvd hPsiDvd hHNe
  rw [natDegree_mul hPhiNe hPsiNe] at hNatDegree10
  rw [natDegree_mul (pow_ne_zero _ hPhiNe) hHNe, natDegree_pow] at hfr
  have hULt : u < r := by nlinarith
  have : Fact p.Prime := ⟨hp⟩
  rw [eval_mul]
  refine dvd_mul_of_dvd_left ?_ _
  by_contra hp2
  rw [eval_mul, eval_pow] at hEvalEq hfy
  have hPhiEvalNe : φ.eval k ≠ 0 := fun h0 => by simp [h0, zero_pow (by omega : u ≠ 0)] at hEvalEq
  have hhk : h.eval k ≠ 0 := right_ne_zero_of_mul hEvalEq
  have hy : y ≠ 0 := ne_zero_pow (by omega) (hfy ▸ hEvalEq)
  have hValOne : padicValInt p (φ.eval k) = 1 := by
    have h1 := (padicValInt_dvd_iff 1 _).mp (by simpa using hFactorDvd)
    have h2 := mt (padicValInt_dvd_iff 2 _).mpr hp2
    omega
  have hValHZero : padicValInt p (h.eval k) = 0 :=
    padicValInt.eq_zero_of_not_dvd fun hd => hNotDvdPsi (hp'.dvd_of_dvd_pow (hd.trans (by
      simpa using eval_dvd (x := k) hDvdPow)))
  have hValPow (a : ℤ) (n : ℕ) : padicValInt p (a ^ n) = n * padicValInt p a := by
    simp [padicValInt, Int.natAbs_pow, padicValNat.pow]
  have hValEq := congrArg (padicValInt p) hfy
  rw [padicValInt.mul (pow_ne_zero _ hPhiEvalNe) hhk, hValPow, hValPow, hValOne, hValHZero] at hValEq
  obtain h0 | h0 := (padicValInt p y).eq_zero_or_pos
  · rw [h0, mul_zero] at hValEq
    omega
  · nlinarith

end ArithmeticResults
