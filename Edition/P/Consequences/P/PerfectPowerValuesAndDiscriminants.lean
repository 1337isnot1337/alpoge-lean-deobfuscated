/- Reading edition
Derives a divisibility condition relating g(k) and the discriminant of g when a related
polynomial takes a nonzero perfect power value.
-/

module

public import P.Consequences.H.HeightBoundsAndRationalDistanceReductions

@[expose] public section

namespace ArithmeticResults

open Polynomial

private theorem dvd_discr_of_dvd_eval_and_deriv {g : ℤ[X]} (hg : g.Monic) (hdeg : 0 < g.natDegree)
    {d k : ℤ} (h₁ : d ∣ g.eval k) (h₂ : d ∣ g.derivative.eval k) : d ∣ g.discr := by
  obtain ⟨a, b, -, -, hab⟩ := exists_mul_add_mul_eq_C_resultant g g.derivative le_rfl
    (natDegree_derivative_le g) (Or.inl hdeg.ne')
  have hres := resultant_deriv (natDegree_pos_iff_degree_pos.mp hdeg)
  have hRealization := congrArg (eval k) hab
  simp only [eval_add, eval_mul, eval_C] at hRealization
  have hd : d ∣ resultant g g.derivative g.natDegree (g.natDegree - 1) :=
    hRealization ▸ dvd_add (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_left h₂ _)
  rw [hres, hg.leadingCoeff, mul_one] at hd
  exact ((isUnit_neg_one.pow _).dvd_mul_left).mp hd

theorem discr_condition_of_power_eval : PowerValueGivesPowerfulPart := by
  intro r f g k y hg hdeg _ hfr hgf hfg hfy hfNeZero2 p hp hpg hpAux
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hNotDvdDeriv : ¬ (p : ℤ) ∣ g.derivative.eval k := fun h =>
    hpAux (dvd_discr_of_dvd_eval_and_deriv hg (by omega) hpg h)
  obtain ⟨φ, hImageMem5, hFactor20⟩ :
      ∃ φ ∈ UniqueFactorizationMonoid.factors g, (p : ℤ) ∣ φ.eval k := by
    have h := eval_dvd (x := k) (UniqueFactorizationMonoid.factors_prod hg.ne_zero).symm.dvd
    rw [eval_multiset_prod] at h
    obtain ⟨a, ha, hpa⟩ := hp'.exists_mem_multiset_dvd (hpg.trans h)
    obtain ⟨φ, hφ, rfl⟩ := Multiset.mem_map.mp ha
    exact ⟨φ, hφ, hpa⟩
  have hPhiIrreducible := UniqueFactorizationMonoid.irreducible_of_factor φ hImageMem5
  obtain ⟨ψ, rfl⟩ := UniqueFactorizationMonoid.dvd_of_mem_factors hImageMem5
  have hPsiPrime2 : ¬ (p : ℤ) ∣ ψ.eval k := fun h => hNotDvdDeriv <| by
    rw [derivative_mul, eval_add, eval_mul, eval_mul]
    exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_left hFactor20 _)
  have hφψ : IsRelPrime φ ψ :=
    hPhiIrreducible.isRelPrime_iff_not_dvd.mpr fun h => hPsiPrime2 (hFactor20.trans (eval_dvd h))
  have hDet11 : f ≠ 0 := by rintro rfl; simp at hfNeZero2
  obtain ⟨u, h, hPhiImage, rfl⟩ := WfDvdMonoid.max_power_factor hDet11 hPhiIrreducible
  have hDvdPow : h ∣ ψ ^ r := by
    rw [mul_pow] at hfg
    exact ((hPhiIrreducible.isRelPrime_iff_not_dvd.mpr hPhiImage).symm.pow_right).dvd_of_dvd_mul_left
      ((dvd_mul_left h _).trans hfg)
  have hPsiZero : ψ ∣ h := (hφψ.symm.pow_right (n := u)).dvd_of_dvd_mul_left
    ((dvd_mul_left ψ φ).trans hgf)
  have hhNonneg2 : h ≠ 0 := by rintro rfl; simp at hfNeZero2
  have hPhiNonneg : φ ≠ 0 := hPhiIrreducible.ne_zero
  have hPsiNonneg : ψ ≠ 0 := by rintro rfl; simp at hdeg
  have hDegPos4 : 0 < φ.natDegree := by
    by_contra! h0
    have hlc := hg.leadingCoeff
    rw [leadingCoeff_mul, leadingCoeff, Nat.le_zero.mp h0] at hlc
    exact hPhiIrreducible.not_isUnit (by
      rw [eq_C_of_natDegree_eq_zero (Nat.le_zero.mp h0), isUnit_C]
      exact .of_mul_eq_one _ hlc)
  have hu : 1 ≤ u := by
    by_contra! hu0
    obtain rfl : u = 0 := by omega
    exact hPhiImage (by simpa using (dvd_mul_right φ ψ).trans hgf)
  have hDegLe19 := natDegree_le_of_dvd hPsiZero hhNonneg2
  rw [natDegree_mul hPhiNonneg hPsiNonneg] at hdeg
  rw [natDegree_mul (pow_ne_zero _ hPhiNonneg) hhNonneg2, natDegree_pow] at hfr
  have hUnitPow : u < r := by nlinarith
  have : Fact p.Prime := ⟨hp⟩
  rw [eval_mul]
  refine dvd_mul_of_dvd_left ?_ _
  by_contra hp2
  rw [eval_mul, eval_pow] at hfNeZero2 hfy
  have hMapEq41 : φ.eval k ≠ 0 := fun h0 => by simp [h0, zero_pow (by omega : u ≠ 0)] at hfNeZero2
  have hhk : h.eval k ≠ 0 := right_ne_zero_of_mul hfNeZero2
  have hy : y ≠ 0 := ne_zero_pow (by omega) (hfy ▸ hfNeZero2)
  have hWitness : padicValInt p (φ.eval k) = 1 := by
    have h1 := (padicValInt_dvd_iff 1 _).mp (by simpa using hFactor20)
    have h2 := mt (padicValInt_dvd_iff 2 _).mpr hp2
    omega
  have hValH : padicValInt p (h.eval k) = 0 :=
    padicValInt.eq_zero_of_not_dvd fun hd => hPsiPrime2 (hp'.dvd_of_dvd_pow (hd.trans (by
      simpa using eval_dvd (x := k) hDvdPow)))
  have hPowBound8 (a : ℤ) (n : ℕ) : padicValInt p (a ^ n) = n * padicValInt p a := by
    simp [padicValInt, Int.natAbs_pow, padicValNat.pow]
  have hVal2 := congrArg (padicValInt p) hfy
  rw [padicValInt.mul (pow_ne_zero _ hMapEq41) hhk, hPowBound8, hPowBound8, hWitness, hValH] at hVal2
  obtain h0 | h0 := (padicValInt p y).eq_zero_or_pos
  · rw [h0, mul_zero] at hVal2
    omega
  · nlinarith

end ArithmeticResults
