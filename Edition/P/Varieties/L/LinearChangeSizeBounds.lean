/- Reading edition
Derives integral size bounds for forms after a linear change of variables, and a bounded
positive integer clearing denominators, from computability closure and the bundled
estimates.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Varieties.C.CoefficientNormBoundsForPolynomials
import P.Varieties.H.HeightBoundsForPolynomialValues
set_option autoImplicit false

namespace ProjectiveVarieties2.E
open MvPolynomial

attribute [local irreducible] multiDegreeSupport linearSubst4 ofCoeffs2

theorem transformed_form_size_bounds : DirectionsIncluded → ArithmeticToolkit → CoefficientSizeTransport := by
  intro o e
  have hSqComputable : Computable fun σ : ℕ => (σ + 1) * (σ + 1) := ((e.addClosure _ _).2 Computable.succ Computable.succ).2.1
  have hPowComputable : Computable fun σ : ℕ => (σ + 1) ^ ((σ + 1) * (σ + 1)) := ((e.addClosure _ _).2 Computable.succ hSqComputable).2.2.1
  refine ⟨fun σ => (σ + 1) ^ ((σ + 1) * (σ + 1)) * (σ + 1) ^ ((σ + 1) * (σ + 1)) + 1, Computable.succ.comp ((e.addClosure _ _).2 hPowComputable hPowComputable).2.1, ?_⟩
  intro σ s N n d a b K _ _ F le _ hF H H1
  have d0 := hF.pos
  have H0 := zero_le_one.trans H1
  have hDegLeSq : (s + 1) * d ≤ (σ + 1) * (σ + 1) := Nat.mul_le_mul (by omega) (by omega)
  have hPowLe : (d + 1) ^ ((s + 1) * N) ≤ (σ + 1) ^ ((σ + 1) * (σ + 1)) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right σ.succ_pos (Nat.mul_le_mul (by omega) (by omega)))
  have hNPowLe : N ^ ((s + 1) * d) ≤ (σ + 1) ^ ((σ + 1) * (σ + 1)) := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right σ.succ_pos hDegLeSq)
  have hDegLePow : (s + 1) * d ≤ (σ + 1) ^ ((σ + 1) * (σ + 1)) := hDegLeSq.trans (Nat.lt_pow_self (by omega)).le
  have hCardLe : Fintype.card (multiDegreeSupport s N d) ≤ (σ + 1) ^ ((σ + 1) * (σ + 1)) := (Fintype.card_coe _).le.trans ((CoefficientNormBounds.card s N d).trans hPowLe)
  beta_reduce
  generalize (σ + 1) ^ ((σ + 1) * (σ + 1)) = A at hPowLe hNPowLe hDegLePow hCardLe
  have c1 : (1 : ℝ) ≤ (A * A + 1 : ℕ) := Nat.one_le_cast.2 (Nat.succ_pos _)
  refine ⟨fun g h1 h2 α => ⟨(o.linearSubst4 s N K F).2.2.2.2.2.2.2.2.1 (integralClosure ℤ K).toSubring g (fun α => (h1 α).1) (fun i j => (h2 i j).1) α, fun ι => ?_⟩, fun h => ?_⟩
  · obtain ⟨m1, -, -, -, hOSpecLast⟩ := (o.linearSubst4 s N K F).2.2.2.2.2.1 ℂ ι
    rw [← coeff_map, m1]
    exact (CoefficientNormBounds.sub2 (hOSpecLast d hF.isMultihomogeneous_action) H0 (fun α => by rw [coeff_map]; exact (h1 α).2 ι) (fun i j => (h2 i j).2 ι) α).trans
      (HeightBoundsForPolynomialValues.up H1 (Nat.cast_le.2 ((Nat.mul_le_mul hPowLe hNPowLe).trans (Nat.le_succ _))) (Nat.succ_le_succ (hDegLePow.trans (Nat.le_mul_self A))))
  choose u u0 u1 hUEq12 using fun α : multiDegreeSupport s N d => (h α.1).1
  have t1 := HeightBoundsForPolynomialValues.prod_cast_le_pow_card u1
  refine ⟨∏ α, u α, Finset.prod_pos fun α _ => u0 α, t1.trans ((one_mul _).ge.trans (HeightBoundsForPolynomialValues.up H1 c1 (hCardLe.trans ((Nat.le_mul_self A).trans (Nat.le_succ _))))), fun α => ?_⟩
  rw [coeff_C_mul]
  refine ⟨?_, fun ι => ?_⟩
  · by_cases m : α ∈ multiDegreeSupport s N d
    · obtain ⟨w, hw⟩ := (Finset.dvd_prod_of_mem u (Finset.mem_univ ⟨α, m⟩)).trans (dvd_pow_self _ (Nat.mul_pos s.succ_pos d0).ne')
      have q := (hUEq12 ⟨α, m⟩).nsmul w
      rwa [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, mul_comm w, ← hw, Nat.cast_pow] at q
    · rw [notMem_support_iff.1 fun z => m (hF.isMultihomogeneous_action z), mul_zero]
      exact isIntegral_zero
  · rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast]
    refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) t1 _) ((h α).2 ι) (norm_nonneg _) (by positivity)).trans ?_
    rw [← pow_mul, ← pow_succ]
    exact (one_mul _).ge.trans (HeightBoundsForPolynomialValues.up H1 c1 (Nat.succ_le_succ (Nat.mul_le_mul hCardLe hDegLePow)))

end ProjectiveVarieties2.E
