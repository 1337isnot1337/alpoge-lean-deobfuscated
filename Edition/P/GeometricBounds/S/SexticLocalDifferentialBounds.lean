/- Reading edition
Combines reciprocal presentations, polynomial Bézout identities and local valuation
estimates at places above and away from six to bound scaled sextic differentials.
-/

import P.GeometricBounds.H.HyperellipticHeightSharpnessAssembly

noncomputable section

namespace ArithmeticCore.MilnorWood2.Algebra3

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open ArithmeticCore.MilnorWood2.Field ArithmeticCore.MilnorWood2.Genus2

namespace sextic_bounds_from_local_estimates

def sexticDegeneracyFactor (t : ℤ) : ℤ := 6 * t * (t + 1) * (3 * t - 1) * (t - 3)

theorem map_sextic_family {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] (f : Λ →+* Λ') (t : Λ) :
    (sexticFamily t).map f = sexticFamily (f t) := by
  simp [sexticFamily, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow]

theorem sextic_natDegree_le_six {Λ : Type} [CommRing Λ] (t : Λ) : (sexticFamily t).natDegree ≤ 6 := by
  unfold sexticFamily
  compute_degree

theorem constant_in_derivative_ideal_map {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] (f : Λ →+* Λ') {R : Λ} {G : Λ[X]}
    (h : ConstantInDerivativeIdeal R G) : ConstantInDerivativeIdeal (f R) (G.map f) := by
  unfold ConstantInDerivativeIdeal at *
  have := Ideal.mem_map_of_mem (Polynomial.mapRingHom f) h
  rw [Ideal.map_span, Set.image_pair] at this
  simpa [Polynomial.derivative_map] using this

theorem bezout_power_add {Λ : Type} [CommRing Λ] {N : Λ} {G : Λ[X]} {a : ℕ} (h : ConstantInDerivativeIdeal (N ^ a) G)
    (b : ℕ) : ConstantInDerivativeIdeal (N ^ (a + b)) G := by
  unfold ConstantInDerivativeIdeal at *
  rw [pow_add, C_mul]
  exact Ideal.mul_mem_right _ _ h

theorem exists_common_sextic_bezout_power (rev : ReciprocalPresentation) (radical3 : DerivativeIdealPowerOfFiberwiseSeparable) (regular5 : SexticFamilyGeometry) :
    ∃ e : ℕ, ∀ t : ℤ, ConstantInDerivativeIdeal (sexticDegeneracyFactor t ^ e) (sexticFamily t) ∧ ConstantInDerivativeIdeal (sexticDegeneracyFactor t ^ e) (reflect 6 (sexticFamily t)) := by
  set N : ℤ[X] := 6 * X * (X + 1) * (3 * X - 1) * (X - 3) with hN
  have hNonzeroImp : ∀ (κ : Type) [Field κ] (ρ : ℤ[X] →+* κ), ρ N ≠ 0 →
      IsSplitEvenHyperellipticPolynomial 2 ((sexticFamily (X : ℤ[X])).map ρ) := by
    intro κ _ ρ hρ
    rw [map_sextic_family]
    have hRhoN : ρ N = 6 * (ρ X * (ρ X + 1) * (3 * ρ X - 1) * (ρ X - 3)) := by
      simp only [hN, map_mul, map_add, map_sub, map_ofNat, map_one]
      ring
    rw [hRhoN] at hρ
    exact (regular5 κ (ρ X) (left_ne_zero_of_mul hρ)).1 (right_ne_zero_of_mul hρ)
  obtain ⟨e₁, h₁⟩ := radical3 ℤ[X] (sexticFamily X) N fun κ _ ρ h => (hNonzeroImp κ ρ h).2.1
  obtain ⟨e₂, h₂⟩ := radical3 ℤ[X] (reflect 6 (sexticFamily X)) N fun κ _ ρ h => by
    rw [← reflect_map]
    exact (rev κ κ 2 _ (hNonzeroImp κ ρ h)).1
  refine ⟨e₁ + e₂, fun t => ?_⟩
  have hφ : Polynomial.evalRingHom t N = sexticDegeneracyFactor t := by simp [hN, sexticDegeneracyFactor]
  have hf : (sexticFamily (X : ℤ[X])).map (Polynomial.evalRingHom t) = sexticFamily t := by
    rw [map_sextic_family]; simp
  constructor
  · have := constant_in_derivative_ideal_map (Polynomial.evalRingHom t) (bezout_power_add h₁ e₂)
    rwa [map_pow, hφ, hf] at this
  · have := constant_in_derivative_ideal_map (Polynomial.evalRingHom t) (add_comm e₂ e₁ ▸ bezout_power_add h₂ e₁)
    rwa [map_pow, hφ, ← reflect_map, hf] at this

section valuation
variable {L : Type} [Field L] (O : ValuationSubring L)

theorem valuation_intCast_le_one9 (m : ℤ) : O.valuation (m : L) ≤ 1 :=
  (O.valuation_le_one_iff _).2 (intCast_mem O m)

theorem divisorial_bound_mono {D : Derivation ℤ L L} {x y η η' : L} (h : HasLogDerivativeValuationBound O D x y η')
    (hle : O.valuation η ≤ O.valuation η') : HasLogDerivativeValuationBound O D x y η := by
  obtain ⟨u, hu, h⟩ := h
  exact ⟨u, hu, hle.trans h⟩

theorem divisorial_bound_mul_integral {D : Derivation ℤ L L} {x y η c : L} (hc : c ∈ O) (h : HasLogDerivativeValuationBound O D x y η) :
    HasLogDerivativeValuationBound O D x y (c * η) := by
  refine divisorial_bound_mono O h ?_
  rw [map_mul]
  exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hc)

theorem valuation_mul_deriv_le_log_deriv (D : Derivation ℤ L L) {a u : L} (ha : a ∈ O) (hu : u ∈ O) :
    O.valuation (a * D u) ≤ O.valuation (D u / u) := by
  by_cases h0 : u = 0
  · simp [h0]
  · have : a * D u = (a * u) * (D u / u) := by field_simp
    rw [this, map_mul]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (mul_mem ha hu))

theorem divisorial_bound_of_two_derivatives (D : Derivation ℤ L L) {x y η a b u v : L} (ha : a ∈ O) (hb : b ∈ O)
    (hu : u ∈ O) (hWitness : v ∈ O) (huc : u ∈ Subfield.closure {x, y})
    (hvc : v ∈ Subfield.closure {x, y}) (h : η = a * D u + b * D v) : HasLogDerivativeValuationBound O D x y η := by
  rcases le_total (O.valuation (D u / u)) (O.valuation (D v / v)) with h1 | h1
  · refine ⟨v, hvc, ?_⟩
    rw [h]
    exact (Valuation.map_add _ _ _).trans
      (max_le ((valuation_mul_deriv_le_log_deriv O D ha hu).trans h1) (valuation_mul_deriv_le_log_deriv O D hb hWitness))
  · refine ⟨u, huc, ?_⟩
    rw [h]
    exact (Valuation.map_add _ _ _).trans
      (max_le (valuation_mul_deriv_le_log_deriv O D ha hu) ((valuation_mul_deriv_le_log_deriv O D hb hWitness).trans h1))

theorem valuation_six_mul_add_unit (hSixVal : O.valuation (6 : L) < 1) (m : ℤ) {s : L} (hs : O.valuation s = 1) :
    O.valuation (6 * (m : L) + s) = 1 := by
  rw [Valuation.map_add_eq_of_lt_right _ ?_, hs]
  rw [hs, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (valuation_intCast_le_one9 O m)) hSixVal

theorem valuation_scaled_sextic_factor (hSixVal : O.valuation (6 : L) < 1) (t : ℤ) (ht : t % 12 = 1) (e : ℕ) (w : L) :
    O.valuation (((48 ^ e : ℕ) : L) * w) = O.valuation (algebraMap ℤ L (sexticDegeneracyFactor t ^ e) * w) := by
  obtain ⟨k, rfl⟩ : ∃ k, t = 12 * k + 1 := ⟨t / 12, by omega⟩
  have hfac : sexticDegeneracyFactor (12 * k + 1) =
      48 * ((6 * (2 * k) + 1) * (6 * k + 1) * (6 * (3 * k) + 1) * (6 * k + -1)) := by
    unfold sexticDegeneracyFactor; ring
  have hValOne : O.valuation (1 : L) = 1 := map_one _
  have hValNegOne : O.valuation (-1 : L) = 1 := by rw [Valuation.map_neg, map_one]
  rw [algebraMap_int_eq, eq_intCast, hfac]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_add, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
    Nat.cast_pow, Nat.cast_ofNat, map_mul, map_pow]
  rw [show (6 : L) * (2 * (k : L)) = 6 * ((2 * k : ℤ) : L) by push_cast; ring,
    show (6 : L) * (3 * (k : L)) = 6 * ((3 * k : ℤ) : L) by push_cast; ring,
    valuation_six_mul_add_unit O hSixVal _ hValOne, valuation_six_mul_add_unit O hSixVal _ hValOne, valuation_six_mul_add_unit O hSixVal _ hValOne,
    valuation_six_mul_add_unit O hSixVal _ hValNegOne]
  simp

end valuation

section residue
variable {L : Type} [Field L] (O : ValuationSubring L)

theorem valuation_eq_one_iff_residue_ne_zero (w : O) : O.valuation (w : L) = 1 ↔ IsLocalRing.residue O w ≠ 0 := by
  rw [IsLocalRing.residue_ne_zero_iff_isUnit, O.valuation_eq_one_iff]

theorem valuation_lt_one_iff_residue_eq_zero2 (w : O) : O.valuation (w : L) < 1 ↔ IsLocalRing.residue O w = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff]

theorem valuation_intCast_eq_one_iff2 (m : ℤ) :
    O.valuation (m : L) = 1 ↔ (m : IsLocalRing.ResidueField O) ≠ 0 := by
  have := valuation_eq_one_iff_residue_ne_zero O (m : O)
  simpa using this

theorem valuation_intCast_lt_one_iff (m : ℤ) :
    O.valuation (m : L) < 1 ↔ (m : IsLocalRing.ResidueField O) = 0 := by
  have := valuation_lt_one_iff_residue_eq_zero2 O (m : O)
  simpa using this

theorem valuation_aeval_eq_one_iff (P : ℤ[X]) (w : O) :
    O.valuation (aeval (w : L) P) = 1 ↔
      (P.map (Int.castRingHom (IsLocalRing.ResidueField O))).eval
        (IsLocalRing.residue O w) ≠ 0 := by
  have h1 : aeval (w : L) P = ((aeval w P : O) : L) := by
    have := Polynomial.aeval_algebraMap_apply L w P
    exact this
  have h2 : IsLocalRing.residue O (aeval w P) =
      (P.map (Int.castRingHom _)).eval (IsLocalRing.residue O w) := by
    rw [aeval_def, Polynomial.hom_eval₂, eval_map]
    congr 1
  rw [h1, valuation_eq_one_iff_residue_ne_zero, h2]

end residue

theorem sextic_bound_at_places_over_six (res : ScaledDifferentialDecomposition) {L : Type} [Field L] (D : Derivation ℤ L L)
    (O : ValuationSubring L) (e : ℕ) (t : ℤ) (x y : L) (ht : t % 12 = 1) (hy : y ≠ 0)
    (hxy : y ^ 2 = aeval x (sexticFamily t))
    (hk : ConstantInDerivativeIdeal (sexticDegeneracyFactor t ^ e) (sexticFamily t) ∧ ConstantInDerivativeIdeal (sexticDegeneracyFactor t ^ e) (reflect 6 (sexticFamily t)))
    (hSixVal : O.valuation (6 : L) < 1) (p : ℤ[X]) (hp : p.natDegree + 1 ≤ 2) :
    HasLogDerivativeValuationBound O D x y (((48 ^ e : ℕ) : L) * (aeval x p / y * D x)) := by
  obtain ⟨a, ha, b, hb, u, hu, v, hWitness, huc, hvc, heq⟩ :=
    res ℤ L L D O 2 (sexticFamily t) p (sexticDegeneracyFactor t ^ e) x y (fun c => by simp [intCast_mem])
      (sextic_natDegree_le_six t) hp hk.1 hk.2 hy hxy
  have hDivisorial2 : HasLogDerivativeValuationBound O D x y (algebraMap ℤ L (sexticDegeneracyFactor t ^ e) * (aeval x p / y * D x)) := by
    refine divisorial_bound_of_two_derivatives O D ha hb hu hWitness huc hvc ?_
    rw [← smul_eq_mul a, ← smul_eq_mul b, ← heq, smul_eq_mul]
    ring
  exact divisorial_bound_mono O hDivisorial2 (valuation_scaled_sextic_factor O hSixVal t ht e _).le

theorem sextic_bounds_away_from_six (node2 : LogDerivativeBoundOfLocalUnitDerivative) (regular5 : SexticFamilyGeometry) (monomialLift : MonomialLiftOfResiduePowers) {L : Type} [Field L]
    (D : Derivation ℤ L L) (O : ValuationSubring L) (t : ℤ) (x y : L) (hy : y ≠ 0)
    (hxy : y ^ 2 = aeval x (sexticFamily t)) (hSixVal : O.valuation (6 : L) = 1) {c : L} (hc : c ∈ O) :
    HasLogDerivativeValuationBound O D x y (c * x / y * D x) ∧
      (O.valuation (t : L) = 1 → HasLogDerivativeValuationBound O D x y (c / y * D x)) := by
  have h2 : O.valuation (2 : L) = 1 := by
    refine le_antisymm ((O.valuation_le_one_iff _).2 (ofNat_mem O 2)) ?_
    calc (1 : _) = O.valuation (6 : L) := hSixVal.symm
      _ = O.valuation (2 : L) * O.valuation (3 : L) := by rw [← map_mul]; norm_num
      _ ≤ O.valuation (2 : L) :=
        mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (ofNat_mem O 3))
  have hSixNe : (6 : IsLocalRing.ResidueField O) ≠ 0 := by
    have := (valuation_intCast_eq_one_iff2 O 6).1 (by exact_mod_cast hSixVal)
    exact_mod_cast this
  have hSlotMap : sexticFamily (t : IsLocalRing.ResidueField O) =
      (sexticFamily t).map (Int.castRingHom (IsLocalRing.ResidueField O)) := by
    rw [map_sextic_family]; simp
  obtain ⟨-, hroots, hinf⟩ := regular5 _ (t : IsLocalRing.ResidueField O) hSixNe
  by_cases hx : x ∈ O
  · by_cases hDerivs : ∀ i ≤ 2, (derivative^[i] (sexticFamily (t : IsLocalRing.ResidueField O))).eval
        (IsLocalRing.residue O ⟨x, hx⟩) = 0
    · obtain ⟨hTRes, hx0⟩ := hroots _ hDerivs
      have htv : O.valuation (t : L) < 1 := (valuation_intCast_lt_one_iff O t).2 hTRes
      have hxv : O.valuation x < 1 := (valuation_lt_one_iff_residue_eq_zero2 O ⟨x, hx⟩).2 hx0
      have hcusp := monomialLift L D O t x y hy hxy hSixVal htv hxv
      refine ⟨?_, fun h => absurd h htv.ne⟩
      rw [show c * x / y * D x = c * (x / y * D x) by ring]
      exact divisorial_bound_mul_integral O hc hcusp
    · push Not at hDerivs
      obtain ⟨i, hi, hNonzero⟩ := hDerivs
      have hunit : O.valuation (aeval x (derivative^[i] (sexticFamily t))) = 1 := by
        rw [show x = ((⟨x, hx⟩ : O) : L) from rfl, valuation_aeval_eq_one_iff,
          ← iterate_derivative_map, ← hSlotMap]
        exact hNonzero
      have hKey := node2 L D O (sexticFamily t) x y hx hy hxy h2 ⟨i, hi, hunit⟩
      refine ⟨?_, fun _ => ?_⟩
      · rw [show c * x / y * D x = (c * x) * (1 / y * D x) by ring]
        exact divisorial_bound_mul_integral O (mul_mem hc hx) hKey
      · rw [show c / y * D x = c * (1 / y * D x) by ring]
        exact divisorial_bound_mul_integral O hc hKey
  · have hx0 : x ≠ 0 := fun h => hx (h ▸ zero_mem O)
    have hInvMem : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
    have hInvValLt : O.valuation x⁻¹ < 1 := by
      refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hInvMem) fun h => hx ?_
      rw [← O.valuation_le_one_iff, ← inv_inv x, map_inv₀, h, inv_one]
    have hResZero : IsLocalRing.residue O ⟨x⁻¹, hInvMem⟩ = 0 := (valuation_lt_one_iff_residue_eq_zero2 O ⟨x⁻¹, hInvMem⟩).1 hInvValLt
    have hY : (y / x ^ 3) ^ 2 = aeval x⁻¹ (reflect 6 (sexticFamily t)) := by
      let := invertibleOfNonzero hx0
      have := eval₂_reflect_mul_pow (algebraMap ℤ L) x 6 (sexticFamily t) (sextic_natDegree_le_six t)
      rw [invOf_eq_inv, ← aeval_def, ← aeval_def, ← hxy] at this
      rw [div_pow, ← this, ← pow_mul]
      exact mul_div_cancel_right₀ _ (pow_ne_zero _ hx0)
    obtain ⟨i, hi, hNonzero⟩ := hinf
    have hunit : O.valuation (aeval x⁻¹ (derivative^[i] (reflect 6 (sexticFamily t)))) = 1 := by
      rw [show x⁻¹ = ((⟨x⁻¹, hInvMem⟩ : O) : L) from rfl, valuation_aeval_eq_one_iff, hResZero,
        ← iterate_derivative_map, ← reflect_map, ← hSlotMap]
      exact hNonzero
    have hDivNe : y / x ^ 3 ≠ 0 := div_ne_zero hy (pow_ne_zero _ hx0)
    obtain ⟨u, hu, hle⟩ :=
      node2 L D O (reflect 6 (sexticFamily t)) x⁻¹ (y / x ^ 3) hInvMem hDivNe hY h2 ⟨i, hi, hunit⟩
    have hClosureLe : Subfield.closure {x⁻¹, y / x ^ 3} ≤ Subfield.closure {x, y} := by
      rw [Subfield.closure_le]
      rintro z (rfl | rfl)
      · exact inv_mem (Subfield.subset_closure (by simp))
      · exact div_mem (Subfield.subset_closure (by simp))
          (pow_mem (Subfield.subset_closure (by simp)) _)
    have hDerivEq : 1 / (y / x ^ 3) * D x⁻¹ = -(x / y * D x) := by
      rw [Derivation.leibniz_inv, smul_eq_mul]
      field_simp
    have hDivisorial2 : HasLogDerivativeValuationBound O D x y (x / y * D x) :=
      ⟨u, hClosureLe hu, by rw [← Valuation.map_neg, ← hDerivEq]; exact hle⟩
    refine ⟨?_, fun _ => ?_⟩
    · rw [show c * x / y * D x = c * (x / y * D x) by ring]
      exact divisorial_bound_mul_integral O hc hDivisorial2
    · rw [show c / y * D x = (c * x⁻¹) * (x / y * D x) by field_simp]
      exact divisorial_bound_mul_integral O (mul_mem hc hInvMem) hDivisorial2

end sextic_bounds_from_local_estimates

theorem sextic_bounds_from_local_estimates : SexticBoundsFromLocalEstimates := by
  intro rev radical3 res node2 regular5 monomialLift
  obtain ⟨e, hk⟩ := sextic_bounds_from_local_estimates.exists_common_sextic_bezout_power rev radical3 regular5
  refine ⟨48 ^ e, by positivity, fun t L _ D O x y ht hy hxy => ?_⟩
  have hR : ((48 ^ e : ℕ) : L) ∈ O := natCast_mem O _
  by_cases hSixVal : O.valuation (6 : L) < 1
  · refine ⟨?_, fun _ => ?_⟩
    · have := sextic_bounds_from_local_estimates.sextic_bound_at_places_over_six res D O e t x y ht hy hxy (hk t) hSixVal X (by simp)
      rw [aeval_X] at this
      rw [show ((48 ^ e : ℕ) : L) * x / y * D x = ((48 ^ e : ℕ) : L) * (x / y * D x) by ring]
      exact this
    · have := sextic_bounds_from_local_estimates.sextic_bound_at_places_over_six res D O e t x y ht hy hxy (hk t) hSixVal 1 (by simp)
      rw [map_one] at this
      rw [show ((48 ^ e : ℕ) : L) / y * D x = ((48 ^ e : ℕ) : L) * (1 / y * D x) by ring]
      exact this
  · have hValSix : O.valuation (6 : L) = 1 :=
      le_antisymm ((O.valuation_le_one_iff _).2 (ofNat_mem O 6)) (not_lt.1 hSixVal)
    exact sextic_bounds_from_local_estimates.sextic_bounds_away_from_six node2 regular5 monomialLift D O t x y hy hxy hValSix hR

end ArithmeticCore.MilnorWood2.Algebra3
