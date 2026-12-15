/- Reading edition
Uses a polynomial representation hypothesis to separate Fricke values on distinct elliptic
stabilizer orbits and prove integrality of reciprocal differences after multiplication by
powers of 6p.
-/

module
public import P.Consequences.E.EllipticReferencePointStabilizersPart3
public import P.Consequences.S.ScaledReciprocalWpRatioIntegralityPart2
import P.Consequences.T.TorsionWeierstrassModularTransformationPart3
import P.Consequences.L.LatticeInvariantsAsEisensteinPart3
import P.Consequences.T.TorsionWeierstrassPSeparationPart3
import P.Consequences.M.ModularJAtEllipticFixedPointsPart3

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix ModularGroup
open scoped MatrixGroups

section Helpers

private lemma sl2_reduction_mul (p : ℕ) (g h : SL(2, ℤ)) :
    (g * h).1.map ((↑) : ℤ → ZMod p) = g.1.map (↑) * h.1.map (↑) := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private lemma mulVec_map_ne_zero3 (p : ℕ) (g : SL(2, ℤ)) {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec a ≠ 0 := by
  intro h
  apply ha
  have h' := congrArg ((g⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ ·) h
  simp only [mulVec_zero] at h'
  rwa [mulVec_mulVec, ← sl2_reduction_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
    Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec] at h'

private lemma sl2_reduction_neg_mul_vec (p : ℕ) (g : SL(2, ℤ)) (a : Fin 2 → ZMod p) :
    ((-g).1.map ((↑) : ℤ → ZMod p)).mulVec a = -((g.1.map ((↑) : ℤ → ZMod p)).mulVec a) := by
  rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.map_neg _ Int.cast_neg, Matrix.neg_mulVec]

private lemma sl2_reduction_one_mul_vec (p : ℕ) (a : Fin 2 → ZMod p) :
    ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec a = a := by
  rw [Matrix.SpecialLinearGroup.coe_one, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]

private lemma torsion_wp_stabilizer_transform {p c : ℕ} [Fact p.Prime] {U : SL(2, ℤ)} (hU : U ∈ ellipticStabilizer c)
    (a : Fin 2 → ZMod p) :
    torsionWeierstrassP p ((U.1.map ((↑) : ℤ → ZMod p)).mulVec a) (ellipticReferencePoint c) =
      automorphyFactor U (ellipticReferencePoint c) ^ 2 * torsionWeierstrassP p a (ellipticReferencePoint c) := by
  have h := torsion_wp_smul p U a (ellipticReferencePoint c)
  rwa [(fixes_reference_iff_mem_stabilizer c U).2 hU] at h

private lemma wp_ratio_integral_of_orbit_ne (hQLower : QExpansionPolynomialInJ) {p c : ℕ} [Fact p.Prime]
    {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ U ∈ ellipticStabilizer c, b ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a)
    (hj : modularJ (ellipticReferencePoint c) ∈ cyclotomicIntegers p) {U : SL(2, ℤ)}
    (hU : U ∈ ellipticStabilizer c) (hU' : -U ∈ ellipticStabilizer c) :
    torsionWeierstrassP p b (ellipticReferencePoint c) ≠
        torsionWeierstrassP p ((U.1.map ((↑) : ℤ → ZMod p)).mulVec a) (ellipticReferencePoint c) ∧
      ∃ m : ℕ, IsIntegral (cyclotomicIntegers p) ((p : ℂ) ^ m /
        wpDifferenceRatio p b ((U.1.map ((↑) : ℤ → ZMod p)).mulVec a) (ellipticReferencePoint c)) := by
  have h₀ := mulVec_map_ne_zero3 p U ha
  have h₁ := hab U hU
  have h₂ : b ≠ -((U.1.map ((↑) : ℤ → ZMod p)).mulVec a) := by
    rw [← sl2_reduction_neg_mul_vec]
    exact hab _ hU'
  exact ⟨torsionWeierstrassP_ne_of_ne_pm p _ _ hb h₀ h₁ h₂ _,
    exists_integral_p_pow_div_wp_ratio2 hQLower hb h₀ h₁ h₂ hj⟩

private lemma wp_difference_ratio_ne_zero {p : ℕ} {a b : Fin 2 → ZMod p} {τ : ℍ}
    (h : torsionWeierstrassP p b τ ≠ torsionWeierstrassP p a τ) : wpDifferenceRatio p b a τ ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (sub_ne_zero.2 h)) (pow_ne_zero _ (latticeDisc_ne_zero τ))

private lemma integral_inv_diff_of_twelfth_power {p : ℕ} [Fact p.Prime] {u v K W : ℂ} (c : ℕ)
    (hK : (6 : ℂ) ^ 48 = K * c) (hD : (u - v) ^ 12 = K * W) (hK0 : K ≠ 0) (hWNeZero : W ≠ 0) {m : ℕ}
    (hW : IsIntegral (cyclotomicIntegers p) ((p : ℂ) ^ m / W)) :
    u ≠ v ∧ ∃ n : ℕ, IsIntegral (cyclotomicIntegers p) ((6 * p : ℂ) ^ n / (u - v)) := by
  have hKW : K * W ≠ 0 := mul_ne_zero hK0 hWNeZero
  have hD0 : u - v ≠ 0 := fun h => hKW (by rw [← hD, h, zero_pow (by norm_num)])
  refine ⟨sub_ne_zero.1 hD0, m + 4, ?_⟩
  have hc : IsIntegral (cyclotomicIntegers p)
      (((c * 6 ^ (12 * m) * p ^ (11 * m + 48) : ℕ)) : ℂ) := by
    exact isIntegral_natCast (R := cyclotomicIntegers p) (B := ℂ) _
  refine IsIntegral.of_pow (n := 12) (by norm_num) ?_
  have e : ((6 * p : ℂ) ^ (m + 4) / (u - v)) ^ 12 =
      (((c * 6 ^ (12 * m) * p ^ (11 * m + 48) : ℕ)) : ℂ) * ((p : ℂ) ^ m / W) := by
    rw [div_pow, hD, mul_div_assoc', div_eq_div_iff hKW hWNeZero]
    push_cast
    linear_combination ((6 : ℂ) ^ (12 * m) * (p : ℂ) ^ (12 * m + 48) * W) * hK
  rw [e]
  exact hc.mul hW

end Helpers

private lemma fricke_orbit_separation_at_rho (hQLower : QExpansionPolynomialInJ) {p : ℕ} [Fact p.Prime]
    {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ U ∈ ellipticStabilizer 0, b ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a) :
    frickeFunction 2 p b (ellipticReferencePoint 0) ≠ frickeFunction 2 p a (ellipticReferencePoint 0) ∧
      ∃ m : ℕ, IsIntegral (cyclotomicIntegers p) ((6 * p : ℂ) ^ m /
        (frickeFunction 2 p b (ellipticReferencePoint 0) - frickeFunction 2 p a (ellipticReferencePoint 0))) := by
  have hj : modularJ (ellipticReferencePoint 0) ∈ cyclotomicIntegers p := by
    rw [elliptic_reference_zero_eq_rho, modular_j_rho_eq_zero]
    exact zero_mem _
  have h1 : (1 : SL(2, ℤ)) ∈ ellipticStabilizer 0 := one_mem_elliptic_stabilizer 0
  have hm1 : (-1 : SL(2, ℤ)) ∈ ellipticStabilizer 0 := by simp [ellipticStabilizer]
  have hR : S * T ∈ ellipticStabilizer 0 := by simp [ellipticStabilizer]
  have hR' : -(S * T) ∈ ellipticStabilizer 0 := by simp [ellipticStabilizer]
  have hQ : T⁻¹ * S ∈ ellipticStabilizer 0 := by simp [ellipticStabilizer]
  have hQ' : -(T⁻¹ * S) ∈ ellipticStabilizer 0 := by simp [ellipticStabilizer]
  obtain ⟨ω, hValueEq2⟩ : ∃ ω : ℂ, (ellipticReferencePoint 0 : ℂ) = ω := ⟨_, rfl⟩
  have hω : ω ^ 2 = -ω - 1 := by
    rw [← hValueEq2, elliptic_reference_zero_eq_rho]
    exact UpperHalfPlane.ρ_sq
  have hfR : automorphyFactor (S * T) (ellipticReferencePoint 0) = ω + 1 := by
    simp [automorphyFactor, ModularGroup.coe_S, ModularGroup.coe_T, hValueEq2]
  have hQAux5 : automorphyFactor (T⁻¹ * S) (ellipticReferencePoint 0) = ω := by
    simp [automorphyFactor, ModularGroup.coe_S, hValueEq2]
  have h4 : ω ^ 4 = ω := by linear_combination (ω * (ω - 1)) * hω
  have hOmega3 : ω - 1 ≠ 0 := by
    intro h
    have hMapAux4 := (ellipticReferencePoint 0).im_pos
    rw [← UpperHalfPlane.coe_im, hValueEq2, sub_eq_zero.1 h] at hMapAux4
    simp at hMapAux4
  have hcFour : latticeC4 (ellipticReferencePoint 0) = 0 := by
    have h := (lattice_invariants_smul (T⁻¹ * S) (ellipticReferencePoint 0)).1
    rw [(fixes_reference_iff_mem_stabilizer 0 _).2 hQ, hQAux5] at h
    have h' : (ω - 1) * latticeC4 (ellipticReferencePoint 0) = 0 := by
      linear_combination (-1 : ℂ) * h - latticeC4 (ellipticReferencePoint 0) * h4
    exact (mul_eq_zero.1 h').resolve_left hOmega3
  have hC : latticeC6 (ellipticReferencePoint 0) ^ 2 = -(1728 * latticeDiscriminant (ellipticReferencePoint 0)) := by
    simp only [latticeDiscriminant, hcFour]
    ring
  have hΔ := latticeDisc_ne_zero (ellipticReferencePoint 0)
  have hx1 := torsion_wp_stabilizer_transform (p := p) hR a
  rw [hfR, show (ω + 1) ^ 2 = ω by linear_combination hω] at hx1
  have hx2 := torsion_wp_stabilizer_transform (p := p) hQ a
  rw [hQAux5] at hx2
  obtain ⟨hne1, n1, hn1⟩ := wp_ratio_integral_of_orbit_ne hQLower ha hb hab hj h1 hm1
  obtain ⟨hne2, hFirstBound4, hn2⟩ := wp_ratio_integral_of_orbit_ne hQLower ha hb hab hj hR hR'
  obtain ⟨huThreeNeZero, sampleDegrees, hn3⟩ := wp_ratio_integral_of_orbit_ne hQLower ha hb hab hj hQ hQ'
  rw [sl2_reduction_one_mul_vec] at hne1 hn1
  have hW : IsIntegral (cyclotomicIntegers p) ((p : ℂ) ^ (n1 + hFirstBound4 + sampleDegrees) /
      (wpDifferenceRatio p b a (ellipticReferencePoint 0) *
        wpDifferenceRatio p b (((S * T).1.map ((↑) : ℤ → ZMod p)).mulVec a) (ellipticReferencePoint 0) *
        wpDifferenceRatio p b (((T⁻¹ * S).1.map ((↑) : ℤ → ZMod p)).mulVec a) (ellipticReferencePoint 0))) := by
    rw [pow_add, pow_add, mul_div_mul_comm, mul_div_mul_comm]
    exact (hn1.mul hn2).mul hn3
  have hWNeZero := mul_ne_zero (mul_ne_zero (wp_difference_ratio_ne_zero hne1)
    (wp_difference_ratio_ne_zero hne2)) (wp_difference_ratio_ne_zero huThreeNeZero)
  have hD : (frickeFunction 2 p b (ellipticReferencePoint 0) - frickeFunction 2 p a (ellipticReferencePoint 0)) ^ 12 =
      (1728 : ℂ) ^ 6 * (wpDifferenceRatio p b a (ellipticReferencePoint 0) *
        wpDifferenceRatio p b (((S * T).1.map ((↑) : ℤ → ZMod p)).mulVec a) (ellipticReferencePoint 0) *
        wpDifferenceRatio p b (((T⁻¹ * S).1.map ((↑) : ℤ → ZMod p)).mulVec a) (ellipticReferencePoint 0)) := by
    simp only [frickeFunction, wpDifferenceRatio, hx1, hx2]
    generalize torsionWeierstrassP p a (ellipticReferencePoint 0) = X
    generalize torsionWeierstrassP p b (ellipticReferencePoint 0) = Y
    generalize latticeC6 (ellipticReferencePoint 0) = C at hC ⊢
    generalize latticeDiscriminant (ellipticReferencePoint 0) = Δ at hC hΔ ⊢
    have hfac : (Y - X) * (Y - ω * X) * (Y - ω ^ 2 * X) = Y ^ 3 - X ^ 3 := by
      linear_combination (-X * Y ^ 2 + ω * X ^ 2 * Y - (ω - 1) * X ^ 3) * hω
    rw [show C * Y ^ 3 / Δ - C * X ^ 3 / Δ =
      C * ((Y - X) * (Y - ω * X) * (Y - ω ^ 2 * X)) / Δ by rw [hfac]; ring]
    rw [div_pow, mul_pow, show C ^ 12 = (C ^ 2) ^ 6 by ring, hC]
    generalize (1728 : ℂ) = k
    field_simp
  exact integral_inv_diff_of_twelfth_power (2 ^ 12 * 3 ^ 30) (by norm_num) hD (by norm_num) hWNeZero hW

private lemma fricke_orbit_separation_at_i (hQLower : QExpansionPolynomialInJ) {p : ℕ} [Fact p.Prime] {c : ℕ} (hc : c ≠ 0)
    {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ U ∈ ellipticStabilizer c, b ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a) :
    frickeFunction 1 p b (ellipticReferencePoint c) ≠ frickeFunction 1 p a (ellipticReferencePoint c) ∧
      ∃ m : ℕ, IsIntegral (cyclotomicIntegers p) ((6 * p : ℂ) ^ m /
        (frickeFunction 1 p b (ellipticReferencePoint c) - frickeFunction 1 p a (ellipticReferencePoint c))) := by
  have hPoint4 : ellipticReferencePoint c = UpperHalfPlane.I := by simp [ellipticReferencePoint, hc]
  have hj : modularJ (ellipticReferencePoint c) ∈ cyclotomicIntegers p := by
    rw [hPoint4, modular_j_I_eq_1728]
    exact_mod_cast natCast_mem (cyclotomicIntegers p) 1728
  have h1 : (1 : SL(2, ℤ)) ∈ ellipticStabilizer c := one_mem_elliptic_stabilizer c
  have hm1 : (-1 : SL(2, ℤ)) ∈ ellipticStabilizer c := by simp [ellipticStabilizer, hc]
  have hS : S ∈ ellipticStabilizer c := by simp [ellipticStabilizer, hc]
  have hS' : -S ∈ ellipticStabilizer c := by simp [ellipticStabilizer, hc]
  have hMapLe2 : automorphyFactor S (ellipticReferencePoint c) = Complex.I := by
    simp [automorphyFactor, ModularGroup.coe_S, hPoint4]
  have hISix : Complex.I ^ 6 = -1 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, Complex.I_sq]
    norm_num
  have hSixAux : latticeC6 (ellipticReferencePoint c) = 0 := by
    have h := (lattice_invariants_smul S (ellipticReferencePoint c)).2.1
    rw [(fixes_reference_iff_mem_stabilizer c _).2 hS, hMapLe2, hISix] at h
    linear_combination h / 2
  have hC : latticeC4 (ellipticReferencePoint c) ^ 3 = 1728 * latticeDiscriminant (ellipticReferencePoint c) := by
    simp only [latticeDiscriminant, hSixAux]
    ring
  have hΔ := latticeDisc_ne_zero (ellipticReferencePoint c)
  have hx1 := torsion_wp_stabilizer_transform (p := p) hS a
  rw [hMapLe2, Complex.I_sq] at hx1
  obtain ⟨hne1, n1, hn1⟩ := wp_ratio_integral_of_orbit_ne hQLower ha hb hab hj h1 hm1
  obtain ⟨hne2, hFirstBound4, hn2⟩ := wp_ratio_integral_of_orbit_ne hQLower ha hb hab hj hS hS'
  rw [sl2_reduction_one_mul_vec] at hne1 hn1
  have hW : IsIntegral (cyclotomicIntegers p) ((p : ℂ) ^ (n1 + hFirstBound4) /
      (wpDifferenceRatio p b a (ellipticReferencePoint c) *
        wpDifferenceRatio p b ((S.1.map ((↑) : ℤ → ZMod p)).mulVec a) (ellipticReferencePoint c))) := by
    rw [pow_add, mul_div_mul_comm]
    exact hn1.mul hn2
  have hWNeZero := mul_ne_zero (wp_difference_ratio_ne_zero hne1) (wp_difference_ratio_ne_zero hne2)
  have hD : (frickeFunction 1 p b (ellipticReferencePoint c) - frickeFunction 1 p a (ellipticReferencePoint c)) ^ 12 =
      (1728 : ℂ) ^ 8 * (wpDifferenceRatio p b a (ellipticReferencePoint c) *
        wpDifferenceRatio p b ((S.1.map ((↑) : ℤ → ZMod p)).mulVec a) (ellipticReferencePoint c)) := by
    simp only [frickeFunction, wpDifferenceRatio, hx1]
    generalize torsionWeierstrassP p a (ellipticReferencePoint c) = X
    generalize torsionWeierstrassP p b (ellipticReferencePoint c) = Y
    generalize latticeC4 (ellipticReferencePoint c) = C at hC ⊢
    generalize latticeDiscriminant (ellipticReferencePoint c) = Δ at hC hΔ ⊢
    rw [show C ^ 2 * Y ^ 2 / Δ - C ^ 2 * X ^ 2 / Δ =
      C ^ 2 * ((Y - X) * (Y - -1 * X)) / Δ by ring]
    rw [div_pow, mul_pow, show (C ^ 2) ^ 12 = (C ^ 3) ^ 8 by ring, hC]
    generalize (1728 : ℂ) = k
    field_simp
  exact integral_inv_diff_of_twelfth_power (3 ^ 24) (by norm_num) hD (by norm_num) hWNeZero hW

theorem elliptic_fricke_orbit_separation (hQLower : QExpansionPolynomialInJ) {p : ℕ}
    [Fact p.Prime] {c : ℕ} {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ U ∈ ellipticStabilizer c, b ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a) :
    frickeFunction (ellipticFrickeIndex c) p b (ellipticReferencePoint c) ≠ frickeFunction (ellipticFrickeIndex c) p a (ellipticReferencePoint c) ∧
      ∃ m : ℕ, IsIntegral (cyclotomicIntegers p) ((6 * p : ℂ) ^ m /
        (frickeFunction (ellipticFrickeIndex c) p b (ellipticReferencePoint c) -
          frickeFunction (ellipticFrickeIndex c) p a (ellipticReferencePoint c))) := by
  by_cases hc : c = 0
  · subst hc
    rw [show ellipticFrickeIndex 0 = 2 from rfl]
    exact fricke_orbit_separation_at_rho hQLower ha hb hab
  · rw [show ellipticFrickeIndex c = 1 by simp [ellipticFrickeIndex, hc]]
    exact fricke_orbit_separation_at_i hQLower hc ha hb hab

end ArithmeticResults
