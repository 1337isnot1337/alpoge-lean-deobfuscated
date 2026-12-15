/- Reading edition
Shows that at a place prime to 6p, differences of Fricke function values at non-equivalent
p-torsion vectors at an elliptic point have valuation one, assuming supplied
Kronecker–Fricke inputs.
-/

module
public import P.Consequences.F.FrobeniusConditionAndFrickeInputsPart3
public import P.Consequences.E.EllipticFrickeOrbitSeparationPart3
import P.Consequences.S.ScaledFrickeValueIntegralityPart2
import P.Consequences.M.ModularInvariantPolynomialWrappersPart3

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma mulVec_map_mul {p : ℕ} (g h : SL(2, ℤ)) (b : Fin 2 → ZMod p) :
    ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec b) := by
  rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
  exact congrArg (· *ᵥ b) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private lemma exists_prime_det_matrix_fixing_point (c : ℕ) : ∃ (l : ℕ) (A : Matrix (Fin 2) (Fin 2) ℤ),
    l.Prime ∧ A.det = l ∧ IsMobiusTransform A (ellipticReferencePoint c) (ellipticReferencePoint c) := by
  by_cases hc : c = 0
  · refine ⟨3, !![1, -1; 1, 2], Nat.prime_three, by simp [Matrix.det_fin_two_of],
      by simp [Matrix.det_fin_two_of], ?_⟩
    have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    simp only [ellipticReferencePoint, hc, ↓reduceIte, UpperHalfPlane.coe_mk, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    apply Complex.ext <;> simp <;> nlinarith [h3]
  · refine ⟨2, !![1, -1; 1, 1], Nat.prime_two, by simp [Matrix.det_fin_two_of],
      by simp [Matrix.det_fin_two_of], ?_⟩
    simp only [ellipticReferencePoint, hc, ↓reduceIte, UpperHalfPlane.coe_I, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    apply Complex.ext <;> simp

private lemma is_integral_of_mem_cyclotomic_integers3 {p : ℕ} [Fact p.Prime] {y : ℂ}
    (hy : y ∈ cyclotomicIntegers p) : IsIntegral ℤ y := by
  have hle : cyclotomicIntegers p ≤ (integralClosure ℤ ℂ).toSubring := by
    unfold cyclotomicIntegers
    refine Subring.closure_le.2 (Set.singleton_subset_iff.2 ?_)
    have hPowBound8 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
        AddChar.map_zero_eq_one]
    show IsIntegral ℤ _
    refine ⟨Polynomial.X ^ p - Polynomial.C 1,
      Polynomial.monic_X_pow_sub_C 1 (Fact.out : p.Prime).ne_zero, ?_⟩
    simp [hPowBound8]
  exact hle hy

private lemma valuation_divisor_eq_one {M : Type} [Field M] [NumberField M] {p : ℕ}
    {w' : HeightOneSpectrum (𝓞 M)} (hw' : ((6 * p : ℕ) : 𝓞 M) ∉ w'.asIdeal) {n : ℕ}
    (hn : n ∣ 6 * p) : w'.valuation M (n : M) = 1 := by
  obtain ⟨k, hk⟩ := hn
  rw [← map_natCast (algebraMap (𝓞 M) M), HeightOneSpectrum.valuation_eq_one_iff_notMem]
  intro h
  exact hw' (by rw [hk, Nat.cast_mul]; exact w'.asIdeal.mul_mem_right _ h)

theorem valuation_fricke_difference_eq_one (hT : KroneckerFrickeInputs) {M : Type} [Field M]
    [NumberField M] (ιM : M →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 7 ≤ p)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : ((6 * p : ℕ) : 𝓞 M) ∉ w'.asIdeal) (c : ℕ)
    (g : SL(2, ℤ)) (Ξ : (Fin 2 → ZMod p) → M)
    (hXiSpec : ∀ v, v ≠ 0 → ιM (Ξ v) = frickeScale (ellipticFrickeIndex c) p *
      frickeFunction (ellipticFrickeIndex c) p v (g • ellipticReferencePoint c))
    (a b : Fin 2 → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ U : SL(2, ℤ), U • (g • ellipticReferencePoint c) = g • ellipticReferencePoint c →
      b ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a) :
    w'.valuation M (Ξ a - Ξ b) = 1 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set k := ellipticFrickeIndex c with hk
  set τ := ellipticReferencePoint c with hτ
  have hpre : ∀ v : Fin 2 → ZMod p, ∃ v', (g.1.map ((↑) : ℤ → ZMod p)).mulVec v' = v := fun v =>
    ⟨(g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec v, by rw [← mulVec_map_mul, mul_inv_cancel]; simp⟩
  obtain ⟨a', rfl⟩ := hpre a
  obtain ⟨b', rfl⟩ := hpre b
  have ha' : a' ≠ 0 := fun h => ha (by rw [h, Matrix.mulVec_zero])
  have hb' : b' ≠ 0 := fun h => hb (by rw [h, Matrix.mulVec_zero])
  have hab' : ∀ U ∈ ellipticStabilizer c, b' ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a' := by
    intro U hU hBasicOpenLe
    have hfix : (g * U * g⁻¹) • (g • τ) = g • τ := by
      rw [mul_smul, mul_smul, inv_smul_smul, (fixes_reference_iff_mem_stabilizer c U).2 hU]
    apply hab _ hfix
    rw [hBasicOpenLe]
    simp only [← mulVec_map_mul, inv_mul_cancel_right]
  obtain ⟨hNonzero, m, hm⟩ :=
    elliptic_fricke_orbit_separation exists_polynomial_in_j ha' hb' hab'
  have hMapXiA : ιM (Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec a')) =
      frickeScale k p * frickeFunction k p a' τ := by
    rw [hXiSpec _ ha, hT.frickeInvariant]
  have hMapXiB : ιM (Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec b')) =
      frickeScale k p * frickeFunction k p b' τ := by
    rw [hXiSpec _ hb, hT.frickeInvariant]
  obtain ⟨l, A, hl, hA, hATau⟩ := exists_prime_det_matrix_fixing_point c
  have hIntegralBound14 : IsIntegral ℤ (modularJ (g • τ)) := by
    rw [(hT.hReduction7.2 τ (g • τ)).2 ⟨g, rfl⟩ |>.symm]
    exact is_integral_j_of_prime_det_fixed hT hl hA hATau
  have hint : ∀ v, v ≠ 0 → w'.valuation M (Ξ v) ≤ 1 := by
    intro v hWitness
    have hC : IsIntegral ℤ (ιM.toIntAlgHom (Ξ v)) := by
      rw [RingHom.toIntAlgHom_apply, hXiSpec v hWitness]
      exact scaled_fricke_integral_of_j_integral hT k p hIntegralBound14 hWitness
    exact w'.valuation_le_one (K := M)
      (⟨Ξ v, (isIntegral_algHom_iff _ ιM.injective).1 hC⟩ : 𝓞 M)
  have hValSixPOne : w'.valuation M ((6 * p : ℕ) : M) = 1 := valuation_divisor_eq_one hw' dvd_rfl
  have hPlaceAux : w'.valuation M (frickeScale k p : M) = 1 := by
    rw [frickeScale, Nat.cast_pow, map_pow, show 12 * p = 2 * (6 * p) by ring, Nat.cast_mul,
      map_mul, valuation_divisor_eq_one hw' (Dvd.dvd.mul_right (by norm_num) p), hValSixPOne,
      one_mul, one_pow]
  set d : M := Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec b') -
    Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec a') with hd
  have hμ0 : ((frickeScale k p : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (by positivity))
  have hWNeZero : frickeFunction k p b' τ - frickeFunction k p a' τ ≠ 0 := sub_ne_zero.2 hNonzero
  have hImageEq14 : ιM d = frickeScale k p * (frickeFunction k p b' τ - frickeFunction k p a' τ) := by
    rw [hd, map_sub, hMapXiA, hMapXiB]
    ring
  have hdNonneg : d ≠ 0 := fun h => by
    have h' := hImageEq14
    rw [h, map_zero] at h'
    exact mul_ne_zero hμ0 hWNeZero h'.symm
  set y : M := (frickeScale k p : M) * ((6 * p : ℕ) : M) ^ m / d with hy
  have hIotaY2 : ιM y = (6 * p : ℂ) ^ m / (frickeFunction k p b' τ - frickeFunction k p a' τ) := by
    rw [hy, map_div₀, map_mul, map_pow, map_natCast, map_natCast, hImageEq14]
    push_cast
    field_simp
  have hyIntegral : IsIntegral ℤ (ιM y) := by
    have : Algebra.IsIntegral ℤ (cyclotomicIntegers p) := ⟨fun z =>
      (isIntegral_algHom_iff (cyclotomicIntegers p).subtype.toIntAlgHom Subtype.val_injective).1
        (is_integral_of_mem_cyclotomic_integers3 z.2)⟩
    rw [hIotaY2]
    exact isIntegral_trans _ hm
  have hy1 : w'.valuation M y ≤ 1 :=
    w'.valuation_le_one (K := M) (⟨y, (isIntegral_algHom_iff ιM.toIntAlgHom ιM.injective).1 hyIntegral⟩ : 𝓞 M)
  have hdy : d * y = (frickeScale k p : M) * ((6 * p : ℕ) : M) ^ m := by
    rw [hy, mul_div_cancel₀ _ hdNonneg]
  have hControl4 : 1 ≤ w'.valuation M d := by
    refine not_lt.1 fun hlt => ?_
    have h := congrArg (w'.valuation M) hdy
    rw [map_mul, map_mul, map_pow, hPlaceAux, hValSixPOne, one_pow, one_mul] at h
    exact (mul_lt_one_of_lt_of_le hlt hy1).ne h
  have hle : w'.valuation M d ≤ 1 :=
    ((w'.valuation M).map_sub _ _).trans (max_le (hint _ hb) (hint _ ha))
  rw [Valuation.map_sub_swap]
  exact le_antisymm hle hControl4

end ArithmeticResults
