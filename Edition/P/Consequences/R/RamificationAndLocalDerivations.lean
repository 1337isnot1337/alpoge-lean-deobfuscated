/- Reading edition
Relates uniformizer derivatives to ramification indices and establishes local derivative
estimates both at zeros of a squarefree polynomial and away from them.
-/

module
public import P.Consequences.E.EffectiveIntegralBasisReductions
public import P.Arithmetic.U.UniformizerExistenceProof
public import P.Arithmetic.U.UniformizerDifferentialSpan
public import P.Arithmetic.U.UniformizerDerivativeAtPolynomialPrime
public import P.Consequences.T.TraceDualityByClearingDenominators

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
namespace LocalDerivationEstimates

open Polynomial IntermediateField
open ArithmeticCore.forAllCurveFunctionFields (IsUniformizer TowerMatchesFrame ContainsConstants differentialRatio d_mem_uniformizer_span
  establish_uniformizer_derivative_bound)
open scoped IntermediateField.algebraAdjoinAdjoin

variable {F K : Type} [Field F] [Field K] [Algebra F K]

private theorem exists_uniformizer_generating_values [CharZero F] {s : K} (hs : Transcendental F s)
    [FiniteDimensional F⟮s⟯ K] {O : ValuationSubring K} (hO : ContainsConstants F K O) (hsMem : s ∈ O)
    (hx : ∃ x : K, x ∉ O) : ∃ π : K, IsUniformizer K O π ∧
      ∀ x : K, x ≠ 0 → ∃ a b : ℕ, O.valuation x * O.valuation π ^ b = O.valuation π ^ a := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  let A := Algebra.adjoin F ({s} : Set K)
  have : IsPrincipalIdealRing A := ArithmeticCore.forAllCurveFunctionFields.FiniteChartIntegralBasis.isPrincipalIdealRing_adjoin_transcendental hs
  let C := integralClosure A K
  have : IsDedekindDomain C := integralClosure.isDedekindDomain (A := A) (K := F⟮s⟯) (L := K)
  have : IsFractionRing C K :=
    integralClosure.isFractionRing_of_finite_extension (A := A) (K := F⟮s⟯) (L := K)
  have hConst : ∀ c : C, (c : K) ∈ O := fun c ↦
    (ArithmeticCore.forAllCurveFunctionFields.FiniteChartIntegralBasis.mem_finite_chart_iff_expansion s c).2 c.2 O hO hsMem
  let φ : C →+* O := (algebraMap C K).codRestrict O hConst
  let p : Ideal C := (IsLocalRing.maximalIdeal O).comap φ
  have hunit : ∀ c : C, c ∉ p → O.valuation (c : K) = 1 := fun c hc ↦ by
    have : IsUnit (φ c) := by
      simpa [p, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hc
    exact (O.valuation_eq_one_iff (φ c)).1 this
  have hp : p ≠ ⊥ := by
    intro hp
    obtain ⟨x, hXIntegral⟩ := hx
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := C) x
    apply hXIntegral
    have hNonneg6 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hDistSwap : b ∉ p := by rw [hp, Ideal.mem_bot]; exact hNonneg6
    rw [← O.valuation_le_one_iff, map_div₀,
      show O.valuation (algebraMap C K b) = 1 from hunit b hDistSwap, div_one]
    exact (O.valuation_le_one_iff _).2 (hConst a)
  let R := Localization.AtPrime p
  have : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain C hp R
  have hψ : ∀ y : p.primeCompl, IsUnit (φ y) := fun y ↦
    not_not.1 fun hn ↦ y.2 ((IsLocalRing.mem_maximalIdeal _).2 hn)
  let ψ : R →+* O := IsLocalization.lift hψ
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hPowBound8 : ∀ c : C, c ≠ 0 → ∃ n : ℕ, O.valuation (c : K) = O.valuation ((ψ ϖ : O) : K) ^ n := by
    intro c hc
    have hc' : algebraMap C R c ≠ 0 := fun h ↦ hc (IsLocalization.injective R
      p.primeCompl_le_nonZeroDivisors (by rw [h, map_zero]))
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc' hϖ
    have hφ : φ c = ψ (algebraMap C R c) := (IsLocalization.lift_eq hψ c).symm
    have hK : (c : K) = ((ψ u : O) : K) * ((ψ ϖ : O) : K) ^ n := by
      change ((φ c : O) : K) = _
      rw [hφ, hu, map_mul, map_pow]
      rfl
    refine ⟨n, ?_⟩
    rw [hK, map_mul, map_pow, (O.valuation_eq_one_iff _).1 ((u.isUnit).map ψ), one_mul]
  set π : K := ((ψ ϖ : O) : K)
  have hRatioBound : ∀ x : K, x ≠ 0 →
      ∃ a b : ℕ, O.valuation x * O.valuation π ^ b = O.valuation π ^ a := by
    intro x hx0
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := C) x
    have hNonneg6 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have ha0 : a ≠ 0 := by rintro rfl; exact hx0 (by rw [map_zero, zero_div])
    obtain ⟨m, hm⟩ := hPowBound8 a ha0
    obtain ⟨n, hn⟩ := hPowBound8 b hNonneg6
    have hvb : O.valuation (algebraMap C K b) ≠ 0 :=
      (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective C K)).2 hNonneg6)
    refine ⟨m, n, ?_⟩
    rw [map_div₀, ← show O.valuation (algebraMap C K b) = _ from hn, div_mul_cancel₀ _ hvb]
    exact hm
  obtain ⟨c, hcp, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  have hValLtOne9 : O.valuation (c : K) < 1 := (O.valuation_lt_one_iff (φ c)).1 hcp
  obtain ⟨n, hn⟩ := hPowBound8 c hc0
  have hGamma2 : O.valuation π ≤ 1 := (O.valuation_le_one_iff π).2 (ψ ϖ).2
  have hnNonneg : n ≠ 0 := by rintro rfl; rw [hn, pow_zero] at hValLtOne9; exact lt_irrefl _ hValLtOne9
  have hGamma : O.valuation π ≠ 0 := by
    intro h
    have hcLower2 : (c : K) ≠ 0 := fun h' ↦ hc0 (Subtype.ext h')
    rw [h, zero_pow hnNonneg] at hn
    exact hcLower2 ((map_eq_zero _).1 hn)
  have hlt : O.valuation π < 1 := lt_of_le_of_ne hGamma2 fun h ↦ by
    rw [hn, h, one_pow] at hValLtOne9; exact lt_irrefl _ hValLtOne9
  exact ⟨π, ArithmeticCore.forAllCurveFunctionFields.UniformizerExistence.isUniformizer_of_value_generation (ψ ϖ).2 hlt
    (fun h ↦ hGamma (by rw [h, map_zero])) hRatioBound, hRatioBound⟩

private theorem valuation_eq_pow_sub {O : ValuationSubring K} {π x : K} (hPiNeZero : π ≠ 0)
    (hlt : O.valuation π < 1) (hx : x ∈ O) {a b : ℕ}
    (hab : O.valuation x * O.valuation π ^ b = O.valuation π ^ a) :
    O.valuation x = O.valuation π ^ (a - b) := by
  have hNz2 : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr hPiNeZero
  have hba : b ≤ a := by
    by_contra h
    have h1 : O.valuation π ^ b < O.valuation π ^ a :=
      pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.mpr hNz2) hlt (not_le.mp h)
    have h2 : O.valuation x * O.valuation π ^ b ≤ O.valuation π ^ b :=
      mul_le_of_le_one_left' ((O.valuation_le_one_iff x).mpr hx)
    rw [hab] at h2
    exact absurd h2 (not_le.mpr h1)
  rw [← Nat.sub_add_cancel hba, pow_add] at hab
  exact mul_right_cancel₀ (pow_ne_zero _ hNz2) hab

private theorem valuation_nat_cast_eq_one2 [CharZero F] {O : ValuationSubring K} (hO : ContainsConstants F K O)
    {N : ℕ} (hN : N ≠ 0) : O.valuation (N : K) = 1 := by
  have hc : (N : K) = algebraMap F K (N : F) := (map_natCast _ _).symm
  rw [hc]
  refine ArithmeticCore.forAllCurveFunctionFields.UniformizerDerivativeBound.valuation_eq_one_of_unit
    ((_root_.map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hN)) (hO _) ?_
  rw [← map_inv₀]
  exact hO _

private theorem derivation_eq_directional_mul [CharZero F] {t : K} (ht : Transcendental F t)
    [FiniteDimensional F⟮t⟯ K] (D : Derivation F K K) {w : K}
    (hw : KaehlerDifferential.D F K w ≠ 0) (u : K) : D u = differentialRatio F K w u * D w := by
  rw [← D.liftKaehlerDifferential_comp_D u,
    ArithmeticCore.forAllCurveFunctionFields.UniformizerDerivativeBound.d_eq_directional_derivative_smul ht hw u, map_smul,
    D.liftKaehlerDifferential_comp_D, smul_eq_mul]

private theorem uniformizer_differential_ne_zero [CharZero F] {t : K} (ht : Transcendental F t)
    (hfin : FiniteDimensional F⟮t⟯ K) {O : ValuationSubring K} (hO : ContainsConstants F K O) {π : K}
    (hπ : IsUniformizer K O π) : KaehlerDifferential.D F K π ≠ 0 := by
  have hPiTrans := ArithmeticCore.forAllCurveFunctionFields.RegularDifferentialCriterion.uniformizer_transcendental3 hO hπ
  have := ArithmeticCore.forAllCurveFunctionFields.UniformizerDifferentialGeneration.finite_dimensional_adjoin_transcendental2 ht hfin hPiTrans
  exact (ArithmeticCore.forAllCurveFunctionFields.UniformizerDerivativeBound.parameter_differential_ne_zero_spans hPiTrans).1

private theorem exists_ramification_derivative_data [CharZero F] {t : K} (ht : Transcendental F t)
    (hfin : FiniteDimensional F⟮t⟯ K) (D : Derivation F K K) (hD : D t = 1) {p : F[X]}
    {O : ValuationSubring K} (hp : Irreducible p) (hO : TowerMatchesFrame F K t p O) {π : K}
    (hπ : IsUniformizer K O π) :
    ∃ (e : ℕ) (w : K), 0 < e ∧ w ∈ O ∧ O.valuation w = 1 ∧ aeval t p = π ^ e * w ∧
      O.valuation (D π) * O.valuation π ^ e = O.valuation π := by
  have hqPos2 : aeval t p ≠ 0 := fun h => ht ⟨p, hp.ne_zero, h⟩
  obtain ⟨m, w, hWMem3, hw1, hAux3⟩ :=
    ArithmeticCore.forAllCurveFunctionFields.UniformizerDerivativeBound.factor_of_truncInvSymPow_eq_zero hO hp hqPos2 hπ
  refine ⟨m + 1, w, m.succ_pos, hWMem3, hw1, hAux3, ?_⟩
  have hDNe := (ArithmeticCore.forAllCurveFunctionFields.UniformizerDerivativeBound.parameter_differential_ne_zero_spans (K := K) ht).1
  have hDPiNe : D π = differentialRatio F K t π := by
    rw [derivation_eq_directional_mul ht D hDNe π, hD, mul_one]
  have hPiNeZero : π ≠ 0 := hπ.2.1
  have hNz2 : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr hPiNeZero
  have hs0 : differentialRatio F K t π ≠ 0 := by
    intro h0
    apply uniformizer_differential_ne_zero ht hfin hO.1 hπ
    rw [ArithmeticCore.forAllCurveFunctionFields.UniformizerDerivativeBound.d_eq_directional_derivative_smul ht hDNe π, h0, zero_smul]
  obtain ⟨h1, h2⟩ := establish_uniformizer_derivative_bound d_mem_uniformizer_span F K t p O π ht hfin hp hO hπ
  have hXZero : differentialRatio F K t π * aeval t p / π ≠ 0 :=
    div_ne_zero (mul_ne_zero hs0 hqPos2) hPiNeZero
  have hX := ArithmeticCore.forAllCurveFunctionFields.UniformizerDerivativeBound.valuation_eq_one_of_unit hXZero h1 (by rwa [inv_div])
  rw [← hDPiNe, hAux3, map_div₀, map_mul, map_mul, map_pow, hw1, mul_one,
    div_eq_one_iff_eq hNz2] at hX
  exact hX

private theorem valuation_deriv_mul_pow_le [CharZero F] {t : K} (ht : Transcendental F t)
    (hfin : FiniteDimensional F⟮t⟯ K) (D : Derivation F K K) {O : ValuationSubring K}
    (hO : ContainsConstants F K O) {π : K} (hπ : IsUniformizer K O π) {e : ℕ}
    (hAux : O.valuation (D π) * O.valuation π ^ e = O.valuation π) {u : K} (hu : u ∈ O) :
    O.valuation (D u) * O.valuation π ^ e ≤ O.valuation π := by
  rw [derivation_eq_directional_mul ht D (uniformizer_differential_ne_zero ht hfin hO hπ) u, map_mul, mul_assoc, hAux]
  exact mul_le_of_le_one_left'
    ((O.valuation_le_one_iff _).mpr (d_mem_uniformizer_span F K t ht hfin O π hO hπ u hu))

private theorem derivation_mem_of_adjoin_generators (D : Derivation F K K) {S : Set K} {B : Subalgebra F K}
    (hSB : Algebra.adjoin F S ≤ B) (hD : ∀ s ∈ S, D s ∈ B) {x : K}
    (hx : x ∈ Algebra.adjoin F S) : D x ∈ B := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hD x hx
  | algebraMap c => rw [D.map_algebraMap]; exact B.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact B.add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact B.add_mem (B.mul_mem (hSB hx') hy) (B.mul_mem (hSB hy') hx)

private theorem bivariate_eval_mem_adjoin (t y : K) (A : F[X][X]) :
    A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y ∈ Algebra.adjoin F ({t, y} : Set K) := by
  rw [eval₂_eq_sum_range]
  refine Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ ?_
    (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _)
  exact Algebra.adjoin_mono (by simp) (aeval_mem_adjoin_singleton F t)

private theorem deriv_eval_sub_chain_mem_adjoin (D : Derivation F K K) {t : K} (hD : D t = 1) (y : K)
    (A : F[X][X]) :
    D (A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) -
      (derivative A).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y * D y ∈
        Algebra.adjoin F ({t, y} : Set K) := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval₂_add, derivative_add, eval₂_add, map_add]
    convert Subalgebra.add_mem _ hp hq using 1
    ring
  | monomial n c =>
    have h1 : D (aeval t c) = aeval t (derivative c) := by
      rw [Derivation.map_aeval, hD, smul_eq_mul, mul_one]
    have hmem : y ^ n * aeval t (derivative c) ∈ Algebra.adjoin F ({t, y} : Set K) :=
      Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _)
        (Algebra.adjoin_mono (by simp) (aeval_mem_adjoin_singleton F t))
    rw [eval₂_monomial, derivative_monomial, eval₂_monomial]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_natCast,
      Derivation.leibniz, Derivation.leibniz_pow, h1, smul_eq_mul, nsmul_eq_mul]
    convert hmem using 1
    ring

private theorem exists_polynomial_clearing_denominator {t y : K} (hfin : FiniteDimensional F⟮t⟯ K)
    (hScaledY : F⟮t, y⟯ = ⊤) (x : K) :
    ∃ b : F[X], b ≠ 0 ∧ aeval t b * x ∈ Algebra.adjoin F ({t, y} : Set K) := by
  have hyIntegral : IsIntegral F⟮t⟯ y := Algebra.IsIntegral.isIntegral y
  have hadj : ∀ b : F[X], aeval t b ∈ Algebra.adjoin F ({t, y} : Set K) := fun b =>
    Algebra.adjoin_mono (by simp) (aeval_mem_adjoin_singleton F t)
  have hx : x ∈ Algebra.adjoin F⟮t⟯ ({y} : Set K) := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hyIntegral.isAlgebraic, mem_toSubalgebra]
    have h : x ∈ (F⟮t⟯⟮y⟯).restrictScalars F := by
      rw [adjoin_simple_adjoin_simple, hScaledY]
      trivial
    exact h
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    rw [Set.mem_singleton_iff.mp hz]
    exact ⟨1, one_ne_zero, by rw [map_one, one_mul]; exact Algebra.subset_adjoin (by simp)⟩
  | algebraMap c =>
    obtain ⟨a, b, hab⟩ := (mem_adjoin_simple_iff F (c : K)).mp c.2
    rw [IntermediateField.algebraMap_apply, hab]
    by_cases hb : aeval t b = 0
    · refine ⟨1, one_ne_zero, ?_⟩
      rw [hb, div_zero, mul_zero]
      exact Subalgebra.zero_mem _
    · refine ⟨b, fun h => hb (by rw [h, map_zero]), ?_⟩
      rw [mul_div_cancel₀ _ hb]
      exact hadj a
  | add x₁ x₂ _ _ h₁ h₂ =>
    obtain ⟨b₁, hb₁, m₁⟩ := h₁
    obtain ⟨b₂, hb₂, m₂⟩ := h₂
    refine ⟨b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
    have he : aeval t (b₁ * b₂) * (x₁ + x₂) =
        aeval t b₂ * (aeval t b₁ * x₁) + aeval t b₁ * (aeval t b₂ * x₂) := by
      rw [map_mul]
      ring
    rw [he]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (hadj b₂) m₁)
      (Subalgebra.mul_mem _ (hadj b₁) m₂)
  | mul x₁ x₂ _ _ h₁ h₂ =>
    obtain ⟨b₁, hb₁, m₁⟩ := h₁
    obtain ⟨b₂, hb₂, m₂⟩ := h₂
    refine ⟨b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
    have he : aeval t (b₁ * b₂) * (x₁ * x₂) = (aeval t b₁ * x₁) * (aeval t b₂ * x₂) := by
      rw [map_mul]
      ring
    rw [he]
    exact Subalgebra.mul_mem _ m₁ m₂

private theorem ramification_index_le_finrank {t : K} (hfin : FiniteDimensional F⟮t⟯ K) {p : F[X]}
    {O : ValuationSubring K} (hp : Irreducible p) (hO : TowerMatchesFrame F K t p O)
    (hqPos2 : aeval t p ≠ 0) {π : K} (hπ : IsUniformizer K O π) {e : ℕ} {w : K}
    (hw1 : O.valuation w = 1) (hAux3 : aeval t p = π ^ e * w) :
    e ≤ Module.finrank F⟮t⟯ K := by
  classical
  obtain ⟨hPiMem, hPiNeZero, hiff⟩ := hπ
  have hlt : O.valuation π < 1 := (hiff π hPiMem).mpr ⟨1, O.one_mem, (mul_one π).symm⟩
  have hValPi : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr hPiNeZero
  have hvp : O.valuation (aeval t p) = O.valuation π ^ e := by
    rw [hAux3, map_mul, hw1, mul_one, map_pow]
  have hNonzero : ∀ (c d : F⟮t⟯) (i j : ℕ), c ≠ 0 → d ≠ 0 → i < j → j < e →
      O.valuation ((c : K) * π ^ i) ≠ O.valuation ((d : K) * π ^ j) := by
    intro c d i j hc hd hij hjProp heq
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hij
    have hdAux2 : (d : K) ≠ 0 := by exact_mod_cast hd
    have hQuotNeZero3 : ((c / d : F⟮t⟯) : K) ≠ 0 := by exact_mod_cast div_ne_zero hc hd
    have hsplit : O.valuation π ^ (i + m + 1) = O.valuation π ^ (m + 1) * O.valuation π ^ i := by
      rw [← pow_add]
      congr 1
      omega
    rw [map_mul, map_mul, map_pow, map_pow, hsplit, ← mul_assoc] at heq
    have hcd : O.valuation (c : K) = O.valuation π ^ (m + 1) * O.valuation (d : K) := by
      rw [mul_right_cancel₀ (pow_ne_zero i hValPi) heq, mul_comm]
    have hVal2 : O.valuation ((c / d : F⟮t⟯) : K) = O.valuation π ^ (m + 1) := by
      rw [IntermediateField.coe_div, map_div₀]
      exact div_eq_of_eq_mul ((Valuation.ne_zero_iff _).mpr hdAux2) hcd
    rcases ArithmeticCore.forAllCurveFunctionFields.UniformizerDerivativeBound.valuation_gap_on_parameter_field hO hp hqPos2 (SetLike.coe_mem _) hQuotNeZero3
      with h1 | h1
    · rw [hVal2] at h1
      exact absurd h1 (not_le.mpr (pow_lt_one₀ zero_le hlt (Nat.succ_ne_zero m)))
    · rw [hVal2, hvp] at h1
      exact absurd h1 (not_le.mpr
        (pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.mpr hValPi) hlt (by omega)))
  have hli : LinearIndependent F⟮t⟯ fun n : Fin e => π ^ (n : ℕ) := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    by_contra hgi
    have hsum' : ∑ n ∈ s, (g n : K) * π ^ (n : ℕ) = 0 := by
      simpa [Algebra.smul_def] using hsum
    rw [← Finset.sum_filter_of_ne (p := fun n => g n ≠ 0)
      (fun n _ hn h0 => hn (by simp [h0]))] at hsum'
    obtain ⟨j, hj, hmax⟩ := (s.filter fun n => g n ≠ 0).exists_max_image
      (fun n => O.valuation ((g n : K) * π ^ (n : ℕ))) ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
    have hGMul : g j ≠ 0 := (Finset.mem_filter.mp hj).2
    have heq := O.valuation.map_sum_eq_of_lt hj fun n hn => by
      obtain ⟨hn, hnj⟩ := Finset.mem_sdiff.mp hn
      have hgn : g n ≠ 0 := (Finset.mem_filter.mp hn).2
      have hnj : n ≠ j := by simpa using hnj
      refine lt_of_le_of_ne (hmax n hn) ?_
      rcases lt_or_gt_of_ne hnj with hl | hl
      · exact hNonzero _ _ _ _ hgn hGMul hl j.2
      · exact (hNonzero _ _ _ _ hGMul hgn hl n.2).symm
    rw [hsum', map_zero, eq_comm, Valuation.zero_iff] at heq
    exact mul_ne_zero (by exact_mod_cast hGMul) (pow_ne_zero _ hPiNeZero) heq
  simpa using hli.fintype_card_le_finrank

private theorem exists_irreducible_eval_lt_one {t : K} (hfin : FiniteDimensional F⟮t⟯ K)
    {O : ValuationSubring K} (hO : ContainsConstants F K O) (htMemO : t ∈ O) {x : K} (hx : x ∉ O) :
    ∃ p : F[X], Irreducible p ∧ O.valuation (aeval t p) < 1 := by
  by_contra h
  push Not at h
  exact hx (TraceDualCriterion.mem_valuation_ring_of_no_prime hfin hO htMemO (fun p hp => not_lt.mpr (h p hp)) x)

private theorem derivation_mem_of_discriminant_unit [CharZero F] {P : F[X][X]} {t y : K} {r : F[X]} (D : Derivation F K K)
    {k : ℕ} {O : ValuationSubring K} (hPm : importedIsModel P t y) (hMon : P.Monic) (hD : D t = 1)
    (hdisc : P.discr ∣ r ^ k) (hO : ContainsConstants F K O) (htMemO : t ∈ O)
    (hr1 : O.valuation (aeval t r) = 1) {f : K} (hf : f ∈ O) : D f ∈ O := by
  have ht := hPm.transcendental
  have hfin : FiniteDimensional F⟮t⟯ K :=
    Module.finite_of_finrank_pos (hPm.natDegree_eq ▸ hPm.natDegree_pos)
  by_cases imported_bound_spec : ∀ x : K, x ∈ O
  · exact imported_bound_spec _
  push Not at imported_bound_spec
  obtain ⟨x₀, hx₀⟩ := imported_bound_spec
  obtain ⟨p, hp, hLtIdx⟩ := exists_irreducible_eval_lt_one hfin hO htMemO hx₀
  have hPlace6 : TowerMatchesFrame F K t p O := ⟨hO, htMemO, hLtIdx⟩
  obtain ⟨π, hπ, hRatioBound⟩ := exists_uniformizer_generating_values ht hO htMemO ⟨x₀, hx₀⟩
  obtain ⟨e, w, he, hWMem3, hw1, hAux3, hAux⟩ := exists_ramification_derivative_data ht hfin D hD hp hPlace6 hπ
  have hDiffPiNe := uniformizer_differential_ne_zero ht hfin hO hπ
  have hPiNeZero : π ≠ 0 := hπ.2.1
  have hValLtOne10 : O.valuation π < 1 := (hπ.2.2 π hπ.1).mpr ⟨1, O.one_mem, (mul_one π).symm⟩
  have hNz2 : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr hPiNeZero
  suffices he1 : e = 1 by
    subst he1
    rw [pow_one] at hAux
    have hDPiNe : O.valuation (D π) = 1 := mul_right_cancel₀ hNz2 (hAux.trans (one_mul _).symm)
    rw [derivation_eq_directional_mul ht D hDiffPiNe f]
    exact mul_mem (d_mem_uniformizer_span F K t ht hfin O π hO hπ f hf)
      ((O.valuation_le_one_iff _).mp hDPiNe.le)
  obtain ⟨c, hc⟩ := hdisc
  have hCAux8 : aeval t c ∈ O := ArithmeticCore.forAllCurveFunctionFields.UniformizerDerivativeBound.aeval_mem hO htMemO c
  have hDeltaEval3 : aeval t P.discr ∈ O := ArithmeticCore.forAllCurveFunctionFields.UniformizerDerivativeBound.aeval_mem hO htMemO _
  have hDeltaOne : O.valuation (aeval t P.discr) = 1 := by
    have h := congrArg (fun g => O.valuation (aeval t g)) hc
    simp only [map_pow, map_mul, hr1, one_pow] at h
    refine le_antisymm ((O.valuation_le_one_iff _).mpr hDeltaEval3) ?_
    calc (1 : O.ValueGroup) = _ := h
      _ ≤ _ := mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr hCAux8)
  set φ := (aeval t : F[X] →ₐ[F] K).toRingHom with hφ
  have hY5 : y ∈ O := by
    let ψ : F[X] →+* O :=
      φ.codRestrict O (fun g => ArithmeticCore.forAllCurveFunctionFields.UniformizerDerivativeBound.aeval_mem hO htMemO g)
    have hint : IsIntegral O y := ⟨P.map ψ, hMon.map ψ, by rw [eval₂_map]; exact hPm.root⟩
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    rw [← hz]
    exact z.2
  let A : Subalgebra F K := { O.toSubring with algebraMap_mem' := hO }
  have hScaledY : Algebra.adjoin F ({t, y} : Set K) ≤ A :=
    Algebra.adjoin_le (Set.insert_subset_iff.mpr ⟨htMemO, Set.singleton_subset_iff.mpr hY5⟩)
  set u := (derivative P).eval₂ φ y with hu
  have hnd : 0 < P.natDegree := hPm.natDegree_pos
  obtain ⟨a, b, -, -, hab⟩ := exists_mul_add_mul_eq_C_resultant (m := P.natDegree)
    (n := P.natDegree - 1) P (derivative P) le_rfl (natDegree_derivative_le P) (Or.inl hnd.ne')
  rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp hnd), hMon.leadingCoeff, mul_one] at hab
  have hRealization := congrArg (eval₂ φ y) hab
  rw [eval₂_add, eval₂_mul, eval₂_mul, hPm.root, zero_mul, zero_add, eval₂_C] at hRealization
  have hbO : b.eval₂ φ y ∈ O := hScaledY (bivariate_eval_mem_adjoin t y b)
  have huMem2 : u ∈ O := hScaledY (bivariate_eval_mem_adjoin t y (derivative P))
  have hu1 : O.valuation u = 1 := by
    have h := congrArg O.valuation hRealization
    simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow, map_neg, map_one,
      Valuation.map_neg, one_pow, one_mul, hDeltaOne] at h
    refine le_antisymm ((O.valuation_le_one_iff _).mpr huMem2) ?_
    calc (1 : O.ValueGroup) = _ := h.symm
      _ ≤ _ := mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr hbO)
  have hu0 : u ≠ 0 := fun h => by rw [h, map_zero] at hu1; exact zero_ne_one hu1
  set B := Algebra.adjoin F ({t, y, u⁻¹} : Set K) with hB
  have hBSubset : ∀ z ∈ B, z ∈ O := by
    intro z hz
    have hle : B ≤ A := Algebra.adjoin_le (Set.insert_subset_iff.mpr ⟨htMemO,
      Set.insert_subset_iff.mpr ⟨hY5, Set.singleton_subset_iff.mpr
        ((O.valuation_le_one_iff _).mp (by rw [map_inv₀, hu1, inv_one]))⟩⟩)
    exact hle hz
  have hsub : Algebra.adjoin F ({t, y} : Set K) ≤ B :=
    Algebra.adjoin_mono (Set.insert_subset_insert (Set.singleton_subset_iff.mpr
      (Set.mem_insert _ _)))
  have huInvMem2 : u⁻¹ ∈ B := Algebra.subset_adjoin (by simp)
  have hDt : D t ∈ B := by rw [hD]; exact B.one_mem
  have hDyMem2 : D y ∈ B := by
    have h := deriv_eval_sub_chain_mem_adjoin D hD y P
    rw [hPm.root, map_zero, zero_sub] at h
    have he : D y = -u⁻¹ * -(u * D y) := by field_simp
    rw [he]
    exact B.mul_mem (B.neg_mem huInvMem2) (hsub h)
  have hDuMem : D u ∈ B := derivation_mem_of_adjoin_generators D hsub
    (fun s hs => by
      rcases hs with rfl | hs
      · exact hDt
      · rw [Set.mem_singleton_iff.mp hs]; exact hDyMem2)
    (bivariate_eval_mem_adjoin t y (derivative P))
  have hHeightSum : ∀ z ∈ B, D z ∈ B := fun z hz => derivation_mem_of_adjoin_generators D le_rfl
    (fun s hs => by
      rcases hs with rfl | rfl | hs
      · exact hDt
      · exact hDyMem2
      · rw [Set.mem_singleton_iff.mp hs, Derivation.leibniz_inv, smul_eq_mul]
        exact B.mul_mem (B.neg_mem (B.pow_mem huInvMem2 2)) hDuMem) hz
  have hValEq : ∀ N : ℕ, ∀ h ∈ B, O.valuation h = O.valuation π ^ N → e ∣ N := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro h hSizeBound3 hValH
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact dvd_zero e
    have hhNonneg2 : h ≠ 0 := by rintro rfl; rw [map_zero] at hValH; exact pow_ne_zero N hNz2 hValH.symm
    set g := h / π ^ N with hg
    have hIdentity3 : h = π ^ N * g := by rw [hg, mul_div_cancel₀ _ (pow_ne_zero N hPiNeZero)]
    have hg1 : O.valuation g = 1 := by
      rw [hg, map_div₀, hValH, map_pow, div_self (pow_ne_zero _ hNz2)]
    have hIntegralBound4 : g ∈ O := (O.valuation_le_one_iff _).mp hg1.le
    have hδ := d_mem_uniformizer_span F K t ht hfin O π hO hπ g hIntegralBound4
    have hDEstimate : D h = π ^ (N - 1) * D π * ((N : K) * g + π * differentialRatio F K π g) := by
      obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      rw [hIdentity3, Derivation.leibniz, Derivation.leibniz_pow, derivation_eq_directional_mul ht D hDiffPiNe g]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      push_cast
      ring
    have hN1 : O.valuation (N : K) = 1 := valuation_nat_cast_eq_one2 hO hN.ne'
    have hunit : O.valuation ((N : K) * g + π * differentialRatio F K π g) = 1 := by
      have hlt : O.valuation (π * differentialRatio F K π g) < O.valuation ((N : K) * g) := by
        rw [map_mul, map_mul, hN1, hg1, mul_one]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr hδ)) hValLtOne10
      rw [Valuation.map_add_eq_of_lt_left _ hlt, map_mul, hN1, hg1, mul_one]
    have hValEq3 : O.valuation (D h) * O.valuation π ^ e = O.valuation π ^ N := by
      rw [hDEstimate, map_mul, map_mul, hunit, mul_one, map_pow, mul_assoc, hAux, ← pow_succ,
        Nat.sub_add_cancel hN]
    have hDerivAux10 : D h ≠ 0 := fun h0 => by
      rw [h0, map_zero, zero_mul] at hValEq3; exact pow_ne_zero N hNz2 hValEq3.symm
    obtain ⟨a', b', hab'⟩ := hRatioBound (D h) hDerivAux10
    have hM := valuation_eq_pow_sub hPiNeZero hValLtOne10 (hBSubset _ (hHeightSum h hSizeBound3)) hab'
    rw [hM, ← pow_add] at hValEq3
    have hMN : a' - b' + e = N :=
      pow_right_injective₀ (zero_lt_iff.mpr hNz2) hValLtOne10.ne hValEq3
    rw [← hMN]
    exact dvd_add (ih (a' - b') (by omega) (D h) (hHeightSum h hSizeBound3) hM) dvd_rfl
  obtain ⟨scaleK, hbSq, hClearDenom2⟩ := exists_polynomial_clearing_denominator hfin hPm.adjoin_eq π
  obtain ⟨j, hj⟩ := ArithmeticCore.forAllCurveFunctionFields.UniformizerDerivativeBound.valuation_aeval_eq_prime_pow hPlace6 hp hbSq
  have hWitness : O.valuation (aeval t scaleK * π) = O.valuation π ^ (e * j + 1) := by
    rw [map_mul, hj, hAux3, map_mul, hw1, mul_one, map_pow, ← pow_mul, pow_succ]
  have hdvd := hValEq _ _ (hsub hClearDenom2) hWitness
  exact Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_mul_right e j)).mp hdvd)

private theorem exists_uniformizer_derivation_estimate [CharZero F] {P : F[X][X]} {t y : K} {r : F[X]} (D : Derivation F K K)
    {O : ValuationSubring K} (hPm : importedIsModel P t y) (hD : D t = 1) (hr : Squarefree r)
    (hO : ContainsConstants F K O) (htMemO : t ∈ O) (hStrictBound6 : O.valuation (aeval t r) < 1) :
    ∃ (e : ℕ) (π : K), 0 < e ∧ e ≤ P.natDegree ∧ π ≠ 0 ∧
      O.valuation π < 1 ∧ (∀ f : K, f ≠ 0 → ∃ m : ℤ, O.valuation f = O.valuation π ^ m) ∧
      O.valuation (aeval t r) = O.valuation π ^ e ∧
      ∀ (f : K) (m : ℤ), f ≠ 0 → O.valuation f = O.valuation π ^ m →
        O.valuation (aeval t r * D f - (m : K) / e * (aeval t (derivative r) * f)) <
          O.valuation f := by
  have ht := hPm.transcendental
  have hfin : FiniteDimensional F⟮t⟯ K :=
    Module.finite_of_finrank_pos (hPm.natDegree_eq ▸ hPm.natDegree_pos)
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hr0 : aeval t r ≠ 0 := fun h => ht ⟨r, hr.ne_zero, h⟩
  have hInvR : (aeval t r)⁻¹ ∉ O := by
    intro h
    rw [ArithmeticCore.forAllCurveFunctionFields.UniformizerDerivativeBound.valuation_eq_one_of_unit hr0
      (ArithmeticCore.forAllCurveFunctionFields.UniformizerDerivativeBound.aeval_mem hO htMemO r) h] at hStrictBound6
    exact lt_irrefl _ hStrictBound6
  obtain ⟨p, hp, hLtIdx⟩ := exists_irreducible_eval_lt_one hfin hO htMemO hInvR
  have hPlace6 : TowerMatchesFrame F K t p O := ⟨hO, htMemO, hLtIdx⟩
  have hpr : p ∣ r := by
    by_contra h
    rw [ArithmeticCore.forAllCurveFunctionFields.UniformizerDerivativeBound.valuation_aeval_eq_one hPlace6
      ((hp.coprime_iff_not_dvd).mpr h)] at hStrictBound6
    exact lt_irrefl _ hStrictBound6
  obtain ⟨s, rfl⟩ := hpr
  have hps : ¬ p ∣ s := fun ⟨q, hq⟩ => hp.not_isUnit (hr p ⟨q, by rw [hq]; ring⟩)
  have hs1 : O.valuation (aeval t s) = 1 :=
    ArithmeticCore.forAllCurveFunctionFields.UniformizerDerivativeBound.valuation_aeval_eq_one hPlace6 ((hp.coprime_iff_not_dvd).mpr hps)
  have hsMem : aeval t s ∈ O := ArithmeticCore.forAllCurveFunctionFields.UniformizerDerivativeBound.aeval_mem hO htMemO s
  obtain ⟨π, hπ, hRatioBound⟩ := exists_uniformizer_generating_values ht hO htMemO ⟨_, hInvR⟩
  obtain ⟨e, w, he, hWMem3, hw1, hAux3, hAux⟩ := exists_ramification_derivative_data ht hfin D hD hp hPlace6 hπ
  have hPiNeZero : π ≠ 0 := hπ.2.1
  have hValLtOne10 : O.valuation π < 1 := (hπ.2.2 π hπ.1).mpr ⟨1, O.one_mem, (mul_one π).symm⟩
  have hNz2 : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr hPiNeZero
  set W := w * aeval t s with hW
  have hRhoLeTheta : aeval t (p * s) = π ^ e * W := by rw [map_mul, hAux3, hW]; ring
  have hAux6 : O.valuation W = 1 := by rw [hW, map_mul, hw1, hs1, one_mul]
  have hWIntegral2 : W ∈ O := mul_mem hWMem3 hsMem
  refine ⟨e, π, he, ?_, hPiNeZero, hValLtOne10, ?_, ?_, ?_⟩
  · rw [hPm.natDegree_eq]
    exact ramification_index_le_finrank hfin hp hPlace6 (fun h => ht ⟨p, hp.ne_zero, h⟩) hπ hw1 hAux3
  · intro f hf
    obtain ⟨a, b, hab⟩ := hRatioBound f hf
    refine ⟨a - b, ?_⟩
    rw [zpow_sub₀ hNz2, zpow_natCast, zpow_natCast, eq_div_iff (pow_ne_zero _ hNz2)]
    exact hab
  · rw [hRhoLeTheta, map_mul, hAux6, mul_one, map_pow]
  · intro f m hf hvf
    have hB0 : π ^ m ≠ 0 := zpow_ne_zero m hPiNeZero
    set g := f / π ^ m with hg
    have hfg : f = π ^ m * g := by rw [hg, mul_div_cancel₀ _ hB0]
    have hg1 : O.valuation g = 1 := by
      rw [hg, map_div₀, hvf, map_zpow₀, div_self (zpow_ne_zero _ hNz2)]
    have hIntegralBound4 : g ∈ O := (O.valuation_le_one_iff _).mp hg1.le
    have hr' : aeval t (derivative (p * s)) = D (aeval t (p * s)) := by
      rw [Derivation.map_aeval, hD, smul_eq_mul, mul_one]
    have hHeightSum : D (π ^ m) = (m : K) * (π ^ m * π⁻¹) * D π := by
      rw [Derivation.leibniz_zpow, zpow_sub_one₀ hPiNeZero, zsmul_eq_mul, smul_eq_mul]
      ring
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    have he0 : ((e' + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr e'.succ_ne_zero
    set cm : K := (m : K) / ((e' + 1 : ℕ) : K) with hExpFactor
    have hDerivIdentity : aeval t (p * s) * D f - cm * (aeval t (derivative (p * s)) * f) =
        π ^ m * (W * (π ^ (e' + 1) * D g) - cm * g * (π ^ (e' + 1) * D W)) := by
      rw [hr', hRhoLeTheta, hfg, Derivation.leibniz, hHeightSum, Derivation.leibniz, Derivation.leibniz_pow,
        hExpFactor]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      field_simp
      push_cast
      ring
    have hCmMem : cm ∈ O := by
      have : cm = algebraMap F K ((m : F) / ((e' + 1 : ℕ) : F)) := by
        rw [hExpFactor, map_div₀, map_intCast, map_natCast]
      rw [this]
      exact hO _
    have hStrict3 : O.valuation (W * (π ^ (e' + 1) * D g) - cm * g * (π ^ (e' + 1) * D W)) < 1 := by
      have hPointwiseLe := valuation_deriv_mul_pow_le ht hfin D hO hπ hAux hIntegralBound4
      have hPowerEstimate := valuation_deriv_mul_pow_le ht hfin D hO hπ hAux hWIntegral2
      refine Valuation.map_sub_lt _ ?_ ?_
      · rw [Valuation.map_mul O.valuation W, hAux6, one_mul, map_mul, map_pow, mul_comm]
        exact lt_of_le_of_lt hPointwiseLe hValLtOne10
      · rw [map_mul, map_mul, map_mul, map_pow, hg1, mul_one, mul_comm (O.valuation π ^ (e' + 1))]
        exact lt_of_le_of_lt ((mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr hCmMem)).trans
          hPowerEstimate) hValLtOne10
    rw [hDerivIdentity, map_mul, map_zpow₀, ← hvf]
    have hfNeZero2 : O.valuation f ≠ 0 := (Valuation.ne_zero_iff _).mpr hf
    exact mul_lt_of_lt_one_right (zero_lt_iff.mpr hfNeZero2) hStrict3

end LocalDerivationEstimates

open LocalDerivationEstimates in
public theorem local_derivation_estimates : LocalDerivativeFromTraceDual := by
  intro _ F K _ _ _ _ P t y r D k O _ hPm hMon hD hr hdisc hO htMemO
  exact ⟨fun h1 f hf => derivation_mem_of_discriminant_unit D hPm hMon hD hdisc hO htMemO h1 hf,
    fun hlt => exists_uniformizer_derivation_estimate D hPm hD hr hO htMemO hlt⟩

end ArithmeticResults.Curves2
