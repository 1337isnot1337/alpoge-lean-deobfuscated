/- Reading edition
Uses a valuation on which Galois acts nearly trivially to show that eigenvalue exponents
of eigenvectors scale with their valuations. This local data is assembled for compatible
torsion bases of two curves.
-/

module
public import P.Consequences.B.BalancedBinomialTruncationValuationsPart2
public import P.Consequences.F.FrickeFunctionStatementsDuplicatePart2
public import P.Consequences.Q.QExpansionPolynomialInJStatementsPart3
public import P.Consequences.R.RamificationSumOverPrimesAbovePart3
public import P.Consequences.I.InertiaLiftToAlgebraicallyClosedFieldPart3
public import P.Consequences.F.FrickeParameterValuationConstruction
public import P.Consequences.S.SignedUnipotentInertiaAction
public import P.Consequences.T.TorsionPairValuationThresholdLargePrimePart2

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma is_primitive_root_std_add_char_one (p : ℕ) [Fact p.Prime] :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) p := by
  have hCharPow : ∀ l : ℕ, (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  refine IsPrimitiveRoot.iff_def _ _ |>.2 ⟨?_, fun l hl => ?_⟩
  · rw [hCharPow, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · rw [hCharPow, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).1 (ZMod.injective_stdAddChar hl)

private lemma exists_cyclotomic_embedding {L : Type} [Field L] {p : ℕ} [Fact p.Prime] {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) : ∃ κ : cyclotomicIntegers p →+* L, ∀ z, ι (κ z) = z := by
  have hι : IsPrimitiveRoot (ι ζ) p := hζ.map_of_injective ι.injective
  obtain ⟨i, -, hi⟩ := hι.eq_pow_of_pow_eq_one (is_primitive_root_std_add_char_one p).pow_eq_one
  have hle : cyclotomicIntegers p ≤ ι.range := by
    refine Subring.closure_le.2 ?_
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    exact ⟨ζ ^ i, by rw [map_pow, hi, hz]⟩
  let e : L ≃+* ι.range := RingEquiv.ofBijective ι.rangeRestrict
    ⟨fun a b h => ι.injective (congrArg Subtype.val h), ι.rangeRestrict_surjective⟩
  refine ⟨e.symm.toRingHom.comp (Subring.inclusion hle), fun z => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (Subring.inclusion hle z))

private lemma valuation_root_of_unity_eq_zero {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    {p : ℕ} (hp : 0 < p) {ω : Ω} (hω : ω ^ p = 1) : ν ω = 0 := by
  have hOmegaNe5 : ω ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne'] at hω
    exact zero_ne_one hω
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff ν).2 hOmegaNe5)
  have h := congrArg ν hω
  rw [AddValuation.map_pow, AddValuation.map_one, ← hc, ← WithTop.coe_nsmul] at h
  have h' : (p : ℝ) * c = 0 := by
    rw [← nsmul_eq_mul]
    exact_mod_cast h
  rw [← hc, (mul_eq_zero.1 h').resolve_left (by exact_mod_cast hp.ne'), WithTop.coe_zero]

private lemma root_eq_one_of_add_valuation_sub_one_pos {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ)) {p : ℕ}
    (hν : ν (p : Ω) = 0) {η : Ω} (hη : η ^ p = 1) (h : 0 < ν (η - 1)) : η = 1 := by
  by_contra hNonzero
  have hsum : ∑ i ∈ Finset.range p, η ^ i = 0 := by
    have := geom_sum_mul η p
    rw [hη, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hNonzero)
  have hValNonneg : (0 : WithTop ℝ) ≤ ν η := by
    have := AddValuation.map_add ν (η - 1) 1
    rw [sub_add_cancel, AddValuation.map_one] at this
    exact le_trans (le_min h.le le_rfl) this
  have hValLe : ∀ i ∈ Finset.range p, ν (η - 1) ≤ ν (η ^ i - 1) := by
    intro i _
    rw [← geom_sum_mul η i, AddValuation.map_mul]
    have : (0 : WithTop ℝ) ≤ ν (∑ j ∈ Finset.range i, η ^ j) :=
      AddValuation.map_le_sum ν fun j _ => by
        rw [AddValuation.map_pow]
        exact nsmul_nonneg hValNonneg j
    exact le_add_of_nonneg_left this
  have hSumEq : ∑ i ∈ Finset.range p, (η ^ i - 1) = -(p : Ω) := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      zero_sub]
  have hle := AddValuation.map_le_sum ν hValLe
  rw [hSumEq, AddValuation.map_neg, hν] at hle
  exact absurd (lt_of_lt_of_le h hle) (lt_irrefl _)

private lemma galois_eigenvalue_ratio_eq {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    (σ' : Ω ≃+* Ω) (hσ : ∀ z, 0 ≤ ν z → 0 < ν (σ' z - z)) {p : ℕ} [Fact p.Prime]
    (hν : ν (p : Ω) = 0) {ω : Ω} (hω : IsPrimitiveRoot ω p) {x₁ x₂ : Ω} {n₁ n₂ : ℕ} {l : ℝ}
    (hx₁ : ν x₁ = ((l * n₁ : ℝ) : WithTop ℝ)) (hx₂ : ν x₂ = ((l * n₂ : ℝ) : WithTop ℝ))
    {c₁ c₂ : ZMod p} (h₁ : σ' x₁ = ω ^ c₁.val * x₁) (h₂ : σ' x₂ = ω ^ c₂.val * x₂) :
    c₁ * n₂ = c₂ * n₁ := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hx2NeZero : x₂ ≠ 0 := by
    intro h
    rw [h, AddValuation.map_zero] at hx₂
    exact WithTop.top_ne_coe hx₂
  have hOmegaNe5 : ω ≠ 0 := hω.ne_zero hp.ne'
  set y := x₁ ^ n₂ * (x₂ ^ n₁)⁻¹ with hyDef
  have hy : ν y = 0 := by
    have hx1NeZero : x₁ ≠ 0 := by
      intro h
      rw [h, AddValuation.map_zero] at hx₁
      exact WithTop.top_ne_coe hx₁
    have hy0 : y ≠ 0 := mul_ne_zero (pow_ne_zero _ hx1NeZero) (inv_ne_zero (pow_ne_zero _ hx2NeZero))
    have hmul : ν y + ν (x₂ ^ n₁) = ν (x₁ ^ n₂) := by
      rw [← AddValuation.map_mul, hyDef, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hx2NeZero),
        mul_one]
    rw [AddValuation.map_pow, AddValuation.map_pow, hx₁, hx₂, ← WithTop.coe_nsmul,
      ← WithTop.coe_nsmul, nsmul_eq_mul, nsmul_eq_mul] at hmul
    obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff ν).2 hy0)
    rw [← hd, ← WithTop.coe_add, WithTop.coe_eq_coe] at hmul
    rw [← hd, WithTop.coe_eq_zero]
    linear_combination hmul
  set η := ω ^ (c₁.val * n₂) * (ω ^ (c₂.val * n₁))⁻¹ with hEtaDef2
  have hSigmaSub : σ' y - y = (η - 1) * y := by
    rw [hyDef, hEtaDef2, map_mul, map_inv₀, map_pow, map_pow, h₁, h₂]
    field_simp
    ring
  have hpos := hσ y (le_of_eq hy.symm)
  rw [hSigmaSub, AddValuation.map_mul, hy, add_zero] at hpos
  have hEtaPow : η ^ p = 1 := by
    rw [hEtaDef2, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm _ p, mul_comm _ p, pow_mul ω p,
      pow_mul ω p, hω.pow_eq_one, one_pow, one_pow, inv_one, mul_one]
  have hEtaIdent := root_eq_one_of_add_valuation_sub_one_pos ν hν hEtaPow hpos
  rw [hEtaDef2, mul_inv_eq_one₀ (pow_ne_zero _ hOmegaNe5)] at hEtaIdent
  have hdvd : p ∣ c₁.val * n₂ + (p - 1) * (c₂.val * n₁) := by
    have hb : c₂.val * n₁ + (p - 1) * (c₂.val * n₁) = p * (c₂.val * n₁) := by
      calc c₂.val * n₁ + (p - 1) * (c₂.val * n₁) = (1 + (p - 1)) * (c₂.val * n₁) := by ring
        _ = p * (c₂.val * n₁) := by rw [Nat.add_sub_cancel' hp]
    rw [← hω.pow_eq_one_iff_dvd, pow_add, hEtaIdent, ← pow_add, hb, pow_mul, hω.pow_eq_one, one_pow]
  have h0 := (ZMod.natCast_eq_zero_iff _ p).2 hdvd
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp, ZMod.natCast_self,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Nat.cast_one] at h0
  linear_combination h0

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

omit [FiniteDimensional F L] [IsGalois F L] in
private lemma valuation_p_eq_zero_above {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)}
    (hwv : LiesAbovePrime2 w v) {p : ℕ} (hp : p ≠ 0) (hOrdZero3 : projectiveVanishingOrder v (6 * p : F) = 0) {Ω : Type}
    [Field Ω] [Algebra L Ω] (ν : AddValuation Ω (WithTop ℝ))
    (hν : ∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((projectiveVanishingOrder w y : ℝ) : WithTop ℝ)) :
    ν (p : Ω) = 0 := by
  have hVal6p : v.valuation F (6 * p : F) = 1 := by
    have hNonzero : v.valuation F (6 * p : F) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 hp)
    unfold projectiveVanishingOrder at hOrdZero3
    rw [← WithZero.exp_log hNonzero, neg_eq_zero.1 hOrdZero3, WithZero.exp_zero]
  have hn : ∀ n : ℕ, v.valuation F (n : F) ≤ 1 := fun n => by
    exact_mod_cast v.valuation_le_one (K := F) (n : 𝓞 F)
  have hSixVal : v.valuation F (6 : F) ≤ 1 := by simpa using hn 6
  have hPVal : v.valuation F (p : F) = 1 := by
    refine le_antisymm (hn p) (not_lt.1 fun hlt => ?_)
    have := mul_lt_one_of_lt_of_le hlt hSixVal
    rw [← map_mul, show (p : F) * 6 = 6 * p by ring, hVal6p] at this
    exact lt_irrefl _ this
  have hPOrderF : projectiveVanishingOrder v (p : F) = 0 := by
    unfold projectiveVanishingOrder
    rw [hPVal, WithZero.log_one, neg_zero]
  have hPOrderL : projectiveVanishingOrder w (p : L) = 0 := by
    have := vanishing_order_algebraMap_eq_mul_ramification hwv (p : F)
    rwa [map_natCast, hPOrderF, mul_zero] at this
  have := hν (p : L) (Nat.cast_ne_zero.2 hp)
  rwa [map_natCast, hPOrderL, Int.cast_zero, WithTop.coe_zero] at this

theorem compatible_torsion_bases_valuation_data
    (hFrickeInv : frickeInvariance) (hFrickeExp : frickeIntegralExpansion) (hFrickeAux : frickeGaloisAction) (hFrickeRel : frickeRelations)
    (hWpUnits : wpDifferenceUnits) (hOrbitPoly : orbitPolynomialIntegral) (hRigidity5 : matrixAgreementRigidity) (hJSurj : jSurjectiveOrbits)
    (hJRamification : jRamificationOrder) (hIndexJ : latticeJEqJ) (hPuiseux : puiseuxRootBound) (hQExpPoly : QExpansionPolynomialInJ)
    (hSymmPoly : SymmetricFunctionsPolynomialInJ) (hTwoVarQExp : TwoVariableQExpansionPolynomialInJ)
    {W₁ W₂ : WeierstrassCurve F} (hΔ₁ : W₁.Δ ≠ 0) (hDiscTwo : W₂.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P₁ : CompatibleTorsionBasis F L W₁ p ι ζ)
    (P₂ : CompatibleTorsionBasis F L W₂ p ι ζ) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → cyclotomicIntegers p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomicIntegers p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : ModularExpansionData t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ρ : L) (hρ : ι ρ = R ψ P₁.τ P₂.τ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : LiesAbovePrime2 w v)
    (hOrdZero3 : projectiveVanishingOrder v (6 * p : F) = 0)
    (h₁ : 0 < -projectiveVanishingOrder v (jInv2 W₁) ∧ -projectiveVanishingOrder v (jInv2 W₁) < p)
    (h₂ : 0 < -projectiveVanishingOrder v (jInv2 W₂) ∧ -projectiveVanishingOrder v (jInv2 W₂) < p)
    (σ : L ≃ₐ[F] L) (M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hσ : IsInertiaAt2 w σ)
    (hM₁ : RepresentsTorsionAction P₁.e σ M₁) (hM₂ : RepresentsTorsionAction P₂.e σ M₂) (Λ : ℝ) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra L Ω) (ν : AddValuation Ω (WithTop ℝ))
      (κ : cyclotomicIntegers p →+* Ω) (x₁ x₂ : Ω) (g₁ g₂ : Matrix (Fin 2) (Fin 2) (ZMod p))
      (ε₁ ε₂ r₁ r₂ : ZMod p) (D₀ : ℕ),
      (∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((projectiveVanishingOrder w y : ℝ) : WithTop ℝ)) ∧
      (∀ z, (0 : WithTop ℝ) ≤ ν (κ z)) ∧
      ν x₁ = (((relativeRamificationIndex (F := F) w : ℝ) * (-projectiveVanishingOrder v (jInv2 W₁) : ℤ) / p : ℝ) :
        WithTop ℝ) ∧
      ν x₂ = (((relativeRamificationIndex (F := F) w : ℝ) * (-projectiveVanishingOrder v (jInv2 W₂) : ℤ) / p : ℝ) :
        WithTop ℝ) ∧
      g₁.det = 1 ∧ g₂.det = 1 ∧ (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧
      M₁ = ε₁ • (g₁ * !![1, r₁; 0, 1] * g₁⁻¹) ∧ M₂ = ε₂ • (g₂ * !![1, r₂; 0, 1] * g₂⁻¹) ∧
      r₁ * ((-projectiveVanishingOrder v (jInv2 W₂) : ℤ) : ZMod p) = r₂ * ((-projectiveVanishingOrder v (jInv2 W₁) : ℤ) : ZMod p) ∧
      ∀ D, D₀ ≤ D → ((Λ : ℝ) : WithTop ℝ) ≤
        ν (algebraMap L Ω ((n : L) * ρ) * x₁ ^ A * x₂ ^ A -
          cyclotomicSquareTruncation κ (fun a b => ∑ i, ∑ i', m (g₂⁻¹ * ψ * g₁) i i' * β i a * β i' b)
            x₁ x₂ D) := by
  have hpP : p.Prime := Fact.out
  have hp0 : 0 < p := hpP.pos
  obtain ⟨κ, hκ⟩ := exists_cyclotomic_embedding (ι := ι) hζ
  obtain ⟨Ω, _, _, _, ν, σ', hν, hSigmaPrimeSpec, hCardEstimate, hScaledAdmissible⟩ := exists_alg_closed_inertia_lift hσ
  obtain ⟨Λ₁, hLambdaOneSpec⟩ := inertia_action_signed_unipotent hFrickeInv hFrickeExp hFrickeAux hFrickeRel hWpUnits hOrbitPoly hRigidity5 hJSurj hJRamification hIndexJ hPuiseux
    hQExpPoly hSymmPoly hTwoVarQExp hΔ₁ hp hζ P₁ hwv hOrdZero3 h₁ σ hσ M₁ hM₁ ν hν σ' hSigmaPrimeSpec hCardEstimate κ hκ
  obtain ⟨Λ₂, hLambdaTwoSpec⟩ := inertia_action_signed_unipotent hFrickeInv hFrickeExp hFrickeAux hFrickeRel hWpUnits hOrbitPoly hRigidity5 hJSurj hJRamification hIndexJ hPuiseux
    hQExpPoly hSymmPoly hTwoVarQExp hDiscTwo hp hζ P₂ hwv hOrdZero3 h₂ σ hσ M₂ hM₂ ν hν σ' hSigmaPrimeSpec hCardEstimate κ hκ
  obtain ⟨hAuxLeft, hAuxRight⟩ := exists_torsion_pair_threshold hFrickeInv hFrickeExp hFrickeAux hFrickeRel hWpUnits hOrbitPoly hRigidity5 hJSurj hJRamification hIndexJ hPuiseux
    hQExpPoly hSymmPoly hTwoVarQExp hΔ₁ hDiscTwo hp hζ P₁ P₂ hR ψ hψ ρ hρ hwv hOrdZero3 h₁ h₂ ν hν κ hκ Λ
  set Λ' := max Λ₁ (max Λ₂ hAuxLeft) with hLambdaBound
  obtain ⟨q₁, x₁, g₁, hq₁, hgOne, hx₁, hm₁⟩ := exists_fricke_parameter_root_and_sl hFrickeInv hFrickeExp hFrickeAux hFrickeRel hWpUnits hOrbitPoly hRigidity5
    hJSurj hJRamification hIndexJ hPuiseux hQExpPoly hSymmPoly hTwoVarQExp hΔ₁ hp hζ P₁ hwv hOrdZero3 h₁ ν hν κ hκ Λ'
  obtain ⟨q₂, x₂, g₂, hq₂, hgTwo, hx₂, hm₂⟩ := exists_fricke_parameter_root_and_sl hFrickeInv hFrickeExp hFrickeAux hFrickeRel hWpUnits hOrbitPoly hRigidity5
    hJSurj hJRamification hIndexJ hPuiseux hQExpPoly hSymmPoly hTwoVarQExp hDiscTwo hp hζ P₂ hwv hOrdZero3 h₂ ν hν κ hκ Λ'
  obtain ⟨ε₁, c₁, hε₁, hcOne, hBoundOne⟩ := hLambdaOneSpec q₁ x₁ g₁ hq₁ hgOne (hm₁.mono (le_max_left _ _))
  obtain ⟨ε₂, c₂, hε₂, hcTwo, hBoundTwo⟩ := hLambdaTwoSpec q₂ x₂ g₂ hq₂ hgTwo
    (hm₂.mono (le_trans (le_max_left _ _) (le_max_right _ _)))
  obtain ⟨D₀, hD⟩ := hAuxRight x₁ x₂ g₁ g₂ hx₁ hx₂
    (hm₁.mono (le_trans (le_max_right _ _) (le_max_right _ _)))
    (hm₂.mono (le_trans (le_max_right _ _) (le_max_right _ _)))
  set G₁ := g₁.1.map ((↑) : ℤ → ZMod p) with hGOneDef
  set G₂ := g₂.1.map ((↑) : ℤ → ZMod p) with hGTwoDef
  have hDetMapOne : ∀ g : SL(2, ℤ), (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    intro g
    have h := (Int.castRingHom (ZMod p)).map_det g.1
    rw [g.2, map_one] at h
    exact h.symm
  have hu₁ : IsUnit G₁.det := by rw [hDetMapOne g₁]; exact isUnit_one
  have hu₂ : IsUnit G₂.det := by rw [hDetMapOne g₂]; exact isUnit_one
  have hinv : ∀ g : SL(2, ℤ), (g.1.map ((↑) : ℤ → ZMod p))⁻¹.det = 1 := by
    intro g
    rw [Matrix.det_nonsing_inv, hDetMapOne g, Ring.inverse_one]
  set ω : Ω := algebraMap L Ω (κ ⟨(ZMod.stdAddChar (1 : ZMod p) : ℂ), Subring.subset_closure rfl⟩)
    with hLocalDef2
  have hPrimRoot : IsPrimitiveRoot (κ ⟨(ZMod.stdAddChar (1 : ZMod p) : ℂ), Subring.subset_closure rfl⟩) p :=
    IsPrimitiveRoot.of_map_of_injective (f := ι) (by rw [hκ]; exact is_primitive_root_std_add_char_one p)
      ι.injective
  have hω : IsPrimitiveRoot ω p := hPrimRoot.map_of_injective (algebraMap L Ω).injective
  obtain ⟨n₁, hn₁⟩ := Int.eq_ofNat_of_zero_le h₁.1.le
  obtain ⟨n₂, hn₂⟩ := Int.eq_ofNat_of_zero_le h₂.1.le
  have hl : ∀ k : ℕ, (((relativeRamificationIndex (F := F) w : ℝ) * ((k : ℤ) : ℝ) / p : ℝ) : WithTop ℝ) =
      (((relativeRamificationIndex (F := F) w / p : ℝ) * k : ℝ) : WithTop ℝ) := by
    intro k
    congr 1
    push_cast
    ring
  have hxOneAlias := hx₁
  have hx₂' := hx₂
  rw [hn₁, hl] at hxOneAlias
  rw [hn₂, hl] at hx₂'
  have hc := galois_eigenvalue_ratio_eq ν σ' hScaledAdmissible (valuation_p_eq_zero_above hwv hpP.ne_zero hOrdZero3 ν hν) hω
    hxOneAlias hx₂' hcOne hcTwo
  have hκν : ∀ z, (0 : WithTop ℝ) ≤ ν (((algebraMap L Ω).comp κ) z) := by
    rintro ⟨z, hz⟩
    induction hz using Subring.closure_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact le_of_eq (valuation_root_of_unity_eq_zero ν hp0 hω.pow_eq_one).symm
    | zero =>
      have h : (⟨0, Subring.zero_mem _⟩ : cyclotomicIntegers p) = 0 := rfl
      rw [h, map_zero, AddValuation.map_zero]
      exact le_top
    | one =>
      have h : (⟨1, Subring.one_mem _⟩ : cyclotomicIntegers p) = 1 := rfl
      rw [h, map_one, AddValuation.map_one]
    | add x y hx hy ihx ihy =>
      have h : (⟨x + y, Subring.add_mem _ hx hy⟩ : cyclotomicIntegers p) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [h, map_add]
      exact le_trans (le_min ihx ihy) (AddValuation.map_add _ _ _)
    | neg x hx ih =>
      have h : (⟨-x, Subring.neg_mem _ hx⟩ : cyclotomicIntegers p) = -⟨x, hx⟩ := rfl
      rw [h, map_neg, AddValuation.map_neg]
      exact ih
    | mul x y hx hy ihx ihy =>
      have h : (⟨x * y, Subring.mul_mem _ hx hy⟩ : cyclotomicIntegers p) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
      rw [h, map_mul, AddValuation.map_mul]
      exact add_nonneg ihx ihy
  refine ⟨Ω, inferInstance, inferInstance, ν, (algebraMap L Ω).comp κ, x₁, x₂, G₁⁻¹, G₂⁻¹, ε₁, ε₂,
    c₁, c₂, D₀, hν, hκν, hx₁, hx₂, hinv g₁, hinv g₂, hε₁, hε₂, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.nonsing_inv_nonsing_inv G₁ hu₁]
    exact hBoundOne
  · rw [Matrix.nonsing_inv_nonsing_inv G₂ hu₂]
    exact hBoundTwo
  · rw [hn₁, hn₂]
    push_cast
    linear_combination -hc
  · intro D hD'
    rw [Matrix.nonsing_inv_nonsing_inv G₂ hu₂]
    exact hD D hD'

end ArithmeticResults
