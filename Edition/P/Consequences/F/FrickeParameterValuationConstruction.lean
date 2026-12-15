/- Reading edition
Uses modular expansion and Fricke hypotheses for primes p ≥ 1000 to obtain a parameter of
order opposite to j and a pth root with prescribed valuation.
-/

module
public import P.Consequences.F.FrickeApproximationAltExpansionPart2
public import P.Consequences.F.FrickeFunctionStatementsDuplicatePart2
public import P.Consequences.Q.QExpansionPolynomialInJStatementsPart3
import P.Consequences.P.PermutationPolynomialValuationMatching
import P.Consequences.F.FinitePlaceApproximationOfQParameterPart3
import P.Consequences.O.OrbitPolynomialTruncationCongruence
import P.Consequences.O.OrbitProductQSeriesCoefficientsCopyPart2
import P.Consequences.R.RamificationSumOverPrimesAbovePart3
import P.Consequences.J.JFunctionMatchesCurveInvariantPart3
import P.Consequences.J.JInvariantIntegralQExpansionPart3
import P.Consequences.A.AnalyticityAndUniquenessOfQSeriesPart3

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

@[instance_reducible]
private noncomputable def sl2MulActionOnLabeledVectors (p : ℕ) : MulAction SL(2, ℤ) (Fin 3 × (Fin 2 → ZMod p)) where
  smul g i := (i.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec i.2)
  one_smul i := by
    change (i.1, ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec i.2) = i
    simp
  mul_smul g h i := by
    change (i.1, ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec i.2) =
      (i.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec i.2))
    rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
    exact congrArg (fun M => (i.1, M *ᵥ i.2)) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private lemma mulVec_map_ne_zero2 {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  have hDetModP : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    rw [show g.1.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix g.1 from rfl,
      ← RingHom.map_det, Matrix.SpecialLinearGroup.det_coe, map_one]
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, hDetModP, one_smul, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this

private lemma map_permutation_orbit_polynomial2 {ι R S : Type} [Fintype ι] [CommRing R] [CommRing S] (f : R →+* S)
    (E : Finset (Equiv.Perm ι)) (y : ι → R) :
    MvPolynomial.map f (permutationProductPolynomial E y) = permutationProductPolynomial E (f ∘ y) := by
  simp [permutationProductPolynomial, map_prod, map_sub, map_sum, map_mul]

private lemma add_valuation_root_of_unity_eq_zero {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    {p : ℕ} (hp : 0 < p) {ω : Ω} (hω : ω ^ p = 1) : ν ω = 0 := by
  have hOmegaNeZero : ω ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne'] at hω
    exact zero_ne_one hω
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff ν).2 hOmegaNeZero)
  have h := congrArg ν hω
  rw [AddValuation.map_pow, AddValuation.map_one, ← hc, ← WithTop.coe_nsmul] at h
  have h' : (p : ℝ) * c = 0 := by
    rw [← nsmul_eq_mul]
    exact_mod_cast h
  rw [← hc, (mul_eq_zero.1 h').resolve_left (by exact_mod_cast hp.ne'), WithTop.coe_zero]

private lemma add_valuation_cyclotomic_nonneg {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    {p : ℕ} [Fact p.Prime] (κ : cyclotomicIntegers p →+* Ω) (z : cyclotomicIntegers p) : 0 ≤ ν (κ z) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨z, hz⟩ := z
  induction hz using Subring.closure_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine le_of_eq (add_valuation_root_of_unity_eq_zero ν hp0 ?_).symm
    rw [← map_pow]
    have h1 : (⟨(ZMod.stdAddChar (1 : ZMod p) : ℂ), Subring.subset_closure rfl⟩ : cyclotomicIntegers p) ^ p
        = 1 := Subtype.ext (by
      change ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) ^ p = 1
      rw [← AddChar.map_nsmul_eq_pow]
      simp)
    rw [h1, map_one]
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

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem exists_fricke_parameter_root_and_sl
    (hFrickeInv : frickeInvariance) (hFrickeExp : frickeIntegralExpansion) (hFrickeAux : frickeGaloisAction) (hFrickeRel : frickeRelations)
    (hWpUnits : wpDifferenceUnits) (hOrbitPoly : orbitPolynomialIntegral) (hRigidity5 : matrixAgreementRigidity) (hJSurj : jSurjectiveOrbits)
    (hJRamification : jRamificationOrder) (hIndexJ : latticeJEqJ) (hPuiseux : puiseuxRootBound) (hQExpPoly : QExpansionPolynomialInJ)
    (hSymmPoly : SymmetricFunctionsPolynomialInJ) (hTwoVarQExp : TwoVariableQExpansionPolynomialInJ)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : CompatibleTorsionBasis F L W p ι ζ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : LiesAbovePrime2 w v)
    (hOrdZero3 : projectiveVanishingOrder v (6 * p : F) = 0) (hWitness : 0 < -projectiveVanishingOrder v (jInv2 W) ∧ -projectiveVanishingOrder v (jInv2 W) < p)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra L Ω] (ν : AddValuation Ω (WithTop ℝ))
    (hν : ∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((projectiveVanishingOrder w y : ℝ) : WithTop ℝ))
    (κ : cyclotomicIntegers p →+* L) (hκ : ∀ z, ι (κ z) = z) (Λ : ℝ) :
    ∃ (q : F) (x : Ω) (g : SL(2, ℤ)), projectiveVanishingOrder v q = -projectiveVanishingOrder v (jInv2 W) ∧
      x ^ p = algebraMap L Ω (algebraMap F L q) ∧
      ν x = (((relativeRamificationIndex (F := F) w : ℝ) * (-projectiveVanishingOrder v (jInv2 W) : ℤ) / p : ℝ) :
        WithTop ℝ) ∧
      FrickeValuationApprox P.e ν κ x g Λ := by
  have hpP : p.Prime := Fact.out
  have hp0 : 0 < p := hpP.pos
  let := sl2MulActionOnLabeledVectors p
  let Ξ : Fin 3 × (Fin 2 → ZMod p) → ℍ → ℂ := fun i τ =>
    if i.2 = 0 then 0 else (frickeScale i.1 p : ℂ) * frickeFunction i.1 p i.2 τ
  have hSeqExists : ∀ i, ∃ β : ℕ → ℂ, (∀ n, β n ∈ cyclotomicIntegers p) ∧ HasShiftedQExpansion p p (Ξ i) β := by
    intro i
    by_cases hb : i.2 = 0
    · have h0 : Ξ i = fun _ => 0 := funext fun τ => by simp [Ξ, hb]
      refine ⟨0, fun _ => zero_mem _, ?_⟩
      rw [h0]
      exact ⟨mdifferentiable_const, fun τ => by simp [hasSum_zero]⟩
    · obtain ⟨β, hβ, hE⟩ := hFrickeExp i.1 p i.2 hb
      have h1 : Ξ i = fun τ => (frickeScale i.1 p : ℂ) * frickeFunction i.1 p i.2 τ :=
        funext fun τ => by simp [Ξ, hb]
      exact ⟨β, hβ, h1 ▸ hE⟩
  have hinv : ∀ (g : SL(2, ℤ)) i τ, Ξ (g • i) (g • τ) = Ξ i τ := by
    intro g i τ
    change Ξ (i.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec i.2) (g • τ) = Ξ i τ
    by_cases hb : i.2 = 0
    · simp [Ξ, hb]
    · simp only [Ξ, hb, mulVec_map_ne_zero2 g hb, ↓reduceIte]
      rw [hFrickeInv i.1 p g i.2 τ]
  obtain ⟨H, hH⟩ := hOrbitPoly (cyclotomicIntegers p) (Fin 3 × (Fin 2 → ZMod p)) p p Ξ hp0 hSeqExists hinv
  obtain ⟨E, hEBound2, hOneMemE, hESpec⟩ : ∃ E : Finset (Equiv.Perm (Fin 3 × (Fin 2 → ZMod p))),
      (∀ e ∈ E, ∃ g : SL(2, ℤ), ∀ b, g • b = e b) ∧ 1 ∈ E ∧ ∀ τ : ℍ,
        permutationProductPolynomial E (fun i => Ξ i τ) =
          MvPolynomial.map (Polynomial.eval₂RingHom (cyclotomicIntegers p).subtype (modularJ τ)) H := by
    refine ⟨_, ?_, ?_, hH⟩
    · intro e he
      exact (Finset.mem_filter.1 he).2
    · exact Finset.mem_filter.2 ⟨by convert Finset.mem_univ _, 1, fun b => one_smul _ b⟩
  choose β hBetaMem18 hBeta10 using hSeqExists
  let S : Fin 3 × (Fin 2 → ZMod p) → PowerSeries (cyclotomicIntegers p) :=
    fun i => PowerSeries.mk fun r => ⟨β i r, hBetaMem18 i r⟩
  have hS : ∀ i, hasShiftedQExpansion p p (Ξ i) ((S i).map (cyclotomicIntegers p).subtype) := by
    intro i τ
    simpa [S, PowerSeries.coeff_map] using (hBeta10 i).2 τ
  obtain ⟨c, hc0, hc⟩ := j_integral_expansion
  have hMainBound := orbit_polynomial_power_series_coeff hp0 E Ξ S hS H hESpec c hc0 hc
  let frickeVals : Fin 3 × (Fin 2 → ZMod p) → L := fun i =>
    if i.2 = 0 then 0 else (frickeScale i.1 p : L) * algebraicFrickeValue2 P.e i.1 i.2
  have hJTau : modularJ P.τ = ι (algebraMap F L (jInv2 W)) := by
    obtain ⟨Λ₀, hLattice, hτ, -⟩ := P.lattice
    have hDeltaNe : (W.map (ι.comp (algebraMap F L))).Δ ≠ 0 := by
      rw [WeierstrassCurve.map_Δ]
      exact (map_ne_zero _).2 hΔ
    rw [jFunction_eq_jInvariant_of_ratio hIndexJ _ hDeltaNe Λ₀ hLattice P.τ hτ]
    simp [jInv2, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  have hIotaComp : ι.comp κ = (cyclotomicIntegers p).subtype := RingHom.ext hκ
  have hyL : permutationProductPolynomial E frickeVals =
      MvPolynomial.map (Polynomial.eval₂RingHom κ (algebraMap F L (jInv2 W))) H := by
    apply MvPolynomial.map_injective ι ι.injective
    rw [map_permutation_orbit_polynomial2, MvPolynomial.map_map]
    have e1 : ι.comp (Polynomial.eval₂RingHom κ (algebraMap F L (jInv2 W))) =
        Polynomial.eval₂RingHom (cyclotomicIntegers p).subtype (modularJ P.τ) :=
      Polynomial.ringHom_ext (fun a => by simp [← hIotaComp]) (by simp [hJTau])
    have e2 : ⇑ι ∘ frickeVals = fun i => Ξ i P.τ := by
      funext i
      by_cases hb : i.2 = 0
      · simp [frickeVals, Ξ, hb]
      · simp [frickeVals, Ξ, hb, map_algebraic_fricke_value hΔ P i.1 hb]
    rw [e1, e2, hESpec]
  let embedOmega : cyclotomicIntegers p →+* Ω := (algebraMap L Ω).comp κ
  let J₀ : Ω := algebraMap L Ω (algebraMap F L (jInv2 W))
  let y : Fin 3 × (Fin 2 → ZMod p) → Ω := fun i => algebraMap L Ω (frickeVals i)
  have hy : permutationProductPolynomial E y = MvPolynomial.map (Polynomial.eval₂RingHom embedOmega J₀) H := by
    have h := congrArg (MvPolynomial.map (algebraMap L Ω)) hyL
    rw [map_permutation_orbit_polynomial2, MvPolynomial.map_map] at h
    have hEvalComp : (algebraMap L Ω).comp (Polynomial.eval₂RingHom κ (algebraMap F L (jInv2 W))) =
        Polynomial.eval₂RingHom embedOmega J₀ :=
      Polynomial.ringHom_ext (fun a => by
        simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        rfl) (by
        simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        rfl)
    rw [show y = (algebraMap L Ω) ∘ frickeVals from rfl, h, hEvalComp]
  have hκν : ∀ z, 0 ≤ ν (embedOmega z) := add_valuation_cyclotomic_nonneg ν embedOmega
  have he : 0 < relativeRamificationIndex (F := F) w := by
    unfold relativeRamificationIndex
    exact Ideal.ramificationIdx_pos _ _
  have hValAlgebraMap : ∀ z : F, z ≠ 0 → ν (algebraMap L Ω (algebraMap F L z)) =
      (((relativeRamificationIndex (F := F) w * projectiveVanishingOrder v z : ℤ) : ℝ) : WithTop ℝ) := by
    intro z hz
    rw [hν _ ((map_ne_zero _).2 hz), vanishing_order_algebraMap_eq_mul_ramification hwv]
  set Λ₀ : ℝ := max Λ 0 with hLattice
  have hLambdaZeroNonneg : 0 ≤ Λ₀ := le_max_right _ _
  have hECardPos : (0 : ℝ) < E.card := by exact_mod_cast Finset.card_pos.2 ⟨1, hOneMemE⟩
  set Λ₁ : ℝ := E.card * Λ₀ with hDeriv5
  have hLambdaOneNonneg : 0 ≤ Λ₁ := mul_nonneg hECardPos.le hLambdaZeroNonneg
  obtain ⟨q, hq, hqSpec, hHeightLe⟩ := exists_q_approximation_of_pole v hWitness.1 c hc0 (⌈Λ₁⌉₊ : ℤ)
  have hQNeZero : q ≠ 0 := by
    rintro rfl
    have h0 : projectiveVanishingOrder v (0 : F) = 0 := by simp [projectiveVanishingOrder]
    have := hWitness.1
    rw [h0] at hq
    omega
  have hValBound : ∀ d : F, d ≠ 0 → ((⌈Λ₁⌉₊ : ℕ) : ℤ) ≤ projectiveVanishingOrder v d →
      ((Λ₁ : ℝ) : WithTop ℝ) ≤ ν (algebraMap L Ω (algebraMap F L d)) := by
    intro d hd h
    rw [hValAlgebraMap d hd, WithTop.coe_le_coe]
    push_cast
    have hCeilLe : (⌈Λ₁⌉₊ : ℝ) ≤ (projectiveVanishingOrder v d : ℝ) := by exact_mod_cast h
    have he1 : (1 : ℝ) ≤ (relativeRamificationIndex (F := F) w : ℝ) := by exact_mod_cast he
    have hnn : 0 ≤ (projectiveVanishingOrder v d : ℝ) := le_trans (Nat.cast_nonneg _) hCeilLe
    nlinarith [Nat.le_ceil Λ₁]
  have hqImageNe : algebraMap L Ω (algebraMap F L q) ≠ 0 :=
    (map_ne_zero _).2 ((map_ne_zero _).2 hQNeZero)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap L Ω (algebraMap F L q)) hp0
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hp0.ne'] at hx
    exact hqImageNe hx.symm
  set ℓ : ℝ := (relativeRamificationIndex (F := F) w : ℝ) * (-projectiveVanishingOrder v (jInv2 W) : ℤ) / p with hℓ
  have hEllPos : 0 < ℓ := by
    rw [hℓ]
    have h1 : (0 : ℝ) < ((-projectiveVanishingOrder v (jInv2 W) : ℤ) : ℝ) := by exact_mod_cast hWitness.1
    have h2 : (0 : ℝ) < (relativeRamificationIndex (F := F) w : ℝ) := by exact_mod_cast he
    have h3 : (0 : ℝ) < p := by exact_mod_cast hp0
    positivity
  have hNuX : ν x = ((ℓ : ℝ) : WithTop ℝ) := by
    have h1 := congrArg ν hx
    rw [AddValuation.map_pow, hValAlgebraMap q hQNeZero, hq] at h1
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff ν).2 hx0)
    rw [← ht] at h1 ⊢
    rw [← WithTop.coe_nsmul, WithTop.coe_eq_coe, nsmul_eq_mul] at h1
    rw [WithTop.coe_eq_coe, hℓ, eq_div_iff (by exact_mod_cast hp0.ne')]
    push_cast at h1 ⊢
    linarith
  have hxpos : 0 < ν x := by
    rw [hNuX]
    exact_mod_cast hEllPos
  have hIndexJ : ∃ D₀ : ℕ, ∀ D, D₀ ≤ D → ((Λ₁ : ℝ) : WithTop ℝ) ≤
      ν (x ^ p * J₀ - ∑ i ∈ Finset.range (D + 1), (c i : Ω) * x ^ (p * i)) := by
    refine ⟨hqSpec, fun D hD => ?_⟩
    have e1 : x ^ p * J₀ - ∑ i ∈ Finset.range (D + 1), (c i : Ω) * x ^ (p * i) =
        algebraMap L Ω (algebraMap F L
          (q * jInv2 W - ∑ i ∈ Finset.range (D + 1), (c i : F) * q ^ i)) := by
      simp only [map_sub, map_mul, map_sum, map_pow, map_intCast, pow_mul, hx, J₀]
    rw [e1]
    by_cases h0 : q * jInv2 W - ∑ i ∈ Finset.range (D + 1), (c i : F) * q ^ i = 0
    · rw [h0, map_zero, map_zero, AddValuation.map_zero]
      exact le_top
    · exact hValBound _ h0 ((hHeightLe D hD).resolve_left h0)
  obtain ⟨D₀, hDZeroSpec⟩ := orbit_coeff_truncation_approximation ν embedOmega hκν E H S hp0 c hMainBound hxpos hy hLambdaOneNonneg hIndexJ
  set D₁ : ℕ := max D₀ ⌈Λ₀ / ℓ⌉₊ with hDBound
  have htail : Λ₀ ≤ ((D₁ + 1 : ℕ) : ℝ) * ℓ := by
    have h1 : Λ₀ / ℓ ≤ (D₁ : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right _ _)
    rw [div_le_iff₀ hEllPos] at h1
    push_cast
    nlinarith
  have hNuLower : ∀ (a : cyclotomicIntegers p) (r : ℕ), (((r * ℓ : ℝ)) : WithTop ℝ) ≤ ν (embedOmega a * x ^ r) := by
    intro a r
    rw [AddValuation.map_mul, AddValuation.map_pow, hNuX, ← WithTop.coe_nsmul, nsmul_eq_mul]
    exact le_add_of_nonneg_left (hκν a)
  let z : Fin 3 × (Fin 2 → ZMod p) → Ω := fun i =>
    ∑ r ∈ Finset.range (D₁ + 1), embedOmega (PowerSeries.coeff r (S i)) * x ^ r
  have hz : ∀ i, 0 ≤ ν (z i) := fun i => AddValuation.map_le_sum ν fun r _ =>
    le_trans (WithTop.coe_nonneg.2 (mul_nonneg (Nat.cast_nonneg r) hEllPos.le)) (hNuLower _ r)
  obtain ⟨e, heE, heSpec⟩ := exists_perm_of_coeff_valuation_bound ν hOneMemE (y := fun i => x ^ p * y i)
    (z := z) hz hLambdaOneNonneg (hDZeroSpec D₁ (le_max_left _ _))
  have hLambdaDiv : Λ₁ / E.card = Λ₀ := by
    rw [hDeriv5]
    field_simp
  obtain ⟨g, hg⟩ := hEBound2 e heE
  refine ⟨q, x, g, hq, hx, hNuX, ?_⟩
  intro k a β' ha hβ'
  refine ⟨D₁, fun D hD => ?_⟩
  refine le_trans (WithTop.coe_le_coe.2 (le_max_left Λ 0)) ?_
  set b := (g.1.map ((↑) : ℤ → ZMod p)).mulVec a with hb
  have hbNe : b ≠ 0 := mulVec_map_ne_zero2 g ha
  have heImage : e (k, a) = (k, b) := (hg (k, a)).symm
  have hCoeffS : ∀ r, PowerSeries.coeff r (S (k, b)) = β' r := by
    have h1 : hasShiftedQExpansion p p (Ξ (k, b)) (PowerSeries.mk fun r => (β' r : ℂ)) := by
      have e1 : Ξ (k, b) = fun τ => (frickeScale k p : ℂ) * frickeFunction k p b τ :=
        funext fun τ => by simp [Ξ, hbNe]
      intro τ
      rw [e1]
      simpa using hβ'.2 τ
    have h2 := hasShiftedQExpansion.unique2 hp0 (hS (k, b)) h1
    intro r
    apply Subtype.ext
    have h3 := congrArg (PowerSeries.coeff r) h2
    simpa [PowerSeries.coeff_map] using h3
  have hm := heSpec (k, a)
  rw [hLambdaDiv, heImage] at hm
  have hyEq : y (k, a) = algebraMap L Ω ((frickeScale k p : L) * algebraicFrickeValue2 P.e k a) := by
    simp [y, frickeVals, ha]
  have hz' : z (k, b) = ∑ r ∈ Finset.range (D₁ + 1), embedOmega (β' r) * x ^ r := by
    simp [z, hCoeffS]
  have hsplit : algebraMap L Ω ((frickeScale k p : L) * algebraicFrickeValue2 P.e k a) * x ^ p -
      ∑ i ∈ Finset.range (D + 1), algebraMap L Ω (κ (β' i)) * x ^ i =
      (x ^ p * y (k, a) - z (k, b)) - ∑ i ∈ Finset.Ico (D₁ + 1) (D + 1), embedOmega (β' i) * x ^ i := by
    rw [hyEq, hz', ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hD)]
    simp only [embedOmega, RingHom.comp_apply]
    ring
  rw [hsplit]
  refine le_trans (le_min hm ?_) (AddValuation.map_sub _ _ _)
  refine AddValuation.map_le_sum ν fun i hi => le_trans ?_ (hNuLower _ i)
  have hi' : D₁ + 1 ≤ i := (Finset.mem_Ico.1 hi).1
  have h4 : ((D₁ + 1 : ℕ) : ℝ) * ℓ ≤ (i : ℝ) * ℓ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hi') hEllPos.le
  exact WithTop.coe_le_coe.2 (le_trans htail h4)


end ArithmeticResults
