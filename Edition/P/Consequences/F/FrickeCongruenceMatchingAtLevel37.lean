/- Reading edition
For primes p ≥ 37, uses orbit polynomial integrality and reduction to find a modular
transformation matching Fricke values when j reduces to 0 or 1728.
-/

module
public import P.Consequences.E.EllipticReferencePointsAndFrickeCongruencesPart2
public import P.Consequences.Q.QExpansionPolynomialInJStatementsPart2
import P.Consequences.A.AlgebraicFrickeValuesFromTorsionPart2
import P.Consequences.R.RamificationSumOverPrimesAbovePart2
import P.Consequences.J.JFunctionMatchesCurveInvariantPart2
import P.Consequences.M.ModularJAtEllipticFixedPointsPart2
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.RingTheory.Valuation.Integral

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

section Linear

variable {ι : Type} [Fintype ι]

private noncomputable def permutationOrbitPolynomial {R : Type} [CommRing R] (E : Finset (Equiv.Perm ι))
    (y : ι → R) : MvPolynomial (Option ι) R :=
  ∏ e ∈ E, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (y (e a)))

private lemma map_permutation_orbit_polynomial {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (E : Finset (Equiv.Perm ι)) (y : ι → R) :
    MvPolynomial.map f (permutationOrbitPolynomial E y) = permutationOrbitPolynomial E (f ∘ y) := by
  simp [permutationOrbitPolynomial, map_prod, map_sub, map_sum, map_mul]

private lemma orbit_identity_of_injective_map {K S A : Type} [CommRing K] [CommRing S] [CommRing A]
    (f : K →+* S) (hf : Function.Injective f) (φ : A →+* K) (j : K) {E : Finset (Equiv.Perm ι)}
    (H : MvPolynomial (Option ι) (Polynomial A)) {y : ι → K}
    (h : permutationOrbitPolynomial E (f ∘ y) = MvPolynomial.map (Polynomial.eval₂RingHom (f.comp φ) (f j)) H) :
    permutationOrbitPolynomial E y = MvPolynomial.map (Polynomial.eval₂RingHom φ j) H := by
  apply MvPolynomial.map_injective f hf
  have e : f.comp (Polynomial.eval₂RingHom φ j) = Polynomial.eval₂RingHom (f.comp φ) (f j) :=
    Polynomial.ringHom_ext (fun c => by simp) (by simp)
  rw [map_permutation_orbit_polynomial, MvPolynomial.map_map, e, h]

private lemma integral_of_orbit_identity {R K A : Type} [CommRing R] [Field K] [Algebra R K]
    [CommRing A] (hR : Function.Injective (algebraMap R K)) (φ : A →+* R) (j : R)
    {E : Finset (Equiv.Perm ι)} (hE : 1 ∈ E) (H : MvPolynomial (Option ι) (Polynomial A))
    {y : ι → K}
    (h : permutationOrbitPolynomial E y = MvPolynomial.map ((algebraMap R K).comp (Polynomial.eval₂RingHom φ j)) H)
    (a : ι) : IsIntegral R (y a) := by
  let evalVec : Option ι → Polynomial R := fun o => o.elim Polynomial.X fun b => if b = a then 1 else 0
  let evalVecK : Option ι → Polynomial K := fun o => o.elim Polynomial.X fun b => if b = a then 1 else 0
  let Q : Polynomial R :=
    MvPolynomial.eval₂Hom Polynomial.C evalVec (MvPolynomial.map (Polynomial.eval₂RingHom φ j) H)
  have key : (Polynomial.mapRingHom (algebraMap R K)).comp (MvPolynomial.eval₂Hom Polynomial.C evalVec) =
      (MvPolynomial.eval₂Hom Polynomial.C evalVecK).comp (MvPolynomial.map (algebraMap R K)) := by
    refine MvPolynomial.ringHom_ext (fun c => by simp) (fun o => ?_)
    cases o with
    | none => simp [evalVec, evalVecK]
    | some b => by_cases hb : b = a <;> simp [evalVec, evalVecK, hb]
  have hQ : Q.map (algebraMap R K) = ∏ e ∈ E, (Polynomial.X - Polynomial.C (y (e a))) := by
    have := congrArg (fun f => f (MvPolynomial.map (Polynomial.eval₂RingHom φ j) H)) key
    simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom] at this
    rw [this, MvPolynomial.map_map, ← h]
    simp [permutationOrbitPolynomial, map_prod, evalVecK, ite_mul, Finset.sum_ite_eq']
  have hMapMonic : (Q.map (algebraMap R K)).Monic := by
    rw [hQ]
    exact Polynomial.monic_prod_of_monic _ _ fun e _ => Polynomial.monic_X_sub_C _
  refine ⟨Q, Polynomial.monic_of_injective hR hMapMonic, ?_⟩
  rw [Polynomial.eval₂_eq_eval_map, hQ, Polynomial.eval_prod]
  exact Finset.prod_eq_zero hE (by simp)

end Linear

private def valuationStrictUnitBallIdeal {K : Type} [Field K] (v : Valuation K ℝ≥0) : Ideal v.integer where
  carrier := {x | v (x : K) < 1}
  add_mem' {x y} hx hy := by
    change v ((x : K) + y) < 1
    exact lt_of_le_of_lt (v.map_add _ _) (max_lt hx hy)
  zero_mem' := by simp
  smul_mem' c x hx := by
    change v ((c : K) * x) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (show v (c : K) ≤ 1 from c.2)) hx

private lemma strict_unit_ball_ideal_is_prime {K : Type} [Field K] (v : Valuation K ℝ≥0) :
    (valuationStrictUnitBallIdeal v).IsPrime where
  ne_top' h := by
    have h1 : (1 : v.integer) ∈ valuationStrictUnitBallIdeal v := h ▸ Submodule.mem_top
    change v ((1 : v.integer) : K) < 1 at h1
    simp at h1
  mem_or_mem' {x y} hxy := by
    by_contra hn
    rcases not_or.1 hn with ⟨hx, hy⟩
    change ¬ v (x : K) < 1 at hx
    change ¬ v (y : K) < 1 at hy
    change v ((x : K) * y) < 1 at hxy
    have hx1 : v (x : K) ≤ 1 := x.2
    have hy1 : v (y : K) ≤ 1 := y.2
    rw [map_mul, le_antisymm hx1 (not_lt.1 hx), le_antisymm hy1 (not_lt.1 hy), one_mul] at hxy
    exact lt_irrefl _ hxy

private lemma exists_perm_of_congruent_orbit_data {ι : Type} [Fintype ι] {K A : Type} [Field K]
    [CommRing A] (v : Valuation K ℝ≥0) (φ : A →+* K) (hφ : ∀ c, v (φ c) ≤ 1)
    {E : Finset (Equiv.Perm ι)} (hE : 1 ∈ E) (H : MvPolynomial (Option ι) (Polynomial A))
    {j₁ j₀ : K} (hj₁ : v j₁ ≤ 1) (hJZeroLe : v j₀ ≤ 1) (hj : v (j₁ - j₀) < 1) {y₁ y₀ : ι → K}
    (h₁ : permutationOrbitPolynomial E y₁ = MvPolynomial.map (Polynomial.eval₂RingHom φ j₁) H)
    (h₀ : permutationOrbitPolynomial E y₀ = MvPolynomial.map (Polynomial.eval₂RingHom φ j₀) H) :
    ∃ e ∈ E, ∀ a, v (y₀ (e a)) ≤ 1 ∧ v (y₁ a - y₀ (e a)) < 1 := by
  let O := v.integer
  let phiO : A →+* O := φ.codRestrict O hφ
  have hPhiO : ∀ c, (phiO c : K) = φ c := fun c => rfl
  have hψ : ∀ (j : K) (hj : v j ≤ 1),
      O.subtype.comp (Polynomial.eval₂RingHom phiO ⟨j, hj⟩) = Polynomial.eval₂RingHom φ j :=
    fun j hj => Polynomial.ringHom_ext (fun c => by simp [hPhiO]) (by simp)
  have hint : ∀ (j : K) (hj : v j ≤ 1) (y : ι → K),
      permutationOrbitPolynomial E y = MvPolynomial.map (Polynomial.eval₂RingHom φ j) H → ∀ a, v (y a) ≤ 1 := by
    intro j hj y h a
    have hI := integral_of_orbit_identity (R := O) Subtype.val_injective phiO ⟨j, hj⟩ hE H (y := y)
      (by rw [h, show (algebraMap O K).comp (Polynomial.eval₂RingHom phiO ⟨j, hj⟩) =
        Polynomial.eval₂RingHom φ j from hψ j hj]) a
    exact (Valuation.integer.integers v).mem_of_integral hI
  have hi₁ := hint j₁ hj₁ y₁ h₁
  have hi₀ := hint j₀ hJZeroLe y₀ h₀
  let Y₁ : ι → O := fun a => ⟨y₁ a, hi₁ a⟩
  let Y₀ : ι → O := fun a => ⟨y₀ a, hi₀ a⟩
  have hO : ∀ (j : K) (hj : v j ≤ 1) (Y : ι → O),
      permutationOrbitPolynomial E (O.subtype ∘ Y) = MvPolynomial.map (Polynomial.eval₂RingHom φ j) H →
        permutationOrbitPolynomial E Y = MvPolynomial.map (Polynomial.eval₂RingHom phiO ⟨j, hj⟩) H :=
    fun j hj Y h => orbit_identity_of_injective_map O.subtype Subtype.val_injective phiO ⟨j, hj⟩ H (by
      have e : Polynomial.eval₂RingHom (O.subtype.comp phiO) (O.subtype ⟨j, hj⟩) =
          Polynomial.eval₂RingHom φ j :=
        Polynomial.ringHom_ext (fun c => by simp [hPhiO]) (by simp)
      rw [e]
      exact h)
  have g₁ := hO j₁ hj₁ Y₁ h₁
  have g₀ := hO j₀ hJZeroLe Y₀ h₀
  have := strict_unit_ball_ideal_is_prime v
  let red := Ideal.Quotient.mk (valuationStrictUnitBallIdeal v)
  have hRedComp : red.comp (Polynomial.eval₂RingHom phiO ⟨j₁, hj₁⟩) =
      red.comp (Polynomial.eval₂RingHom phiO ⟨j₀, hJZeroLe⟩) := by
    refine Polynomial.ringHom_ext (fun c => by simp) ?_
    simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    exact Ideal.Quotient.eq.2 hj
  let σ : Option ι → MvPolynomial ι (O ⧸ valuationStrictUnitBallIdeal v) :=
    fun o => o.elim (∑ a, MvPolynomial.X a * MvPolynomial.C (red (Y₁ a))) MvPolynomial.X
  let evalHom := MvPolynomial.eval₂Hom (MvPolynomial.C.comp red) σ
  have hProdFormula : ∀ Y : ι → O, evalHom (permutationOrbitPolynomial E Y) = ∏ e ∈ E,
      (∑ a, MvPolynomial.X a * MvPolynomial.C (red (Y₁ a)) -
        ∑ a, MvPolynomial.X a * MvPolynomial.C (red (Y (e a)))) := by
    intro Y
    simp [evalHom, σ, permutationOrbitPolynomial, map_prod]
  have hz₁ : evalHom (permutationOrbitPolynomial E Y₁) = 0 := by
    rw [hProdFormula]
    exact Finset.prod_eq_zero hE (by simp)
  have hz₀ : evalHom (permutationOrbitPolynomial E Y₀) = 0 := by
    rw [← hz₁, g₁, g₀]
    simp only [evalHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map, RingHom.comp_assoc, hRedComp]
  rw [hProdFormula, Finset.prod_eq_zero_iff] at hz₀
  obtain ⟨e, he, hz⟩ := hz₀
  refine ⟨e, he, fun a => ⟨hi₀ _, ?_⟩⟩
  have hc := congrArg (MvPolynomial.eval fun b => if b = a then (1 : O ⧸ valuationStrictUnitBallIdeal v) else 0) hz
  simp only [map_sub, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_zero, sub_eq_zero] at hc
  exact Ideal.Quotient.eq.1 hc

section Helpers

@[instance_reducible]
private noncomputable def modularGroupVectorAction (p : ℕ) : MulAction SL(2, ℤ) (Fin 2 → ZMod p) where
  smul g b := (g.1.map ((↑) : ℤ → ZMod p)).mulVec b
  one_smul b := by
    change ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec b = b
    simp
  mul_smul g h b := by
    change ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec b)
    rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
    exact congrArg (· *ᵥ b) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private lemma modular_mul_vec_ne_zero {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  have hDetModP : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    rw [show g.1.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix g.1 from rfl,
      ← RingHom.map_det, Matrix.SpecialLinearGroup.det_coe, map_one]
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, hDetModP, one_smul, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private lemma valuation_algebra_map_eq_pow {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)}
    (hwv : LiesAbovePrime2 w v) (x : F) :
    w.valuation L (algebraMap F L x) = v.valuation F x ^ v.asIdeal.ramificationIdx' w.asIdeal := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨hwv.symm⟩
  exact (HeightOneSpectrum.valuation_liesOver L v w x).symm

private lemma order_nonneg_iff_valuation_le_one3 {v : HeightOneSpectrum (𝓞 F)} (x : F) :
    0 ≤ projectiveVanishingOrder v x ↔ v.valuation F x ≤ 1 := by
  unfold projectiveVanishingOrder
  by_cases hx : v.valuation F x = 0
  · simp [hx]
  · rw [neg_nonneg, WithZero.log_le_iff_le_exp hx, WithZero.exp_zero]

private lemma valuation_natCast_le_one {v : HeightOneSpectrum (𝓞 F)} (n : ℕ) :
    v.valuation F (n : F) ≤ 1 := by
  simpa using v.valuation_le_one (K := F) (n : 𝓞 F)

private lemma valuation_twelve_p_of_order_six_p {v : HeightOneSpectrum (𝓞 F)} {p : ℕ} (hp : p ≠ 0)
    (hOrdZero3 : projectiveVanishingOrder v (6 * p : F) = 0) : v.valuation F (12 * p : F) = 1 := by
  have hVal6p : v.valuation F (6 * p : F) = 1 := by
    have hNonzero : v.valuation F (6 * p : F) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 hp)
    unfold projectiveVanishingOrder at hOrdZero3
    rw [← WithZero.exp_log hNonzero, neg_eq_zero.1 hOrdZero3, WithZero.exp_zero]
  have h2 : v.valuation F (2 : F) ≤ 1 := by exact_mod_cast valuation_natCast_le_one (v := v) 2
  have h3 : v.valuation F (3 * p : F) ≤ 1 := by
    exact_mod_cast valuation_natCast_le_one (v := v) (3 * p)
  have h2' : v.valuation F (2 : F) = 1 := by
    refine le_antisymm h2 (not_lt.1 fun hlt => ?_)
    have := mul_lt_one_of_lt_of_le hlt h3
    rw [← map_mul, show (2 : F) * (3 * p) = 6 * p by ring, hVal6p] at this
    exact lt_irrefl _ this
  rw [show (12 * p : F) = 2 * (6 * p) by ring, map_mul, h2', hVal6p, one_mul]

private lemma projectiveVanishingOrder_pos_of_valuation_lt_one {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0)
    (h : v.valuation F x < 1) : 0 < projectiveVanishingOrder v x := by
  have hNonzero : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  unfold projectiveVanishingOrder
  rw [neg_pos, WithZero.log_lt_iff_lt_exp hNonzero, WithZero.exp_zero]
  exact h

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem exists_special_point_matching_translate
    (hFrickeInv : frickeInvariance) (hFrickeExp : frickeIntegralExpansion) (hFricke3 : frickeRelations) (hWpUnits : wpDifferenceUnits)
    (hOrbitPoly : orbitPolynomialIntegral) (hSurjective7 : jSurjectiveOrbits) (hIndexJ : latticeJEqJ) (hQExpPoly : QExpansionPolynomialInJ)
    (hSymmPoly : SymmetricFunctionsPolynomialInJ)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 37 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : CompatibleTorsionBasis F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : LiesAbovePrime2 w v) (hOrdZero3 : projectiveVanishingOrder v (6 * p : F) = 0)
    {c : ℕ} (hc : c = 0 ∨ c = 1728) (hjc : v.valuation F (jInv2 W - c) < 1)
    (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0)
    (hExtends4 : ValuationExtendsPrimeOrder ι w K hK v') (hContains10 : ContainsEllipticModularValues K p c) :
    ∃ g : SL(2, ℤ), FrickeValuesCongruentAtTranslate ι w p (ellipticFrickeIndex c) P.τ (ellipticReferencePoint c) g K v' := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hLeftInv : modularJ (ellipticReferencePoint c) = c := by
    rcases hc with rfl | rfl
    · have e : ellipticReferencePoint 0 = UpperHalfPlane.ρ := UpperHalfPlane.ext (Complex.ext
        (by simp [ellipticReferencePoint, UpperHalfPlane.ρ]) (by simp [ellipticReferencePoint, UpperHalfPlane.ρ]))
      rw [e, modular_j_rho_eq_zero, Nat.cast_zero]
    · have e : ellipticReferencePoint 1728 = UpperHalfPlane.I := by simp [ellipticReferencePoint]
      rw [e, modular_j_I_eq_1728, Nat.cast_ofNat]
  obtain ⟨Λ, hΛ, hτ, -⟩ := P.lattice
  have hDeltaNe : (W.map (ι.comp (algebraMap F L))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  have hJTau : modularJ P.τ = ι (algebraMap F L (jInv2 W)) := by
    rw [jFunction_eq_jInvariant_of_ratio hIndexJ _ hDeltaNe Λ hΛ P.τ hτ]
    simp [jInv2, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  set k := ellipticFrickeIndex c with hk
  set τ₀ := ellipticReferencePoint c with hTauHalf
  set m : ℕ := frickeScale k p with hm
  have hm0 : (m : ℂ) ≠ 0 := by simp [m, frickeScale, hp0]
  have hIntegralMap : ∀ x : L, w.valuation L x ≤ 1 → v' ⟨ι x, hK x⟩ ≤ 1 := by
    intro x hx
    by_cases h0 : x = 0
    · have e : (⟨ι x, hK x⟩ : K) = 0 := Subtype.ext (by simp [h0])
      rw [e, map_zero]
      exact zero_le_one
    · rw [hExtends4 x h0]
      exact zpow_le_one_of_nonpos₀ one_le_two (neg_nonpos.2 ((order_nonneg_iff_valuation_le_one3 x).2 hx))
  have hvmOne : v' (m : K) = 1 := by
    have hValMOne : w.valuation L (m : L) = 1 := by
      have h : (m : L) = algebraMap F L ((12 * p : F) ^ (k.val + 1)) := by
        simp only [m, frickeScale, map_pow, map_mul, map_natCast, map_ofNat, Nat.cast_pow,
          Nat.cast_mul, Nat.cast_ofNat]
      rw [h, valuation_algebra_map_eq_pow hwv, map_pow, valuation_twelve_p_of_order_six_p hp0 hOrdZero3, one_pow, one_pow]
    have e : (m : K) = ⟨ι (m : L), hK _⟩ := Subtype.ext (by simp)
    have hmNeZero : (m : L) ≠ 0 := by
      intro h
      rw [h, map_zero] at hValMOne
      exact zero_ne_one hValMOne
    rw [e, hExtends4 _ hmNeZero]
    simp [projectiveVanishingOrder, hValMOne]
  let := modularGroupVectorAction p
  set Ξ : (Fin 2 → ZMod p) → ℍ → ℂ :=
    fun b τ => if b = 0 then 0 else (m : ℂ) * frickeFunction k p b τ with hXiSpec
  have hBetaExists : ∀ b, ∃ β : ℕ → ℂ, (∀ n, β n ∈ cyclotomicIntegers p) ∧ HasShiftedQExpansion p p (Ξ b) β := by
    intro b
    by_cases hb : b = 0
    · have h0 : Ξ b = fun _ => 0 := funext fun τ => by simp [Ξ, hb]
      refine ⟨0, fun _ => zero_mem _, ?_⟩
      rw [h0]
      exact ⟨mdifferentiable_const, fun τ => by simp [hasSum_zero]⟩
    · obtain ⟨β, hβ, hE⟩ := hFrickeExp k p b hb
      have h1 : Ξ b = fun τ => (m : ℂ) * frickeFunction k p b τ := funext fun τ => by simp [Ξ, hb]
      exact ⟨β, hβ, h1 ▸ hE⟩
  have hinv : ∀ (g : SL(2, ℤ)) b τ, Ξ (g • b) (g • τ) = Ξ b τ := by
    intro g b τ
    change Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec b) (g • τ) = Ξ b τ
    by_cases hb : b = 0
    · simp [Ξ, hb]
    · simp only [Ξ, hb, modular_mul_vec_ne_zero g hb, ↓reduceIte]
      rw [hFrickeInv k p g b τ]
  obtain ⟨H, hH⟩ := hOrbitPoly (cyclotomicIntegers p) (Fin 2 → ZMod p) p p Ξ
    (Fact.out : p.Prime).pos hBetaExists hinv
  obtain ⟨E, hTowerLe, hEBound, hHReal⟩ : ∃ E : Finset (Equiv.Perm (Fin 2 → ZMod p)),
      (∀ e ∈ E, ∃ g : SL(2, ℤ), ∀ b, g • b = e b) ∧ 1 ∈ E ∧ ∀ τ : ℍ,
        permutationOrbitPolynomial E (fun b => Ξ b τ) =
          MvPolynomial.map (Polynomial.eval₂RingHom (cyclotomicIntegers p).subtype (modularJ τ)) H := by
    refine ⟨_, ?_, ?_, hH⟩
    · intro e he
      exact (Finset.mem_filter.1 he).2
    · exact Finset.mem_filter.2 ⟨by convert Finset.mem_univ _, 1, fun b => one_smul _ b⟩
  set R₀ : Subring ℂ := ((w.valuation L).integer).map ι with hR₀
  have hCycloLe : cyclotomicIntegers p ≤ R₀ := by
    rw [cyclotomicIntegers, Subring.closure_le, Set.singleton_subset_iff]
    have hprim : IsPrimitiveRoot (ι ζ) p := hζ.map_of_injective ι.injective
    have hCharPow : ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow]
      simp
    obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one hCharPow
    refine ⟨ζ ^ i, ?_, by rw [map_pow, hi]⟩
    have hIntegers : (w.valuation L).Integers (w.valuation L).integer := Valuation.integer.integers _
    have hZetaIntegral : IsIntegral (w.valuation L).integer ζ := ⟨Polynomial.X ^ p - Polynomial.C 1,
      Polynomial.monic_X_pow_sub_C 1 hp0, by simp [hζ.pow_eq_one]⟩
    exact Subring.pow_mem _ (hIntegers.mem_of_integral hZetaIntegral) i
  have hRK : ∀ z ∈ R₀, ∃ h : z ∈ K, v' ⟨z, h⟩ ≤ 1 := by
    rintro z ⟨x, hx, rfl⟩
    exact ⟨hK x, hIntegralMap x hx⟩
  let φK : cyclotomicIntegers p →+* K :=
    (cyclotomicIntegers p).subtype.codRestrict K fun a => (hRK _ (hCycloLe a.2)).1
  have hPhiKLe : ∀ a, v' (φK a) ≤ 1 := fun a => (hRK _ (hCycloLe a.2)).2
  have hSubtypeComp : K.subtype.comp φK = (cyclotomicIntegers p).subtype := RingHom.ext fun _ => rfl
  let j₁ : K := ⟨ι (algebraMap F L (jInv2 W)), hK _⟩
  let j₀ : K := ⟨ι (c : L), hK _⟩
  have hJInvLe : v.valuation F (jInv2 W) ≤ 1 := by
    have e : jInv2 W = (jInv2 W - c) + c := by ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le hjc.le (valuation_natCast_le_one c))
  have hj₁ : v' j₁ ≤ 1 := hIntegralMap _ (by rw [valuation_algebra_map_eq_pow hwv]; exact pow_le_one' hJInvLe _)
  have hJZeroLe : v' j₀ ≤ 1 := hIntegralMap _ (by
    have h := valuation_natCast_le_one (v := v) c
    have e : ((c : ℕ) : L) = algebraMap F L (c : F) := by simp
    rw [e, valuation_algebra_map_eq_pow hwv]
    exact pow_le_one' h _)
  have hJDiffLt : v' (j₁ - j₀) < 1 := by
    have e : j₁ - j₀ = ⟨ι (algebraMap F L (jInv2 W - c)), hK _⟩ := Subtype.ext (by simp [j₁, j₀])
    rw [e]
    by_cases hz : jInv2 W - (c : F) = 0
    · have e0 : (⟨ι (algebraMap F L (jInv2 W - c)), hK _⟩ : K) = 0 := Subtype.ext (by simp [hz])
      rw [e0, map_zero]
      exact zero_lt_one
    · rw [hExtends4 _ ((map_ne_zero _).2 hz)]
      refine zpow_lt_one_of_neg₀ one_lt_two (neg_neg_of_pos ?_)
      rw [vanishing_order_algebraMap_eq_mul_ramification hwv]
      have he : 0 < relativeRamificationIndex (F := F) w := by
        unfold relativeRamificationIndex
        exact Ideal.ramificationIdx_pos _ _
      exact mul_pos (by exact_mod_cast he) (projectiveVanishingOrder_pos_of_valuation_lt_one hz hjc)
  have hXiMem : ∀ b, Ξ b P.τ ∈ K := by
    intro b
    by_cases hb : b = 0
    · simp only [Ξ, hb, ↓reduceIte]
      exact K.zero_mem
    · have e : Ξ b P.τ = ι ((m : L) * algebraicFrickeValue2 P.e k b) := by
        simp [Ξ, hb, map_algebraic_fricke_value hΔ P k hb]
      rw [e]
      exact hK _
  have hXiMemBase : ∀ b, Ξ b τ₀ ∈ K := by
    intro b
    by_cases hb : b = 0
    · simp only [Ξ, hb, ↓reduceIte]
      exact K.zero_mem
    · simp only [Ξ, hb, ↓reduceIte]
      have h := (hContains10 1 k b b).1
      rw [one_smul] at h
      exact K.mul_mem (natCast_mem K m) h
  let y₁ : (Fin 2 → ZMod p) → K := fun b => ⟨Ξ b P.τ, hXiMem b⟩
  let y₀ : (Fin 2 → ZMod p) → K := fun b => ⟨Ξ b τ₀, hXiMemBase b⟩
  have h₁ : permutationOrbitPolynomial E y₁ = MvPolynomial.map (Polynomial.eval₂RingHom φK j₁) H :=
    orbit_identity_of_injective_map K.subtype Subtype.val_injective φK j₁ H (by
      rw [hSubtypeComp, show K.subtype j₁ = modularJ P.τ from hJTau.symm]
      exact hHReal P.τ)
  have h₀ : permutationOrbitPolynomial E y₀ = MvPolynomial.map (Polynomial.eval₂RingHom φK j₀) H :=
    orbit_identity_of_injective_map K.subtype Subtype.val_injective φK j₀ H (by
      rw [hSubtypeComp, show K.subtype j₀ = modularJ τ₀ by simp [j₀, hLeftInv]]
      exact hHReal τ₀)
  obtain ⟨e, heE, he⟩ := exists_perm_of_congruent_orbit_data v' φK hPhiKLe hEBound H hj₁ hJZeroLe hJDiffLt h₁ h₀
  obtain ⟨g, hg⟩ := hTowerLe e heE
  refine ⟨g⁻¹, fun a ha => ?_⟩
  have hga : e a ≠ 0 := by
    rw [← hg a]
    exact modular_mul_vec_ne_zero g ha
  have hFrickeTransform : frickeFunction k p a (g⁻¹ • τ₀) = frickeFunction k p (e a) τ₀ := by
    rw [← hg a]
    have h := hFrickeInv k p g⁻¹ (g • a) τ₀
    rwa [show ((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec (g • a) = a from inv_smul_smul g a] at h
  have hFrickeMem : frickeFunction k p a P.τ ∈ K := by
    rw [← map_algebraic_fricke_value hΔ P k ha]
    exact hK _
  have hFrickeInvMem : frickeFunction k p a (g⁻¹ • τ₀) ∈ K := (hContains10 g⁻¹ k a a).1
  have hValInvMul : ∀ z : K, v' ((m : K)⁻¹ * z) = v' z := fun z => by
    rw [map_mul, map_inv₀, hvmOne, inv_one, one_mul]
  have e₁ : (⟨_, hFrickeMem⟩ : K) = (m : K)⁻¹ * y₁ a :=
    Subtype.ext (by simp [y₁, Ξ, ha, hm0])
  have e₂ : (⟨_, hFrickeInvMem⟩ : K) = (m : K)⁻¹ * y₀ (e a) :=
    Subtype.ext (by
      change frickeFunction k p a (g⁻¹ • τ₀) = _
      rw [hFrickeTransform]
      simp [y₀, Ξ, hga, hm0])
  refine ⟨hFrickeMem, hFrickeInvMem, ?_, ?_⟩
  · rw [e₂, hValInvMul]
    exact (he a).1
  · rw [e₁, e₂, ← mul_sub, hValInvMul]
    exact (he a).2

end ArithmeticResults
