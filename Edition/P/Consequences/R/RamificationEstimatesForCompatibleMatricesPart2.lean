/- Reading edition
Combines valuation estimates and Fricke matching hypotheses for two curves to obtain a
ramification estimate involving the size of a finite set of compatible matrices.
-/

module
public import P.Consequences.E.EllipticReferencePointsAndFrickeCongruencesPart3
public import P.Consequences.Q.QExpansionPolynomialInJStatementsPart3
public import P.Consequences.R.RamificationSumOverPrimesAbovePart3
public import P.Consequences.F.FrickeEllipticOrbitSeparationLargePrimes
public import P.Consequences.O.OrbitPolynomialCardinalityBounds
public import P.Consequences.V.VanishingOrderAtEllipticPointsBoundPart3
import P.Consequences.J.JFunctionMatchesCurveInvariantPart3

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

section Helpers

private lemma valuation_nat_cast_le_one {K : Type} [Field K] (v : Valuation K ℝ≥0) (n : ℕ) :
    v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact (v.map_add _ _).trans (max_le ih (le_of_eq v.map_one))

private lemma order_pos_of_valuation_lt_one4 {F : Type} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) (h : v.valuation F x < 1) :
    0 < projectiveVanishingOrder v x := by
  have hValNeZero : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  unfold projectiveVanishingOrder
  rw [neg_pos, WithZero.log_lt_iff_lt_exp hValNeZero, WithZero.exp_zero]
  exact h

private lemma le_of_two_rpow_le_two_rpow2 {a b : ℝ} (h : (2 : ℝ≥0) ^ a ≤ (2 : ℝ≥0) ^ b) : a ≤ b := by
  have h' := NNReal.coe_le_coe.2 h
  rw [NNReal.coe_rpow, NNReal.coe_rpow, NNReal.coe_ofNat] at h'
  exact (Real.rpow_le_rpow_left_iff one_lt_two).1 h'

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

omit [NumberField F] [NumberField L] [FiniteDimensional F L] [IsGalois F L] in
private lemma modular_j_eq_embedded_curve_j (hIndexJ : latticeJEqJ) {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ}
    [Fact p.Prime] {ι : L →+* ℂ} {ζ : L} (P : CompatibleTorsionBasis F L W p ι ζ) :
    modularJ P.τ = ι (algebraMap F L (jInv2 W)) := by
  obtain ⟨Λ, hΛ, hτ, -⟩ := P.lattice
  have hDeltaNe : (W.map (ι.comp (algebraMap F L))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  rw [jFunction_eq_jInvariant_of_ratio hIndexJ _ hDeltaNe Λ hΛ P.τ hτ]
  simp [jInv2, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]

omit [FiniteDimensional F L] [IsGalois F L] in
private lemma embedded_j_sub_valuation_bound {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 L)}
    (hwv : LiesAbovePrime2 w v) {ι : L →+* ℂ} (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K)
    (v' : Valuation K ℝ≥0) (hExtends4 : ValuationExtendsPrimeOrder ι w K hK v') {j : F} {c : ℕ}
    (hj : v.valuation F (j - c) < 1) :
    v' ⟨ι (algebraMap F L (j - c)), hK _⟩ ≤ (2 : ℝ≥0) ^ (-(relativeRamificationIndex (F := F) w : ℤ)) := by
  by_cases h0 : j - c = 0
  · have : (⟨ι (algebraMap F L (j - c)), hK _⟩ : K) = 0 := by
      ext
      simp [h0]
    rw [this, map_zero]
    positivity
  rw [hExtends4 _ ((map_ne_zero _).2 h0), vanishing_order_algebraMap_eq_mul_ramification hwv]
  have h1 : 1 ≤ projectiveVanishingOrder v (j - c) := order_pos_of_valuation_lt_one4 h0 hj
  apply zpow_le_zpow_right₀ one_le_two
  have : (0 : ℤ) ≤ relativeRamificationIndex (F := F) w := by positivity
  nlinarith

theorem compatible_matrix_card_ramification
    (hFrickeInv : frickeInvariance) (hFrickeExp : frickeIntegralExpansion) (hFrickeAux : frickeGaloisAction) (hFrickeRel : frickeRelations)
    (hWpUnits : wpDifferenceUnits) (hOrbitPoly : orbitPolynomialIntegral) (hRigidity5 : matrixAgreementRigidity) (hJSurj : jSurjectiveOrbits)
    (hJRamification : jRamificationOrder) (hIndexJ : latticeJEqJ) (hPuiseux : puiseuxRootBound) (hQExpPoly : QExpansionPolynomialInJ)
    (hSymmPoly : SymmetricFunctionsPolynomialInJ) (hTwoVarQExp : TwoVariableQExpansionPolynomialInJ)
    {W₁ W₂ : WeierstrassCurve F} (hΔ₁ : W₁.Δ ≠ 0) (hDeltaTwoNe2 : W₂.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P₁ : CompatibleTorsionBasis F L W₁ p ι ζ)
    (P₂ : CompatibleTorsionBasis F L W₂ p ι ζ) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → cyclotomicIntegers p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomicIntegers p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : ModularExpansionData t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ρ : L) (hρ : ι ρ = R ψ P₁.τ P₂.τ)
    (hRhoNonneg22 : ρ ≠ 0) {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)}
    (hwv : LiesAbovePrime2 w v) (hOrdZero3 : projectiveVanishingOrder v (6 * p : F) = 0) {c : ℕ} (hc : c = 0 ∨ c = 1728)
    (hc₁ : v.valuation F (jInv2 W₁ - c) < 1) (hc₂ : v.valuation F (jInv2 W₂ - c) < 1)
    {g₁ g₂ : SL(2, ℤ)} (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0)
    (hExtends4 : ValuationExtendsPrimeOrder ι w K hK v') (hModular6 : ContainsEllipticModularValues K p c)
    (hm₁ : FrickeValuesCongruentAtTranslate ι w p (ellipticFrickeIndex c) P₁.τ (ellipticReferencePoint c) g₁ K v')
    (hm₂ : FrickeValuesCongruentAtTranslate ι w p (ellipticFrickeIndex c) P₂.τ (ellipticReferencePoint c) g₂ K v')
    (s : Finset (Matrix (Fin 2) (Fin 2) ℤ))
    (hs : ∀ X ∈ s, IsSmallModularWitness ψ X ∧ IsMobiusTransform X (g₁ • ellipticReferencePoint c) (g₂ • ellipticReferencePoint c) ∧ -X ∉ s) :
    (N * s.card * relativeRamificationIndex (F := F) w : ℝ) / 3 ≤ projectiveVanishingOrder w ρ := by
  classical
  set μ₀ := N * s.card with hμ₀
  set e' : ℕ := if c = 0 then 3 else 2 with hTorsionRange
  have hePos : 0 < e' := by rw [hTorsionRange]; split_ifs <;> norm_num
  have heLeThree : (e' : ℝ) ≤ 3 := by rw [hTorsionRange]; split_ifs <;> norm_num
  obtain ⟨T₁, hl₁, he₁, hv₁, hTOneAux, hu₁⟩ := frickeProduct_vanishing_and_unit hFrickeInv hFrickeExp hWpUnits hRigidity5
    hIndexJ hSymmPoly hp hζ hwv hOrdZero3 hc K hK v' hExtends4 hModular6 hm₁ μ₀
  obtain ⟨T₂, hl₂, he₂, hv₂, hTTwoAux, hu₂⟩ := frickeProduct_vanishing_and_unit hFrickeInv hFrickeExp hWpUnits hRigidity5
    hIndexJ hSymmPoly hp hζ hwv hOrdZero3 hc K hK v' hExtends4 hModular6 hm₂ μ₀
  obtain ⟨Q, hQSpec, hQi, hQAux, hQReal⟩ := exists_approx_polynomial_relation hTwoVarQExp hζ hR ψ hψ K hK v' hExtends4 s hs hl₁ hl₂
    he₁ he₂ hv₁ hv₂
  have hj₁ : modularJ P₁.τ ∈ K := (modular_j_eq_embedded_curve_j hIndexJ hΔ₁ P₁) ▸ hK _
  have hj₂ : modularJ P₂.τ ∈ K := (modular_j_eq_embedded_curve_j hIndexJ hDeltaTwoNe2 P₂) ▸ hK _
  have hy : R ψ P₁.τ P₂.τ * T₁ P₁.τ * T₂ P₂.τ ∈ K :=
    mul_mem (mul_mem (hρ ▸ hK ρ) hTOneAux) hTTwoAux
  set x : Fin 2 → K := ![⟨_, hj₁⟩, ⟨_, hj₂⟩] with hx
  set y : K := ⟨_, hy⟩ with hyDef2
  have hQRealApplied := hQReal P₁.τ P₂.τ hj₁ hj₂ hy
  have hDistLe : ∀ k, v' (x k - (c : K)) ≤ (2 : ℝ≥0) ^ (-(relativeRamificationIndex (F := F) w : ℤ)) := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · have e : x 0 - (c : K) = ⟨ι (algebraMap F L (jInv2 W₁ - c)), hK _⟩ := by
        ext
        simp [x, modular_j_eq_embedded_curve_j hIndexJ hΔ₁ P₁]
      rw [e]
      exact embedded_j_sub_valuation_bound hwv K hK v' hExtends4 hc₁
    · have e : x 1 - (c : K) = ⟨ι (algebraMap F L (jInv2 W₂ - c)), hK _⟩ := by
        ext
        simp [x, modular_j_eq_embedded_curve_j hIndexJ hDeltaTwoNe2 P₂]
      rw [e]
      exact embedded_j_sub_valuation_bound hwv K hK v' hExtends4 hc₂
  have hTwoPowLe : (2 : ℝ≥0) ^ (-(relativeRamificationIndex (F := F) w : ℤ)) ≤ 1 :=
    zpow_le_one_of_nonpos₀ one_le_two (by simp)
  have hint : ∀ k, v' ((fun _ => (c : K)) k) ≤ 1 ∧ v' (x k) ≤ 1 := by
    intro k
    refine ⟨valuation_nat_cast_le_one v' c, ?_⟩
    have e : x k = (x k - (c : K)) + (c : K) := by ring
    rw [e]
    exact (v'.map_add _ _).trans
      (max_le ((hDistLe k).trans hTwoPowLe) (valuation_nat_cast_le_one v' c))
  have hSubsetApplied := hPuiseux K v' μ₀ (fun _ => e') (fun _ => (c : K)) x Q y (fun _ => hePos) hQSpec hint
    (fun i m => shifted_poly_coeff_integral v' c _ (hQi i) m)
    (fun i m hm => vanishing_order_le_shifted_degree hJRamification hIndexJ hc _ g₁ g₂ _ (hQAux i) m hm) hQRealApplied
  have hyv : v' y = (2 : ℝ≥0) ^ (-projectiveVanishingOrder w ρ) := by
    have e : y = ⟨ι ρ, hK ρ⟩ * ⟨_, hTOneAux⟩ * ⟨_, hTTwoAux⟩ := by
      ext
      simp [y, hρ]
    rw [e, map_mul, map_mul, hu₁, hu₂, mul_one, mul_one, hExtends4 ρ hRhoNonneg22]
  set B : ℝ≥0 := (2 : ℝ≥0) ^ (-(relativeRamificationIndex (F := F) w : ℝ) / e') with hB
  have hsup : (⨆ k, (v' (x k - (fun _ => (c : K)) k) : ℝ≥0) ^ ((1 : ℝ) / e')) ≤ B := by
    refine ciSup_le fun k => ?_
    have h1 := NNReal.rpow_le_rpow (hDistLe k) (by positivity : (0 : ℝ) ≤ 1 / e')
    refine h1.trans (le_of_eq ?_)
    rw [hB, ← NNReal.rpow_intCast, ← NNReal.rpow_mul]
    congr 1
    push_cast
    ring
  have hfin := hSubsetApplied.trans (pow_le_pow_left₀ (by positivity) hsup μ₀)
  rw [hyv, hB, ← NNReal.rpow_natCast, ← NNReal.rpow_mul, ← NNReal.rpow_intCast] at hfin
  have hFin := le_of_two_rpow_le_two_rpow2 hfin
  have key : (relativeRamificationIndex (F := F) w : ℝ) * μ₀ / e' ≤ projectiveVanishingOrder w ρ := by
    have : -(relativeRamificationIndex (F := F) w : ℝ) / e' * μ₀ = -((relativeRamificationIndex (F := F) w : ℝ) *
      μ₀ / e') := by ring
    rw [Int.cast_neg] at hFin
    linarith
  have h3 : (relativeRamificationIndex (F := F) w : ℝ) * μ₀ / 3 ≤ (relativeRamificationIndex (F := F) w : ℝ) * μ₀ / e' :=
    div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (by exact_mod_cast hePos) heLeThree
  have hScaleEq : (N * s.card * relativeRamificationIndex (F := F) w : ℝ) / 3 =
      (relativeRamificationIndex (F := F) w : ℝ) * μ₀ / 3 := by
    rw [hμ₀]
    push_cast
    ring
  rw [hScaleEq]
  exact h3.trans key

end ArithmeticResults
