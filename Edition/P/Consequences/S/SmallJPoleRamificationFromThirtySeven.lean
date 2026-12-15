/- Reading edition
Constructs a nonzero element fixed by automorphisms acting trivially on p-torsion and
satisfying a ramification relation when p ≥ 37 and the j-pole order lies between zero and
p.
-/

module
public import P.Consequences.E.ExceptionalPrimesAndTorsionGaloisDataPart2
public import P.Consequences.F.FrickeFunctionStatementsDuplicate
public import P.Consequences.A.AlgebraicFrickeValuesFromTorsionPart2
public import P.Consequences.F.FrickeDifferenceOrderAtSmallPolesPart2
import Mathlib.NumberTheory.RamificationInertia.Valuation

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private lemma order_algebraMap_eq_ramification_mul {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)}
    (hwv : LiesAbovePrime2 w v) (x : F) :
    projectiveVanishingOrder w (algebraMap F L x) = relativeRamificationIndex (F := F) w * projectiveVanishingOrder v x := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨hwv.symm⟩
  have h := HeightOneSpectrum.valuation_liesOver L v w x
  rw [Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot] at h
  unfold projectiveVanishingOrder relativeRamificationIndex
  rw [← h, WithZero.log_pow]
  rw [nsmul_eq_mul]
  ring

omit [NumberField F] [NumberField L] in
private lemma galois_map_point {W : WeierstrassCurve F} (σ : L ≃ₐ[F] L) (Q : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) Q).xRep 0 = σ (Q.xRep 0) := by
  rcases Q with _ | ⟨x, y, h⟩
  · simp [WeierstrassCurve.Affine.Point.map, WeierstrassCurve.Affine.Point.xRep]
  · simp [WeierstrassCurve.Affine.Point.map_some]

omit [NumberField F] [NumberField L] in
private lemma fixes_fricke_zero_of_trivial_action {W : WeierstrassCurve F} {p : ℕ}
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) {σ : L ≃ₐ[F] L}
    (hσ : RepresentsTorsionAction e σ 1) (a : Fin 2 → ZMod p) :
    σ (algebraicFrickeValue2 e 0 a) = algebraicFrickeValue2 e 0 a := by
  have hx : σ ((e a).xRep 0) = (e a).xRep 0 := by
    rw [← galois_map_point σ, hσ a, Matrix.one_mulVec]
  simp only [algebraicFrickeValue2, map_div₀, map_mul, map_add, AlgEquiv.commutes, map_ofNat, hx]

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem exists_torsion_fixed_element_of_order
    (hFrickeInv : frickeInvariance) (hFrickeExp : frickeIntegralExpansion) (hFrickeAux : frickeGaloisAction) (hFricke3 : frickeRelations)
    (hWpUnits : wpDifferenceUnits) (hOrbitPoly : orbitPolynomialIntegral) (hRigidity7 : matrixAgreementRigidity) (hSurjective7 : jSurjectiveOrbits)
    (hJRamification : jRamificationOrder) (hIndexJ : latticeJEqJ) (hExistsC2 : frickeFirstCoeffDifference) (hPuiseux : puiseuxRootBound)
    (hQExpPoly : QExpansionPolynomialInJ) (hSymmPoly : SymmetricFunctionsPolynomialInJ) (hTwoVarQExp : TwoVariableQExpansionPolynomialInJ)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 37 ≤ p) {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (P : CompatibleTorsionBasis F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : LiesAbovePrime2 w v) (hOrdZero3 : projectiveVanishingOrder v (6 * p : F) = 0)
    (hWitness : 0 < -projectiveVanishingOrder v (jInv2 W) ∧ -projectiveVanishingOrder v (jInv2 W) < p) :
    ∃ y : L, y ≠ 0 ∧ (∀ σ : L ≃ₐ[F] L, RepresentsTorsionAction P.e σ 1 → σ y = y) ∧
      ∃ m : ℤ, ¬ (p : ℤ) ∣ m ∧ (p : ℤ) * projectiveVanishingOrder w y = relativeRamificationIndex (F := F) w * m := by
  have hpp : (p : ℕ).Prime := Fact.out
  have hN : 0 < relativeRamificationIndex (F := F) w := w.asIdeal.ramificationIdx_pos (𝓞 F)
  have hOrderMap : projectiveVanishingOrder w (algebraMap F L (jInv2 W)) = relativeRamificationIndex (F := F) w * projectiveVanishingOrder v (jInv2 W) :=
    order_algebraMap_eq_ramification_mul hwv _
  have hOrderNeg : projectiveVanishingOrder w (algebraMap F L (jInv2 W)) < 0 := by
    rw [hOrderMap]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast hN) (by omega)
  obtain ⟨a, b, ha, hb, hab⟩ := exists_fricke_difference_order_eq hFrickeInv hFrickeExp hFrickeAux hFricke3 hWpUnits hOrbitPoly hRigidity7 hSurjective7
    hJRamification hIndexJ hExistsC2 hPuiseux hQExpPoly hSymmPoly hTwoVarQExp hΔ hp hζ P hwv hOrdZero3 hWitness
  refine ⟨algebraicFrickeValue2 P.e 0 a - algebraicFrickeValue2 P.e 0 b, ?_, ?_,
    (p - 1) * projectiveVanishingOrder v (jInv2 W), ?_, ?_⟩
  ·
    intro h0
    rw [h0] at hab
    have hOrderZero : projectiveVanishingOrder w (0 : L) = 0 := by simp [projectiveVanishingOrder]
    rw [hOrderZero, mul_zero] at hab
    have hp1 : (0 : ℤ) < p - 1 := by
      have : (2 : ℤ) ≤ p := by exact_mod_cast hpp.two_le
      omega
    nlinarith
  · intro σ hσ
    rw [map_sub, fixes_fricke_zero_of_trivial_action P.e hσ, fixes_fricke_zero_of_trivial_action P.e hσ]
  ·
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
    have h2 : (2 : ℤ) ≤ p := by exact_mod_cast hpp.two_le
    rintro hd
    rcases hpz.dvd_or_dvd hd with ⟨t, ht⟩ | ⟨t, ht⟩
    · have h1 : 0 < t := by nlinarith
      have h3 : t < 1 := by nlinarith
      omega
    · have h1 : t < 0 := by nlinarith
      have h3 : -1 < t := by nlinarith
      omega
  · rw [hab, hOrderMap]
    ring

end ArithmeticResults
