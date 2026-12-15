/- Reading edition
Defines the short Weierstrass curve with coefficients −g2/4 and −g3/4, shows its
compatibility with a period pair, and finds a subfield with an extended valuation
containing algebraic invariants and torsion ℘-values.
-/

module
public import P.Consequences.W.WeierstrassCoordinateLawsAndDivisionLattices
public import P.Consequences.A.AlgebraicValuesAtCMPoints
import P.Consequences.A.AlgebraicityOfEllipticTorsionCoordinates
import P.Consequences.W.WeierstrassUniformizationHom
import P.Consequences.C.ComplexWeierstrassPeriodExistence
import P.Consequences.W.WeierstrassPSurjectiveEvenFibers
import P.Consequences.W.WeierstrassHalfPeriodsAndDiscriminant

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

section Torsion

open WeierstrassCurve WeierstrassCurve.Affine

private noncomputable def affinePointX {W : WeierstrassCurve ℂ} : W.toAffine.Point → ℂ
  | 0 => 0
  | .some x _ _ => x

private noncomputable def affinePointY {W : WeierstrassCurve ℂ} : W.toAffine.Point → ℂ
  | 0 => 0
  | .some _ y _ => y

private def shortWeierstrassOfInvariants {F : Type} [Field F] (a b : F) : WeierstrassCurve F :=
  ⟨0, 0, 0, -(a / 4), -(b / 4)⟩

private lemma map_shortWeierstrass {F : Type} [Field F] (σ : F →+* ℂ) (a b : F) :
    (shortWeierstrassOfInvariants a b).map σ = shortWeierstrassOfInvariants (σ a) (σ b) := by
  ext <;> simp [shortWeierstrassOfInvariants, map_div₀, map_ofNat]

private lemma shortWeierstrass_compatible (M : PeriodPair) :
    IsCompatiblePeriodPair (shortWeierstrassOfInvariants M.g₂ M.g₃) M := by
  refine ⟨?_, ?_⟩ <;> simp only [shortWeierstrassOfInvariants, c₄, c₆, b₂, b₄, b₆] <;> ring

end Torsion

open WeierstrassCurve WeierstrassCurve.Affine in
theorem exists_subfield_valuation_with_torsion {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ)
    (w : HeightOneSpectrum (𝓞 L)) (M : PeriodPair) (hg₂ : IsAlgebraic ℚ M.g₂)
    (hg₃ : IsAlgebraic ℚ M.g₃) {m : ℕ} (hm : 0 < m) :
    ∃ (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v : Valuation K ℝ≥0), ValuationExtendsPrimeOrder ι w K hK v ∧
      M.g₂ ∈ K ∧ M.g₃ ∈ K ∧ ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
        M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K := by
  have hF := weierstrassP_surjective_and_fibers
  set E := IntermediateField.adjoin ℚ ({M.g₂, M.g₃} : Set ℂ)
  have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin (by
    rintro s (rfl | rfl)
    exacts [hg₂.isIntegral, hg₃.isIntegral])
  have : NumberField E := ⟨⟩
  let a : E := ⟨M.g₂, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let b : E := ⟨M.g₃, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let σ : E →+* ℂ := E.val.toRingHom
  set C := (shortWeierstrassOfInvariants a b).map σ with hCDef17
  have hCurveEq : C = shortWeierstrassOfInvariants M.g₂ M.g₃ := map_shortWeierstrass σ a b
  have hL : IsCompatiblePeriodPair C M := hCurveEq ▸ shortWeierstrass_compatible M
  have hΔ : (shortWeierstrassOfInvariants a b).Δ ≠ 0 := by
    intro h
    apply ((discriminant_and_zeros_of_wp_fibers hF) M).1
    have hC : C.Δ = 0 := by rw [hCDef17, WeierstrassCurve.map_Δ, h, map_zero]
    rw [latticeDiscriminant2, hL.1, hL.2, ← hC]
    linear_combination -C.c_relation / 1728
  set T := {P : C.toAffine.Point | m • P = 0}
  have hT : T.Finite := torsion_points_finite hF hL hm
  have hTAlgebraic : ∀ P ∈ T, IsAlgebraic ℚ (affinePointX P) ∧ IsAlgebraic ℚ (affinePointY P) := by
    rintro (_ | ⟨x, y, h⟩) hP
    · exact ⟨isAlgebraic_zero, isAlgebraic_zero⟩
    · exact torsion_coords_algebraic_over_rat exists_complex_weierstrass_periods hF (shortWeierstrassOfInvariants a b) σ hΔ hm h hP
  set S := affinePointX '' T ∪ affinePointY '' T ∪ {M.g₂, M.g₃}
  have hS : S.Finite := ((hT.image _).union (hT.image _)).union (by simp)
  have hSAlgebraic : ∀ s ∈ S, IsAlgebraic ℚ s := by
    rintro s ((⟨P, hP, rfl⟩ | ⟨P, hP, rfl⟩) | (rfl | rfl))
    exacts [(hTAlgebraic P hP).1, (hTAlgebraic P hP).2, hg₂, hg₃]
  obtain ⟨K, hK, v, hSK, hvSpec⟩ := exists_subfield_extending_valuation ι w S hS hSAlgebraic
  refine ⟨K, hK, v, hvSpec, hSK (by simp [S]), hSK (by simp [S]), fun z hzMem hz => ?_⟩
  obtain ⟨h, hP⟩ := weierstrassPoint_exists_some hF hL hz
  have hWeierMemT : weierstrassPoint C M z ∈ T := by
    change m • weierstrassPoint C M z = 0
    rw [← show weierstrassUniformizationHom hF hL z = weierstrassPoint C M z from rfl, ← map_nsmul, nsmul_eq_mul]
    exact (weierstrassPoint_eq_zero_iff hF hL _).2 hzMem
  have hx : affinePointX (weierstrassPoint C M z) = M.weierstrassP z := by
    rw [hP]
    change uniformizationX C M z = _
    rw [uniformizationX, hCurveEq]
    simp [shortWeierstrassOfInvariants, b₂]
  have hy : 2 * affinePointY (weierstrassPoint C M z) = M.derivWeierstrassP z := by
    rw [hP]
    change 2 * uniformizationY C M z = _
    rw [uniformizationY, hCurveEq]
    simp [shortWeierstrassOfInvariants]
    ring
  refine ⟨hx ▸ hSK (Or.inl (Or.inl ⟨_, hWeierMemT, rfl⟩)), hy ▸ K.mul_mem (ofNat_mem K 2) ?_⟩
  exact hSK (Or.inl (Or.inr ⟨_, hWeierMemT, rfl⟩))

end ArithmeticResults.DegreeTheory
