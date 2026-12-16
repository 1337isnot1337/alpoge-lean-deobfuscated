/- Reading edition
Bounds heights of j-invariants of cyclic isogenous curves through Legendre parameters,
using coordinate height estimates and the relation 256(λ²−λ+1)³ = jλ²(λ−1)² to compare λ
and j heights.
-/

import Mathlib
import P.AdditionalResults.S.SubgroupCoordinateHeightBoundInstance
import P.AdditionalResults.L.LegendrePointFieldEmbedding
import P.AdditionalResults.L.LegendreTorsionCoordinateAlgebraicity
import P.AdditionalResults.M.ModularConstructionOfLegendrePeriods
import P.AdditionalResults.C.CyclicTorsionOverlattice
import P.AdditionalResults.L.LatticeQuotientIsogenyFormulas
import P.AdditionalResults.H.HeightInvarianceUnderFieldEmbeddings
import P.AdditionalResults.H.HeckeRelationGaloisEquivariance
import P.AdditionalResults.I.IsogenousCoefficientsAlgebraic
import P.AdditionalResults.L.LegendreCurveJInvariantAndNonCM
import P.AdditionalResults.Z.ZilberPinkReductionInterfaces
import P.AdditionalResults.A.AffineHeightToolkit
import P.AdditionalResults.A.AffineHeightSubmultiplicativity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.ZilberPinkReductionInterfaces.LegendreIsogenyHeights

open Polynomial WeierstrassCurve.Affine IntermediateField

noncomputable section

theorem coord_height_le_height {F : Type} [Field F] [NumberField F] [DecidableEq F] (l : F)
    (C : AddSubgroup (CyclicIsogenyBounds.legendreCurveAt l).toAffine.Point) (i : Fin 6) :
    Height.logHeight₁ (CyclicIsogenyBounds.V.subgroupHeightCoordinates l C i) ≤ Height.logHeight (CyclicIsogenyBounds.V.subgroupHeightCoordinates l C) := by
  rw [Height.logHeight₁_eq_logHeight]
  have e : ![CyclicIsogenyBounds.V.subgroupHeightCoordinates l C i, 1] = CyclicIsogenyBounds.V.subgroupHeightCoordinates l C ∘ ![i, 0] := by
    funext k
    fin_cases k <;> rfl
  rw [e]
  exact Height.logHeight_comp_le _ _

theorem j_invariant_height_bound {F : Type} [Field F] [NumberField F] (q r : F) :
    Height.logHeight₁ (q ^ 3 / (q ^ 3 - r ^ 2)) ≤
      (Module.finrank ℚ F : ℝ) * Real.log 2 + 6 * Height.logHeight₁ q +
        2 * Height.logHeight₁ r := by
  rw [div_eq_mul_inv]
  have h1 := Height.logHeight₁_mul_le (q ^ 3) (q ^ 3 - r ^ 2)⁻¹
  rw [Height.logHeight₁_inv, Height.logHeight₁_pow] at h1
  have h2 := Height.logHeight₁_sub_le (q ^ 3) (r ^ 2)
  rw [Height.logHeight₁_pow, Height.logHeight₁_pow] at h2
  have hw : (Height.totalWeight F : ℝ) = (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast NumberField.totalWeight_eq_finrank F
  rw [hw] at h2
  push_cast at h1 h2
  linarith

theorem isogeny_poly_coeffs {SampleDomain : Type} [Field SampleDomain] [CharZero SampleDomain] [DecidableEq SampleDomain] (l : SampleDomain)
    (C : AddSubgroup (CyclicIsogenyBounds.legendreCurveAt l).toAffine.Point) :
    (CyclicIsogenyBounds.g l C).coeff 1 = l - 5 * CyclicIsogenyBounds.subgroupDerivativeSum l C ∧
      (CyclicIsogenyBounds.g l C).coeff 0 = -4 * CyclicIsogenyBounds.legendreA2Coeff l * CyclicIsogenyBounds.subgroupDerivativeSum l C - 7 * CyclicIsogenyBounds.subgroupCubicMoment l C := by
  constructor <;> simp [CyclicIsogenyBounds.g, coeff_X, coeff_C, coeff_X_pow]

theorem curve_map_base_change {R S : Type} [Field R] [Field S] (φ : R →+* S) (l : R) :
    (CyclicIsogenyBounds.legendreCurveAt l).map φ = CyclicIsogenyBounds.legendreCurveAt (φ l) := by
  ext <;> simp [CyclicIsogenyBounds.legendreCurveAt, CyclicIsogenyBounds.legendreA2Coeff]

theorem affineHeight_periodJInvariant_le_of_isCyclicExtension (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] (relativeMass : F)
    (hNe19 : algebraMap F ℂ relativeMass ≠ 0) (hNeZero33 : algebraMap F ℂ relativeMass ≠ 1) (L : PeriodPair)
    (hc : CyclicIsogenyBounds.PeriodMethod.ad_cube_zero_real_cast L (CyclicIsogenyBounds.legendreA2Coeff (algebraMap F ℂ relativeMass)) = CyclicIsogenyBounds.f (algebraMap F ℂ relativeMass))
    (w : ℂ) (N : ℕ) (hN : 0 < N) (hMulMem17 : (N : ℂ) * w ∈ L.lattice)
    (hMinimal12 : ∀ k : ℕ, 0 < k → (k : ℂ) * w ∈ L.lattice → N ≤ k)
    (L' : PeriodPair) (hL' : ModularUnlikelyIntersections.G.IsCyclicExtension L L' w)
    (ten_pow_eight_le_T : (CyclicIsogenyBounds.legendreCurveAt relativeMass).toAffine.Point)
    (hTNeZero5 : ∀ m : (CyclicIsogenyBounds.legendreCurveAt relativeMass).toAffine.Point →+ (CyclicIsogenyBounds.legendreCurveAt (algebraMap F ℂ relativeMass)).toAffine.Point,
      (∀ (x y : F) (h : (CyclicIsogenyBounds.legendreCurveAt relativeMass).toAffine.Nonsingular x y),
        ∃ h' : (CyclicIsogenyBounds.legendreCurveAt (algebraMap F ℂ relativeMass)).toAffine.Nonsingular (algebraMap F ℂ x)
          (algebraMap F ℂ y), m (.some x y h) = .some _ _ h') →
      m ten_pow_eight_le_T = ModularUnlikelyIntersections.G.uniformizedPoint L (algebraMap F ℂ relativeMass) w) :
    CyclicIsogenyBounds.affineHeight2 (ModularUnlikelyIntersections.P.periodJInvariant L') ≤ CyclicIsogenyBounds.affineHeight2 (1728 : ℂ) + Real.log 2 +
      8 * (5 * CyclicIsogenyBounds.affineHeight2 (algebraMap F ℂ relativeMass) + 25 * Real.log (6 * (N : ℝ))) := by
  classical
  have : NumberField F := {}
  set ι := algebraMap F ℂ with iota3
  obtain ⟨m, hmProp, hmSpec⟩ := CyclicIsogenyBounds.C.exists_injective_legendre_point_map F ℂ ι relativeMass
  have hmAux := hTNeZero5 m hmSpec
  have hao : addOrderOf (ModularUnlikelyIntersections.G.uniformizedPoint L (ι relativeMass) w) = N := by
    refine (addOrderOf_eq_iff hN).2
      ⟨(ModularUnlikelyIntersections.G.ZeroEstimate.uniformization_nat_mul (ι relativeMass) L hc w N).1 hMulMem17, fun k hk hkCond h => ?_⟩
    exact absurd (hMinimal12 k hkCond ((ModularUnlikelyIntersections.G.ZeroEstimate.uniformization_nat_mul (ι relativeMass) L hc w k).2 h)) (not_le.2 hk)
  have hAddOrder2 : addOrderOf ten_pow_eight_le_T = N := by
    rw [← addOrderOf_injective m hmProp, hmAux, hao]
  have hFinAddOrder : IsOfFinAddOrder ten_pow_eight_le_T := addOrderOf_pos_iff.1 (hAddOrder2 ▸ hN)
  have : Finite (AddSubgroup.zmultiples ten_pow_eight_le_T) := hFinAddOrder.finite_zmultiples
  have hOrderEq10 : CyclicIsogenyBounds.legendreSubgroupCard relativeMass (AddSubgroup.zmultiples ten_pow_eight_le_T) = N := by
    unfold CyclicIsogenyBounds.legendreSubgroupCard
    rw [Nat.card_zmultiples, hAddOrder2]
  have hZMultiplesSpec := (CyclicIsogenyBounds.F.extended_subgroup_map_compatibility F ℂ ι relativeMass m hmSpec (AddSubgroup.zmultiples ten_pow_eight_le_T)).2.2.2.2
  rw [AddMonoidHom.map_zmultiples, hmAux] at hZMultiplesSpec
  have hLatticeLe : L.lattice ≤ L'.lattice := fun z hz => (hL' z).2 ⟨0, by simpa using hz⟩
  have h1 := CyclicIsogenyBounds.PeriodMethod.overlattice_cubic_eq_quotient (ι relativeMass) L L' hc hLatticeLe
  rw [ModularUnlikelyIntersections.G.ZeroEstimate.kernel_eq_zmultiples (ι relativeMass) L L' hc w hL'] at h1
  have hMapEq : CyclicIsogenyBounds.PeriodMethod.ad_cube_zero_real_cast L' (CyclicIsogenyBounds.legendreA2Coeff (ι relativeMass)) = (CyclicIsogenyBounds.g relativeMass (AddSubgroup.zmultiples ten_pow_eight_le_T)).map ι := by
    rw [h1]
    convert hZMultiplesSpec using 2
  have c1 := congrArg (fun p : ℂ[X] => p.coeff 1) hMapEq
  have c0 := congrArg (fun p : ℂ[X] => p.coeff 0) hMapEq
  simp only [coeff_map, (ModularUnlikelyIntersections.G.ZeroEstimate.shifted_cubic_coeffs L' _).1, (ModularUnlikelyIntersections.G.ZeroEstimate.shifted_cubic_coeffs L' _).2] at c1 c0
  have ha : CyclicIsogenyBounds.legendreA2Coeff (ι relativeMass) = ι (CyclicIsogenyBounds.legendreA2Coeff relativeMass) := by simp [CyclicIsogenyBounds.legendreA2Coeff]
  rw [ha] at c1 c0
  set C0 := AddSubgroup.zmultiples ten_pow_eight_le_T with hProdNonneg23
  obtain ⟨e1, e0⟩ := isogeny_poly_coeffs relativeMass C0
  rw [e1] at c1
  rw [e0] at c0
  set A := CyclicIsogenyBounds.legendreA2Coeff relativeMass
  set t1 := CyclicIsogenyBounds.subgroupDerivativeSum relativeMass C0
  set t2 := CyclicIsogenyBounds.subgroupCubicMoment relativeMass C0
  set G2 : F := 4 * (A ^ 2 / 3 - (relativeMass - 5 * t1)) with hGSq
  set rVal : F := 4 * (A ^ 3 / 27 - 4 * (A ^ 2 / 3 - (relativeMass - 5 * t1)) * A / 12 -
    (-4 * A * t1 - 7 * t2)) with hGCube
  simp only [map_mul, map_sub, map_neg, map_ofNat] at c1 c0
  have hg2 : L'.g₂ = ι G2 := by
    simp only [hGSq, map_mul, map_sub, map_div₀, map_pow, map_ofNat]
    linear_combination (-4) * c1
  have hg3 : L'.g₃ = ι rVal := by
    simp only [hGCube, map_mul, map_sub, map_div₀, map_pow, map_ofNat, map_neg]
    linear_combination (-4) * c0 + (4 * ι A / 3) * c1
  have hNNeZeroF : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  set q := CyclicIsogenyBounds.Q relativeMass C0 with hq
  set r := CyclicIsogenyBounds.R relativeMass C0 with hr
  have hq' : G2 = 12 * (N : F) ^ 2 * q := by
    rw [hq, CyclicIsogenyBounds.Q, hOrderEq10, hGSq]
    field_simp
    ring
  have hr' : rVal = -8 * (N : F) ^ 3 * r := by
    rw [hr, CyclicIsogenyBounds.R, hOrderEq10, hGCube]
    field_simp
    ring
  have hJInvLPrimeEq : ModularUnlikelyIntersections.P.periodJInvariant L' = 1728 * ι (q ^ 3 / (q ^ 3 - r ^ 2)) := by
    have e : 1728 * G2 ^ 3 / (G2 ^ 3 - 27 * rVal ^ 2) = 1728 * (q ^ 3 / (q ^ 3 - r ^ 2)) := by
      rw [hq', hr']
      have hk : (1728 * (N : F) ^ 6 : F) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hNNeZeroF)
      rw [show 1728 * (12 * (N : F) ^ 2 * q) ^ 3 = 1728 * ((1728 * (N : F) ^ 6) * q ^ 3) by ring,
        show (12 * (N : F) ^ 2 * q) ^ 3 - 27 * (-8 * (N : F) ^ 3 * r) ^ 2 =
          (1728 * (N : F) ^ 6) * (q ^ 3 - r ^ 2) by ring, mul_div_assoc,
        mul_div_mul_left _ _ hk]
    unfold ModularUnlikelyIntersections.P.periodJInvariant
    rw [hg2, hg3]
    have e' : ι (1728 * G2 ^ 3 / (G2 ^ 3 - 27 * rVal ^ 2)) =
        1728 * ι G2 ^ 3 / (ι G2 ^ 3 - 27 * ι rVal ^ 2) := by
      simp only [map_mul, map_sub, map_div₀, map_pow, map_ofNat]
    rw [← e', e, map_mul, map_ofNat]
  have hNeZero : relativeMass ≠ 0 := fun h => hNe19 (by rw [h, map_zero])
  have hMassNeOne : relativeMass ≠ 1 := fun h => hNeZero33 (by rw [h, map_one])
  have hV := CyclicIsogenyBounds.V.subgroup_coordinate_height_bound_proof F relativeMass hNeZero hMassNeOne C0
  rw [hOrderEq10] at hV
  have hq4 := coord_height_le_height relativeMass C0 4
  have hHeightAux := coord_height_le_height relativeMass C0 5
  have hLogHeightQLe : Height.logHeight₁ q ≤ Height.logHeight (CyclicIsogenyBounds.V.subgroupHeightCoordinates relativeMass C0) := hq4
  have hLogHeightLe : Height.logHeight₁ r ≤ Height.logHeight (CyclicIsogenyBounds.V.subgroupHeightCoordinates relativeMass C0) := hHeightAux
  have hz := j_invariant_height_bound q r
  have hd := ModularFiniteness.ZilberPinkReductionInterfaces.AffineHeightProperties.finrank_rat_cast_pos F
  have hHeightRatioLe : CyclicIsogenyBounds.affineHeight2 (ι (q ^ 3 / (q ^ 3 - r ^ 2))) ≤
      Real.log 2 + 8 * (5 * CyclicIsogenyBounds.affineHeight2 (ι relativeMass) + 25 * Real.log (6 * (N : ℝ))) := by
    rw [ModularFiniteness.ZilberPinkReductionInterfaces.AffineHeightProperties.affineHeight_eq_logHeight_div_finrank F, CyclicIsogenyBounds.G.affine_height_map F ℂ ι relativeMass]
    rw [div_le_iff₀ hd] at hV ⊢
    nlinarith
  have halg : IsAlgebraic ℚ (ι (q ^ 3 / (q ^ 3 - r ^ 2))) := by
    have h := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (q ^ 3 / (q ^ 3 - r ^ 2))
    exact IntermediateField.isAlgebraic_iff.mp h
  have h1728 : IsAlgebraic ℚ (1728 : ℂ) := isAlgebraic_natCast 1728
  rw [hJInvLPrimeEq]
  have hm := ModularFiniteness.ZilberPinkReductionInterfaces.mul_height_bound_holds _ _ h1728 halg
  linarith

theorem isogenous_j_height_bound (l : ℂ) (hl : IsAlgebraic ℚ l) (hNe19 : l ≠ 0) (hNeZero33 : l ≠ 1) (L : PeriodPair)
    (hc : CyclicIsogenyBounds.PeriodMethod.ad_cube_zero_real_cast L (CyclicIsogenyBounds.legendreA2Coeff l) = CyclicIsogenyBounds.f l)
    (w : ℂ) (N : ℕ) (hN : 0 < N) (hMulMem17 : (N : ℂ) * w ∈ L.lattice)
    (hMinimal12 : ∀ k : ℕ, 0 < k → (k : ℂ) * w ∈ L.lattice → N ≤ k)
    (L' : PeriodPair) (hL' : ModularUnlikelyIntersections.G.IsCyclicExtension L L' w) :
    CyclicIsogenyBounds.affineHeight2 (ModularUnlikelyIntersections.P.periodJInvariant L') ≤ CyclicIsogenyBounds.affineHeight2 (1728 : ℂ) + Real.log 2 +
      8 * (5 * CyclicIsogenyBounds.affineHeight2 l + 25 * Real.log (6 * (N : ℝ))) := by
  classical
  have hfin := ModularUnlikelyIntersections.G.ZeroEstimate.uniformized_point_finite_order l L hc w N hN hMulMem17
  obtain ⟨S, hS, hlMemS, hSSpec⟩ : ∃ S : Finset ℂ, (∀ z ∈ S, IsAlgebraic ℚ z) ∧ l ∈ S ∧
      ∀ (x y : ℂ) (h : (CyclicIsogenyBounds.legendreCurveAt l).toAffine.Nonsingular x y),
        ModularUnlikelyIntersections.G.uniformizedPoint L l w = .some x y h → x ∈ S ∧ y ∈ S := by
    cases hT : ModularUnlikelyIntersections.G.uniformizedPoint L l w with
    | zero =>
      refine ⟨{l}, by simpa using hl, by simp, fun x y h e => ?_⟩
      cases e
    | some x y h =>
      have hOrderEq10 : addOrderOf (Point.some x y h : (CyclicIsogenyBounds.legendreCurveAt l).toAffine.Point) ≠ 0 := by
        rw [← hT]
        exact (addOrderOf_pos_iff.2 hfin).ne'
      obtain ⟨hx, hy⟩ := CyclicIsogenyBounds.PeriodMethod.legendre_torsion_coords_algebraic l hl x y h hOrderEq10
      refine ⟨{l, x, y}, ?_, by simp, fun x' y' h' e => ?_⟩
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hl
        · exact hx
        · exact hy
      · cases e
        simp
  obtain ⟨F, hF, hm⟩ := ModularFiniteness.ZilberPinkReductionInterfaces.AffineHeightProperties.exists_numberField_containing2 S hS
  obtain ⟨relativeMass, rfl⟩ : ∃ relativeMass : F, algebraMap F ℂ relativeMass = l := ⟨⟨l, hm l hlMemS⟩, rfl⟩
  have hTNeZero5 : ∃ ten_pow_eight_le_T : (CyclicIsogenyBounds.legendreCurveAt relativeMass).toAffine.Point,
      ∀ m : (CyclicIsogenyBounds.legendreCurveAt relativeMass).toAffine.Point →+ (CyclicIsogenyBounds.legendreCurveAt (algebraMap F ℂ relativeMass)).toAffine.Point,
        (∀ (x y : F) (h : (CyclicIsogenyBounds.legendreCurveAt relativeMass).toAffine.Nonsingular x y),
          ∃ h' : (CyclicIsogenyBounds.legendreCurveAt (algebraMap F ℂ relativeMass)).toAffine.Nonsingular (algebraMap F ℂ x)
            (algebraMap F ℂ y), m (.some x y h) = .some _ _ h') →
        m ten_pow_eight_le_T = ModularUnlikelyIntersections.G.uniformizedPoint L (algebraMap F ℂ relativeMass) w := by
    cases hT : ModularUnlikelyIntersections.G.uniformizedPoint L (algebraMap F ℂ relativeMass) w with
    | zero => exact ⟨0, fun m _ => map_zero m⟩
    | some x y h =>
      obtain ⟨hx, hy⟩ := hSSpec x y h hT
      obtain ⟨x0, rfl⟩ : ∃ x0 : F, algebraMap F ℂ x0 = x := ⟨⟨x, hm x hx⟩, rfl⟩
      obtain ⟨yLift, rfl⟩ : ∃ yLift : F, algebraMap F ℂ yLift = y := ⟨⟨y, hm y hy⟩, rfl⟩
      have h0 : (CyclicIsogenyBounds.legendreCurveAt relativeMass).toAffine.Nonsingular x0 yLift := by
        refine (WeierstrassCurve.Affine.map_nonsingular (CyclicIsogenyBounds.legendreCurveAt relativeMass).toAffine
          (algebraMap F ℂ).injective x0 yLift).1 ?_
        convert h using 2
        exact curve_map_base_change (algebraMap F ℂ) relativeMass
      refine ⟨.some x0 yLift h0, fun m hms => ?_⟩
      obtain ⟨h', e⟩ := hms x0 yLift h0
      rw [e]
  obtain ⟨ten_pow_eight_le_T, hTNeZero5⟩ := hTNeZero5
  exact affineHeight_periodJInvariant_le_of_isCyclicExtension F relativeMass hNe19 hNeZero33 L hc w N hN hMulMem17 hMinimal12 L' hL' ten_pow_eight_le_T hTNeZero5

def jNumeratorPoly : ℤ[X] := 256 * (X ^ 2 - X + 1) ^ 3

def jDenominatorPoly : ℤ[X] := X ^ 2 * (X - 1) ^ 2

theorem lambda_height_le_j_height : ∃ c : ℝ, ∀ x l : ℂ, IsAlgebraic ℚ x →
    256 * (l ^ 2 - l + 1) ^ 3 = x * (l ^ 2 * (l - 1) ^ 2) → CyclicIsogenyBounds.affineHeight2 l ≤ 7 * CyclicIsogenyBounds.affineHeight2 x + c := by
  refine ⟨(∑ i ∈ Finset.range 7, (Real.log 2 + CyclicIsogenyBounds.affineHeight2 ((jNumeratorPoly.coeff i : ℤ) : ℂ) +
    CyclicIsogenyBounds.affineHeight2 (-((jDenominatorPoly.coeff i : ℤ) : ℂ)))) + Real.log 6, ?_⟩
  intro x l hx he
  set f : ℂ[X] := jNumeratorPoly.map (Int.castRingHom ℂ) - C x * jDenominatorPoly.map (Int.castRingHom ℂ) with hf
  have hcoeff : ∀ i, f.coeff i = ((jNumeratorPoly.coeff i : ℤ) : ℂ) + x * (-((jDenominatorPoly.coeff i : ℤ) : ℂ)) := by
    intro i
    simp only [hf, coeff_sub, coeff_C_mul, coeff_map, eq_intCast]
    ring
  have hCoeffIsAlg : ∀ i, IsAlgebraic ℚ ((jNumeratorPoly.coeff i : ℤ) : ℂ) := fun i => isAlgebraic_intCast _
  have hBi : ∀ i, IsAlgebraic ℚ (-((jDenominatorPoly.coeff i : ℤ) : ℂ)) := fun i => (isAlgebraic_intCast _).neg
  have hCoeffAlgebraic : ∀ i, IsAlgebraic ℚ (f.coeff i) := by
    intro i
    rw [hcoeff]
    exact (hCoeffIsAlg i).add (hx.mul (hBi i))
  have hfEvalZero : f.eval 0 = 256 := by
    simp [hf, jNumeratorPoly, jDenominatorPoly]
  have hfNeZero : f ≠ 0 := by
    intro h
    rw [h, eval_zero] at hfEvalZero
    norm_num at hfEvalZero
  have hEvalRoot3 : f.eval l = 0 := by
    simp only [hf, jNumeratorPoly, jDenominatorPoly, eval_sub, eval_mul, eval_C, eval_map, eval₂_mul, eval₂_pow,
      eval₂_add, eval₂_sub, eval₂_X, eval₂_one, eval₂_ofNat]
    linear_combination he
  have hA : jNumeratorPoly.natDegree ≤ 6 := by
    unfold jNumeratorPoly
    compute_degree
  have hB : jDenominatorPoly.natDegree ≤ 6 := by
    unfold jDenominatorPoly
    compute_degree
    norm_num
  have hfNatDegreeLeSix : f.natDegree ≤ 6 := by
    rw [hf]
    exact (natDegree_sub_le _ _).trans (max_le (natDegree_map_le.trans hA)
      ((natDegree_C_mul_le _ _).trans (natDegree_map_le.trans hB)))
  have hfSpec := ModularFiniteness.ZilberPinkReductionInterfaces.AffineHeightProperties.affineHeight_root_le_coeffs f hfNeZero hCoeffAlgebraic l hEvalRoot3
  have hCoeffHeightLe : ∀ i, CyclicIsogenyBounds.affineHeight2 (f.coeff i) ≤ CyclicIsogenyBounds.affineHeight2 x + (Real.log 2 +
      CyclicIsogenyBounds.affineHeight2 ((jNumeratorPoly.coeff i : ℤ) : ℂ) + CyclicIsogenyBounds.affineHeight2 (-((jDenominatorPoly.coeff i : ℤ) : ℂ))) := by
    intro i
    rw [hcoeff]
    have h1 := ModularFiniteness.ZilberPinkReductionInterfaces.affineHeight_add_bound_holds _ _ (hCoeffIsAlg i) (hx.mul (hBi i))
    have h2 := ModularFiniteness.ZilberPinkReductionInterfaces.mul_height_bound_holds _ _ hx (hBi i)
    linarith
  have hsum : ∑ i ∈ Finset.range (f.natDegree + 1), CyclicIsogenyBounds.affineHeight2 (f.coeff i) ≤
      ∑ i ∈ Finset.range 7, CyclicIsogenyBounds.affineHeight2 (f.coeff i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
      (fun i _ _ => ModularFiniteness.ZilberPinkReductionInterfaces.AffineHeightProperties.affineHeight_nonneg _ (hCoeffAlgebraic i))
  have hSumRangeLe := Finset.sum_le_sum (s := Finset.range 7) (fun i _ => hCoeffHeightLe i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hSumRangeLe
  have hLogNatDegreeLe : Real.log (f.natDegree : ℝ) ≤ Real.log 6 := by
    rcases Nat.eq_zero_or_pos f.natDegree with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (by norm_num)
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hfNatDegreeLeSix)
  push_cast at hSumRangeLe
  linarith

end

end ModularFiniteness.ZilberPinkReductionInterfaces.LegendreIsogenyHeights

namespace ModularFiniteness.ZilberPinkReductionInterfaces

theorem rank_bound_holds : ModularFiniteness.ZilberPinkReductionInterfaces.HeightBoundStatement6 := by
  obtain ⟨c1, hc1⟩ := ModularFiniteness.ZilberPinkReductionInterfaces.LegendreIsogenyHeights.lambda_height_le_j_height
  set c0 := CyclicIsogenyBounds.affineHeight2 (1728 : ℂ) + Real.log 2 + 40 * c1 + 200 * Real.log 6 with hc0
  refine ⟨280 + |c0|, by positivity, ?_⟩
  rintro N x y ⟨τ, τ', hτ', rfl, rfl⟩ hx
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exfalso
      have h1 := τ'.im_pos
      rw [← UpperHalfPlane.coe_im, hτ', h] at h1
      simp at h1
    · exact h
  have hNNeZeroC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨baseField, hF0, hm0⟩ := ModularFiniteness.ZilberPinkReductionInterfaces.AffineHeightProperties.exists_numberField_containing2 {ModularUnlikelyIntersections.jScaled τ} (by simpa using hx)
  obtain ⟨l, hNe19, hNeZero33, hlj, F', -, hlMemFPrime, hF', -⟩ :=
    ModularUnlikelyIntersections.G.legendre_param_statement_holds baseField hF0 (ModularUnlikelyIntersections.jScaled τ) (hm0 _ (by simp))
  have hlIsAlgebraic : IsAlgebraic ℚ l := by
    have h := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (⟨l, hlMemFPrime⟩ : F')
    exact IntermediateField.isAlgebraic_iff.mp h
  have he : 256 * (l ^ 2 - l + 1) ^ 3 = ModularUnlikelyIntersections.jScaled τ * (l ^ 2 * (l - 1) ^ 2) := by
    rw [ModularUnlikelyIntersections.G.ZeroEstimate.legendre_jInvariant_formula] at hlj
    have hd : l ^ 2 * (l - 1) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hNe19) (pow_ne_zero _ (sub_ne_zero.mpr hNeZero33))
    rw [← hlj, div_mul_cancel₀ _ hd]
  obtain ⟨L, -, hc⟩ := CyclicIsogenyBounds.PeriodMethod.legendre_period_realization l hNe19 hNeZero33
  have hτ : 0 < ((τ : ℂ) / 1).im := by simpa using τ.im_pos
  have hj0 : ModularUnlikelyIntersections.P.periodJInvariant (CyclicIsogenyBounds.PeriodMethod.ModularPeriodConstruction.ofRatio 1 τ hτ) = ModularUnlikelyIntersections.jScaled τ := by
    rw [ModularUnlikelyIntersections.G.ZeroEstimate.jOfLattice_periodPair, div_one, ModularUnlikelyIntersections.jComplex_coe]
  have hJInvLEq : ModularUnlikelyIntersections.P.periodJInvariant L = ModularUnlikelyIntersections.jScaled τ := (ModularUnlikelyIntersections.J.latticeJ_properties_holds.2.1 L l hc).trans hlj
  obtain ⟨s, hs, hsSpec⟩ := ModularUnlikelyIntersections.J.latticeJ_properties_holds.2.2 _ L (hj0.trans hJInvLEq.symm)
  have hMemLatticeIff : ∀ z : ℂ, z ∈ L.lattice ↔ ∃ m n : ℤ, s * ((m : ℂ) + n * τ) = z := by
    intro z
    have e : z ∈ (L.lattice : Set ℂ) ↔
        z ∈ (fun u => s * u) '' ((CyclicIsogenyBounds.PeriodMethod.ModularPeriodConstruction.ofRatio 1 τ hτ).lattice : Set ℂ) := by
      rw [hsSpec]
    rw [SetLike.mem_coe] at e
    rw [e]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hu
      exact ⟨m, n, by change s * ((m : ℂ) + n * τ) = s * ((m : ℂ) * 1 + n * τ); ring⟩
    · rintro ⟨m, n, rfl⟩
      exact ⟨_, PeriodPair.mem_lattice.mpr ⟨m, n, rfl⟩,
        by change s * ((m : ℂ) * 1 + n * τ) = s * ((m : ℂ) + n * τ); ring⟩
  have hsN : (N : ℂ) * (s / N) = s := mul_div_cancel₀ s hNNeZeroC
  have hMulMem17 : (N : ℂ) * (s / N) ∈ L.lattice := (hMemLatticeIff _).2 ⟨1, 0, by rw [hsN]; simp⟩
  have hMinimal12 : ∀ k : ℕ, 0 < k → (k : ℂ) * (s / N) ∈ L.lattice → N ≤ k := by
    intro k hk hMemLattice
    obtain ⟨m, n, e⟩ := (hMemLatticeIff _).1 hMemLattice
    have e1 : s * ((N : ℂ) * ((m : ℂ) + n * τ) - k) = 0 := by
      linear_combination (N : ℂ) * e + (k : ℂ) * hsN
    have e2 : (N : ℂ) * ((m : ℂ) + n * τ) - k = 0 := (mul_eq_zero.mp e1).resolve_left hs
    have hTauLinEqZero : (((N : ℤ) * n : ℤ) : ℂ) * (τ : ℂ) + (((N : ℤ) * m - k : ℤ) : ℂ) = 0 := by
      push_cast
      linear_combination e2
    obtain ⟨-, h2⟩ := ModularUnlikelyIntersections.J.WeierstrassLattices.int_comb_eq_zero τ hTauLinEqZero
    have hk' : (k : ℤ) = N * m := by linarith
    have hNPosInt : (0 : ℤ) < N := by exact_mod_cast hN
    have hKPosInt : (0 : ℤ) < k := by exact_mod_cast hk
    have hm : 1 ≤ m := by
      by_contra hm
      push Not at hm
      nlinarith
    have : (N : ℤ) ≤ k := by nlinarith
    exact_mod_cast this
  obtain ⟨L', hL'⟩ := CyclicIsogenyBounds.PeriodMethod.SubgroupFieldDescent.exists_lattice_adjoin_torsion L (s / N) N hN hMulMem17
  have hq : s * (τ : ℂ) / (s / N) = (τ' : ℂ) := by
    rw [hτ']
    field_simp
  have hQ : 0 < (s * (τ : ℂ) / (s / N)).im := by
    rw [hq]
    exact τ'.im_pos
  have hLatticeEqLPrime : (CyclicIsogenyBounds.PeriodMethod.ModularPeriodConstruction.ofRatio (s / N) (s * τ) hQ).lattice = L'.lattice := by
    ext z
    rw [PeriodPair.mem_lattice, hL']
    constructor
    · rintro ⟨a, b, rfl⟩
      refine ⟨a, (hMemLatticeIff _).2 ⟨0, b, ?_⟩⟩
      change s * (((0 : ℤ) : ℂ) + b * τ) = (a : ℂ) * (s / N) + b * (s * τ) - a * (s / N)
      push_cast
      ring
    · rintro ⟨k, hk⟩
      obtain ⟨m, n, e⟩ := (hMemLatticeIff _).1 hk
      refine ⟨k + N * m, n, ?_⟩
      change ((k + N * m : ℤ) : ℂ) * (s / N) + n * (s * τ) = z
      push_cast
      linear_combination e + (m : ℂ) * hsN
  have hJInvLPrime : ModularUnlikelyIntersections.P.periodJInvariant L' = ModularUnlikelyIntersections.jScaled τ' := by
    rw [← ModularUnlikelyIntersections.G.ZeroEstimate.jOfLattice_eq_of_lattice_eq _ _ hLatticeEqLPrime, ModularUnlikelyIntersections.G.ZeroEstimate.jOfLattice_periodPair, hq, ModularUnlikelyIntersections.jComplex_coe]
  have hb := ModularFiniteness.ZilberPinkReductionInterfaces.LegendreIsogenyHeights.isogenous_j_height_bound l hlIsAlgebraic hNe19 hNeZero33 L hc (s / N) N hN hMulMem17 hMinimal12 L' hL'
  rw [hJInvLPrime] at hb
  have hlh := hc1 _ l hx he
  have hHeightNonneg := ModularFiniteness.ZilberPinkReductionInterfaces.AffineHeightProperties.affineHeight_nonneg _ hx
  have hLogNNonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hLogSixMulN : Real.log (6 * (N : ℝ)) = Real.log 6 + Real.log N :=
    Real.log_mul (by norm_num) (by exact_mod_cast hN.ne')
  rw [hLogSixMulN] at hb
  have habs := le_abs_self c0
  have hAbsMulHeightNonneg : 0 ≤ |c0| * CyclicIsogenyBounds.affineHeight2 (ModularUnlikelyIntersections.jScaled τ) := mul_nonneg (abs_nonneg _) hHeightNonneg
  have hAbsMulLogNNonneg : 0 ≤ |c0| * Real.log (N : ℝ) := mul_nonneg (abs_nonneg _) hLogNNonneg
  have hMulSumEq : (280 + |c0|) * (CyclicIsogenyBounds.affineHeight2 (ModularUnlikelyIntersections.jScaled τ) + Real.log (N : ℝ) + 1) =
      280 * CyclicIsogenyBounds.affineHeight2 (ModularUnlikelyIntersections.jScaled τ) + 280 * Real.log (N : ℝ) + 280 + |c0| * CyclicIsogenyBounds.affineHeight2 (ModularUnlikelyIntersections.jScaled τ) +
        |c0| * Real.log (N : ℝ) + |c0| := by ring
  rw [hMulSumEq]
  linarith

end ModularFiniteness.ZilberPinkReductionInterfaces
