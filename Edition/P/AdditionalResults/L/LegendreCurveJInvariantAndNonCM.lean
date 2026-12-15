/- Reading edition
Computes c4 and Δ for the Legendre curve, shows its j-invariant commutes with field maps,
and finds Legendre parameters of bounded degree. Uses Galois invariance of isogenies to
derive a non-CM conclusion.
-/

import Mathlib
import P.AdditionalResults.L.LegendreIsogenyGaloisInterfaces
import P.AdditionalResults.I.IsogenyMatrixArithmeticProofs
import P.AdditionalResults.L.LatticeJInvariantProperties
import P.AdditionalResults.C.ComplexFieldAutomorphisms

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.G.Iterate3

noncomputable section

theorem legendre_c4_discriminant (l : ℂ) :
    (CyclicIsogenyBounds.legendreCurveAt l).c₄ = 16 * (l ^ 2 - l + 1) ∧ (CyclicIsogenyBounds.legendreCurveAt l).Δ = 16 * l ^ 2 * (l - 1) ^ 2 := by
  constructor
  · simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, CyclicIsogenyBounds.legendreCurveAt, CyclicIsogenyBounds.legendreA2Coeff]
    ring
  · simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, CyclicIsogenyBounds.legendreCurveAt, CyclicIsogenyBounds.legendreA2Coeff]
    ring

open Polynomial in
theorem exists_legendre_param_bounded_degree : ModularUnlikelyIntersections.G.LegendreParameterDegreeBound := by
  intro F hF x hx
  set xElem : F := ⟨x, hx⟩ with hxF
  set P : F[X] := C 256 * (X ^ 2 - X + 1) ^ 3 - C xElem * (X ^ 4 - 2 * X ^ 3 + X ^ 2) with hP
  set Q : ℂ[X] := C 256 * (X ^ 2 - X + 1) ^ 3 - C x * (X ^ 4 - 2 * X ^ 3 + X ^ 2) with hQ
  have hPQ : P.map (algebraMap F ℂ) = Q := by
    simp [hP, hQ, hxF]
    left
    rfl
  have hQDeg : Q.natDegree = 6 := by rw [hQ]; compute_degree!
  have hQNe : Q ≠ 0 := by
    intro h; rw [h] at hQDeg; simp at hQDeg
  have hQDegNe : Q.degree ≠ 0 := by
    rw [degree_eq_natDegree hQNe, hQDeg]; decide
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_root Q hQDegNe
  have hl' : 256 * (l ^ 2 - l + 1) ^ 3 - x * (l ^ 4 - 2 * l ^ 3 + l ^ 2) = 0 := by
    simpa [hQ, IsRoot] using hl
  have hlNeZero : l ≠ 0 := by
    rintro rfl; norm_num at hl'
  have hlNeOne : l ≠ 1 := by
    rintro rfl; norm_num at hl'
  have hP0 : P ≠ 0 := by
    intro h; apply hQNe; rw [← hPQ, h, Polynomial.map_zero]
  have hRoot : aeval l P = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hPQ]; exact hl
  have hint : IsIntegral F l := (IsAlgebraic.isIntegral ⟨P, hP0, hRoot⟩)
  have hPdeg : P.natDegree ≤ 6 := by rw [hP]; compute_degree
  have hfr : Module.finrank F (IntermediateField.adjoin F {l}) ≤ 6 := by
    rw [IntermediateField.adjoin.finrank hint]
    exact (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F l hP0 hRoot)).trans hPdeg
  have hRankPos : 0 < Module.finrank F (IntermediateField.adjoin F {l}) := by
    have : FiniteDimensional F (IntermediateField.adjoin F {l}) :=
      IntermediateField.adjoin.finiteDimensional hint
    exact Module.finrank_pos
  have hF0 : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hRankEq : Module.finrank ℚ ((IntermediateField.adjoin F {l}).restrictScalars ℚ) =
      Module.finrank ℚ F * Module.finrank F (IntermediateField.adjoin F {l}) := by
    rw [Module.finrank_mul_finrank ℚ F (IntermediateField.adjoin F {l})]
    rfl
  refine ⟨l, hlNeZero, hlNeOne, ?_, (IntermediateField.adjoin F {l}).restrictScalars ℚ, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h4, hD⟩ := legendre_c4_discriminant l
    rw [h4, hD]
    have hNonzero : 16 * l ^ 2 * (l - 1) ^ 2 ≠ 0 := by
      have : l - 1 ≠ 0 := sub_ne_zero.2 hlNeOne
      exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hlNeZero)) (pow_ne_zero _ this)
    rw [div_eq_iff hNonzero]
    linear_combination 16 * hl'
  · intro y hy
    rw [IntermediateField.mem_restrictScalars]
    exact IntermediateField.algebraMap_mem (IntermediateField.adjoin F {l}) (⟨y, hy⟩ : F)
  · rw [IntermediateField.mem_restrictScalars]
    exact IntermediateField.mem_adjoin_simple_self F l
  · exact Module.finite_of_finrank_pos (by rw [hRankEq]; positivity)
  · rw [hRankEq, mul_comm]
    exact Nat.mul_le_mul_right _ hfr


theorem cellSide_map {R S : Type} [Field R] [Field S] (φ : R →+* S) (l : R) :
    (CyclicIsogenyBounds.legendreCurveAt l).map φ = CyclicIsogenyBounds.legendreCurveAt (φ l) := by
  simp only [CyclicIsogenyBounds.legendreCurveAt, CyclicIsogenyBounds.legendreA2Coeff, WeierstrassCurve.map, map_zero, map_neg, map_add, map_one]

theorem legendre_jInvariant_map {R S : Type} [Field R] [Field S] (φ : R →+* S) (l : R) :
    (CyclicIsogenyBounds.legendreCurveAt (φ l)).c₄ ^ 3 / (CyclicIsogenyBounds.legendreCurveAt (φ l)).Δ = φ ((CyclicIsogenyBounds.legendreCurveAt l).c₄ ^ 3 / (CyclicIsogenyBounds.legendreCurveAt l).Δ) := by
  rw [← cellSide_map, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, map_div₀, map_pow]

theorem legendre_j_eq_of_param {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K)
    (l' : AlgebraicClosure K) (hIsoClass : CyclicIsogenyBounds.PeriodMethod.HasLegendreParameter W l') :
    (CyclicIsogenyBounds.legendreCurveAt l').c₄ ^ 3 / (CyclicIsogenyBounds.legendreCurveAt l').Δ =
      algebraMap K (AlgebraicClosure K) (W.c₄ ^ 3 / W.Δ) := by
  obtain ⟨unitPair, hRest⟩ := hIsoClass
  have hu : (↑unitPair.u⁻¹ : AlgebraicClosure K) ≠ 0 := Units.ne_zero _
  rw [← hRest, WeierstrassCurve.variableChange_c₄, WeierstrassCurve.variableChange_Δ,
    WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, map_div₀,
    map_pow]
  rcases eq_or_ne (algebraMap K (AlgebraicClosure K) W.Δ) 0 with h | h
  · rw [h]; simp
  · field_simp

theorem no_cm_of_galois_invariance (hGalInput : ModularUnlikelyIntersections.G.HeckeRelationGaloisEquivariant) : ModularUnlikelyIntersections.G.NonCMHasNoExtraEndomorphisms := by
  intro F hF l hl2 l' hIsoClass ι L hL β hβ
  by_contra hNonzero
  have hβ' : β ∉ Set.range (Int.cast : ℤ → ℂ) := by
    rintro ⟨n, rfl⟩; exact hNonzero ⟨n, rfl⟩
  have hMem : ModularUnlikelyIntersections.IsCM2 (ModularUnlikelyIntersections.P.periodJInvariant L) := (ModularUnlikelyIntersections.J.cm_iff_extra_endomorphism_spec _).2 ⟨L, rfl, β, hβ', hβ⟩
  have hj : ModularUnlikelyIntersections.P.periodJInvariant L = (ι.comp (algebraMap F (AlgebraicClosure F)))
      ((CyclicIsogenyBounds.legendreCurveAt l).c₄ ^ 3 / (CyclicIsogenyBounds.legendreCurveAt l).Δ) := by
    rw [ModularUnlikelyIntersections.J.latticeJ_properties_holds.2.1 L (ι l') hL, legendre_jInvariant_map, legendre_j_eq_of_param _ l' hIsoClass]
    rfl
  have hx : ((CyclicIsogenyBounds.legendreCurveAt (l : ℂ)).c₄ ^ 3 / (CyclicIsogenyBounds.legendreCurveAt (l : ℂ)).Δ) =
      algebraMap F ℂ ((CyclicIsogenyBounds.legendreCurveAt l).c₄ ^ 3 / (CyclicIsogenyBounds.legendreCurveAt l).Δ) := legendre_jInvariant_map (algebraMap F ℂ) l
  have : Algebra.IsAlgebraic ℚ F := Algebra.IsAlgebraic.of_finite ℚ F
  obtain ⟨σ, hσ⟩ := ModularUnlikelyIntersections.C.embeddings_extend_holds ℚ F ((ι.comp (algebraMap F (AlgebraicClosure F))).toRatAlgHom)
    (IsScalarTower.toAlgHom ℚ F ℂ)
  have hJInv : σ (ModularUnlikelyIntersections.P.periodJInvariant L) = (CyclicIsogenyBounds.legendreCurveAt (l : ℂ)).c₄ ^ 3 / (CyclicIsogenyBounds.legendreCurveAt (l : ℂ)).Δ := by
    rw [hj, hx]
    exact congrArg (fun φ : F →ₐ[ℚ] ℂ => φ ((CyclicIsogenyBounds.legendreCurveAt l).c₄ ^ 3 / (CyclicIsogenyBounds.legendreCurveAt l).Δ)) hσ
  obtain ⟨N, hN2, hN⟩ := (ModularUnlikelyIntersections.J.cm_iff_self_isogeny_spec _).1 hMem
  have h2 := hGalInput σ.toRingHom N _ _ hN
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at h2
  rw [hJInv] at h2
  exact hl2 ((ModularUnlikelyIntersections.J.cm_iff_self_isogeny_spec _).2 ⟨N, hN2, h2⟩)

end

end ModularUnlikelyIntersections.G.Iterate3

namespace ModularUnlikelyIntersections.G

theorem legendre_param_statement_holds : LegendreParameterDegreeBound := Iterate3.exists_legendre_param_bounded_degree

theorem no_cm_statement_of_galois (h : HeckeRelationGaloisEquivariant) : NonCMHasNoExtraEndomorphisms := Iterate3.no_cm_of_galois_invariance h

end ModularUnlikelyIntersections.G
