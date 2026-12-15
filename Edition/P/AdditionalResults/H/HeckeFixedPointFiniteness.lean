/- Reading edition
Proves CM points are countable and Hecke fixed points are finite and algebraic via
diagonal modular polynomials, then deduces finiteness of bounded-degree CM points from
level bounds.
-/

import Mathlib
import P.AdditionalResults.M.ModularZilberPinkReductionInterfaces
import P.AdditionalResults.C.ComplexFieldAutomorphisms
import P.AdditionalResults.M.ModularPolynomialFromNorms
import P.AdditionalResults.I.IsogenyMatrixArithmeticProofs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.C.HeckeFixedPoints

open Polynomial

noncomputable section

theorem cm_points_countable : {x : ℂ | IsCM2 x}.Countable := by
  have hsub : {x : ℂ | IsCM2 x} ⊆ ⋃ v : ℤ × ℤ × ℤ,
      jScaled '' {τ : UpperHalfPlane | v.1 ≠ 0 ∧
        (v.1 : ℂ) * (τ : ℂ) ^ 2 + (v.2.1 : ℂ) * (τ : ℂ) + (v.2.2 : ℂ) = 0} := by
    rintro x ⟨τ, a, b, c, ha, hq, rfl⟩
    exact Set.mem_iUnion.2 ⟨(a, b, c), τ, ⟨ha, hq⟩, rfl⟩
  refine Set.Countable.mono hsub (Set.countable_iUnion fun v => ?_)
  refine Set.Countable.image ?_ _
  by_cases ha : v.1 = 0
  · have : {τ : UpperHalfPlane | v.1 ≠ 0 ∧
        (v.1 : ℂ) * (τ : ℂ) ^ 2 + (v.2.1 : ℂ) * (τ : ℂ) + (v.2.2 : ℂ) = 0} = ∅ := by
      ext τ; simp [ha]
    rw [this]; exact Set.countable_empty
  · set P : Polynomial ℂ := C (v.1 : ℂ) * X ^ 2 + C (v.2.1 : ℂ) * X + C (v.2.2 : ℂ) with hP
    have hdeg : P.natDegree = 2 := by
      rw [hP]; compute_degree!
    have hP0 : P ≠ 0 := by
      intro h; rw [h] at hdeg; simp at hdeg
    have hfin : {z : ℂ | P.IsRoot z}.Finite := Polynomial.finite_setOfPred_isRoot hP0
    refine Set.Countable.mono (s₂ := (fun τ : UpperHalfPlane => (τ : ℂ)) ⁻¹' {z : ℂ | P.IsRoot z}) ?_ ?_
    · rintro τ ⟨-, hq⟩
      show P.IsRoot (τ : ℂ)
      simp [hP, Polynomial.IsRoot, hq]
    · exact (hfin.preimage UpperHalfPlane.coe_injective.injOn).countable

theorem eval_diagonal_eq_evalEval (Φ : Polynomial (Polynomial ℂ)) (x : ℂ) :
    (Φ.eval X).eval x = evalEval x x Φ := by
  have h1 : (Φ.eval X).eval x = eval₂ (evalRingHom x) x Φ := by
    rw [← coe_evalRingHom, ← eval₂_hom, coe_evalRingHom, eval_X]
  have h2 : evalEval x x Φ = eval₂ (evalRingHom x) x Φ := by
    rw [Polynomial.evalEval, ← coe_evalRingHom, ← eval₂_hom, coe_evalRingHom, eval_C]
  rw [h1, h2]

theorem fixed_points_finite_of_modular_poly (hExistsPoly2 : ModularUnlikelyIntersections.J.ModularPolynomialExists) (hJBound11 : ModularUnlikelyIntersections.J.CMIffSelfIsogeny) : HeckeFixedPointsFinite := by
  intro N hN
  obtain ⟨Φ, -, hΦ⟩ := hExistsPoly2 N (by omega)
  set ψ : Polynomial ℂ := Φ.eval X
  have hψ : ∀ x, ψ.eval x = 0 ↔ IsModularRelated N x x := fun x => by
    rw [eval_diagonal_eq_evalEval]; exact hΦ x x
  have hPsiNeZero : ψ ≠ 0 := by
    intro h0
    have huniv : (Set.univ : Set ℂ) ⊆ {x : ℂ | IsCM2 x} := fun x _ =>
      (hJBound11 x).2 ⟨N, hN, (hψ x).1 (by rw [h0]; simp)⟩
    have hc : (Set.univ : Set ℂ).Countable := Set.Countable.mono huniv cm_points_countable
    exact not_countable_complex hc
  refine (Polynomial.finite_setOfPred_isRoot hPsiNeZero).subset fun x hx => ?_
  exact (hψ x).2 hx

theorem fixed_points_algebraic_of_finite (hfin : HeckeFixedPointsFinite) (hOneLe2 : PointMorphisms) (hst : HeckeFixedPointsGaloisStable) : DuplicationIdentity := by
  intro N hN x hx
  by_contra hq
  have hTranscendental : Transcendental ℚ x := fun h => hq (mem_algebraicClosure_iff.2 h)
  have hmem : ∀ m : ℤ, x + (m : ℂ) ∈ {z : ℂ | IsModularRelated N z z} := by
    intro m
    obtain ⟨σ, hσ⟩ := hOneLe2 ℚ x hTranscendental m
    have := hst N σ.toRingHom x hx
    simpa [hσ] using this
  have hinj : Function.Injective (fun m : ℤ => x + (m : ℂ)) := by
    intro a b h
    simpa using h
  exact Set.infinite_of_injective_forall_mem hinj hmem (hfin N hN)

theorem cm_degree_finite_of_bounds (hfin : HeckeFixedPointsFinite) (hCoreInput6 : unitCombination) : mulSpec := by
  intro A B hA hU m
  obtain ⟨κ, hκ, hBoundProp⟩ := hCoreInput6 B
  obtain ⟨c, hc, hF⟩ := hBoundProp A hA hU
  refine (Set.Finite.biUnion (Set.finite_Icc 2 ⌊c * (m : ℝ) ^ κ⌋₊)
    fun N hN => hfin N hN.1).subset ?_
  rintro x ⟨hxProp, hq, hdeg⟩
  have hint : IsIntegral ℚ x := (mem_algebraicClosure_iff.1 hq).isIntegral
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {x}) :=
    IntermediateField.adjoin.finiteDimensional hint
  obtain ⟨N, hN2, hNSpec, hrel⟩ := (hF (IntermediateField.adjoin ℚ {x}) inferInstance).2 x
    (IntermediateField.mem_adjoin_simple_self ℚ x) hxProp
  rw [IntermediateField.adjoin.finrank hint] at hNSpec
  have hle : (N : ℝ) ≤ c * (m : ℝ) ^ κ := hNSpec.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hdeg)
      (by linarith)) (by linarith))
  exact Set.mem_biUnion ⟨hN2, Nat.le_floor hle⟩ hrel

end

end ModularUnlikelyIntersections.C.HeckeFixedPoints

namespace ModularUnlikelyIntersections.C

theorem hecke_fixed_points_finite : HeckeFixedPointsFinite := HeckeFixedPoints.fixed_points_finite_of_modular_poly ModularUnlikelyIntersections.J.modular_polynomial_exists_spec ModularUnlikelyIntersections.J.cm_iff_self_isogeny_spec

theorem fixed_points_algebraic_of_stable (h : HeckeFixedPointsGaloisStable) : DuplicationIdentity := HeckeFixedPoints.fixed_points_algebraic_of_finite hecke_fixed_points_finite exists_galois_enclosure_with_lifts h

theorem fixed_points_algebraic_of_equivariant (h : ModularUnlikelyIntersections.G.HeckeRelationGaloisEquivariant) : DuplicationIdentity := fixed_points_algebraic_of_stable (fixed_points_stable_of_equivariant h)

theorem fixed_point_step_holds : FixedPointStep := fun hExistsPoly2 hJBound11 hHyp hOneLe2 =>
  ⟨HeckeFixedPoints.fixed_points_finite_of_modular_poly hExistsPoly2 hJBound11,
    HeckeFixedPoints.fixed_points_algebraic_of_finite (HeckeFixedPoints.fixed_points_finite_of_modular_poly hExistsPoly2 hJBound11) hOneLe2 (fixed_points_stable_of_equivariant hHyp)⟩

theorem cm_degree_finite_of_level_bound (h : unitCombination) : mulSpec := HeckeFixedPoints.cm_degree_finite_of_bounds hecke_fixed_points_finite h

theorem cm_finiteness_step_holds : CMFinitenessStep := fun hfin hCoreInput6 => HeckeFixedPoints.cm_degree_finite_of_bounds hfin hCoreInput6

end ModularUnlikelyIntersections.C
