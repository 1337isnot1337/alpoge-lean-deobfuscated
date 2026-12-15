/- Reading edition
Shows that two transcendental generators satisfying the same monic plane equation of full
degree give a field embedding, and uses it to prove the separable specialization property.
-/

import P.Arithmetic.B.BivariateEvaluationAndDifferentiation
import P.Arithmetic.H.HypothesisBundleChainSecondHalf

noncomputable section
namespace ArithmeticCore.Pipeline
open Local4 coordinateData.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate

namespace Specialization11

theorem exists_ring_hom_of_common_monic_relation {k M N : Type} [Field k] [Field M] [Field N] [Algebra k M] [Algebra k N] {x y : M} {x' y' : N}
    {G : k[X][Y]} (tr : Transcendental k x) (hTransPrime : Transcendental k x') (top : k⟮x, y⟯ = ⊤) (m : G.Monic)
    (hd : G.natDegree = finrank k⟮x⟯ M) (hG : aevalAeval x y G = 0) (hG' : aevalAeval x' y' G = 0) :
    ∃ φ : M →+* N, (∀ a, φ (algebraMap k M a) = algebraMap k N a) ∧ φ x = x' ∧ φ y = y' := by
  obtain ⟨_, _, _, _, e⟩ := exists_polynomial_fraction_tower tr
  have e' : ∀ p, algebraMap k[X] k⟮x⟯ p = toAdjoin2 x p := fun p => (algebraMap k⟮x⟯ M).injective (by
    rw [algebraMap_eval_adjoin_gen, ← IsScalarTower.algebraMap_apply, e])
  let j : k⟮x⟯ →+* N := IsFractionRing.lift (A := k[X]) (g := (aeval x').toRingHom)
    (transcendental_iff_injective.1 hTransPrime)
  have hj : ∀ p, j (toAdjoin2 x p) = aeval x' p := fun p => e' p ▸ IsFractionRing.lift_algebraMap _ p
  let _ := j.toAlgebra
  have r : aeval y (G.map (toAdjoin2 x)) = 0 := by rw [aeval_map_adjoin_gen, hG]
  have i : IsIntegral k⟮x⟯ y := ⟨_, m.map _, r⟩
  have mp : G.map (toAdjoin2 x) = minpoly k⟮x⟯ y :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic i) (m.map _) (minpoly.dvd _ _ r) (by
      rw [m.natDegree_map, hd, ← finrank_top', ← adjoin_simple_top_of_adjoin_pair_top top, adjoin.finrank i])
  have r' : aeval y' (minpoly k⟮x⟯ (adjoin.powerBasis i).gen) = 0 := by
    rw [adjoin.powerBasis_gen, minpoly_gen, ← mp, ← hG', aeval_aeval_eq_eval_map7, aeval_def, eval₂_map, eval_map]
    congr 1
    exact RingHom.ext hj
  let φ : M →ₐ[k⟮x⟯] N := ((adjoin.powerBasis i).lift y' r').comp
    ((equivOfEq (adjoin_simple_top_of_adjoin_pair_top top)).trans topEquiv).symm.toAlgHom
  have hφ : ∀ p : k[X], φ (aeval x p) = aeval x' p := fun p => by
    rw [← algebraMap_eval_adjoin_gen, φ.commutes]; exact hj p
  exact ⟨φ, fun a => by simpa using hφ (C a), by simpa using hφ X, (adjoin.powerBasis i).lift_gen y' r'⟩

end Specialization11
open Specialization11

theorem separable_specialization_of_transfer (h : HypCoefficientTransfer) : PlaneModelResidueRealization := by
  intro K L _ _ _ _ _ _ W hW k M _ _ _ _ _ ψ x y G x' y' hPoint tr m top hG hTransPrime top' hd hG'
  obtain ⟨_, _, hb, -⟩ := h.basic K L W hW
  obtain ⟨fin, ⟨V, hV⟩, -⟩ := h.closure K L W hW x tr
  obtain ⟨_, -, mv, -⟩ := hb V
  have := IsLocalHom.of_surjective ψ hPoint
  let e : ResidueField W ≃+* k := RingEquiv.ofBijective (ResidueField.lift ψ) ⟨RingHom.injective _, fun a => by
    obtain ⟨a, rfl⟩ := hPoint a
    exact ⟨residue W a, rfl⟩⟩
  have he : ∀ a, e (residue W a) = ψ a := fun _ => rfl
  have m' := (m.map (mapRingHom W.subtype)).map (aeval x : K[X] →ₐ[K] L).toRingHom
  have hYMemV : y ∈ V.V := root_mem_of_inv_leading_coeff_mem V.V m'.ne_zero (fun i => by
    simpa using (aeval_aeval_mem_and_residue V hV.1 hV.1 (C (G.coeff i))).1) (by rw [m'.leadingCoeff, inv_one]; exact one_mem _)
    ((aeval_aeval_eq_eval_map7 x y _).symm.trans hG)
  have t := (mv x).1 hV
  obtain ⟨φ, c, ex, hPhiProps⟩ : ∃ φ : M →+* V.residueField4, (∀ a, φ (algebraMap k M a) = algebraMap _ _ (e.symm a)) ∧ φ x' = V.reduce2 x ∧
      φ y' = V.reduce2 y := by
    let _ := ((algebraMap (ResidueField W) V.residueField4).comp e.symm.toRingHom).toAlgebra
    refine exists_ring_hom_of_common_monic_relation hTransPrime (transcendental_iff_not_constant.2 fun ⟨a, ha⟩ => transcendental_iff_not_constant.1 t ⟨_, ha⟩) top' (m.map _)
      ((m.natDegree_map _).trans hd) hG' ?_
    have := (aeval_aeval_mem_and_residue V hV.1 hYMemV G).2
    rw [hG, V.residue_zero, aeval_aeval_map] at this
    rw [aeval_aeval_map, this]
    congr 2
    exact RingHom.ext fun a => congrArg (algebraMap (ResidueField W) V.residueField4) (e.symm_apply_eq.2 (he a).symm)
  let μ : FunctionFieldMorphism k M (ResidueField W) V.residueField4 := ⟨φ, e.symm, c⟩
  have rk : finrank (ResidueField W)⟮V.reduce2 x⟯ V.residueField4 = G.natDegree * μ.indexWeight := by
    have := finrank_map_subfield_eq_mul_degree μ k⟮x'⟯.toSubfield
    rw [← adjoin_map_toSubfield_eq_map] at this
    rw [hd, ← ex]
    exact this
  have le := finrank_le_of_exceptional_generator top tr (m.map _).ne_zero hG
  rw [m.natDegree_map] at le
  have sum := (h.frame K L W hW x tr).1
  rw [finsum_mem_eq_finite_toFinset_sum _ fin, ← Finset.add_sum_erase _ _ (fin.mem_toFinset.2 hV), rk] at sum
  have pos : 0 < G.natDegree := by
    have := finite_dimensional_over_parameter hTransPrime
    rw [hd]; exact finrank_pos
  have d1 : μ.indexWeight = 1 := le_antisymm (Nat.le_of_mul_le_mul_left (by omega) pos) μ.degree_pos2
  rw [d1, mul_one] at sum
  have one : residualTranscendenceLocus W x = {V} := Set.eq_singleton_iff_unique_mem.2 ⟨hV, fun V' hV' => by
    by_contra n
    obtain ⟨_, -, mv, -⟩ := hb V'
    have := finite_dimensional_over_parameter ((mv x).1 hV')
    exact finrank_pos.ne' (Finset.sum_eq_zero_iff.1 (show ∑ V' ∈ fin.toFinset.erase V,
      finrank (ResidueField W)⟮V'.reduce2 x⟯ V'.residueField4 = 0 by omega) V' (Finset.mem_erase.2 ⟨n, fin.mem_toFinset.2 hV'⟩))⟩
  let e' := (RingEquiv.ofBijective φ ⟨φ.injective, μ.degree_eq_one_iff_surjective.1 d1⟩).symm
  refine ⟨?_, V, e, e', one, hYMemV, (RingEquiv.symm_apply_eq _).2 ex.symm, (RingEquiv.symm_apply_eq _).2 hPhiProps.symm, he,
    fun a => (RingEquiv.symm_apply_eq _).2 ((c _).trans (by rw [e.symm_apply_apply])).symm, by omega⟩
  obtain ⟨-, ⟨c, -⟩, hc⟩ := h.sections K L W hW x tr
  obtain ⟨c, -, hD, hE⟩ := hc c c (-1)
  have := h.sublatticeTriv K L W hW x tr c ∅ (by simp)
  rw [(FunctionFieldMorphism.isomorphism_properties d1).2.2.1]
  simpa [one, hD, hE, ResidualTranscendentalValuation.g] using this

end ArithmeticCore.Pipeline
