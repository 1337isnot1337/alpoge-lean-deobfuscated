/- Reading edition
Combines directional rigidity, shift invariance and a base-change existence principle to
derive a descent statement for solutions of a derivation system, with predicates depending
on undefined auxiliary conditions.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.T.TranscendentalEmbeddingsAndDescent
set_option autoImplicit false
set_option linter.style.haveILetI false

open MvPolynomial ProjectiveVarieties2.TranscendentalEmbeddings in
theorem ProjectiveVarieties2.descent_of_rigidity_and_base_change : DirectionsIncluded → UniformBoundInputs → DerivativeTransferCriterion → SimultaneousExtensionExists → FrameTransportUnderExtension → FramedPointsDescend := by
  intro o u hPairing hValConj up s N n d a b p E _ _ τ δ₀ F a0 hProdB _ hInterp hPeriodModel R _ _ l S x D pt hIntegralMatrix r ψ hFormQuot
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap AlgNumbers E).injective
  obtain ⟨s₁, hs1⟩ := hValConj E R r ψ hIntegralMatrix hFormQuot
  refine ⟨s₁ + 4, fun L _ _ _ _ ι hIota w => by_contra fun h => ?_⟩
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap AlgNumbers L).injective
  letI : Algebra AlgNumbers R := ((algebraMap E R).comp (algebraMap AlgNumbers E)).toAlgebra
  haveI : IsScalarTower AlgNumbers E R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hForm := hFormQuot.1
  obtain ⟨e⟩ : Nonempty (Option (Fin r) ↪ Fin (s₁ + 4) × Fin r) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    nlinarith [Nat.zero_le (s₁ * r)])
  obtain ⟨M, M0, -, hM⟩ := (u.normalize4 AlgNumbers E R pt.frame.fg hIntegralMatrix r ψ hFormQuot (Fin (s₁ + 4)) L ι hIota).2.2 (by simp) e
  obtain ⟨Ω, _, _, j, hj, t⟩ := exists_extension_transcendental_over (K := UniformBounds2.Φ AlgNumbers ψ ι) h
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  obtain ⟨g, hgSpec, hg⟩ := matrixOfInnerProducts (algebraMap L Ω) j M0
  obtain ⟨R', _, _, i', j', li, hLiSpec⟩ := hs1 L Ω _ ι (algebraMap L Ω) j g (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact (Nat.le_add_right _ 4).trans (Nat.le_mul_of_pos_right _ hForm)) hIota hgSpec fun z => by
      obtain ⟨c, ν, m, q⟩ := hM z
      exact hg c ν _ (fun a => hj ⟨_, m a⟩) q
  have hom := ((o.components3 s N d).2 E F hInterp.isMultihomogeneous_action).1
  have tm : ∀ φ : E →+* Ω, quarterMin φ (components3 d F) = components3 d (map φ F) := fun φ => by
    obtain ⟨ε, -, hε⟩ := (o.components3 s N d).1
    refine funext fun β => MvPolynomial.ext _ _ fun α => ?_
    rw [hε, quarterMin, coeff_map, coeff_map, hε]
  obtain ⟨D1, p1⟩ := up N n d E R _ _ l S x D hom pt Ω R' _ i' hIntegralMatrix li
  obtain ⟨D2, p2⟩ := up N n d E R _ _ l S x D hom pt Ω R' _ j' hIntegralMatrix hLiSpec
  rw [tm] at p1 p2
  obtain ⟨δ, hδ⟩ := (o.latticeInput L Ω).2.1 1 (fun _ => j (algebraMap E L w)) (algebraicIndependent_unique_type_iff.2 t)
  have hCoeffEq : ∀ (φ : E →+* Ω) α, (derivCoeffs2 (δ 0) (map φ F)).coeff α = δ 0 (φ (F.coeff α)) := fun φ α => by
    obtain ⟨-, -, -, -, -, -, -, -, -, m⟩ := o.linearSubst4 s N Ω (map φ F)
    rw [(m L (δ 0)).1, coeff_map]
  obtain ⟨Y, hY⟩ := hPairing s N n d a b L Ω R' _ _ l l S S _ _ D1 D2 (δ 0) a0 hProdB (((o.combineInputs s N n d a b E F).2 Ω _).2 hInterp)
    (((o.combineInputs s N n d a b E F).2 Ω _).2 hInterp) p1 p2 (MvPolynomial.ext _ _ fun α => (hCoeffEq _ α).trans ((δ 0).map_algebraMap _))
  letI : Algebra E Ω := (j.comp (algebraMap E L)).toAlgebra
  refine one_ne_zero ((hδ 0 0).symm.trans ((Module.forall_dual_apply_eq_zero_iff E _).1 fun f => ?_))
  obtain ⟨D', hD⟩ := exists_derivation_restriction (k := AlgNumbers) (E := E) (δ 0) (fun c => by
    show δ 0 (j (algebraMap E L (algebraMap AlgNumbers E c))) = 0
    rw [← IsScalarTower.algebraMap_apply, show j (algebraMap AlgNumbers L c) = algebraMap L Ω (algebraMap AlgNumbers L c) from hj ⟨_, (UniformBounds2.Φ AlgNumbers ψ ι).algebraMap_mem c⟩,
      Derivation.map_algebraMap]) f
  have z := hPeriodModel D' (Y.map f) (MvPolynomial.ext _ _ fun α => by
    obtain ⟨-, -, -, -, -, m1, hmSpec, -, -, hLast⟩ := o.linearSubst4 s N E F
    obtain ⟨-, -, -, -, -, -, hEval, -⟩ := o.linearSubst4 s N Ω (map (j.comp (algebraMap E L)) F)
    have c := hCoeffEq (j.comp (algebraMap E L)) α
    rw [hY, hEval Y (fun _ => α) (l, l), (m1 Ω _).2.2.1] at c
    rw [(hLast AlgNumbers D').1, hmSpec (Y.map f) (fun _ => α) (l, l), hD]
    refine (congrArg f c.symm).trans ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun q _ => map_smul f _ (Y q.1 q.2))
  exact (hD w).symm.trans (by rw [z]; rfl)
