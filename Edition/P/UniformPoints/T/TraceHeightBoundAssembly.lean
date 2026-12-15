/- Reading edition
Combines tensor, coordinate height, intermediate field and descent hypotheses with a
polynomial representation criterion to establish the trace height bound.
-/

import P.UniformPoints.E.EffectivePointBoundStatements
import P.AdditionalResults.G.GeneralTypeTransferAndGaloisAction
import P.UniformPoints.E.EmbeddingInvarianceAndConjugateFields
import P.UniformPoints.B.BoundedAlgebraicDependence
set_option autoImplicit false
noncomputable section
namespace UniformPoints2.HeightBasisChange.Y
open IntermediateField Set Module UniformPoints2.DerivationExtension.W UniformPoints2.HeightBasisChange.V
open Fintype (card)
theorem height_basis_change_of_bounds (hT : UniformBounds2.BaseChangeProperties2) (hC : UniformBounds2.HolomorphicCoordinateHeightComparison) (hS : UniformBounds2.GeneralTypeStableUnderBaseChange) (hD : UniformBounds2.GeneralTypeDescends) (hDegreeBound31 : UniformPoints2.degreeBoundFromValuations) : UniformPoints2.Y.BoundedGeneralTypePresentation := by
  refine ⟨_, fun s => rowSchedule rfl, ?_⟩
  intro s k Ω R _ _ _ _ _ _ _ _ F L κ μ _ _ _ _ _ _ _ _ _ _ j q t y ω w e z cl al ge fr ht hTensorMap ⟨n, hz, hs, thetaZero, top, φ₀, hGenericFiber, h0⟩ hMuFixedFree hw hP gt nb
  classical
  have := UniformBounds2.charZero_of_algebra k Ω
  obtain ⟨h1, h2⟩ := valuation_mul_height_le_iff.1 h0
  have h2 : H k z s (φ₀ * thetaZero) := h2 0
  have fg : UniformBounds2.FinitelyGeneratedExtension k R := (congrArg IntermediateField.FG top).mp (fg_adjoin_of_finite ((finite_range z).insert thetaZero))
  have hAlgIndep : AlgebraicIndependent k (j ∘ z) := hz.1.map' (f := j.restrictScalars k) j.injective
  have rj : ∀ r : adjoin k (range (j ∘ z)), ∃ x, j x = r := fun r => (adjoin_le_iff (T := (j.restrictScalars k).fieldRange)).2 (by rintro _ ⟨i, rfl⟩; exact ⟨z i, rfl⟩) r.2
  have D : ∀ a ∈ insert (algebraMap F L ω) (range w ∪ range (algebraMap Ω L ∘ e)), IsIntegral (adjoin k (range (j ∘ z))) a ∧
      (minpoly (adjoin k (range (j ∘ z))) a).natDegree ≤ s ∧ ∃ φ ≠ (0 : R), H k (j ∘ z) s (j φ) ∧ H k (j ∘ z) s (j φ * a) := fun a m => by
    obtain ⟨P, P0, d, v⟩ := hP a m
    obtain ⟨r, hLowerPos, p1, p2, hLead⟩ := lead hAlgIndep P0 d v
    obtain ⟨x, e⟩ := rj r
    rw [← e] at p1 p2
    exact ⟨(isAlgebraic_adjoin_iff.2 (not_not.1 fun h => P0 ((hAlgIndep.option_iff_transcendental a).2 h (v.trans (map_zero _).symm)))).isIntegral, hLead, x,
      fun z => hLowerPos (Subtype.ext (e.symm.trans (by rw [z, map_zero]; rfl))), p1, p2⟩
  obtain ⟨hOmegaSpec, dω, φ₁, hPhiSpec, a1, a2⟩ := D _ (mem_insert _ _)
  obtain ⟨-, hl, he⟩ := hT.1 Ω F L R j (fg.top Ω) ge fr
  obtain ⟨c, A, _, α, hj, hc, hNextScale, hIsScalar, hAbsSum⟩ := exists_conjugates_and_generators j (fun s => he F L j s fr) ω w hw (Polynomial.map_monic_ne_zero (f := algebraMap _ L) (minpoly.monic hOmegaSpec))
    (Polynomial.natDegree_map_le.trans dω) (fun α a => by
      have := congrArg α.toRingHom (minpoly.aeval (adjoin k (range (j ∘ z))) (algebraMap F L ω))
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero, show α.toRingHom.comp (algebraMap (adjoin k (range (j ∘ z))) L) = algebraMap _ L from RingHom.ext fun r => by
        obtain ⟨x, e⟩ := rj r
        exact (congrArg α e).symm.trans ((a x).trans e)] at this
      exact (Polynomial.eval_map _ _).trans this) nb
  have hFieldExt : GT.GeneralType2 Ω (adjoin Ω (range c)) := by
    have := UniformBounds2.charZero_of_algebra Ω F
    have h3 : GT.GeneralType2 F (⨆ a, adjoin F ((α a).toRingHom '' adjoin F (range w)) :) := hC F L _ _ fun a => by
      obtain ⟨σ, hσ⟩ := hNextScale a
      obtain ⟨β, h4, h5⟩ := UniformBounds2.CommonExtensionBounds.exists_image_restriction_generating (α a).toRingHom (adjoin F (range w))
      exact UniformBounds2.CommonExtensionBounds.frobeniusRootMatrix hS σ β (fun c => Subtype.ext ((h4 _).trans (hσ c))) gt h5
    rw [hIsScalar] at h3
    obtain ⟨j', h4⟩ := UniformBounds2.CommonExtensionBounds.exists_restrict_trdeg_eq j hl (adjoin Ω (range c))
    exact hD Ω F _ _ j' (UniformBounds2.CommonExtensionBounds.fg_top_of_fg _ (fg_adjoin_of_finite (finite_range c))) h4 h3
  have hHTransfer : ∀ c x, H k (j ∘ z) c (j x) → H k z c x := fun c x => (hMapEq12 (j.restrictScalars k)).1
  obtain ⟨φ, p0, p1, p2⟩ := stabilizer_proj_eq_of_cond_indep (k := k) (z := z) (c := s * s + s + 1) (x := Sum.elim (Sum.elim (algebraMap Ω R ∘ e) c) fun o : Option _ => o.elim thetaZero z) (by
    rintro ((i | ⟨i, m⟩) | _ | i)
    · obtain ⟨-, -, φ, p, b1, b2⟩ := D _ (.inr (.inr ⟨i, rfl⟩))
      exact ⟨φ, p, (hHTransfer _ _ b1).mono (by omega), (hHTransfer s _ (by rw [map_mul]; exact (j.commutes (e i)).symm ▸ b2)).mono (by omega)⟩
    · obtain ⟨-, -, φ, p, b1, b2⟩ := D _ (.inr (.inl ⟨i, rfl⟩))
      have l : s * m + s ≤ s * s + s + 1 := by have := Nat.mul_le_mul_left s m.2.le; omega
      refine ⟨φ₁ ^ (m : ℕ) * φ, mul_ne_zero (pow_ne_zero _ hPhiSpec) p, ((hPowBound8 (hHTransfer _ _ a1) m).mul (hHTransfer _ _ b1)).mono l, (hHTransfer _ _ ?_).mono l⟩
      change H k _ _ (j (_ * c (i, m)))
      rw [map_mul, hc, Finset.mul_sum]
      refine (heightSubmodule k (j ∘ z) _).sum_mem fun a _ => ?_
      have := (hMapEq12 ((α a).restrictScalars k)).2 ((hPowBound8 a2 m).mul b2)
      rw [show (α a).restrictScalars k ∘ j ∘ z = j ∘ z from funext fun i => hj a (z i), mul_pow, mul_mul_mul_comm, ← map_pow, ← map_mul j, map_mul] at this
      rw [← hj a]
      exact this
    · exact ⟨φ₀, hGenericFiber, h1.mono (by omega), h2.mono (by omega)⟩
    · exact ⟨1, one_ne_zero, fun O _ => (map_one _).trans_le (one_le_pow₀ (UniformBounds2.one_le_height7 z O)), (one_mul (z i)).symm ▸ (hLt i).mono (by omega)⟩)
  have cl : card ((μ ⊕ μ × Fin s) ⊕ Option (Fin q ⊕ κ)) * (s * s + s + 1) ≤ (s + s * s + (s + 1)) * (s * s + s + 1) := Nat.mul_le_mul_right _ (by
    have := Nat.mul_le_mul_right s hMuFixedFree
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]; omega)
  have p2 := fun i => (p2 i).mono cl
  obtain ⟨d, u, θ, hThetaSpec, hu, m, hConeSpec⟩ := exists_relative_generators_and_primitive (K := adjoin Ω (range c)) ht hTensorMap (g := fun i => ⟨c i, subset_adjoin _ _ ⟨i, rfl⟩⟩) (UniformBounds2.CommonExtensionBounds.adjoin_subtype_eq_top _ _ (by rw [← range_comp]; rfl))
  let v := (adjoin Ω (range c)).val.restrictScalars k
  have ex : (fun o : Option (Fin q ⊕ Fin d) => o.elim (θ : R) (Sum.elim (algebraMap Ω R ∘ t) fun i => (u i : R))) =
      v ∘ fun o => o.elim θ (Sum.elim (algebraMap Ω _ ∘ t) u) := funext fun o => by rcases o with _ | _ | _ <;> rfl
  have tb := UniformBounds2.isTranscendenceBasis_sum_elim ht hu
  have hqdLe : q + d ≤ s := by
    have := (tb.1.map' (f := v) v.injective).cardinalMk_le_trdeg
    rw [← hz.cardinalMk_eq_trdeg, Cardinal.mk_fintype, Cardinal.mk_fintype, Nat.cast_le, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at this
    exact this.trans n
  have := hz.isAlgebraic_field
  have := (adjoin_top_and_finite_of_algebraic (adjoin k (range z)) ((finite_range z).insert thetaZero) top).2
  have t0 : adjoin (adjoin k (range z)) {thetaZero} = ⊤ := restrictScalars_injective k (by rw [adjoin_adjoin_left, union_singleton, top, restrictScalars_top])
  obtain ⟨r, χ, hLowerPos, hRel, h5, -⟩ := exists_bounded_multiple_in_adjoin h1 hGenericFiber
  have hb : H k z (s * s + s) (algebraMap _ R r * thetaZero) := by rw [hRel, mul_assoc]; exact (h5.mono (Nat.mul_le_mul_left s hs)).mul h2
  obtain ⟨P, P0, hPRel, hPSpec⟩ := exists_relation_of_bounded_degree hDegreeBound31 hz hs (gen hLowerPos t0) hb n (x := fun o : Option _ => o.elim thetaZero z) (by rw [Option.range_eq]; exact top)
    (l := v ∘ fun o : Option (Fin q ⊕ Fin d) => o.elim θ (Sum.elim (algebraMap Ω _ ∘ t) u)) (by simpa using hqdLe)
    (fun h => (tb.1.option_iff_transcendental θ).1 (h.of_comp v) (tb.isAlgebraic.1 θ)) p0 (p1.mono cl) (by
      rintro (_ | i | i)
      · exact (Submodule.span_le (p := (heightSubmodule k z _).comap ((LinearMap.mulLeft k φ).comp v.toLinearMap))).2 (by
          rintro _ ⟨i | i, rfl⟩
          exacts [p2 (.inl (.inl i)), p2 (.inl (.inr i))]) m
      · exact p2 (.inr (some (.inl i)))
      · obtain ⟨l, e⟩ := hThetaSpec i
        exact (congrArg (fun x : adjoin Ω (range c) => H k z _ (φ * x)) e).mp (p2 (.inl (.inr l)))) fun o => p2 (.inr o)
  refine ⟨adjoin Ω (range c), d, u, θ, P, Nat.pos_of_ne_zero ?_, hFieldExt, hu, ?_, P0, ex ▸ hPSpec, Nat.add_le_add hqdLe hPRel⟩
  · rintro rfl
    exact hAbsSum fun i => ((hu.isEmpty_iff_isAlgebraic.1 inferInstance).1 ⟨c i, subset_adjoin _ _ ⟨i, rfl⟩⟩).algebraMap
  · rw [ex, range_comp, ← adjoin_map, hConeSpec]
    exact Set.ext fun x => ⟨fun ⟨y, _, e⟩ => e ▸ y.2, fun m => ⟨⟨x, m⟩, trivial, rfl⟩⟩
end UniformPoints2.HeightBasisChange.Y
