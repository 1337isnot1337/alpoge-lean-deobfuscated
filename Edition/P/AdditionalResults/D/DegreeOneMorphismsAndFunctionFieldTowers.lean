/- Reading edition
Proves that degree-one morphisms preserve genus and Riemann–Roch dimensions, establishes
rigidity from agreement on infinitely many places, and treats intermediate fields and
finite extensions.
-/

module
public import P.AdditionalResults.P.PlaceFibersAndRamifiedDivisorPullback

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace coordinateData.V

variable {k F k' E k'' G : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F] [Field k']
  [IsAlgClosed k'] [Field E] [Algebra k' E] [hasGraphSizeBound k' E] [Field k''] [IsAlgClosed k''] [Field G]
  [Algebra k'' G] [hasGraphSizeBound k'' G]

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem finite_dimensional_adjoin_map_iff (L : Type) [Field L] [Algebra k L] [Algebra F L] [IsScalarTower k F L] (t : F) :
    FiniteDimensional k⟮t⟯ L ↔ FiniteDimensional k⟮algebraMap F L t⟯ L := by
  have h : k⟮t⟯.map (IsScalarTower.toAlgHom k F L) = k⟮algebraMap F L t⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  let e := ((k⟮t⟯.equivMap (IsScalarTower.toAlgHom k F L)).trans (equivOfEq h)).toRingEquiv
  refine ⟨fun _ => Module.Finite.of_equiv_equiv e (RingEquiv.refl L) (RingHom.ext fun _ => rfl),
    fun _ => Module.Finite.of_equiv_equiv e.symm (RingEquiv.refl L) (RingHom.ext fun x => ?_)⟩
  obtain ⟨x, rfl⟩ := e.surjective x
  simp only [RingHom.comp_apply, RingHom.coe_coe, RingEquiv.symm_apply_apply]
  rfl

theorem FunctionFieldMorphism.isomorphism_properties {m : FunctionFieldMorphism k F k' E} (h : m.indexWeight = 1) : m.IsUnramified2 ∧ Function.Bijective m.upper_companion ∧
    genus2 k F = genus2 k' E ∧ (∀ Q, m.pull (point2 (m.upper_companion Q)) = point2 Q) ∧
    ∀ D, divisorSpaceDimension (m.pull D) = divisorSpaceDimension D := by
  classical
  have hMProp : m.IsUnramified2 := fun Q => by
    have s := m.finsum_ramification_eq_degree (m.upper_companion Q)
    have f := m.finite_preimage (m.upper_companion Q)
    rw [h, show (∑ᶠ (Q') (_ : m.upper_companion Q' = m.upper_companion Q), m.e Q') = ∑ Q' ∈ f.toFinset, m.e Q' from
      finsum_mem_eq_finite_toFinset_sum _ f] at s
    have := Finset.single_le_sum (f := m.e) (s := f.toFinset) (fun i _ => (m.ramification_index_pos i).le)
      (show Q ∈ f.toFinset by simp)
    have := m.ramification_index_pos Q
    omega
  have inj : Function.Injective m.upper_companion := fun Q Q' e => by
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 ((hMProp.card (m.upper_companion Q')).trans h)
    exact (Set.mem_singleton_iff.1 (ha.le e)).trans (Set.mem_singleton_iff.1 (ha.le rfl)).symm
  have hPullEq := m.degree_eq_one_iff_surjective.1 h
  have hh : ∀ D, divisorSpaceDimension (m.pull D) = divisorSpaceDimension D := fun D => by
    let j : combinedStageValue D →+ combinedStageValue (m.pull D) :=
      { toFun := fun f => ⟨m.φ f, (m.map_mem_riemann_roch_pull_iff D f).2 f.2⟩
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun a b => Subtype.ext (map_add _ _ _) }
    have hBij : Function.Bijective j := ⟨fun a b e => Subtype.ext (m.φ.injective (congrArg Subtype.val e)),
      fun g => (hPullEq g).elim fun f hf => ⟨⟨f, (m.map_mem_riemann_roch_pull_iff D f).1 (hf ▸ g.2)⟩, Subtype.ext hf⟩⟩
    exact congrArg Cardinal.toNat (rank_eq_of_equiv_equiv m.σ (AddEquiv.ofBijective j hBij) m.σ.bijective
      fun r f => Subtype.ext (by
        change m.φ (r • f.1) = m.σ r • m.φ f.1
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, m.comm])).symm
  refine ⟨hMProp, ⟨inj, m.induced_place_surjective⟩, ?_, fun Q => Finsupp.ext fun Q' => ?_, hh⟩
  · obtain ⟨N, hN⟩ := genus_spec (k := k') (F := E)
    refine (Genus2.eq ⟨N, fun D hD => ?_⟩).symm
    have e : (m.pull D).degree = D.degree := by rw [m.degree_pull, h, Nat.cast_one, one_mul]
    rw [← hh, ← e]
    exact hN _ (e ▸ hD)
  · rw [m.pull_apply, hMProp Q', one_mul, Finsupp.single_apply, Finsupp.single_apply]
    exact if_congr inj.eq_iff rfl rfl

theorem FunctionFieldMorphism.ext_of_infinite_place_agreement {m n : FunctionFieldMorphism k F k' E} (hσ : m.σ = n.σ) (h : {Q | m.upper_companion Q = n.upper_companion Q}.Infinite) :
    m = n := by
  refine FunctionFieldMorphism.ext (RingHom.ext fun f => ?_) hσ
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  by_contra c
  refine h ((((finite_valuation_ne_one3 (k := k') ((map_ne_zero m.φ).2 hf)).union
    (finite_valuation_ne_one3 (k := k') ((map_ne_zero n.φ).2 hf))).union
    (finite_valuation_ne_one3 (k := k') (sub_ne_zero.2 c))).subset fun Q hQ => ?_)
  by_contra q
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at q
  have a := Q.valuation_sub_ev_lt_one q.1.1.le
  have b := Q.valuation_sub_ev_lt_one q.1.2.le
  rw [m.ev_map, hσ, show m.upper_companion Q = n.upper_companion Q from hQ, ← n.ev_map] at a
  have := Q.1.map_sub_lt a b
  rw [sub_sub_sub_cancel_right, q.2] at this
  exact this.false

theorem hasGraphSizeBound.sub2 (L : IntermediateField k F) (hL : L ≠ ⊥) : hasGraphSizeBound k L := by
  obtain ⟨t, t1, t2⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.2 hL)
  have tr : Transcendental k t := transcendental_iff_not_constant.2 fun e => t2 (IntermediateField.mem_bot.2 e)
  have := (finite_dimensional_adjoin_map_iff (k := k) F (⟨t, t1⟩ : L)).2 (finite_dimensional_over_parameter tr)
  exact ⟨⟨t, t1⟩, (transcendental_algebraMap_iff (algebraMap L F).injective).1 tr,
    Module.Finite.of_injective (IsScalarTower.toAlgHom _ L F).toLinearMap (algebraMap L F).injective⟩

omit [IsAlgClosed k] in
theorem hasGraphSizeBound.ext (L : Type) [Field L] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
    [FiniteDimensional F L] : hasGraphSizeBound k L := by
  obtain ⟨t, t1, t2⟩ := hasGraphSizeBound.ex (k := k) (F := F)
  exact ⟨algebraMap F L t, (transcendental_algebraMap_iff (algebraMap F L).injective).2 t1,
    (finite_dimensional_adjoin_map_iff L t).1 (Module.Finite.trans F L)⟩

end coordinateData.V

end
