/- Reading edition
Shows a Galois subgroup containing the stabilizer of finitely many algebraic numbers is
the stabilizer of one integral algebraic number. Proves adjoining an étale constant ring
to an étale coordinate subring stays étale.
-/

import P.PureShimura.G.GaloisTransportOfFunctionValues
import P.PureShimura.A.AlgebraicAndLocalRingAuxiliaryFacts

set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie
open Polynomial PureShimura2.normProduct Subring CompatibleTransport

theorem exists_integral_generator_of_stabilizer (V : ValuationSubring ℂ) (G : Subgroup (ℂ ≃+* ℂ)) (A : Finset AlgNumbers) (h : ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ A, σ c = c) → σ ∈ G) :
    ∃ a : AlgNumbers, a.1 ∈ V ∧ ∀ σ, σ ∈ G ↔ σ a = a := by
  classical
  obtain ⟨a, -, -, k⟩ := exists_mem_adjoin_fixing V A
  haveI := (orbit_finite_of_algebraic (G := G) ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (isAlgebraic3 a))).fintype
  let P : AlgNumbers[X] := ∏ w : MulAction.orbit G a.1, (X - .C ⟨w.1, let ⟨g, e⟩ := w.2; e ▸ (mapAlgebraic g a).2⟩)
  have e : P.map (algebraMap AlgNumbers ℂ) = ∏ w : MulAction.orbit G a.1, (X - .C w.1) := by simp [P, Polynomial.map_prod]
  obtain ⟨b, m, u, w⟩ := exists_mem_adjoin_fixing V P.coeffs
  refine ⟨b, m, fun σ => ⟨fun s => ?_, fun s => ?_⟩⟩
  · refine IntermediateField.adjoin_le_iff (T := (σ.toRingHom.eqLocusField (.id ℂ)).toIntermediateField fun q => by simp) |>.2 ?_ u
    rintro _ ⟨c, t, rfl⟩
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 t
    have := (coeff_sum_prod_mem_of_equivariant (G := G) (C := FixedPoints.subring ℂ G) (fun _ u => u) (fun w : MulAction.orbit G a.1 => X - .C w.1)
      (fun g w => by rw [smul_sub, smul_X, smul_C]; rfl) n).2 ⟨σ, s⟩
    rwa [← e, coeff_map] at this
  · have : (P.map (algebraMap AlgNumbers ℂ)).map σ.toRingHom = P.map (algebraMap AlgNumbers ℂ) := Polynomial.ext fun n => by
      rw [coeff_map, coeff_map]
      by_cases z : P.coeff n = 0
      · simp [z]
      · exact w σ s _ (coeff_mem_coeffs z)
    have := congrArg (eval (σ a)) this
    simp only [e, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, eval_prod, eval_sub, eval_X, eval_C] at this
    obtain ⟨⟨_, g, rfl⟩, -, t⟩ := Finset.prod_eq_zero_iff.1 (this.symm.trans (Finset.prod_eq_zero
      (Finset.mem_univ ⟨a.1, MulAction.mem_orbit_self _⟩) (sub_self _)))
    simpa using G.mul_mem g.2 (h (g.1⁻¹ * σ) (k _ (g.1.symm_apply_eq.2 (sub_eq_zero.1 t))))
theorem sup_constants_inclusion_etale (etale_coordinate_ring_properties : EtaleCoordinateProperties) {F : Type} [Field F] [Algebra AlgNumbers F] {S : Subring F} {n : ℕ} {t : Fin n → S} (h : IsEtaleCoordinates t) {W : Subring ℂ}
    (e : (Int.castRingHom W).Etale) (q : ∀ a ∈ W, a ∈ AlgNumbers) : (inclusion (le_sup_left : S ≤ S ⊔ constantLift F W)).Etale := by
  letI := (inclusion (le_sup_left : S ≤ S ⊔ constantLift F W)).toAlgebra
  obtain ⟨auxiliaryObject, -, -, -, nm⟩ := etale_coordinate_ring_properties n S t h
  haveI := (nm inferInstance).1
  haveI : FaithfulSMul S ↥(S ⊔ constantLift F W) := (faithfulSMul_iff_algebraMap_injective _ _).2 (inclusion_injective _)
  obtain ⟨_, hMapSpec⟩ := formallyUnramified_finiteType_of_generators (R := S) (((algebraMap AlgNumbers F).comp (W.subtype.codRestrict AlgNumbers fun x => q _ x.2)).codRestrict (S ⊔ constantLift F W)
    fun x => le_sup_right (a := S) (algebraMap_mem5 x.2)) e Empty.elim (fun T u _ => top_unique fun x _ => by
      obtain ⟨y, r, e⟩ := (sup_le (fun y m => ⟨_, T.algebraMap_mem ⟨y, m⟩, rfl⟩) (lift_le2 fun c m => ⟨_, u ⟨c, m⟩, rfl⟩) :
        S ⊔ constantLift F W ≤ T.toSubring.map (S ⊔ constantLift F W).subtype) x.2
      exact (Subtype.ext e : y = x) ▸ r) fun i => i.elim
  haveI := Algebra.FinitePresentation.of_finiteType.1 hMapSpec
  exact RingHom.etale_algebraMap.2 DerivationTools.etale_of_formallyUnramified

theorem level2 (evalRight : FieldEnlargementBound) (dec : boundedQuotientFamily) (etale_coordinate_ring_properties : EtaleCoordinateProperties) : uniformGeneralTypeBound := by
  intro D C s K W l H N A p hp v P M j E lv hProjection hE
  classical
  haveI := A.fin.1
  obtain ⟨-, d2, d3⟩ := dec p v.V hp.out v.lt
  obtain ⟨h, e1, e2⟩ := P.intervalProjection2 M lv hProjection j
  generalize hB : W.S j ⊔ W.B v.V.toSubring M (W.i j) = B at *
  have hBLeAmbient : B ≤ W.logT M := hB ▸ sup_le (A.baseChart_le_invariantSubring lv.2) inf_le_left
  let G : Subgroup ((ℂ ≃+* ℂ) × (B ≃+* B)) :=
    { carrier := {g | IsProductDecomp v.V g.1 ∧ CombinedMaskIndex C g.1 M ∧ ∀ b : B, W.HasBoundedDuplicationModel g.1 M 1 b (g.2 b)}
      mul_mem' := fun u w => ⟨w.1.trans u.1, w.2.1.trans u.2.1 lv, fun b =>
        A.transport_trans2 lv w.2.1 u.2.1 (hBLeAmbient (Subtype.prop _)) (w.2.2 b) (u.2.2 _)⟩
      one_mem' := ⟨fun _ _ => Iff.rfl, .refl_identity, fun b => A.transport_refl_of_mem lv.1 (hBLeAmbient b.2)⟩
      inv_mem' := fun {g} u => ⟨u.1.symm, u.2.1.symm lv, fun b =>
        A.symm_of_fixed (P.perm_apply_eq_of_fixes_torsion u.1) lv u.2.1 (hBLeAmbient b.2) (by simpa using u.2.2 (g.2.symm b))⟩ }
  have un : ∀ g ∈ G, ∀ (b : B) a, W.HasBoundedDuplicationModel g.1 M 1 b a → (g.2 b).1 = a := fun g u b a w =>
    let ⟨_, _, _, k⟩ := A.exists_automorph_realizing_transport (P.perm_apply_eq_of_fixes_torsion u.1) lv u.2.1; ((k _ (hBLeAmbient b.2) _).1 (u.2.2 b)).symm.trans ((k _ (hBLeAmbient b.2) _).1 w)
  have ex : ∀ σ, IsProductDecomp v.V σ → CombinedMaskIndex C σ M → ∃ Ψ, (σ, Ψ) ∈ G := fun σ d m => by
    obtain ⟨_, Ψ, c, k⟩ := A.exists_automorph_realizing_transport (P.perm_apply_eq_of_fixes_torsion d) lv m
    have f := fun a => A.automorph_fixes_of_fixes_field (a := a) (j := j) c (P.perm_apply_eq_of_fixes_torsion d)
    have st : ∀ Φ : W.F →+* W.F, (∀ a ∈ W.S j, Φ a = a) → (∀ a ∈ W.B v.V.toSubring M (W.i j), Φ a ∈ W.B v.V.toSubring M (W.i j)) →
        B ≤ B.comap Φ := fun Φ u w => hB.ge.trans (sup_le (fun a m => (congrArg (· ∈ B) (u a m)).mpr (hB.le (mem_sup_left2 m)))
          fun a m => hB.le (mem_sup_right2 (w a m)))
    exact ⟨Ψ.restrict B B fun a => ⟨@st Ψ f (fun _ => (c.B d lv).2) a, fun m => Ψ.symm_apply_apply a ▸ st Ψ.symm
      (fun a m => Ψ.symm_apply_eq.2 (f a m).symm) (fun a m => (c.B d lv).1 ((Ψ.apply_symm_apply a).symm ▸ m)) m⟩,
      d, m, fun b => (k _ (hBLeAmbient b.2) _).2 rfl⟩
  have hCombinedMask : ∀ σ, Support2 v.V σ → CombinedMaskIndex C σ M := fun σ i => let ⟨y, y', u, a, b, _⟩ := P.uniform_period_consequence2 σ M i lv hProjection; ⟨y, y', u, a, b⟩
  obtain ⟨S, le, intervalProjection2, sp, fx⟩ := evalRight p v.V W.F _ B h _ _ G (E.subtype (· ∈ B)) hp.out v.lt (A.intervalProjection2 j).1 e1 e2
    (fun σ i => ex σ (d2 σ i).1 (hCombinedMask σ i)) (fun g u => ⟨u.1, fun b => ⟨fun m => Subtype.ext (un g u b _ (m.elim (A.transport_fixes_base (P.perm_apply_eq_of_fixes_torsion u.1) lv)
      fun m => (hE _ (Finset.mem_subtype.1 m)).2 _ u.1)), fun i => by
        obtain ⟨_, _, w, q, c, r⟩ := P.uniform_period_consequence2 _ M i lv hProjection
        obtain ⟨Ψ, t⟩ := A.act _ _ _ _ (P.perm_apply_eq_of_fixes_torsion u.1) q
        let I := (Ideal.span {(p : B)}).radical
        obtain ⟨x, m, e⟩ := (hB.ge.trans (sup_le (fun a m => ⟨⟨a, hB.le (mem_sup_left2 m)⟩, congrArg (Ideal.Quotient.mk I)
          (Subtype.ext (un g u _ _ (A.transport_fixes_base (P.perm_apply_eq_of_fixes_torsion u.1) lv m))), rfl⟩) fun a m => ⟨⟨a, hB.le (mem_sup_right2 m)⟩, Ideal.Quotient.eq.2 (by
            obtain ⟨n, z⟩ := r Ψ t _ a m
            refine ⟨n, Ideal.mem_span_singleton.2 ⟨⟨_, hB.le (mem_sup_right2 z)⟩, Subtype.ext ?_⟩⟩
            have := un g u ⟨a, hB.le (mem_sup_right2 m)⟩ _ (((t.lv M lv a).2 m.1).of_sameValueAt (sameValueAt_symm c))
            have p0 : (p : W.F) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
            simp [this, mul_div_cancel₀ _ p0]), rfl⟩) :
          B ≤ (((Ideal.Quotient.mk I).comp g.2.toRingHom).eqLocus (Ideal.Quotient.mk I)).map B.subtype) b.2
        exact (Subtype.ext e : x = b) ▸ Ideal.Quotient.eq.1 m,
      fun c c' e w => un g u b _ (w ▸ (Subtype.ext e : c' = mapAlgebraic g.1 c) ▸ A.transport_algebraic_constant c)⟩⟩)
    fun b => (A.exists_finite_valuation_conditions M lv _ (hBLeAmbient b.2)).imp fun _ k g u w => Subtype.ext (un g u b _ (k _ w).2)
  have hSLeB : S ≤ B := le_sup_left.trans sp.le
  have hInclusionSpec := ((etale_coordinate_ring_properties _ _ _ (A.intervalProjection2 j).1).2.2.2.1 S (inclusion le)).1.2 intervalProjection2
  obtain ⟨t, ht⟩ := (etale_coordinate_ring_properties _ _ _ hInclusionSpec).2.1.out
  obtain ⟨k, hk⟩ := (inferInstance : Module.Finite ℚ K).fg_top
  choose o ho using fun a : S => A.exists_finite_valuation_conditions M lv _ (hBLeAmbient (hSLeB a.2))
  let G₁ : Subgroup (ℂ ≃+* ℂ) :=
    { carrier := {σ | Invariant2 K σ ∧ CombinedMaskIndex C σ M ∧ ∀ a ∈ S, W.HasBoundedDuplicationModel σ M 1 a a}
      mul_mem' := fun u w => ⟨w.1.trans u.1, w.2.1.trans u.2.1 lv, fun b m =>
        A.transport_trans2 lv w.2.1 u.2.1 (hBLeAmbient (hSLeB m)) (w.2.2 b m) (u.2.2 b m)⟩
      one_mem' := ⟨fun _ _ => rfl, .refl_identity, fun b m => A.transport_refl_of_mem lv.1 (hBLeAmbient (hSLeB m))⟩
      inv_mem' := fun u => ⟨u.1.symm, u.2.1.symm lv, fun b m => A.symm_of_fixed u.1 lv u.2.1 (hBLeAmbient (hSLeB m)) (u.2.2 b m)⟩ }
  obtain ⟨a, hAMem, ha⟩ := exists_integral_generator_of_stabilizer v.V G₁ ((insert 1 t).biUnion o ∪ k.image fun x : K =>
      ⟨x, mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic x).algHom K.val)⟩) fun σ u => by
    have f : Invariant2 K σ := fun x m => DFunLike.congr_fun (LinearMap.ext_on hk (f := (σ.toRingHom.toRatAlgHom.comp K.val).toLinearMap)
      (g := K.val.toLinearMap) fun x m => u _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m))) ⟨x, m⟩
    have w := fun b m => ho b σ fun c r => u c (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨b, m, r⟩))
    obtain ⟨T, hT⟩ := A.exists_subring_of_fixed_values f lv
    exact ⟨f, (w 1 (Finset.mem_insert_self _ _)).1, fun b m => (hT b (hBLeAmbient (hSLeB m))).1 (Algebra.adjoin_le
      (S := subalgebraOfSubring (T.comap S.subtype)) (fun x r => (hT _ (hBLeAmbient (hSLeB x.2))).2 (w x (Finset.mem_insert_of_mem r)).2)
        (ht.ge (trivial : (⟨b, m⟩ : S) ∈ ⊤)))⟩
  have dg : ∀ σ, IsProductDecomp v.V σ → CombinedMaskIndex C σ M → σ ∈ G₁ := fun σ d m => ⟨P.perm_apply_eq_of_fixes_torsion d, m, fun b r => by
    obtain ⟨Ψ, u⟩ := ex σ d m
    simpa only [(fx ⟨b, hSLeB r⟩).2 r _ u] using u.2.2 ⟨b, hSLeB r⟩⟩
  obtain ⟨O, hOAdmissible, hOMem, hOSpec⟩ := (d3 {a.1} (by simpa using isAlgebraic3 a)).1 (by simpa using ⟨hAMem, fun σ i => (ha σ).1 (dg σ (d2 σ i).1 (hCombinedMask σ i))⟩)
  have cl : ∀ L : Subfield ℂ, a.1 ∈ L → ∀ x ∈ O, x ∈ L := fun L u x m => Subfield.closure_le.2 (by simpa using u) (hOMem m).2
  have hSupLeB : S ⊔ constantLift W.F O ≤ B := (sup_le_sup_left (constantLift_mono fun x m => (hOMem m).1) _).trans sp.le
  have gi : ∀ σ ∈ G₁, ∀ b ∈ S ⊔ constantLift W.F O, W.HasBoundedDuplicationModel σ M 1 b b := fun σ u b m => by
    obtain ⟨T, hT⟩ := A.exists_subring_of_fixed_values u.1 lv
    refine (hT b (hBLeAmbient (hSupLeB m))).1 (sup_le (fun x r => (hT x (hBLeAmbient (hSLeB r))).2 (u.2.2 x r)) (lift_le2 fun c r => (hT _ (constantLift_le_invariantSubring (algebraMap_mem5 r))).2 ?_) m)
    simpa only [(Subtype.ext (cl (σ.toRingHom.eqLocusField (.id ℂ)) ((ha σ).1 u) _ r) : mapAlgebraic σ c = c)] using A.transport_algebraic_constant (σ := σ) (M := M) c
  have fs : ∀ σ, W.subringFilter (S ⊔ constantLift W.F O) σ → σ ∈ G₁ := fun σ u => (ha σ).2 (u a (mem_sup_right2 (algebraMap_mem5 (hOSpec _ (Finset.mem_singleton_self _)))))
  exact ⟨S ⊔ constantLift W.F O, ⟨le.trans le_sup_left, RingHom.Etale.stableUnderComposition _ _ intervalProjection2 (sup_constants_inclusion_etale etale_coordinate_ring_properties hInclusionSpec hOAdmissible (cl AlgNumbers.toSubfield a.2)),
    (le_sup_right.trans hB.le).trans (sp.ge.trans (sup_le_sup_right le_sup_left _)), A.polynomialAction_of_between P.nu2 lv (le.trans le_sup_left) (hSupLeB.trans hB.ge),
    fun σ => ⟨fun u => (fs σ u).2.1, fun u => u.elim (fun u => gi σ (fs σ u)) fun d b m y y' w z q c =>
      gi σ (dg σ d ⟨y, y', w, q, c⟩) b m y y' w z q c⟩⟩, hSupLeB, fun b m =>
        mem_sup_left2 ((fx ⟨b, (hE b m).1⟩).1 (Finset.mem_subtype.2 m))⟩

end PureShimura2.extendLie
