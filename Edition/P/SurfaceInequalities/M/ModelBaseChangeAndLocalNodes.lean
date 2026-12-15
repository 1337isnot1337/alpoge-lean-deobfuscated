/- Reading edition
Shows integral models identify function fields with chart forms unique up to local units,
pluricanonical models descend through pullbacks, and nodes embed under base change,
assembling the local model at a prime.
-/

import P.SurfaceInequalities.N.NodeRingBaseChange
import P.SurfaceInequalities.N.NonSmoothPointEmbeddingIntoNodeData
import P.SurfaceInequalities.C.ChartDifferentialsOnIntegralModels

noncomputable section
namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential SmoothCurveData TopologicalSpace Limits
open scoped TensorProduct
namespace NodeBaseChange

theorem power_smul4 {E K : Type} [Field E] [Field K] [Algebra E K] (m : ℕ) (c : K) (ω : Ω[K⁄E]) :
    power2 E m (c • ω) = c ^ m • power2 E m ω := by
  simpa [power2] using (PiTensorProduct.tprod K).map_smul_univ (fun _ : Fin m => c) fun _ => ω

variable {E A : Type} [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E] [IsFractionRing A E]
  {C : SmoothCurveData E} [Algebra A C.field] [IsScalarTower A E C.field] {𝒳 : Scheme.{0}}
  {f : 𝒳 ⟶ Spec (.of A)} {i : C.X ⟶ 𝒳}

theorem exists_function_field_equiv_generator_compat (point_bound_inputs : CurveFoundationInputs) (hI : Integral) (hC : ChartFormsDifferByUnit) (hM : IsAdaptedModel C f i) : ∃ (_ : IsIntegral 𝒳)
    (e : 𝒳.functionField ≃+* C.field), i (genericPoint C.X) = genericPoint 𝒳 ∧
    (∀ U g h a, e (𝒳.presheaf.germ U _ g a) = genericPointMap2 C i U h a) ∧
    (∀ U δ h, IsAffineChart f U δ → ∃ ϑ, ∀ a, D E C.field (genericPointMap2 C i U h a) = genericPointMap2 C i U h (δ a) • ϑ) ∧
    (∀ U h ϑ n, IsLocalDifferentialGenerator2 C f i U h ϑ → power2 E n ϑ ≠ 0) ∧
    ∀ U h ϑ U' h' hRestrict21 y, IsLocalDifferentialGenerator2 C f i U h ϑ → IsLocalDifferentialGenerator2 C f i U' h' hRestrict21 → y ∈ U → y ∈ U' →
      ∃ c, IsUnitAt2 y c ∧ ϑ = e c • hRestrict21 := by
  obtain ⟨_, e, hg, hc, hr, -⟩ := hI E A C 𝒳 f i hM
  have hf := (point_bound_inputs.curveFieldComparison E C).1.1
  obtain ⟨-, ⟨t, ht⟩, hb⟩ := point_bound_inputs.separable2 E C.field hf
  replace hb := hb t ht
  have kill : ∀ r : Base f, D E C.field (e (algebraMap (Base f) 𝒳.functionField r)) = 0 := fun r => by
    obtain ⟨x, y, hxy⟩ := ChartDifferentials.base_elem_eq_div f r
    rw [hxy, map_div₀, hc, hc, IsScalarTower.algebraMap_apply A E C.field, IsScalarTower.algebraMap_apply A E C.field,
      ← map_div₀, Derivation.map_algebraMap]
  obtain ⟨L, L1, L2⟩ : ∃ L : Ω[𝒳.functionField⁄Base f] → Ω[C.field⁄E], (∀ u, L (D _ _ u) = D E _ (e u)) ∧
      ∀ (c : 𝒳.functionField) θ, L (c • θ) = e c • L θ := by
    let moduleInst : Module 𝒳.functionField Ω[C.field⁄E] := Module.compHom _ e.toRingHom
    let baseModule : Module (Base f) Ω[C.field⁄E] := Module.compHom _ (e.toRingHom.comp (algebraMap _ _))
    have : IsScalarTower (Base f) 𝒳.functionField Ω[C.field⁄E] := ⟨fun a b m => by
      show e (a • b) • m = e (algebraMap _ _ a) • (e b • m)
      rw [Algebra.smul_def, map_mul, mul_smul]⟩
    let D' : Derivation (Base f) 𝒳.functionField Ω[C.field⁄E] := Derivation.mk'
      { toFun := fun u => D E _ (e u)
        map_add' := fun a b => by simp
        map_smul' := fun r u => by
          show D E _ (e (r • u)) = e (algebraMap _ _ r) • D E _ (e u)
          rw [Algebra.smul_def, map_mul, Derivation.leibniz, kill, smul_zero, add_zero] }
      fun a b => by
        show D E _ (e (a * b)) = e a • D E _ (e b) + e b • D E _ (e a)
        rw [map_mul, Derivation.leibniz]
    exact ⟨D'.liftKaehlerDifferential, D'.liftKaehlerDifferential_comp_D, fun c θ => map_smul _ c θ⟩
  have hDNe : D E C.field t ≠ 0 := fun h => one_ne_zero (hb.1 (show (1 : C.field) • _ = (0 : C.field) • _ by simp [h]))
  have hex : ∀ U h, IsAffineOpen U → ∃ a, D E C.field (genericPointMap2 C i U h a) ≠ 0 := fun U h hU => by
    by_contra! hn
    have g : genericPoint 𝒳 ∈ U := hg ▸ h
    have : Nonempty U := ⟨⟨_, g⟩⟩
    have hfr := functionField_isFractionRing_of_isAffineOpen 𝒳 U hU
    obtain ⟨p, q, -, hpq⟩ := IsFractionRing.div_surjective (A := Γ(𝒳, U)) (e.symm t)
    have hpq' : (𝒳.presheaf.germ U _ g p : 𝒳.functionField) / 𝒳.presheaf.germ U _ g q = e.symm t := hpq
    apply hDNe
    rw [← e.apply_symm_apply t, ← hpq', map_div₀, hr U g h, hr U g h, Derivation.leibniz_div, hn, hn, smul_zero,
      smul_zero, sub_self, smul_zero]
  have h1 : ∀ U δ h, IsAffineChart f U δ → ∃ θ, IsNodalChart2 f U θ ∧
      ∀ a, D E C.field (genericPointMap2 C i U h a) = genericPointMap2 C i U h (δ a) • L θ := fun U δ h hδ => by
    have g : genericPoint 𝒳 ∈ U := hg ▸ h
    obtain ⟨θ, hθ, H⟩ := ChartDifferentials.exists_chart_differential U point_bound_inputs.cramer f g hδ
    exact ⟨θ, hθ, fun a => by rw [← hr U g h, ← hr U g h, ← L1, H, L2]⟩
  have h2 : ∀ U h ϑ, IsLocalDifferentialGenerator2 C f i U h ϑ → ϑ ≠ 0 ∧ ∃ θ, IsNodalChart2 f U θ ∧ ϑ = L θ := by
    rintro U h ϑ ⟨δ, hδ, hBound129⟩
    obtain ⟨θ, hθ, H⟩ := h1 U δ h hδ
    obtain ⟨-, -, hU, -⟩ := hδ
    obtain ⟨a, ha⟩ := hex U h hU
    rw [hBound129] at ha
    exact ⟨right_ne_zero_of_smul ha, θ, hθ, smul_right_injective _ (left_ne_zero_of_smul ha) ((hBound129 a).symm.trans (H a))⟩
  refine ⟨‹_›, e, hg, hr, fun U δ h hδ => ?_, fun U h ϑ n hBound129 h0 => ?_, fun U h ϑ U' h' hRestrict21 y hBound129 hySpec hy hy' => ?_⟩
  · obtain ⟨θ, -, H⟩ := h1 U δ h hδ
    exact ⟨_, H⟩
  · obtain ⟨s, rfl⟩ := hb.2 ϑ
    refine pow_ne_zero n (left_ne_zero_of_smul (h2 _ _ _ hBound129).1) ((point_bound_inputs.powers E C.field hf t n ht).1.1 ?_)
    exact ((power_smul4 n s _).symm.trans h0).trans (zero_smul _ _).symm
  · obtain ⟨-, θ, hθ, rfl⟩ := h2 _ _ _ hBound129
    obtain ⟨-, θ', hThetaSpec, rfl⟩ := h2 _ _ _ hySpec
    obtain ⟨c, h3, rfl⟩ := hC _ 𝒳 f U U' θ θ' y hθ hThetaSpec hy hy' ⟨e.symm t, fun h0 => hDNe (by
      rw [← e.apply_symm_apply t, ← L1, h0, ← zero_smul 𝒳.functionField 0, L2, map_zero, zero_smul])⟩
    exact ⟨c, h3, L2 _ _⟩

theorem is_unit_at_mul_pow_iff {𝒳 : Scheme.{0}} [IsIntegral 𝒳] {y : 𝒳} {a c : 𝒳.functionField} (hc : IsUnitAt2 y c) (n : ℕ) :
    IsUnitAt2 y (a * c ^ n) ↔ IsUnitAt2 y a := by
  have mul : ∀ {a c : 𝒳.functionField}, IsUnitAt2 y c → IsUnitAt2 y a → IsUnitAt2 y (a * c ^ n) := fun hc ha =>
    ⟨mul_ne_zero ha.1 (pow_ne_zero n hc.1), mul_mem ha.2.1 (pow_mem hc.2.1 n), by
      rw [mul_inv, ← inv_pow]; exact mul_mem ha.2.2 (pow_mem hc.2.2 n)⟩
  refine ⟨fun h => ?_, mul hc⟩
  have := mul (c := c⁻¹) ⟨inv_ne_zero hc.1, hc.2.2, by rw [inv_inv]; exact hc.2.1⟩ h
  rwa [inv_pow, mul_inv_cancel_right₀ (pow_ne_zero n hc.1)] at this

theorem stability_of_bounds (point_bound_inputs : CurveFoundationInputs) (hI : Integral) (hC : ChartFormsDifferByUnit) {R : Type} [CommRing R] [Algebra R E] [Algebra R A]
    {𝒵 : Scheme.{0}} {s : 𝒵 ⟶ Spec (.of R)} {p : 𝒳 ⟶ 𝒵} (H : IsPullback p f s (spec (algebraMap R A)))
    (H' : IsPullback i C.hom f (spec (algebraMap A E))) (hS : IsStable2 C s (i ≫ p)) : IsStable2 C f i := by
  obtain ⟨hM, hS⟩ := hS
  have : IsAffineHom p := MorphismProperty.of_isPullback (P := @IsAffineHom) H.flip inferInstance
  have hM' : IsAdaptedModel C f i := ⟨H', MorphismProperty.of_isPullback (P := @IsProper) H hM.proper,
    MorphismProperty.of_isPullback (P := @Flat) H hM.flat,
    MorphismProperty.of_isPullback (P := @GeometricallyReduced) H hM.reduced, fun y => by
      obtain ⟨U, δ, hy, hδ⟩ := hM.nodes (p y)
      obtain ⟨δ', hDelta34, -⟩ := chart2 point_bound_inputs.nodeInput H hδ
      exact ⟨_, δ', hy, hDelta34⟩⟩
  obtain ⟨_, e, hg, hr, h1, h2, h3⟩ := exists_function_field_equiv_generator_compat point_bound_inputs hI hC hM'
  refine ⟨hM', fun y => ?_⟩
  obtain ⟨n, hn, ω, W, hy, hW, hω⟩ := hS (p y)
  refine ⟨n, hn, ω, p ⁻¹ᵁ W, hy, hW.preimage p, fun U h ϑ hBound129 => ?_⟩
  have g : genericPoint 𝒳 ∈ U := hg ▸ h
  have key : ∀ z ∈ U, ∃ φ, ω = e φ • power2 E n ϑ ∧ φ ∈ localRing2 z ∧ (IsUnitAt2 z φ ↔ p z ∈ W) := fun z hz => by
    obtain ⟨V, δ, hzV, hδ⟩ := hM.nodes (p z)
    obtain ⟨δ', hDelta34, e1⟩ := chart2 point_bound_inputs.nodeInput H hδ
    have g' : genericPoint 𝒳 ∈ p ⁻¹ᵁ V :=
      ((genericPoint_spec 𝒳).mem_open_set_iff (p ⁻¹ᵁ V).isOpen).mpr ⟨z, trivial, hzV⟩
    have h' : genericPoint C.X ∈ i ⁻¹ᵁ p ⁻¹ᵁ V := by
      change i (genericPoint C.X) ∈ p ⁻¹ᵁ V
      rwa [hg]
    obtain ⟨hRestrict21, e2⟩ := h1 _ δ' h' hDelta34
    have hPullbackEq : ∀ a, genericPointMap2 C (i ≫ p) V h' a = genericPointMap2 C i (p ⁻¹ᵁ V) h' (p.app V a) := fun _ => rfl
    obtain ⟨a, haMem, haEq⟩ := hω V h' hRestrict21 ⟨δ, hδ, fun a => by rw [hPullbackEq, hPullbackEq, e2, e1]⟩
    obtain ⟨c, hc, rfl⟩ := h3 _ h' hRestrict21 U h ϑ z ⟨δ', hDelta34, e2⟩ hBound129 hzV hz
    have hZMem := (point_bound_inputs.local_sections 𝒳).2.2 _ g' (p.app V a) z hzV
    refine ⟨(𝒳.presheaf.germ _ _ g' (p.app V a) : 𝒳.functionField) * c ^ n, ?_, mul_mem hZMem.1 (pow_mem hc.2.1 n), ?_⟩
    · rw [haMem, hPullbackEq, power_smul4, smul_smul, map_mul, map_pow, hr _ g' h']
    · rw [is_unit_at_mul_pow_iff hc, hZMem.2, ← Scheme.preimage_basicOpen, ← haEq]
      exact and_iff_right hzV
  obtain ⟨φ, hφ, -⟩ := key _ g
  replace key : ∀ z ∈ U, φ ∈ localRing2 z ∧ (IsUnitAt2 z φ ↔ p z ∈ W) := fun z hz => by
    obtain ⟨φ', e1, e2⟩ := key z hz
    rwa [e.injective (smul_left_injective _ (h2 U h ϑ n hBound129) (hφ.symm.trans e1))]
  obtain ⟨_, a, rfl⟩ := ((point_bound_inputs.sections A 𝒳 f U g).2.1 φ).mpr fun z hz => (key z hz).1
  refine ⟨a, by rw [hφ, hr U g h], ?_⟩
  ext z
  change z ∈ U ∧ p z ∈ W ↔ z ∈ 𝒳.basicOpen a
  refine (and_congr_right fun hz => ?_).trans (and_iff_right_of_imp fun h => 𝒳.basicOpen_le a h)
  rw [← (key z hz).2, ((point_bound_inputs.local_sections 𝒳).2.2 U g a z hz).2]

theorem nodeSupport2 {R A : Type} [CommRing R] [CommRing A] (φ : R →+* A) {𝒳 𝒵 : Scheme.{0}} {f : 𝒳 ⟶ Spec (.of A)}
    {s : 𝒵 ⟶ Spec (.of R)} {p : 𝒳 ⟶ 𝒵} (H : IsPullback p f s (spec φ)) (P : Ideal R) [P.IsPrime] (Q : Ideal A)
    [Q.IsPrime] (h1 : Q.comap φ = P) (h2 : (Q ^ 2).comap φ = P ^ 2) :
    ∃ e : Node2 s P ↪ Node2 f Q, ∀ q, (e q).1.2 = q.1.2 := by
  obtain ⟨ι, hι⟩ := point_bounds_proof.exists_algebraic_closure_lift_of_ker_eq P ((algebraMap A (AlgebraicClosure Q.ResidueField)).comp φ) (by
    rw [← h1, ← RingHom.comap_ker, IsScalarTower.algebraMap_eq A Q.ResidueField,
      RingHom.ker_comp_of_injective _ (RingHom.injective _), Ideal.ker_algebraMap_residueField])
  have := point_bounds_proof.spec_field_hom_epi ι
  have key : ∀ q : Node2 s P, ∃ q' : Node2 f Q, q'.1.1 ≫ p = spec ι ≫ q.1.1 ∧ q'.1.2 = q.1.2 := by
    rintro ⟨⟨q, m⟩, hq, π, h3, h4, h5⟩
    have w : (spec ι ≫ q) ≫ s = spec (algebraMap A _) ≫ spec φ := by
      rw [Category.assoc, hq, ← Spec.map_comp, ← Spec.map_comp]
      exact congr(Spec.map (CommRingCat.ofHom $hι))
    refine ⟨⟨(H.lift _ _ w, m), H.lift_snd _ _ _, φ π, h1.ge h3, fun h => h4 (h2.le h), ?_⟩, H.lift_fst _ _ _, rfl⟩
    rw [← map_pow]
    refine is_node_base_change φ _ H _ ?_
    have : p (H.lift _ _ w (IsLocalRing.closedPoint _)) = WeightedCopyFamily.pointImage q :=
      (congr(WeightedCopyFamily.pointImage $(H.lift_fst _ _ w))).trans (point_bounds_proof.point_spec_comp_eq ι q)
    exact this ▸ h5
  choose e he hSpec93 using key
  refine ⟨⟨e, fun q q' h => Subtype.ext (Prod.ext ?_ ?_)⟩, hSpec93⟩
  · rw [← cancel_epi (spec ι), ← he, ← he, h]
  · rw [← hSpec93, ← hSpec93, h]

end NodeBaseChange
open NodeBaseChange

theorem NodeBaseChange : LocalModelFromCharts := by
  intro point_bound_inputs hI _ hC E _ _ C 𝒳 f i l hS
  suffices ∀ O : ValuationSubring E, l.valuationSubringAtPrime E = O → ∃ (𝒴 : Scheme.{0}) (g : 𝒴 ⟶ Spec (.of O))
      (j : C.X ⟶ 𝒴) (e : Node2 f l.asIdeal ↪ Node2 g (IsLocalRing.maximalIdeal _)), IsStable2 C g j ∧
        ∀ q, (e q).1.2 = q.1.2 from this _ l.valuationSubringAtPrime_eq_valuationSubring
  rintro _ rfl
  have H := IsPullback.of_hasPullback f (spec (algebraMap (𝓞 E) (l.valuationSubringAtPrime E)))
  have F := hS.1.fibre
  rw [IsScalarTower.algebraMap_eq (𝓞 E) (l.valuationSubringAtPrime E) E, CommRingCat.ofHom_comp, Spec.map_comp] at F
  have := l.isMaximal
  obtain ⟨e, he⟩ := NodeBaseChange.nodeSupport2 _ H l.asIdeal (IsLocalRing.maximalIdeal _) (IsLocalization.AtPrime.under_maximalIdeal _ _)
    (IsLocalization.AtPrime.under_maximalIdeal_pow _ _ 2)
  exact ⟨_, _, _, e, stability_of_bounds point_bound_inputs hI hC H (F.of_right' H) (by rw [H.lift_fst]; exact hS), he⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
