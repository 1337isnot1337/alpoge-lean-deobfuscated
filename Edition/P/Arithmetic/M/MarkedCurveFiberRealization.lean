/- Reading edition
Builds an affine open cover of the base-changed fiber pullback from pushout chart rings,
relates chart vanishing to marked valuation subrings, and assembles the marked curve fiber
realization theorem.
-/

import P.Arithmetic.S.SchemeGluingAndCurveCovers
import P.Arithmetic.F.FiberRingPushoutAndCharts

noncomputable section
namespace ArithmeticCore.Pipeline.FiberRealization
open coordinateData.V Polynomial IntermediateField TensorProduct CategoryTheory AlgebraicGeometry SmoothCurveData Limits
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {Q : Fin m → Place2 K L} {d : Derivation K L L} {k : ℕ}
  {A : FiniteChartCover Q d k} (S : ProperAtlasModel A)

theorem generic2 : spec S.X.ι ≫ S.X.X.fromSpecStalk (genericPoint S.X.X) ≫ S.π =
    spec (algebraMap K L) ≫ spec S.T.ι ≫ S.T.X.fromSpecStalk (genericPoint S.T.X) := by
  rw [← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Scheme.SpecMap_stalkSpecializes_fromSpecStalk
    ((genericPoint_spec S.T.X).specializes (y := S.π (genericPoint S.X.X)) trivial)]
  simp only [← Category.assoc, ← Spec.map_comp]
  congr 2
  ext a
  have := S.compat (genericPoint S.X.X) a
  simpa [RingHom.algebraMap_toAlgebra] using this

theorem is_subring_unit_iff_of_div {O : Subring L} {x y : L} (h : IsSubringUnit O (x / y)) : IsSubringUnit O x ↔ IsSubringUnit O y := by
  obtain ⟨x0, hDenNeZero⟩ := div_ne_zero_iff.1 h.1
  refine ⟨fun u => ⟨hDenNeZero, ?_, ?_⟩, fun u => ⟨x0, ?_, ?_⟩⟩
  · convert mul_mem h.2.2 u.2.1 using 1; field_simp
  · convert mul_mem h.2.1 u.2.2 using 1; field_simp
  · convert mul_mem h.2.1 u.2.1 using 1; field_simp
  · convert mul_mem h.2.2 u.2.2 using 1; field_simp

section
variable {Δ : ChartFamily K L m} {R : Subring K} {E : Type} [Field E]

theorem exists_pullback_affine_cover {M : Type} [Field M] [Algebra E M] {P : Set (ValuationSubring M)} (φ : RelativeHeightBounds Δ R Q E P)
    (g : Δ.Good R Q d k) {Z T : Scheme.{0}} [Z.IsSeparated] (π : Z ⟶ T) (a : Spec (.of R) ⟶ T) [Mono a]
    (u : ∀ b, Spec (.of (Δ.ring R b)) ⟶ Z) (uo : ∀ b, IsOpenImmersion (u b))
    (hCompatible14 : ∀ b b', spec (Subring.subtype _) ≫ u b = spec (Subring.subtype _) ≫ u b')
    (sq : ∀ b, u b ≫ π = spec (algebraMap _ _) ≫ a) (cover : ∀ y, π y ∈ Set.range a → ∃ b q, u b q = y) :
    ∃ w : ∀ b, Spec (.of (ring φ b)) ⟶ pullback π (spec φ.ψ ≫ a), CompatibleAffineOpenCover _ w ∧
      (∀ b, w b ≫ pullback.fst _ _ = spec (upper_companion φ b) ≫ u b) ∧ ∀ b, w b ≫ pullback.snd _ _ = spec (baseToChartRing φ b) := by
  let t := spec φ.ψ ≫ a
  have pb : ∀ b, IsPullback (spec (baseToChartRing φ b)) (spec (upper_companion φ b)) t (u b ≫ π) := fun b => by
    rw [sq]
    simpa only [Category.comp_id] using (isPullback_SpecMap_of_isPushout _ _ _ _ (is_pushout_ring φ b)).paste_vert
      (.of_vert_isIso_mono (f := a) ⟨(Category.id_comp _).symm⟩)
  have ex : ∀ b, ∃ w : Spec (.of (ring φ b)) ⟶ pullback π t, w ≫ pullback.fst _ _ = spec (upper_companion φ b) ≫ u b ∧
      w ≫ pullback.snd _ _ = spec (baseToChartRing φ b) := fun b => ⟨pullback.lift (spec (upper_companion φ b) ≫ u b) (spec (baseToChartRing φ b))
        (by rw [Category.assoc, (pb b).w]), pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  choose w hIsPullback hCompEq22 using ex
  have hIsPullback2 : ∀ b, IsPullback (w b) (spec (upper_companion φ b)) (pullback.fst π t) (u b) := fun b =>
    .of_right (by rw [hCompEq22]; exact pb b) (hIsPullback b) (IsPullback.of_hasPullback π t).flip
  obtain ⟨D, i, inj, hi⟩ := exists_common_overring φ g
  have agree : ∀ b b', spec (i b) ≫ u b = spec (i b') ≫ u b' := fun b b' => point_ext2 _ inj (by
    have : ∀ b, ((RingHom.fst _ _).comp D.subtype).comp (i b) = Subring.subtype _ := fun b =>
      RingHom.ext fun y => congrArg Prod.fst (hi b y)
    rw [← Category.assoc, ← Category.assoc, spec_map_comp_of_pointwise_eq, spec_map_comp_of_pointwise_eq, this, this, hCompatible14 b b'])
  have hOpenCover : CompatibleAffineOpenCover (pullback π t) w := by
    refine ⟨fun b => MorphismProperty.of_isPullback (P := @IsOpenImmersion) (hIsPullback2 b).flip (uo b), fun y => ?_,
      fun b b' => pullback.hom_ext ?_ ?_⟩
    · obtain ⟨b, q, hq⟩ := cover (pullback.fst π t y) (by
        rw [← Scheme.Hom.comp_apply, pullback.condition]
        exact ⟨(pullback.snd π t ≫ spec φ.ψ) y, by rw [← Scheme.Hom.comp_apply, Category.assoc]⟩)
      obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback (hIsPullback2 b) y q hq.symm
      exact ⟨b, z, hz⟩
    · have : ∀ b, (ring φ b).subtype.comp (upper_companion φ b) = ((RingHom.snd _ _).comp D.subtype).comp (i b) := fun b =>
        RingHom.ext fun y => (congrArg Prod.snd (hi b y)).symm
      rw [Category.assoc, Category.assoc, hIsPullback, hIsPullback, ← Category.assoc, ← Category.assoc, spec_map_comp_of_pointwise_eq, spec_map_comp_of_pointwise_eq, this, this,
        ← spec_map_comp_of_pointwise_eq (i b), ← spec_map_comp_of_pointwise_eq (i b'), Category.assoc, Category.assoc, agree b b']
    · rw [Category.assoc, Category.assoc, hCompEq22, hCompEq22, spec_map_comp_of_pointwise_eq, spec_map_comp_of_pointwise_eq, subtype_comp_base_map, subtype_comp_base_map]
  exact ⟨w, hOpenCover, hIsPullback, hCompEq22⟩

theorem mem_prime_iff_exists_local_ring {C : SmoothCurveData E} {P : Set (ValuationSubring C.field)} (φ : RelativeHeightBounds Δ R Q E P) (b : Bool)
    (c : Spec (.of (ring φ b)) ⟶ C.X) [IsOpenImmersion c]
    (cg : C.X.fromSpecStalk (genericPoint C.X) = spec (Subring.subtype _) ≫ c) (q : PrimeSpectrum (ring φ b))
    {ch : GaussianRayAgreement K L m} (hch : ch ∈ Δ.toImportedCharts b) (h z : Δ.ring R b) (hh : h.1 = ch.val ch.h) (hz : z.1 = ch.residualTerm Q)
    (hr : upper_companion φ b h ∉ q.asIdeal) : upper_companion φ b z ∈ q.asIdeal ↔ ∃ O ∈ P, O.toSubring = localRing2 (c q) := by
  obtain ⟨-, l, hl⟩ := weighted_copy_family_properties.hKernelInput E C
  have val := local_reduction_compatibility.chart_prime_iff_valuation_lt_one _ c (𝟙 _) (by rw [Category.comp_id, cg]) (c q) q rfl _ (hl (c q)).1
  have hx : ∀ y : C.field, y ∈ hScaleBound10 (⊤ : Subring E) y := fun y =>
    mem_integralClosureOfGenerator_iff.2 (isIntegral_algebraMap (x := (⟨y, mem_gen_of_mem rfl⟩ : gen (⊤ : Subring E) {y})))
  have mk := φ.marks b ch hch h z (l (c q)).1 hh hz (l (c q)).2 (val ⟨_, hx _⟩).1
    (le_antisymm ((ValuationSubring.valuation_le_one_iff _ _).2 (val (upper_companion φ b h)).1)
      (not_lt.1 fun n => hr ((val (upper_companion φ b h)).2.2 n)))
  refine ((val (upper_companion φ b z)).2.trans mk).trans ⟨fun o => ⟨_, o, (hl _).1⟩, fun ⟨O, o, e⟩ => ?_⟩
  rwa [ValuationSubring.toSubring_injective ((hl _).1.trans e.symm)]

end

end FiberRealization
open FiberRealization CategoryTheory AlgebraicGeometry SmoothCurveData Limits

theorem marked_curve_fiber_realization (_ : HypLogAmple) : MarkedCurveFiberRealization := by
  intro K L _ _ _ _ _ _ m Q d k A S _ _ j hj E _ _ C P f φ hf
  obtain ⟨hV, hU, hπ⟩ := S.chart2 j hj
  obtain ⟨a, hOpenImm, ar, hChartSpec, -⟩ := exists_chart_open_immersion S.T hV
  choose u uo hRangeEq6 hCompatible14 hMemIff29 using fun b => exists_chart_open_immersion S.X (hU b)
  have := cutOutInDegree_embed S.T.b
  have := cutOutInDegree_embed S.X.b
  have := cutOutInDegree_embed C.hom
  let t := spec φ.ψ ≫ a
  have := cutOutInDegree_embed (pullback.snd S.π t)
  have sq : ∀ b, u b ≫ S.π = spec (algebraMap _ _) ≫ a := fun b =>
    point_ext2 (Subring.subtype _) Subtype.val_injective (by
      rw [reassoc_of% hCompatible14, generic2, ← hChartSpec, ← Category.assoc, ← Category.assoc, spec_map_comp_of_pointwise_eq, spec_map_comp_of_pointwise_eq]; rfl)
  obtain ⟨w, hOpenCover, hIsPullback, hCompEq22⟩ := exists_pullback_affine_cover φ (A.good j hj) S.π a u uo (fun b b' => (hCompatible14 b).trans (hCompatible14 b').symm) sq
    fun y h => by
      have : y ∈ S.π ⁻¹ᵁ S.V j := ar.le h
      rw [hπ] at this
      exact this.elim (fun h => ⟨false, (hRangeEq6 false).ge h⟩) fun h => ⟨true, (hRangeEq6 true).ge h⟩
  obtain ⟨c, hc, cg⟩ := exists_smooth_curve_affine_cover C φ.x φ.tr
  obtain ⟨e, he⟩ := hc.isomorphism_properties hOpenCover
  refine ⟨t, e.hom ≫ pullback.fst _ _, ?_, fun p => ?_⟩
  · have : e.hom ≫ pullback.snd _ _ = C.hom := hc.ext fun b => point_ext2 (Subring.subtype _) Subtype.val_injective (by
      rw [reassoc_of% he, hCompEq22, ← reassoc_of% cg, local_reduction_input_of_prereqs.generic_stalk_comp_eq_spec_constants, spec_map_comp_of_pointwise_eq, subtype_comp_base_map])
    exact .of_iso_pullback ⟨by rw [← this, Category.assoc, Category.assoc, pullback.condition]⟩ e rfl this
  obtain ⟨b, q, rfl⟩ := hc.cover p
  have := hc.isOpen b
  have e1 : (e.hom ≫ pullback.fst _ _) (c b q) = u b (PrimeSpectrum.comap (upper_companion φ b) q) := by
    rw [← Scheme.Hom.comp_apply, reassoc_of% he, hIsPullback]; rfl
  obtain ⟨ch, hch, h, z, hh, hz, hr, le⟩ := exists_chart_containing (A.good j hj) b _ (PrimeSpectrum.comap (upper_companion φ b) q).2.ne_top
  have un := hf j hj b ch hch _ (le _ (((hU b).2.2.2 _).1 ((hRangeEq6 b).le ⟨_, rfl⟩)) ((hMemIff29 b _ h).2 hr).2.2)
  rw [one_mul] at un
  rw [e1, ← preimage_basic_open_iff_is_unit, is_subring_unit_iff_of_div (y := ch.residualTerm Q) un, ← hz, hMemIff29, not_not]
  exact mem_prime_iff_exists_local_ring φ b (c b) (cg b) q hch h z hh hz hr

end ArithmeticCore.Pipeline
