/- Reading edition
Identifies rational points through residue field isomorphisms, proves injectivity of their
centres and relates degree-one closed points to surjectivity of residue maps.
-/

import P.Curves.S.SectionHeightDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData



namespace rational_centres_of_jacobian
open CategoryTheory AlgebraicGeometry

variable {F : Type} [Field F] (C : SmoothCurveData F)

lemma spec_point_asIdeal_isPrime (z : Spec (CommRingCat.of F)) : z.asIdeal.IsPrime := PrimeSpectrum.isPrime z

attribute [local instance] spec_point_asIdeal_isPrime

def φ (y : C.X) : CommRingCat.of F ⟶ C.X.residueField y :=
  Spec.preimage (C.X.fromSpecResidueField y ≫ C.hom)

lemma spec_map_phi (y : C.X) : Spec.map (φ C y) = C.X.fromSpecResidueField y ≫ C.hom :=
  Spec.map_preimage _

lemma apply_eq_pow (y : C.X) : φ C y = CommRingCat.ofHom (algebraMap F (C.hom y).asIdeal.ResidueField) ≫
    (Scheme.Spec.residueFieldIso _ (C.hom y)).inv ≫ C.hom.residueFieldMap y := by
  apply Spec.map_injective
  rw [spec_map_phi, Spec.map_comp, Spec.map_comp, Category.assoc,
    Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField,
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]

lemma base_residue_map_surjective (y : C.X) : Function.Surjective
    (CommRingCat.ofHom (algebraMap F (C.hom y).asIdeal.ResidueField) ≫
      (Scheme.Spec.residueFieldIso _ (C.hom y)).inv) := by
  have : (C.hom y).asIdeal.IsMaximal := by
    simpa [(C.hom y).asIdeal.eq_bot_of_prime] using Ideal.bot_isMaximal
  have h1 := (C.hom y).asIdeal.algebraMap_residueField_surjective
  have h2 : Function.Surjective (Scheme.Spec.residueFieldIso _ (C.hom y)).inv :=
    ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance).2
  exact h2.comp h1

lemma residueDegree_one_iff_map_surjective (y : C.X) :
    C.hom.residueDegree y = 1 ↔ Function.Surjective (C.hom.residueFieldMap y) := by
  let := (C.hom.residueFieldMap y).hom.toAlgebra
  unfold Scheme.Hom.residueDegree
  rw [← Subalgebra.bot_eq_top_iff_finrank_eq_one, Algebra.eq_top_iff]
  simp only [Algebra.mem_bot, Set.mem_range]
  exact Iff.rfl

lemma residueDegree_one_iff_phi_surjective (y : C.X) :
    C.hom.residueDegree y = 1 ↔ Function.Surjective (φ C y) := by
  rw [residueDegree_one_iff_map_surjective, apply_eq_pow]
  constructor
  · intro h
    exact h.comp (base_residue_map_surjective C y)
  · intro h b
    obtain ⟨a, ha⟩ := h b
    exact ⟨(CommRingCat.ofHom (algebraMap F (C.hom y).asIdeal.ResidueField) ≫
      (Scheme.Spec.residueFieldIso _ (C.hom y)).inv) a, by rw [← ha]; rfl⟩

lemma residueDegree_pos_of_closed (y : C.X) (hy : IsClosed {y}) : 0 < C.hom.residueDegree y := by
  have : IsFinite (C.X.fromSpecResidueField y ≫ C.hom) := by
    have := isClosed_singleton_iff_isClosedImmersion.mp hy
    rw [isFinite_iff_locallyOfFiniteType_of_jacobsonSpace]
    infer_instance
  rw [← spec_map_phi, IsFinite.SpecMap_iff, apply_eq_pow] at this
  have hψ : (C.hom.residueFieldMap y).hom.Finite :=
    RingHom.Finite.of_comp_finite (f := (CommRingCat.Hom.hom
      (Scheme.Spec.residueFieldIso _ (C.hom y)).inv).comp (algebraMap F _)) this
  let := (C.hom.residueFieldMap y).hom.toAlgebra
  have : Module.Finite _ _ := hψ
  exact Module.finrank_pos

lemma point_factors_at_closedPoint (p : C.RationalPoint2) : IsIso (φ C (p.1 (IsLocalRing.closedPoint ↑(CommRingCat.of F)))) ∧
    ∀ _ : IsIso (φ C (p.1 (IsLocalRing.closedPoint ↑(CommRingCat.of F)))),
      p.1 = Spec.map (inv (φ C (p.1 (IsLocalRing.closedPoint ↑(CommRingCat.of F))))) ≫
        C.X.fromSpecResidueField (p.1 (IsLocalRing.closedPoint ↑(CommRingCat.of F))) := by
  have hp := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField F C.X p.1
  set τ := C.X.descResidueField (Scheme.stalkClosedPointTo p.1)
  have h1 : φ C (p.1 (IsLocalRing.closedPoint ↑(CommRingCat.of F))) ≫ τ = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, spec_map_phi, Spec.map_id, ← Category.assoc, hp, p.2]
  have hτ : IsIso τ := by
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨RingHom.injective τ.hom, fun a => ⟨φ C _ a, ?_⟩⟩
    change (φ C _ ≫ τ) a = a
    rw [h1]; rfl
  have h2 : φ C _ = inv τ := IsIso.eq_inv_of_inv_hom_id h1
  refine ⟨by rw [h2]; infer_instance, fun _ => ?_⟩
  have h3 : inv (φ C _) = τ := by simp [h2]
  rw [h3]
  exact hp.symm

lemma point_factors_at_centre (p : C.RationalPoint2) : IsIso (φ C p.centre2) ∧
    ∀ _ : IsIso (φ C p.centre2),
      p.1 = Spec.map (inv (φ C p.centre2)) ≫ C.X.fromSpecResidueField p.centre2 :=
  point_factors_at_closedPoint C p

lemma isIso_phi_of_surjective (y : C.X) (h : Function.Surjective (φ C y)) : IsIso (φ C y) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  exact ⟨RingHom.injective _, h⟩

def pointOfResidueFieldIso (y : C.X) (h : IsIso (φ C y)) : C.RationalPoint2 :=
  ⟨Spec.map (inv (φ C y)) ≫ C.X.fromSpecResidueField y, by
    rw [Category.assoc, ← spec_map_phi, ← Spec.map_comp, IsIso.hom_inv_id, Spec.map_id]⟩

lemma centre_of_residue_iso (y : C.X) (h : IsIso (φ C y)) : (pointOfResidueFieldIso C y h).centre2 = y := by
  show C.X.fromSpecResidueField y
    ((Spec.map (inv (φ C y))) (IsLocalRing.closedPoint ↑(CommRingCat.of F))) = y
  exact Scheme.fromSpecResidueField_apply y _

lemma residue_point_eq_of_eq {y z : C.X} (h : y = z) (hy : IsIso (φ C y)) (hz : IsIso (φ C z)) :
    Spec.map (inv (φ C y)) ≫ C.X.fromSpecResidueField y =
      Spec.map (inv (φ C z)) ≫ C.X.fromSpecResidueField z := by
  subst h
  rfl

lemma centre_injective : Function.Injective (RationalPoint2.centre2 (C := C)) := by
  intro p q h
  obtain ⟨hp, hp'⟩ := point_factors_at_centre C p
  obtain ⟨hq, hq'⟩ := point_factors_at_centre C q
  exact Subtype.ext ((hp' hp).trans ((residue_point_eq_of_eq C h hp hq).trans (hq' hq).symm))

end rational_centres_of_jacobian

theorem rational_centres_of_jacobian : RationalCentresOfJacobian := by
  classical
  intro _ F _ P n
  refine ⟨rational_centres_of_jacobian.centre_injective P.C, ?_⟩
  constructor
  · rintro ⟨hcard, hResDeg⟩
    have hle : ∀ y ∈ P.Δ, (fun _ => 1) y ≤ P.C.hom.residueDegree y :=
      fun y hy => rational_centres_of_jacobian.residueDegree_pos_of_closed P.C y (P.closed y hy)
    have hsum : ∑ y ∈ P.Δ, (fun _ => 1) y = ∑ y ∈ P.Δ, P.C.hom.residueDegree y := by
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
      rw [hcard]
      exact hResDeg.symm
    have hiso : ∀ y : P.Δ, CategoryTheory.IsIso (rational_centres_of_jacobian.φ P.C y.1) := fun y =>
      rational_centres_of_jacobian.isIso_phi_of_surjective P.C _
        ((rational_centres_of_jacobian.residueDegree_one_iff_phi_surjective P.C _).mp
          ((Finset.sum_eq_sum_iff_of_le hle).mp hsum y.1 y.2).symm)
    let e : Fin n ≃ P.Δ := (finCongr hcard.symm).trans P.Δ.equivFin.symm
    refine ⟨fun i => rational_centres_of_jacobian.pointOfResidueFieldIso P.C (e i).1 (hiso (e i)), ?_, ?_⟩
    · intro i j hij
      have := congrArg RationalPoint2.centre2 hij
      simp only [rational_centres_of_jacobian.centre_of_residue_iso] at this
      exact e.injective (Subtype.ext this)
    · ext y
      simp only [Finset.mem_coe, Set.mem_range, rational_centres_of_jacobian.centre_of_residue_iso]
      constructor
      · intro hy
        exact ⟨e.symm ⟨y, hy⟩, by simp⟩
      · rintro ⟨i, rfl⟩
        exact (e i).2
  · rintro ⟨y, hy, hΔ⟩
    have hinj : Function.Injective fun i => (y i).centre2 :=
      (rational_centres_of_jacobian.centre_injective P.C).comp hy
    have hDeltaEq : P.Δ = Finset.univ.image (fun i => (y i).centre2) := by
      apply Finset.coe_injective
      rw [hΔ]
      simp
    have hcard : P.Δ.card = n := by
      rw [hDeltaEq, Finset.card_image_of_injective _ hinj]
      simp
    refine ⟨hcard, ?_⟩
    unfold Pair.degree3
    rw [Finset.sum_congr rfl (g := fun _ => 1), Finset.sum_const, hcard, smul_eq_mul, mul_one]
    intro z hz
    have hz' : z ∈ Set.range fun i => (y i).centre2 := by
      rw [← hΔ]
      exact hz
    obtain ⟨i, rfl⟩ := hz'
    obtain ⟨h1, -⟩ := rational_centres_of_jacobian.point_factors_at_centre P.C (y i)
    exact (rational_centres_of_jacobian.residueDegree_one_iff_phi_surjective P.C _).mpr
      ((CategoryTheory.ConcreteCategory.isIso_iff_bijective _).mp h1).2

end ArithmeticCore.SmoothCurveData
