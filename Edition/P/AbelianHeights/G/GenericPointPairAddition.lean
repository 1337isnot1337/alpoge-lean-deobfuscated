/- Reading edition
Constructs a compositum of two embeddings of the function field of an abelian variety over
a number field, with generic points P, Q and P+Q whose top differential wedge forms agree
up to sign.
-/

module
public import P.AbelianHeights.C.CountingPrerequisiteStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm.GenericPairing
open ArithmeticCore.AbelianHeights2.Neron2 ArithmeticCore.AbelianHeights2.Dual ArithmeticCore.AbelianHeights2.Semistable2

private theorem algHom_ext_of_comp_eq {K L F Ω : Type} [Field K] [Field L] [Algebra K L] [Field F] [Field Ω] [Algebra AlgebraicNumbers3 F]
    [Algebra AlgebraicNumbers3 Ω] {a : K →+* AlgebraicNumbers3} {ψ : L →+* F} (h : IsScalarExtensionCompositum a ψ) {b c : F →ₐ[AlgebraicNumbers3] Ω}
    (e : (b : F →+* Ω).comp ψ = (c : F →+* Ω).comp ψ) : b = c := by
  refine AlgHom.coe_ringHom_injective (RingHom.eq_of_eqOn_of_field_closure_eq_top h.2.2 ?_)
  rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
  · exact (b.commutes x).trans (c.commutes x).symm
  · exact RingHom.congr_fun e x

attribute [local irreducible] RepresentsGenericPoint AbelianVariety2.pointsMap2 in
theorem pair2 (k : CountingPrerequisites) {K : Ground2} [NumberField K] {A : AbelianVariety2 K} {F : Type} [Field F] [Algebra AlgebraicNumbers3 F]
    {ψ : A.functionField2 →+* F} {g : ℕ} {φ : F} {x : Fin g → F} (hψ : IsScalarExtensionCompositum (algebraMap K AlgebraicNumbers3) ψ)
    (r : HasPositiveFiniteArchNorms φ x) (h : HasGroupLawData A (algebraMap K AlgebraicNumbers3) ψ g) :
    ∃ (Φ : Type) (_ : Field Φ) (_ : Algebra AlgebraicNumbers3 Φ) (i₁ i₂ μ : F →ₐ[AlgebraicNumbers3] Φ)
      (P Q : A.points2 ((algebraMap AlgebraicNumbers3 Φ).comp (algebraMap K AlgebraicNumbers3))), isCompositumPair i₁ i₂ ∧
      RepresentsGenericPoint P ((i₁ : F →+* Φ).comp ψ) ∧ RepresentsGenericPoint Q ((i₂ : F →+* Φ).comp ψ) ∧
      RepresentsGenericPoint (P + Q) ((μ : F →+* Φ).comp ψ) ∧
      (productTripleForm μ i₂ φ x = productTripleForm i₁ i₂ φ x ∨ productTripleForm μ i₂ φ x = -productTripleForm i₁ i₂ φ x) := by
  obtain ⟨⟨Φ, _, _, i₁, i₂, μ, P, Q, φ', x', p, d, h₁, h₂, h₃, hLast⟩, ι, R, r₁, r₂⟩ := h
  have up : ∀ {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers3 Ω] (b : F →ₐ[AlgebraicNumbers3] Ω),
      ((b : F →+* Ω).comp ψ).comp (algebraMap K _) = (algebraMap AlgebraicNumbers3 Ω).comp (algebraMap K AlgebraicNumbers3) := fun b => by
    rw [RingHom.comp_assoc, hψ.1, ← RingHom.comp_assoc, b.comp_algebraMap]
  have base : ∀ {Ω Ω' : Type} [Field Ω] [Algebra AlgebraicNumbers3 Ω] [Field Ω'] [Algebra AlgebraicNumbers3 Ω'] (l : Ω →ₐ[AlgebraicNumbers3] Ω'),
      (l : Ω →+* Ω').comp ((algebraMap AlgebraicNumbers3 Ω).comp (algebraMap K AlgebraicNumbers3)) =
        (algebraMap AlgebraicNumbers3 Ω').comp (algebraMap K AlgebraicNumbers3) := fun l => by
    rw [← RingHom.comp_assoc, l.comp_algebraMap]
  choose pt hBaseMem13 uniq using fun (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers3 Ω] (b : F →ₐ[AlgebraicNumbers3] Ω) =>
    (k.model_metric_properties K Ω A _).1 _ (up b)
  have map : ∀ {Ω Ω' : Type} [Field Ω] [Algebra AlgebraicNumbers3 Ω] [Field Ω'] [Algebra AlgebraicNumbers3 Ω'] (l : Ω →ₐ[AlgebraicNumbers3] Ω')
      (b : F →ₐ[AlgebraicNumbers3] Ω), A.pointsMap2 (l : Ω →+* Ω') (base l) (pt Ω b) = pt Ω' (l.comp b) := fun l b =>
    uniq _ _ _ (((k.model_metric_properties K _ A _).2.2.2 _ _ _ (base l)).2 _ _ (hBaseMem13 _ b))
  let G : GenericPointGroup F := ⟨fun Ω _ _ => .of (A.points2 ((algebraMap AlgebraicNumbers3 Ω).comp (algebraMap K AlgebraicNumbers3))),
    fun l => A.pointsMap2 _ (base l), fun b => pt _ b,
    fun b c e => algHom_ext_of_comp_eq hψ (((k.model_metric_properties K _ A _).2.1 _ _ (hBaseMem13 _ c)).2 _ (by have := hBaseMem13 _ b; rwa [e] at this)),
    map, fun {Ω} _ _ b c hRelation10 => by
      obtain ⟨l, rfl, rfl⟩ := ((k.exists_universal_field_compositum F F).2 Ω b c).2.2 Φ i₁ i₂ p hRelation10
      refine ⟨l.comp μ, ?_, fun n y hy => ?_⟩
      · change pt Ω _ = pt Ω _ + pt Ω _
        rw [← map, ← map, ← map, ← uniq _ _ _ h₁, ← uniq _ _ _ h₂, ← uniq _ _ _ h₃, map_add]
      · let _ := (i₂ : F →+* Φ).toAlgebra
        let _ := (l.comp i₂ : F →+* Ω).toAlgebra
        exact (d n y hy).map' (⟨(l : Φ →+* Ω), fun _ => rfl⟩ : Φ →ₐ[F] Ω).toLinearMap
          (LinearMap.ker_eq_bot.2 l.injective),
    ι, by
      change pt F _ = -pt F _
      rw [← uniq _ _ _ r₂, ← uniq _ (AlgHom.id _ _) _ r₁]⟩
  obtain ⟨w⟩ : Nonempty (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) := by
    obtain ⟨M, hM⟩ := Ideal.exists_maximal (NumberField.RingOfIntegers K)
    exact ⟨⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM (NumberField.RingOfIntegers.not_isField K)⟩⟩
  obtain ⟨s, -⟩ := (k.dual_auxiliary_reduction K (algebraMap K AlgebraicNumbers3)).1 w
  refine ⟨Φ, _, _, i₁, i₂, μ, P, Q, p, h₁, h₂, h₃, (k.translation_invariance F G s g φ x Φ i₁ i₂ φ' x' r p hLast).2.2 Φ i₁ i₂ μ p ?_⟩
  change pt Φ μ = pt Φ i₁ + pt Φ i₂
  rw [← uniq _ _ _ h₁, ← uniq _ _ _ h₂, ← uniq _ _ _ h₃]

end ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm.GenericPairing
