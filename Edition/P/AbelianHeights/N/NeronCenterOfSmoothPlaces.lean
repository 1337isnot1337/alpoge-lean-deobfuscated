/- Reading edition
Defines statements on centers of smooth valuation subalgebras on smooth models, including
smooth approximation and an extension property for morphisms from Spec O. Proves smooth
valuation subalgebras are local.
-/

module
public import P.AbelianHeights.H.HeightProofStatementsAndReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Neron2.neronLocalRingContained
open CategoryTheory AlgebraicGeometry NumberField

def CenterFromSpecMorphism : Prop := ∀ (L R : Type) [Field L] [CommRing R] [Algebra R L] (A : AbelianVariety2 L)
  (𝒩 : ImportedSmoothModel A R) (O : Type) [CommRing O] [IsLocalRing O] (ι : O →+* A.functionField2)
  (h : Spec (.of O) ⟶ 𝒩.left), Spec.map (CommRingCat.ofHom ι) ≫ h =
    A.toOver.left.fromSpecStalk (genericPoint _) ≫ 𝒩.generic2 → ∃ z, 𝒩.localSectionsAt z ⊆ Set.range ι

def ValuationPointExtends : Prop := ∀ (L : Type) [Field L] (A : AbelianVariety2 L) (O : ValuationSubring A.functionField2),
  (∀ c : L, algebraMap L A.functionField2 c ∈ O) → ∃ h : Spec (.of O) ⟶ A.toOver.left,
    Spec.map (CommRingCat.ofHom O.subtype) ≫ h = A.toOver.left.fromSpecStalk (genericPoint _)

def SmoothApproximation : Prop := ∀ (L R K : Type) [Field L] [NumberField L] [CommRing R] [Algebra (𝓞 L) R]
  [Algebra R L] [IsScalarTower (𝓞 L) R L] (S : Submonoid (𝓞 L)) [IsLocalization S R] [Field K] [Algebra L K]
  (O : Subalgebra (𝓞 L) K), IsSmoothPlace2 L O → (∀ r : R, algebraMap L K (algebraMap R L r) ∈ O) →
  (∃ c : L, algebraMap L K c ∉ O) → ∀ F : Finset K,
  ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (ι : B →+* K), Algebra.Smooth R B ∧ Function.Injective ι ∧
    (∀ r : R, ι (algebraMap R B r) = algebraMap L K (algebraMap R L r)) ∧ (∀ b, ι b ∈ O) ∧
    ∀ x ∈ F, ∃ c : L, c ≠ 0 ∧ ∃ b, algebraMap L K c * x = ι b

def SpecValuationExtension : Prop := ∀ (L R : Type) [Field L] [NumberField L] [CommRing R] [Algebra (𝓞 L) R] [Algebra R L]
  [IsScalarTower (𝓞 L) R L] (S : Submonoid (𝓞 L)) [IsLocalization S R] (A : AbelianVariety2 L)
  (𝒩 : ImportedSmoothModel A R), 𝒩.IsNeron2 → ∀ O : Subalgebra (𝓞 L) A.functionField2, IsSmoothPlace2 L O →
    (∀ r : R, algebraMap L _ (algebraMap R L r) ∈ O) → (∃ c : L, algebraMap L A.functionField2 c ∉ O) →
    ∃ h : Spec (.of O) ⟶ 𝒩.left,
      Spec.map (CommRingCat.ofHom O.val.toRingHom) ≫ h = A.toOver.left.fromSpecStalk (genericPoint _) ≫ 𝒩.generic2

def ApproximationImpliesExtension : Prop := SmoothApproximation → SpecValuationExtension

theorem smooth_place_isLocalRing {L K : Type} [Field L] [Field K] [Algebra L K] {O : Subalgebra (𝓞 L) K}
    (hO : IsSmoothPlace2 L O) : IsLocalRing O :=
  inferInstanceAs (IsLocalRing ({ O.toSubring with mem_or_inv_mem' := hO.1 } : ValuationSubring K))

theorem of_sufficient_conditions3 (hc : CenterFromSpecMorphism) (hk : ValuationPointExtends) (hWitness : SpecValuationExtension) : Neron2.neronLocalRingContained := by
  intro L R _ _ _ _ _ _ S _ A 𝒩 hN O hO hR
  by_cases hL : ∀ c : L, algebraMap L A.functionField2 c ∈ O
  · let O' : ValuationSubring A.functionField2 := { O.toSubring with mem_or_inv_mem' := hO.1 }
    obtain ⟨h, hh⟩ := hk L A O' hL
    obtain ⟨z, hz⟩ := hc L R A 𝒩 O' O'.subtype (h ≫ 𝒩.generic2) (by rw [← Category.assoc, hh])
    exact ⟨z, hz.trans (by rintro _ ⟨y, rfl⟩; exact y.2)⟩
  · push_neg at hL
    obtain ⟨h, hh⟩ := hWitness L R S A 𝒩 hN O hO hR hL
    haveI := smooth_place_isLocalRing hO
    obtain ⟨z, hz⟩ := hc L R A 𝒩 O O.val.toRingHom h hh
    exact ⟨z, hz.trans (by rintro _ ⟨y, rfl⟩; exact y.2)⟩

end ArithmeticCore.AbelianHeights2.Neron2.neronLocalRingContained
