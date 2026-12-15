/- Reading edition
Builds frame combinations of determinant box coordinates as Witt relation presentations,
states transfer and carry properties, and combines existence, grading, compatibility, jet
and independence parts into admissible relations.
-/

module
public import P.AbelianHeights.A.AdmissibleRelationInterfaces
public import P.AbelianHeights.A.AtlasPolynomialFamilyStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
open SlotRelation Matrix

variable {k E Θ : Type} [Field k] {𝒮 : ProductCompatibility k}

abbrev FunctionDualIndex (𝒮 : ProductCompatibility k) : Type := (Fin 𝒮.rank → 𝒮.Func) × (Option (Fin 𝒮.rank) → 𝒮.CoordDual)

section Model
variable {T : Type} [CommRing T] [Algebra k T] (M : ImportedModel 𝒮 T)

def augmentedFormDet (l : FunctionDualIndex 𝒮) (ω : M.dualNumberDatum.forms2) : T := (Matrix.of fun i j : Option (Fin 𝒮.rank) =>
  M.dualFormData.form (l.2 i) (j.elim ω fun b => M.dualNumberDatum.derivVector (M.dualFormData.func (l.1 b)))).det

def frameCombination (p : ℕ) (l : FunctionDualIndex 𝒮) (η : Fin 𝒮.dim → M.Red2) (ϖ : Fin 𝒮.dim → M.dualNumberDatum.forms2) : T :=
  ∑ a, M.dualNumberDatum.base (η a) ^ p * augmentedFormDet M l (ϖ a)

def isWittRelationPresentation (p : ℕ) (η : E → Fin 𝒮.dim → M.Red2) (P₀ : FunctionDualIndex 𝒮 → 𝒮.Frame → E → T)
    (P : FunctionDualIndex 𝒮 → 𝒮.Frame → E → 𝒮.Coord → T) : Prop :=
  ∃ (δ : M.Red2 → T) (basePoint9 : 𝒮.Frame → Fin 𝒮.dim → M.dualNumberDatum.forms2)
    (ϖ : 𝒮.Frame → 𝒮.Coord → Fin 𝒮.dim → M.dualNumberDatum.forms2), IsPDerivation p M.dualNumberDatum.base 1 δ ∧
    (∀ f, M.dualNumberDatum.hasWittPair p (M.polynomialJacobianCoords f) δ (basePoint9 f) (ϖ f)) ∧
    ∀ l f e, P₀ l f e = frameCombination M p l (η e) (basePoint9 f) ∧ ∀ i, P l f e i = frameCombination M p l (η e) (ϖ f i)
end Model

def wittMorphismTransfer : Prop := ∀ (p : ℕ) [Fact p.Prime] (k E T T' : Type) [Field k] [CharP k p] [CommRing T]
  [Algebra k T] [CommRing T'] [Nontrivial T'] [Algebra k T'] (𝒮 : ProductCompatibility k) (M : ImportedModel 𝒮 T) (M' : ImportedModel 𝒮 T')
  (φ : M.dualNumberDatum.Morphism2 M'.dualNumberDatum) (η : E → _) (η' : E → Fin 𝒮.dim → M'.Red2) (u v s : T') P₀ P δ' basePoint10,
  isWittRelationPresentation M p η P₀ P → M.dualFormData.FormsCompatible M'.dualFormData φ u v →
  (∀ e, φ.matrix *ᵥ (fun i => φ.onBase2 (M.dualNumberDatum.base (η e i))) = fun i => s * M'.dualNumberDatum.base (η' e i)) →
  IsPDerivation p (φ.onBase2.comp M.dualNumberDatum.base) 1 δ' → φ.FrobeniusFrameCondition p 1 δ' basePoint10 → ∀ l f e,
    φ.onBase2 (P₀ l f e) + ∑ i, φ.onBase2 (P l f e i) * δ' (algebraMap _ _ (𝒮.frame f i)) =
      u ^ 𝒮.rank * v ^ (𝒮.rank + 1) * s ^ p * φ.onBase2 (M.coord (𝒮.red (𝒮.jacobian f))) ^ p * frameCombination M' p l (η' e) basePoint10

def cechWittCarry : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
  [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : DifferentialReductionData g n n' ι B S R K) (ℓ : Fin g → ι → S),
  (∀ b c c', 𝒟.red (ℓ b c) - 𝒟.red (ℓ b c') ∈ 𝒟.overlap c c') → ∃ χ : Fin g → 𝒟.forms2,
    ∀ (D : Derivation ℤ B B) (v : Matrix (Fin g) (Fin g) B) (d : ι → Derivation ℤ S S),
      (∀ c b, d c (algebraMap B S b) = algebraMap B S (D b)) → (∀ c, ∀ z ∈ 𝒟.baseAlg c, d c z ∈ 𝒟.baseAlg c) →
      (∀ c z, d c z = d 𝒟.origin z - ∑ a, ∑ b, v a b • (ℓ b c * 𝒟.baseDeriv a z)) →
        𝒟.FrobeniusFrameCondition p 0 (fun b => 𝒟.base (D b) ^ p) fun a => ∑ b, 𝒟.base (v a b) ^ p • χ b

variable [Fintype Θ] {𝒜 : LiftingAtlas 𝒮} {Λ : FrameRelations 𝒮.Base E Θ 𝒮.dim}

def isAtlasPolynomialFamily (η : AtlasDerivationData 𝒜 Λ) (p : ℕ) (P₀ : FunctionDualIndex 𝒮 → 𝒮.Frame → E → 𝒮.Red)
    (P : FunctionDualIndex 𝒮 → 𝒮.Frame → E → 𝒮.Coord → 𝒮.Red) : Prop :=
  isWittRelationPresentation 𝒜.gen p η.gen.η (fun l f e => 𝒜.gen.coord (P₀ l f e)) (fun l f e i => 𝒜.gen.coord (P l f e i)) ∧
    ∀ a, isWittRelationPresentation (𝒜.loc a) p (η.loc a).η (fun l f e => (𝒜.loc a).coord (P₀ l f e))
      fun l f e i => (𝒜.loc a).coord (P l f e i)

def forAllAtlasData (Q : ∀ (_ : ℕ) {k E Θ : Type} [Field k] [Fintype E] [DecidableEq E] [Fintype Θ] {𝒮 : ProductCompatibility k}
    {𝒜 : LiftingAtlas 𝒮} {Λ : FrameRelations 𝒮.Base E Θ 𝒮.dim}, AtlasDerivationData 𝒜 Λ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k E Θ : Type) [Field k] [CharP k p] [Infinite k] [Fintype E] [DecidableEq E] [Fintype Θ]
    (𝒮 : ProductCompatibility k) (𝒜 : LiftingAtlas 𝒮) (Λ : FrameRelations 𝒮.Base E Θ 𝒮.dim) (η : AtlasDerivationData 𝒜 Λ), p ≠ 2 → Q p η

def existsAtlasRelations : Prop := forAllAtlasData fun p _ _ _ _ _ _ _ _ _ _ η => ∃ P₀ P, isAtlasPolynomialFamily η p P₀ P
def atlasRelationsGraded : Prop := forAllAtlasData fun p _ _ _ _ _ _ _ 𝒮 _ _ η => ∀ P₀ P, isAtlasPolynomialFamily η p P₀ P → ∀ b : ℕ,
  𝒮.rank * 𝒮.offset6 + (𝒮.rank + 1) * 𝒮.orderBound4 = b → GradedFrobeniusRelations p b P₀ P
def atlasRelationsCompatible : Prop := forAllAtlasData fun p _ _ _ _ _ _ _ _ 𝒜 Λ η => ∀ P₀ P, isAtlasPolynomialFamily η p P₀ P →
  cramerCompatible Λ p P₀ P ∧ frameChangeInvariant 𝒜 p P₀ P
def atlasRelationsConstantJet : Prop := forAllAtlasData fun p _ _ _ _ _ _ _ _ 𝒜 Λ η => ∀ P₀ P, isAtlasPolynomialFamily η p P₀ P → FrobeniusKernelCompatibility 𝒜 Λ p P
def atlasLinearIndependence : Prop := forAllAtlasData fun p _ _ _ _ _ _ _ _ 𝒜 Λ η => ∀ P₀ P, isAtlasPolynomialFamily η p P₀ P → RegularFibreLinearIndependence 𝒜 Λ P₀ P

def transferImpliesExistence : Prop := wittMorphismTransfer → existsAtlasRelations
def transferImpliesGrading : Prop := wittMorphismTransfer → atlasRelationsGraded
def carryImpliesConstantJet : Prop := cechWittCarry → atlasRelationsConstantJet

theorem existsAdmissibleRelations_of_parts (h₁ : existsAtlasRelations) (h₂ : atlasRelationsGraded) (h₃ : atlasRelationsCompatible) (h₄ : atlasRelationsConstantJet)
    (h₅ : atlasLinearIndependence) : existsAdmissibleRelations := fun p _ k E Θ _ _ _ _ _ _ 𝒮 𝒜 Λ b hp η hb =>
  have ⟨P₀, P, h⟩ := h₁ p k E Θ 𝒮 𝒜 Λ η hp
  ⟨_, P₀, P, h₂ p k E Θ 𝒮 𝒜 Λ η hp P₀ P h b hb, (h₃ p k E Θ 𝒮 𝒜 Λ η hp P₀ P h).1, (h₃ p k E Θ 𝒮 𝒜 Λ η hp P₀ P h).2,
    h₄ p k E Θ 𝒮 𝒜 Λ η hp P₀ P h, h₅ p k E Θ 𝒮 𝒜 Λ η hp P₀ P h⟩

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
