/- Reading edition
States existence of patch morphisms, form compatibility, unit determinant, scaling
eigenvector spanning, gradings, and scaling morphism weights, and proves grading existence
from spanning and lifting results.
-/

module
public import P.AbelianHeights.S.SmoothChartsToLogChartPatches

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.LogChartPatching

open MvPolynomial ArithmeticCore.VarietyChartAndMorphismExistence TensorProduct SlotRelation

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : ScaledDerivationSetup R K g}
  {B T B' T' : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
  [CommRing B'] [Algebra R B'] [Algebra B' K] [CommRing T'] [Algebra B' T']

def IsCompatibleTransition (π : PolynomialFrameModel F B) (π' : PolynomialFrameModel F B') {𝒟 : PatchDatum F B T}
    {TargetDatum : PatchDatum F B' T'} (φ : 𝒟.LiftedMorphism TargetDatum) : Prop :=
  (∀ v : ratioAlgebra B F.coord, (φ.onRing v : K) = v) ∧
    (∀ t (v : ratioAlgebra B F.coord), φ.onFun (t ⊗ₜ v) = φ.onBase2 t ⊗ₜ φ.onRing v) ∧ ∀ b i,
      algebraMap B' T' (π'.lossWeight b * φ.onBase (π.polynomial2.minor π.base)) * φ.matrix b i =
        algebraMap B' T' (φ.onBase (π.weightedReplacementMinor π'.base b i))

def patchMorphismExists : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : ScaledDerivationSetup R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : PolynomialFrameModel F B)
    (B' T' : Type) [CommRing B'] [Algebra R B'] [Algebra B' K] [CommRing T'] [Algebra B' T']
    (π' : PolynomialFrameModel F B') (𝒟 : PatchDatum F B T) (TargetDatum : PatchDatum F B' T')
    (β : B →ₐ[R] B') (j : T →+* T'), (∀ b, algebraMap B' K (β b) = algebraMap B K b) →
    (∀ b, j (algebraMap B T b) = algebraMap B' T' (β b)) → π.IsNormalized 𝒟 → π'.IsNormalized TargetDatum →
      ∃ φ : 𝒟.LiftedMorphism TargetDatum, φ.onBase = β ∧ φ.onBase2 = j ∧ IsCompatibleTransition π π' φ

def patchMorphismReduction : Prop := minorIdentities → tensorLiftProperty → torusChartProperties → patchMorphismExists

def formsCompatibleUnderMorphism : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : ScaledDerivationSetup R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : PolynomialFrameModel F B)
    (B' T' : Type) [CommRing B'] [Algebra R B'] [Algebra B' K] [CommRing T'] [Algebra B' T']
    (π' : PolynomialFrameModel F B') (𝒟 : PatchDatum F B T) (TargetDatum : PatchDatum F B' T')
    (μ : PatchFormData 𝒟) (μ' : PatchFormData TargetDatum) (φ : 𝒟.LiftedMorphism TargetDatum), isGoodPatch F B T →
    π.IsNormalized 𝒟 → π'.IsNormalized TargetDatum → π.formsCompatible μ → π'.formsCompatible μ' →
    (∀ r, φ.onBase (algebraMap R B r) = algebraMap R B' r) → IsCompatibleTransition π π' φ →
      μ.FormsCompatible μ' φ.toMorphism2 1 1

def formsCompatibleReduction : Prop := minorIdentities → formsCompatibleUnderMorphism

def morphismMatrixDetOne : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : ScaledDerivationSetup R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : PolynomialFrameModel F B)
    (B' T' : Type) [CommRing B'] [Algebra R B'] [Algebra B' K] [CommRing T'] [Algebra B' T']
    (π' : PolynomialFrameModel F B') (𝒟 : PatchDatum F B T) (TargetDatum : PatchDatum F B' T')
    (φ : 𝒟.LiftedMorphism TargetDatum), 0 < g → (∀ r, φ.onBase (algebraMap R B r) = algebraMap R B' r) →
    IsCompatibleTransition π π' φ → φ.matrix.det = 1

def detOneReduction : Prop := minorIdentities → morphismMatrixDetOne

def MinorAndFieldScaling : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : ScaledDerivationSetup R K g)
    (B : Type) [CommRing B] [Algebra R B] [Algebra B K] [IsScalarTower R B K] (π : PolynomialFrameModel F B),
    (∀ E, F.scale (algebraMap R K (F.minor E)) =
      2 ^ (F.rank2 + g * F.dimension3) * algebraMap R K (F.minor E)) ∧
    ∀ E j f, F.scale (π.polynomial2.field E j f) =
      2 ^ (F.rank2 + (g - 1) * F.dimension3) * π.polynomial2.field E j (F.scale f)

def scaleEigenvectorsSpan : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [CharZero K] [Algebra R K] (g : ℕ)
    (F : ScaledDerivationSetup R K g) (B : Type) [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] (h : R) [IsLocalization.Away h B] (e : ℕ),
    F.scale (algebraMap R K h) = 2 ^ e * algebraMap R K h →
    AddSubgroup.closure
      (⋃ d : ℤ, {b : B | F.scale (algebraMap B K b) = 2 ^ d * algebraMap B K b}) = ⊤ ∧
    AddSubgroup.closure (⋃ d : ℤ, {v : ratioAlgebra B F.coord | F.scale v = 2 ^ d * (v : K)}) = ⊤ ∧
    ∀ c (v : ratioAlgebra B F.coord), (v : K) ∈ chart2 B F.coord c → v ∈ AddSubgroup.closure
      ((⋃ d : ℤ, {v : ratioAlgebra B F.coord | F.scale v = 2 ^ d * (v : K)}) ∩
        {v | (v : K) ∈ chart2 B F.coord c})

def gradingExists : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [CharZero K] [Algebra R K] (g : ℕ)
    (F : ScaledDerivationSetup R K g) (B T : Type) [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] [CommRing T] [Algebra B T] (π : PolynomialFrameModel F B) (𝒟 : PatchDatum F B T)
    (h : R) [IsLocalization.Away h B] (e : ℕ),
    F.scale (algebraMap R K h) = 2 ^ e * algebraMap R K h → π.IsNormalized 𝒟 →
      ∃ Γ : 𝒟.Grading3, gradingMatchesScale Γ

theorem gradingExists_of_spanning (h₁ : scaleEigenvectorsSpan) (h₂ : HasEigenweightRescaling) (h₃ : torusChartProperties) :
    gradingExists := by
  intro R K _ _ _ _ g F B T _ _ _ _ _ _ π 𝒟 h _ e he hs
  obtain ⟨g₁, g₂, g₃⟩ := h₁ R K g F B h e he
  have hc := (h₃ B K _ F.coord F.genericCoord_ne_zero F.origin).1
  refine ⟨⟨fun d => {b | F.scale (algebraMap B K b) = 2 ^ d * algebraMap B K b},
    fun d => {v | F.scale v = 2 ^ d * (v : K)}, fun _ _ hb => hb, g₁, g₂, fun c v hvScale => ?_,
    h₂ _ K (ratioAlgebra B F.coord).val.toRingHom F.scale Subtype.val_injective g₂⟩,
    fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  rw [hs.2.2.1] at hvScale ⊢
  exact AddSubgroup.closure_mono (Set.inter_subset_inter_right _ fun w hw => (hc c w).2 hw)
    (g₃ c v ((hc c v).1 hvScale))

def isScalingMorphism {𝒟 : PatchDatum F B T} (t : Tˣ) (φ : 𝒟.Morphism2 𝒟) : Prop :=
  (∀ (d : ℤ) (r : T) (v : ratioAlgebra B F.coord), F.scale v = 2 ^ d * (v : K) →
    φ.onFun (r ⊗ₜ v) = (((t ^ d : Tˣ) : T) * φ.onBase2 r) ⊗ₜ v) ∧
    φ.matrix = Matrix.diagonal fun i => ((t ^ (-derivationWeight F i) : Tˣ) : T)

def scalingMorphismExists : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [CharZero K] [Algebra R K] (g : ℕ)
    (F : ScaledDerivationSetup R K g) (B T : Type) [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] [CommRing T] [Algebra B T] (π : PolynomialFrameModel F B) (𝒟 : PatchDatum F B T)
    (h : R) [IsLocalization.Away h B] (Γ : 𝒟.Grading3) (t : Tˣ) (σ : T →+* T),
    π.IsNormalized 𝒟 → gradingMatchesScale Γ →
    (∀ (d : ℕ) (r : R), F.scale (algebraMap R K r) = 2 ^ d * algebraMap R K r →
      σ (algebraMap B T (algebraMap R B r)) = (t : T) ^ d * algebraMap B T (algebraMap R B r)) →
      ∃ φ : 𝒟.Morphism2 𝒟, φ.onBase2 = σ ∧ isScalingMorphism t φ

def scalingMorphismReduction : Prop := MinorAndFieldScaling → tensorLiftProperty → scalingMorphismExists

def scalingMorphismWeights : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : ScaledDerivationSetup R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [IsScalarTower R B K] [CommRing T]
    [Algebra B T] (π : PolynomialFrameModel F B) (𝒟 : PatchDatum F B T) (μ : PatchFormData 𝒟) (t : Tˣ)
    (φ : 𝒟.Morphism2 𝒟), 0 < g → isGoodPatch F B T → π.IsNormalized 𝒟 → π.formsCompatible μ →
    (∀ (d : ℕ) (r : R), F.scale (algebraMap R K r) = 2 ^ d * algebraMap R K r →
      φ.onBase2 (algebraMap B T (algebraMap R B r)) =
        (t : T) ^ d * algebraMap B T (algebraMap R B r)) → isScalingMorphism t φ →
      μ.FormsCompatible μ φ 1 ((t ^ (F.orderBound4 + F.rank2 + (g - 1 : ℤ) * F.dimension3) :
        Tˣ) : T) ∧ φ.matrix.det = ((t ^ (-F.rank2 : ℤ) : Tˣ) : T)

def scalingWeightsReduction : Prop := MinorAndFieldScaling → scalingMorphismWeights

end ArithmeticCore.AbelianHeights2.LogChartPatching
