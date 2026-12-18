/- Reading edition
Defines reduction data and combines height bounds, logarithmic Jacobian estimates, tensor
bounds and dense vanishing criteria to deduce the smallness and Lang statements.
-/

import P.AdditionalResults.P.ProjectiveDynamicsUniformityReduction
import P.AdditionalResults.C.CanonicalHeightUniformityConjectures
set_option autoImplicit false

namespace DerivationHeights.S
open MvPolynomial IntermediateField Filter BoundContext ArithmeticBackground ENNReal Matrix
noncomputable section
structure StructuralData (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] where
  (s M κ δ : ℕ)
  b : Fin s → Ω
  top : adjoin k (Set.range b) = ⊤
  two : 2 ≤ δ
  pos : 0 < κ
  I : Ideal (FinSuccPolynomial M Ω)
  hom : Hom I
  interp : ∀ (L : Type) [Field L] [Algebra Ω L], (I.map (MvPolynomial.map (algebraMap Ω L))).IsPrime
  dim : Algebra.trdeg Ω (FinSuccPolynomial M Ω ⧸ I) = (κ + 1 : ℕ)
  F : Fin (M + 1) → FinSuccPolynomial M Ω
  mapFilt : ∀ j, (F j).IsHomogeneous δ
  maps : ∀ P ∈ I, bind₁ F P ∈ I
  right_base_of_compatible_forms : ∀ (L : Type) [Field L] [Algebra Ω L] (O : ValuationSubring L) (x : Fin (M + 1) → L), (∀ c : k, algebraMap Ω L (algebraMap k Ω c) ∈ O) →
    (∀ i, algebraMap Ω L (b i) ∈ O) → I ≤ defectIdeal Ω x → maxValuation2 O (map_mem2 F x) = maxValuation2 O x ^ δ
def HomogeneousReductionInterpolation : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (Φ : StructuralData ℚ Ω), ∃ (A : IncidenceData Φ.I) (l c : ℕ) (b : Fin l → Ω) (w : Fin 2 → ℕ),
  ∀ a m ν, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) Ω, C.det ≠ 0 ∧ ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra Ω L]
    [CharZero L] n D (y : Fin (n + 1) → L) (x : Fin m → Fin (Φ.M + 1) → L), DualTranscendenceBasis ℚ D y → AlgIndependent Φ.I Φ.κ x →
    (∀ i, y i ∈ adjoin Ω (Set.range x.uncurry)) → ∃ η ∈ adjoin Ω (Set.range x.uncurry), η ≠ 0 ∧ ∀ J,
      weightedSimplex D (η * (C.map (algebraMap Ω L) *ᵥ toTensor2 (A.P a) x) J) (Φ.δ ^ ν) fun O =>
        max 1 (maxValuation2 O (algebraMap Ω L ∘ b)) ^ (c * Φ.δ ^ ν) * ∏ i, maxValuation2 O ((map_mem2 Φ.F)^[ν] (x i)) ^ w a

structure FrameReduction (d : ℕ) (σ : InfiniteDepthScaling) extends DerivationHeights.FrameReduction σ where
  K : σ.I → HeightElimination
  deg : ∀ i, Module.finrank ℚ (K i).F ≤ d
  ω : σ.I → ℝ
  nn : ∀ i, 0 ≤ ω i
variable {σ : InfiniteDepthScaling} {d : ℕ}
def firstRadius (K : σ.I → HeightElimination) (a : σ.Q) : Prop := ∀ᶠ i in σ.U, σ.rep a i ∈ (K i).F
def FrameReduction.boundedHeightPoints (D : FrameReduction d σ) (c : ℕ) : Set (Fin (D.M + 1) → σ.Q) := {x | x ≠ 0 ∧ D.I ≤ defectIdeal σ.Q x ∧ (∀ j, firstRadius D.K (x j)) ∧
  ∀ᶠ i in σ.U, ∃ C : ℝ, ∀ n, algebraicTupleLogHeight ((map_mem2 (D.f i))^[n] fun j => σ.rep (x j) i) ≤ c * D.ω i * D.δ ^ n + C}
def FrameReduction.P (D : FrameReduction d σ) : Set (Fin (D.M + 1) → σ.Q) := ⋃ c, D.boundedHeightPoints c
structure DenseDynamicalData (d : ℕ) (σ : InfiniteDepthScaling) extends toS : FrameReduction d σ where
  κ : ℕ
  pos : 0 < κ
  dim : Algebra.trdeg σ.Q (FinSuccPolynomial M σ.Q ⧸ I) = (κ + 1 : ℕ)
  diagonal_equalizer_stable : ∀ x ∈ toS.P, ∃ c : σ.Q, c • map_mem2 F x ∈ toS.P
  dense : ∀ (G : FinSuccPolynomial M σ.Q) e, G.IsHomogeneous e → G ∉ I → ∃ x ∈ toS.boundedHeightPoints 1, eval x G ≠ 0
def DenseDynamicalData.IsLinearlyNormal2 (D : DenseDynamicalData d σ) : Prop := (∀ G ∈ D.I, G.IsHomogeneous 1 → G = 0) ∧ ∀ (L : Type) [Field L] [Algebra σ.Q L] (x : Fin (D.M + 1) → L),
  defectIdeal σ.Q x = D.I → ∀ a ∈ adjoin σ.Q (Set.range x), (∀ O : ValuationSubring L, Over σ.Q O → O.valuation a ≤ maxValuation2 O x) →
    a ∈ Submodule.span σ.Q (Set.range x)
structure TaggedIndex (d : ℕ) (σ : InfiniteDepthScaling) extends DenseDynamicalData d σ where
  linearlyNormal_preserved : toDenseDynamicalData.IsLinearlyNormal2
  frame : 1 ∈ toS.P ∧ ∀ j, Pi.single j 1 ∈ toS.P
  s : ℕ
  y : Fin s → Fin (M + 1) → σ.Q
  mem : ∀ i, y i ∈ toS.P ∧ y i 0 = 1
  small : σ.ultralimitFiltration ω = 0
  one : σ.indicatorWeight y.uncurry = 1
  coefficientDescent_holds : sectionDefect (adjoin ℚ (Set.range y.uncurry)) I F
abbrev TaggedIndex.E (D : TaggedIndex d σ) : IntermediateField ℚ σ.Q := adjoin ℚ (Set.range D.y.uncurry)
abbrev TaggedIndex.J (D : TaggedIndex d σ) : Ideal (FinSuccPolynomial D.M D.E) := D.I.comap (MvPolynomial.map (algebraMap D.E σ.Q))
def DenseDynamicalData.WeightTendsToZero (D : DenseDynamicalData d σ) : Prop := Tendsto D.ω σ.U (nhds 0)
def AdaptedPolynomialBasis : Prop := ¬ Small2 → ∃ σ, ∃ D : DenseDynamicalData 1 σ, D.WeightTendsToZero
def GaloisEquivThetaRatios : Prop := ∀ σ (D : DenseDynamicalData 1 σ), D.WeightTendsToZero → ∃ D : DenseDynamicalData 1 σ, D.WeightTendsToZero ∧ D.IsLinearlyNormal2
def AnalyticFrameCoordinates : Prop := ∀ σ (D : DenseDynamicalData 1 σ), D.WeightTendsToZero → D.IsLinearlyNormal2 → ∃ σ', Nonempty (TaggedIndex 1 σ')
def ReductionFromLangFailure : Prop := ¬ Lang2 → ∃ d σ, Nonempty (TaggedIndex d σ)
def DegreeBalanceFromSmall : Prop := Small2 → DegreeBalance
def ResidueBox : Prop := ∀ d σ (D : TaggedIndex d σ), ∃ C ≠ ⊤, ∀ x ∈ D.toS.P, σ.indicatorWeight x ≤ C
def FiniteHeightLogJacobianCondition (d : ℕ) : Prop := ∃ c : ℕ, ∀ (σ : InfiniteDepthScaling) (K : σ.I → HeightElimination) (T : Set σ.Q) (H : ℝ≥0∞), (∀ i, Module.finrank ℚ (K i).F ≤ d) → H ≠ ⊤ →
  (∀ a ∈ T, firstRadius K a ∧ σ.indicatorWeight ![1, a] ≤ H) → ∀ (L : Type) [Field L] [IsAlgClosed L] [CharZero L] (e : L →+* σ.Q) n
  (D : Fin n → Derivation ℚ L L) y (U : Finset (Fin n → L)), DualTranscendenceBasis ℚ D y → (∀ i, e (y i) ∈ adjoin ℚ T) →
  (∀ u ∈ U, logJacobianDet2 D u ≠ 0 ∧ ∀ i, e (u i) ∈ adjoin ℚ T) → σ.HasUltraPlaceBound (fun u : U => e (logJacobianDet2 D u.1)) (fun u i => e (u.1 i)) (c * H)
def hErrorNonneg2 (d : ℕ) : Prop := ∀ σ (D : TaggedIndex d σ), ∃ (A : IncidenceData D.J) (C₀ : ℝ≥0∞), C₀ ≠ ⊤ ∧ ∀ a m, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) σ.Q,
  C.det ≠ 0 ∧ ∀ x : Fin m → Fin (D.M + 1) → σ.Q, (∀ i, x i ∈ D.toS.P) → AlgIndependent D.J D.κ x → σ.indicatorWeight (C *ᵥ toTensor2 (A.P a) x) ≤ C₀
def IsKeyConsistent (d : ℕ) : Prop := ∀ σ (D : TaggedIndex d σ), ∃ (A : IncidenceData D.J) (B : ∀ a, Matrix (Fin (A.r a)) (Fin (A.r a)) σ.Q) (Y : Set (Fin (D.M + 1) → σ.Q)),
  (∀ a, (B a).det ≠ 0) ∧ (∀ (G : FinSuccPolynomial D.M σ.Q) e, G.IsHomogeneous e → G ∉ D.I → ∃ x ∈ Y, eval x G ≠ 0) ∧ ∀ x ∈ Y, x ∈ D.toS.P ∧
    ∀ a, ∀ z ∈ ({x, map_mem2 D.F x} : Set (Fin (D.M + 1) → σ.Q)), σ.indicatorWeight (B a *ᵥ fun j => aeval z (A.P a j)) = 0
def special_conjugation_invariance : Prop := ResidueBox → (FiniteHeightLogJacobianCondition 1 → DerivationHeights.HomogeneousReductionInterpolation → hErrorNonneg2 1) ∧ ∀ d, FiniteHeightLogJacobianCondition d → HomogeneousReductionInterpolation → hErrorNonneg2 d
def DenseVanishingFromTensorBounds : Prop := ∀ d, hErrorNonneg2 d → IsKeyConsistent d
def LieEnvelopeDimensionCondition : Prop := ResidueBox → ∀ d, IsKeyConsistent d → ∀ σ, IsEmpty (TaggedIndex d σ)

theorem main_of_inputs7 (red : AdaptedPolynomialBasis) (norm2 : GaloisEquivThetaRatios) (left_supplement_of_base : AnalyticFrameCoordinates) (hb : ResidueBox) (degree5 : FiniteHeightLogJacobianCondition 1) (matrix_height_statement : DerivationHeights.HomogeneousReductionInterpolation) (dyadic_theta_dependence_of_components : special_conjugation_invariance) (cr : DenseVanishingFromTensorBounds) (en : LieEnvelopeDimensionCondition) : Small2 :=
  by_contra fun h => by
    obtain ⟨σ, D, t⟩ := red h
    obtain ⟨D, t, c⟩ := norm2 σ D t
    obtain ⟨σ, ⟨G⟩⟩ := left_supplement_of_base σ D t c
    exact (en hb 1 (cr 1 ((dyadic_theta_dependence_of_components hb).1 degree5 matrix_height_statement)) σ).false G
theorem lang_of_height_and_tensor_criteria (red : ReductionFromLangFailure) (hb : ResidueBox) (degree5 : ∀ d, FiniteHeightLogJacobianCondition d) (matrix_height_statement : HomogeneousReductionInterpolation) (dyadic_theta_dependence_of_components : special_conjugation_invariance) (cr : DenseVanishingFromTensorBounds) (en : LieEnvelopeDimensionCondition) : Lang2 := by_contra fun h => by
  obtain ⟨d, σ, ⟨G⟩⟩ := red h
  exact (en hb d (cr d ((dyadic_theta_dependence_of_components hb).2 d (degree5 d) matrix_height_statement)) σ).false G

end
end DerivationHeights.S
