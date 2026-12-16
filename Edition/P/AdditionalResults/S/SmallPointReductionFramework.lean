/- Reading edition
Defines successive algebraic models for a hypothetical failure of uniform small point
bounds and combines conditional reductions to rule out such a failure.
-/

import P.AdditionalResults.H.HeightBoundsFromNullstellensatz
import P.AdditionalResults.U.UniformProjectiveSmallPointStatement
import P.AdditionalResults.O.OrbitGrowthAndWeightedValuations
set_option autoImplicit false

namespace IntegralBasis
open DerivationHeights MvPolynomial IntermediateField Filter BoundContext ArithmeticBackground ENNReal Matrix
noncomputable section
theorem absLogHeight2 {ι τ : Type} [Fintype ι] [Fintype τ] (a : τ → MvPolynomial ι Qbar) {d : ℕ} (h : ∀ j, (a j).IsHomogeneous d) :
    ∃ C : ℝ, ∀ z, algebraicTupleLogHeight (fun j => aeval z (a j)) ≤ d * algebraicTupleLogHeight z + C := by
  by_contra! q
  have σ : InfiniteDepthScaling := ⟨ℕ, hyperfilter ℕ, Nat.cast, tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop⟩
  choose z hz using fun i : σ.I => q (σ.J i)
  obtain ⟨w, e⟩ := DerivationHeights.Homogeneous3.exists_ultraproduct_tuple_lift z
  have e' := eventually_all.2 fun j => DerivationHeights.Homogeneous3.rep_aeval_eventually_eq (MvPolynomial.map (algebraMap Qbar σ.Q) (a j)) (fun _ => a j) (a j).support
    (fun _ _ => notMem_support_iff.1) (fun α => by rw [coeff_map]; exact σ.represents_const _) w
  obtain ⟨C, hC⟩ := σ.eventually_height_le_of_valuations (fun j => aeval w (MvPolynomial.map (algebraMap Qbar σ.Q) (a j))) w (fun c => by
    obtain ⟨i, a1, a2, a3, hModLt4⟩ := (e.and (e'.and (σ.zero_represents_zero.and (σ.first_supplement_of_conjugation.eventually_ge_atTop 0)))).exists
    have := hz i
    rw [← a1, ← funext a2, funext fun j => (congrArg (σ.rep · i) (congrFun c j)).trans a3, affineHeight_const] at this
    exact this.not_ge (add_nonneg (mul_nonneg d.cast_nonneg (normalized_log_height_nonneg3 _)) hModLt4)) 1 d one_ne_zero fun O o => by
      rw [map_one, one_mul, pow_one]
      refine Finset.sup_le fun j _ => ?_
      have := DerivationHeights.Homogeneous3.val_le_of_label_map O ((h j).map (algebraMap Qbar σ.Q)) w 1 (d := 1) fun α _ => by
        rw [mul_one, coeff_map]; exact (O.valuation_le_one_iff _).2 (o _)
      rwa [mul_one, mul_one] at this
  obtain ⟨i, a1, a2, a3, hModLt4⟩ := (e.and (e'.and (hC.and (σ.first_supplement_of_conjugation.eventually_ge_atTop C)))).exists
  rw [funext a2, a1, Nat.cast_one, one_mul] at a3
  exact (hz i).not_ge (a3.trans (add_le_add le_rfl hModLt4))
theorem Condition.smul {ι : Type} [Fintype ι] {g : (ι → Qbar) → ι → Qbar} {δ k : ℕ} (hg : ∀ (c : Qbar) y, g (c • y) = c ^ δ • g y) {c : Qbar}
    (c0 : c ≠ 0) {z : ι → Qbar} : Condition algebraicTupleLogHeight g δ (1 * (k + 1)) z → Condition algebraicTupleLogHeight g δ k (c • z) :=
  Condition.map normalized_log_height_nonneg3 (Z := fun v w => ∃ c : Qbar, c ≠ 0 ∧ w = c • v) (C := 0) (fun v _ ⟨c, c0, e⟩ => ⟨_, pow_ne_zero δ c0, e ▸ hg c v⟩)
    (fun v _ ⟨c, c0, e⟩ => by rw [e, affineHeight_smul3 v c0, Nat.cast_one, one_mul, add_zero]) ⟨c, c0, rfl⟩
structure FrameReduction (σ : InfiniteDepthScaling) where
  (M δ : ℕ)
  two : 2 ≤ δ
  f : σ.I → Fin (M + 1) → FinSuccPolynomial M Qbar
  fHomogeneous : ∀ i j, (f i j).IsHomogeneous δ
  F : Fin (M + 1) → FinSuccPolynomial M σ.Q
  lim : ∀ j α, ∀ᶠ i in σ.U, σ.rep ((F j).coeff α) i = (f i j).coeff α
  I : Ideal (FinSuccPolynomial M σ.Q)
  prime : I.IsPrime
  hom : Hom I
  maps : ∀ P ∈ I, bind₁ F P ∈ I
  nd : ∀ x : Fin (M + 1) → σ.Q, I ≤ defectIdeal σ.Q x → map_mem2 F x = 0 → x = 0
variable {σ : InfiniteDepthScaling}
def FrameReduction.P (D : FrameReduction σ) : Set (Fin (D.M + 1) → σ.Q) := {x | x ≠ 0 ∧ D.I ≤ defectIdeal σ.Q x ∧ (∀ j, firstRadius (x j)) ∧
  ∀ k, ∀ᶠ i in σ.U, Condition algebraicTupleLogHeight (map_mem2 (D.f i)) D.δ k fun j => σ.rep (x j) i}
structure DenseDynamicalData (σ : InfiniteDepthScaling) extends FrameReduction σ where
  κ : ℕ
  pos : 0 < κ
  dim : Algebra.trdeg σ.Q (FinSuccPolynomial M σ.Q ⧸ I) = (κ + 1 : ℕ)
  diagonal_equalizer_stable : ∀ x ∈ toFrameReduction.P, ∃ c : σ.Q, c • map_mem2 F x ∈ toFrameReduction.P
  dense : ∀ (G : FinSuccPolynomial M σ.Q) e, G.IsHomogeneous e → G ∉ I → ∃ x ∈ toFrameReduction.P, eval x G ≠ 0
def DenseDynamicalData.IsLinearlyNormal2 (D : DenseDynamicalData σ) : Prop := (∀ G ∈ D.I, G.IsHomogeneous 1 → G = 0) ∧ ∀ (L : Type) [Field L] [Algebra σ.Q L] (x : Fin (D.M + 1) → L),
  defectIdeal σ.Q x = D.I → ∀ a ∈ adjoin σ.Q (Set.range x), (∀ O : ValuationSubring L, Over σ.Q O → O.valuation a ≤ maxValuation2 O x) →
    a ∈ Submodule.span σ.Q (Set.range x)
structure TaggedIndex (σ : InfiniteDepthScaling) extends DenseDynamicalData σ where
  linearlyNormal_preserved : toDenseDynamicalData.IsLinearlyNormal2
  frame : 1 ∈ toFrameReduction.P ∧ ∀ j, Pi.single j 1 ∈ toFrameReduction.P
  s : ℕ
  y : Fin s → Fin (M + 1) → σ.Q
  mem : ∀ i, y i ∈ toFrameReduction.P ∧ y i 0 = 1
  one : σ.indicatorWeight y.uncurry = 1
  coefficientDescent_holds : sectionDefect (adjoin ℚ (Set.range y.uncurry)) I F
abbrev TaggedIndex.E (D : TaggedIndex σ) : IntermediateField ℚ σ.Q := adjoin ℚ (Set.range D.y.uncurry)
abbrev TaggedIndex.J (D : TaggedIndex σ) : Ideal (FinSuccPolynomial D.M D.E) := D.I.comap (MvPolynomial.map (algebraMap D.E σ.Q))
def AdaptedPolynomialBasis : Prop := ¬ Small2 → ∃ σ, Nonempty (DenseDynamicalData σ)
def GaloisEquivThetaRatios : Prop := ∀ σ, DenseDynamicalData σ → ∃ D : DenseDynamicalData σ, D.IsLinearlyNormal2
def ValuationCancellation : Prop := ∀ σ (D : FrameReduction σ), (∀ x ∈ D.P, ∀ c : σ.Q, c ≠ 0 → firstRadius c → c • x ∈ D.P) ∧ (∀ j, (D.F j).IsHomogeneous D.δ) ∧
  ∀ E : IntermediateField ℚ σ.Q, sectionDefect E D.I D.F → ∃ (t : ℕ) (G : Fin (D.M + 1) → Fin (D.M + 1) → FinSuccPolynomial D.M σ.Q), ∀ i,
    X i ^ (t + D.δ) - ∑ j, G i j * D.F j ∈ D.I ∧ ∀ j, (G i j).IsHomogeneous t ∧ ∀ α, (G i j).coeff α ∈ E
def AnalyticFrameCoordinates : Prop := ∀ σ (D : DenseDynamicalData σ), D.IsLinearlyNormal2 → ∃ σ', Nonempty (TaggedIndex σ')
def ResidueBox : Prop := ∀ σ (D : TaggedIndex σ), ∃ C ≠ ⊤, ∀ x ∈ D.P, σ.indicatorWeight x ≤ C
def hErrorNonneg2 : Prop := ∀ σ (D : TaggedIndex σ), ∃ (A : IncidenceData D.J) (C₀ : ℝ≥0∞), C₀ ≠ ⊤ ∧ ∀ a m, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) σ.Q,
  C.det ≠ 0 ∧ ∀ x : Fin m → Fin (D.M + 1) → σ.Q, (∀ i, x i ∈ D.P) → AlgIndependent D.J D.κ x → σ.indicatorWeight (C *ᵥ toTensor2 (A.P a) x) ≤ C₀
def special_conjugation_invariance : Prop := ValuationCancellation → ResidueBox → FiniteHeightLogJacobianCondition → LocalLogApproximationAndSeparation → HomogeneousReductionInterpolation → hErrorNonneg2
def IsKeyConsistent : Prop := ∀ σ (D : TaggedIndex σ), ∃ (A : IncidenceData D.J) (B : ∀ a, Matrix (Fin (A.r a)) (Fin (A.r a)) σ.Q) (Y : Set (Fin (D.M + 1) → σ.Q)),
  (∀ a, (B a).det ≠ 0) ∧ (∀ (G : FinSuccPolynomial D.M σ.Q) e, G.IsHomogeneous e → G ∉ D.I → ∃ x ∈ Y, eval x G ≠ 0) ∧ ∀ x ∈ Y, x ∈ D.P ∧
    ∀ a, ∀ z ∈ ({x, map_mem2 D.F x} : Set (Fin (D.M + 1) → σ.Q)), σ.indicatorWeight (B a *ᵥ fun j => aeval z (A.P a j)) = 0
def DenseVanishingFromTensorBounds : Prop := ValuationCancellation → CountableSaturation → ImportedArithmeticInput → hErrorNonneg2 → IsKeyConsistent
def LieEnvelopeDimensionCondition : Prop := ValuationCancellation → CoefficientDescent → ResidueBox → IsKeyConsistent → ∀ σ, IsEmpty (TaggedIndex σ)

theorem main_theorem7 (red : AdaptedPolynomialBasis) (norm2 : GaloisEquivThetaRatios) (boundedProjectorRealization_holds : ValuationCancellation) (sat : CountableSaturation) (coefficientDescent_holds : CoefficientDescent) (left_supplement_of_base : AnalyticFrameCoordinates) (hb : ResidueBox) (degree5 : FiniteHeightLogJacobianCondition) (loc : LocalLogApproximationAndSeparation) (matrix_height_statement : HomogeneousReductionInterpolation)
    (dyadic_theta_dependence_of_components : special_conjugation_invariance) (det : ImportedArithmeticInput) (cr : DenseVanishingFromTensorBounds) (en : LieEnvelopeDimensionCondition) : Small2 := by_contra fun h => by
  obtain ⟨σ, ⟨D⟩⟩ := red h
  obtain ⟨D, c⟩ := norm2 σ D
  obtain ⟨σ, ⟨G⟩⟩ := left_supplement_of_base σ D c
  exact (en boundedProjectorRealization_holds coefficientDescent_holds hb (cr boundedProjectorRealization_holds sat det (dyadic_theta_dependence_of_components boundedProjectorRealization_holds hb degree5 loc matrix_height_statement)) σ).false G

end
end IntegralBasis
