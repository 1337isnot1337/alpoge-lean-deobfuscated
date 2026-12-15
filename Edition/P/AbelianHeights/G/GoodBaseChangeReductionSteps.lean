/- Reading edition
States the Čech exactness transfer, nonzero divisor descent, kernel description and
homogeneous ideal steps, and combines them to prove the good base change criterion.
-/

module
public import P.AbelianHeights.T.TorusChartsAndBaseChange

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.LogChartPatching

open MvPolynomial ArithmeticCore.VarietyChartAndMorphismExistence TensorProduct SlotRelation

def cechExactnessBaseChanges : Prop :=
  ∀ (B T ι : Type) [CommRing B] [CommRing T] [Algebra B T] [LinearOrder ι]
    (𝔞 : Ideal (MvPolynomial ι B)) (q m : ℕ),
    AlgebraicTools.CechCocycleIsCoboundary (AlgebraicTools.mulVarTensor 𝔞 (Unit →₀ T)) (AlgebraicTools.gradedImageTensor 𝔞 (Unit →₀ T)) q m →
      cechExactAt (𝔞.map (MvPolynomial.map (algebraMap B T))) q m

def nonzeroDivisorDescends : Prop :=
  ∀ (B K ι T L : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T]
    [CommRing L] [Algebra B L] (y : ι → K) (j : T →ₐ[B] L), Function.Injective j →
    (∀ c, Module.Flat B (chart2 B y c)) → oneIsNonzeroDivisor B L y → oneIsNonzeroDivisor B T y

def injectiveOfNonzeroDivisor : Prop :=
  ∀ (B K ι T : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T] (y : ι → K),
    (∀ a, y a ≠ 0) → oneIsNonzeroDivisor B T y → chartBaseChangeInjective B T y

def ChartBaseChangeExtension : Prop :=
  ∀ (B K ι T A : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T]
    [CommRing A] (y : ι → K) (hy : ∀ a, y a ≠ 0) (o : ι) (x : T →+* A) (e : chart2 B y o →+* A),
    chartBaseChangeInjective B T y → (∀ b, e (algebraMap B _ b) = x (algebraMap B T b)) →
      ∃ e' : chartRing2 T (baseChangeRatioUnit B T hy o) o →+* A, ∀ w, e' (algebraMap T _ w) = x w

def chartKernelDescription : Prop :=
  ∀ (B K ι T : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T] (y : ι → K)
    (c : ι), (∀ a, y a ≠ 0) → HasHomogeneousRelations B y →
    RingHom.ker (aeval (R := T) fun a =>
      (1 : T) ⊗ₜ[B] (⟨_, coord_div_coord_mem_chart y a c⟩ : chart2 B y c)) =
        baseChangeRelationIdeal B T y ⊔ Ideal.span {X c - 1}

def HomogeneousDehomogenizationSaturation : Prop :=
  ∀ (T ι : Type) [CommRing T] (𝔟 : Ideal (MvPolynomial ι T)) (c : ι) (d : ℕ)
    (G : MvPolynomial ι T), (∀ H ∈ 𝔟, ∀ m, homogeneousComponent m H ∈ 𝔟) → G.IsHomogeneous d →
    G ∈ 𝔟 ⊔ Ideal.span {X c - 1} → ∃ N : ℕ, X c ^ N * G ∈ 𝔟

def homogeneousIdealBaseChange : Prop :=
  ∀ (B T ι : Type) [CommRing B] [CommRing T] (φ : B →+* T) (𝔞 : Ideal (MvPolynomial ι B)),
    (∀ H ∈ 𝔞, ∀ m, homogeneousComponent m H ∈ 𝔞) →
      ∀ H ∈ 𝔞.map (MvPolynomial.map φ), ∀ m, homogeneousComponent m H ∈ 𝔞.map (MvPolynomial.map φ)

def coordinatesOfHomogeneous : Prop :=
  ∀ (B K ι T : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T] (y : ι → K)
    (hy : ∀ a, y a ≠ 0) (o : ι), HasHomogeneousRelations B y → chartBaseChangeInjective B T y →
      IsSaturatedVanishingIdeal (baseChangeRelationIdeal B T y) (baseChangeRatioUnit B T hy o)

def coordinatesFromKernelSteps : Prop :=
  chartKernelDescription → HomogeneousDehomogenizationSaturation → homogeneousIdealBaseChange → coordinatesOfHomogeneous

def gradedPieceInjectivity : Prop :=
  ∀ (B K ι T : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T] (y : ι → K)
    (hy : ∀ a, y a ≠ 0) (o : ι) (m : ℕ), HasHomogeneousRelations B y →
    (∀ G : MvPolynomial ι T, G.IsHomogeneous m →
      aeval (fun a => (baseChangeRatioUnit B T hy o a : T ⊗[B] ratioAlgebra B y)) G = 0 →
        G ∈ baseChangeRelationIdeal B T y) →
      Function.Injective ((gradedPieceToTorus B y o m).baseChange T)

def gradedPieceRangeDescription : Prop :=
  ∀ (B K ι T : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T] (y : ι → K)
    (hy : ∀ a, y a ≠ 0) (o : ι) (m : ℕ) (z : T ⊗[B] ratioAlgebra B y),
    (z ∈ LinearMap.range ((gradedPieceToTorus B y o m).baseChange T) ↔ ∃ G : MvPolynomial ι T,
      G.IsHomogeneous m ∧ aeval (fun a => (baseChangeRatioUnit B T hy o a : T ⊗[B] ratioAlgebra B y)) G = z) ∧
    (z ∈ LinearMap.range ((gradedPieceToTorus B y o m).baseChange T) → ∀ c,
      (((baseChangeRatioUnit B T hy o c)⁻¹ : (T ⊗[B] ratioAlgebra B y)ˣ) : T ⊗[B] ratioAlgebra B y) ^ m * z ∈
        chartRing2 T (baseChangeRatioUnit B T hy o) c)

def goodBaseChangeCriterion : Prop :=
  ∀ (B K ι T L : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T]
    [CommRing L] [Algebra B L] [Fintype ι] [LinearOrder ι] (y : ι → K) (hy : ∀ a, y a ≠ 0) (o : ι)
    (n : ℕ) (j : T →ₐ[B] L) (e : chart2 B y o →+* L), Function.Injective j →
    (∀ b, e (algebraMap B _ b) = algebraMap B L b) → HasHomogeneousRelations B y →
    (∀ c, Module.Flat B (chart2 B y c)) → oneIsNonzeroDivisor B L y →
    (∀ q m, n ≤ m → cechExactAt (baseChangeRelationIdeal B T y) q m) → IsRegularCoordinateSystem B T hy o n

theorem goodBaseChange_of_steps (h₁ : nonzeroDivisorDescends) (h₂ : injectiveOfNonzeroDivisor) (h₃ : ChartBaseChangeExtension)
    (h₄ : coordinatesOfHomogeneous) (h₅ : gradedPieceInjectivity) (h₆ : gradedPieceRangeDescription) (h₇ : sectionsFromHomogeneous)
    (h₈ : homogeneousKernelInIdeal) : goodBaseChangeCriterion := by
  intro B K ι T L _ _ _ _ _ _ _ _ _ y hy o n j e hj he hg hf hr hRel
  have : Nonempty ι := ⟨o⟩
  have hc := h₂ B K ι T y hy (h₁ B K ι T L y j hj hf hr)
  have hx := h₄ B K ι T y hy o hg hc
  refine ⟨fun a b hab => ?_, hc, hx, hRel, fun m hm =>
    ⟨h₅ B K ι T y hy o m hg (h₈ _ _ _ _ _ m hx (hRel 0 m hm)), fun z =>
      ⟨fun hz => (h₆ B K ι T y hy o m z).1.2 (h₇ _ _ _ _ _ m hx (hRel 1 m hm) z hz),
        (h₆ B K ι T y hy o m z).2⟩⟩⟩
  obtain ⟨e', hEPrime⟩ := h₃ B K ι T L y hy o j e hc fun b => by simp [he]
  refine hj ((hEPrime a).symm.trans (Eq.trans ?_ (hEPrime b)))
  exact congrArg e' (Subtype.ext hab)

end ArithmeticCore.AbelianHeights2.LogChartPatching
