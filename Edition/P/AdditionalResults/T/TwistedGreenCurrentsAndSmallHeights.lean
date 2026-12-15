/- Reading edition
States Galois-twisted equidistribution and proportionality of Green currents for
polynomial dynamical systems along generic points of small canonical height, and assembles
these from height, model and genericity facts.
-/

import P.AdditionalResults.E.EquidistributionConstructionAssemblies
import P.AdditionalResults.I.InvariantSubfieldSaturationInduction
import P.AdditionalResults.A.AdmissibleWeightsAndEquilibriumMeasures

set_option autoImplicit false
noncomputable section
namespace Bound2.A
open MvPolynomial MeasureTheory Filter BoundContext
open ComplexConeDynamics.approxClosure (IsLogHomogeneousGreenFunction puncturedCone)
def IsConjugateSchemeUnderReindexing (τ : ComplexRingAut) (S S' : Scheme2 ℂ) (e : S.ι ≃ S'.ι) : Prop := S'.d = S.d ∧ S'.n = S.n ∧ S'.I = (conjIdeal τ S.I).map (rename e : S.R →ₐ[ℂ] S'.R) ∧
  ∀ i, S'.F (e i) = rename e (slotDegree τ S.F i)
def HasGenericSmallHeightPoints (A : HeightStructureWithFiniteness) {ι I : Type} (p : Ideal (Place2 ι)) (S : I → Scheme2 ℂ) (s : ∀ i, (S i).ι → Place2 ι) : Prop :=
  ∀ ε > (0 : ℝ), ∃ᶠ x in gen p, ∀ i, ∀ᶠ l in atTop, A.h ((S i).map_mem2^[l] (ev (s i) x)) ≤ ε * (S i).d ^ l
def SmallApproximationsImplyGenericSmallPoints : Prop := ∀ (A : HeightStructureWithFiniteness) (W : W.DynamicalFieldData) (O : W.V) (K : W.F) (m : Bound2.W.DynamicalModel W.s W.d K), Bound2.W.HasDenseRange O → Bound2.W.HasSmallHeightApproximations (fun _ _ x => A.h x) O m →
  (K = ⊤ → Bound2.W.IsAdmissible18 (fun _ _ x => A.h x) O) ∧ ∀ D, Bound2.W.IsProjectiveValuationCenter O m.y D → ∀ n (K' : Fin n → W.F) (m' : ∀ i, Bound2.W.DynamicalModel W.s W.d (K' i)) (P : ∀ i, (m' i).S.ι → m.S.R),
    (∀ i, (∃ e, ∀ j, (P i j).IsHomogeneous e) ∧ (∃ j, P i j ∉ D) ∧ ∃ c : W.Ω, (m' i).y = c • fun j => aeval m.y (P i j)) → HasGenericSmallHeightPoints A D (fun i => (m' i).S) P
def HeightTowerData : Prop := ∀ A : HeightStructureWithFiniteness, W.ZeroResidueDimensionImpliesZeroTrdeg fun _ _ x => A.h x
def AveragedPushforwardsOfGenericSmallPoints : Prop := ∀ (A : HeightStructureWithFiniteness) (S : Scheme2 ℂ) o r (p : Ideal S.R), S.I ≤ p → Z.IsProjectivePrimeOfDimension r p o → (∀ a, ∀ b > 0, ⨅ j, S.push^[a + b * j] p = S.I) →
  HasGenericSmallHeightPoints A p (fun _ : Unit => S) (fun _ => X) → ∀ᵐ τ ∂A.P, ∀ S' e G, IsConjugateSchemeUnderReindexing τ S S' e → IsLogHomogeneousGreenFunction S' G → Z.averagedPushforwardsConverge S' G (e o) r ((conjIdeal τ p).map (rename e : S.R →ₐ[ℂ] S'.R))
def TwistedCurrentsProportional : Prop := ForAllDimensionData fun ι _ p r => ∀ (A : HeightStructureWithFiniteness) (I : Type) [Fintype I] (S : I → Scheme2 ℂ) (s : ∀ i, (S i).ι → Place2 ι) (σ : Place2 ι) (i₀ : I), σ ∉ p → (∃ D, ∀ i, ∃ a > 0, (S i).d ^ a = D) →
  (∀ i, ∀ x ∈ zeroLocus6 p, eval x σ ≠ 0 → ev (s i) x ∈ puncturedCone (S i)) → HasDominatingPower p (s i₀) → HasGenericSmallHeightPoints A p S s → ∀ᵐ τ ∂A.P, ∀ (S' : I → Scheme2 ℂ) (e : ∀ i, (S i).ι ≃ (S' i).ι)
    (G : ∀ i, ((S' i).ι → ℂ) → ℝ), (∀ i, IsConjugateSchemeUnderReindexing τ (S i) (S' i) (e i) ∧ IsLogHomogeneousGreenFunction (S' i) (G i)) → let Y := {x ∈ zeroLocus6 (conjIdeal τ p) | eval x (map (τ : ℂ →+* ℂ) σ) ≠ 0}
      let u := fun i x => G i (ev (slotDegree τ (s i)) x ∘ (e i).symm)
      ∀ φ : Fin r → I, ∃ c : NNReal, Z.mixedMeasure Y (u ∘ φ) = c • Z.mixedMeasure Y fun _ : Fin r => u i₀
def IsSplitModelOfIterateImage {N d : ℕ} (f : Coordinates4.ProjectiveEndomorphism ℂ N d) (Y : Set (Fin (N + 1) → ℂ)) (W : W.DynamicalFieldData) (O : W.V) (a b : ℕ) (x : Fin (N + 1) → W.Ω) : Prop :=
  0 < b ∧ W.d = d ^ b ∧ Bound2.W.algebraicClosureOfSet (embed2 x) = ⊤ ∧ (∃ c : W.Ω, W.s ∘ x = c • (fun w i => aeval w (f.F i))^[b] x) ∧ Bound2.W.HasDenseRange O ∧
    ∃ D, Bound2.W.IsProjectiveValuationCenter O x D ∧ ∀ e (P : Place2 (Fin (N + 1))), P.IsHomogeneous e → (P ∈ D ↔ ∀ y ∈ f.map_mem2^[a] '' Y, eval y P = 0)
def ExistsSplitModelOfIterateImage : Prop := ∀ N d (f : Coordinates4.ProjectiveEndomorphism ℂ N d) Y, 2 ≤ d → Coordinates4.IsConeVariety Y → ∃ W O a b x, IsSplitModelOfIterateImage f Y W O a b x
def IsProjectivelyCompatibleOrbitPoint {d : ℕ} (W : W.DynamicalFieldData) (C : HomogeneousConeEndomorphism d) (y : C.κ → W.Ω) : Prop := y ≠ 0 ∧ C.J ≤ defectIdeal ℂ y ∧ ∃ a b, 0 < a ∧ d ^ a = W.d ^ b ∧ ∃ c : W.Ω, ⇑(W.s ^ b) ∘ y = c • (fun w i => aeval w (C.F i))^[a] y
def EventualHeightComparison : Prop := ∀ (A : HeightStructureWithFiniteness) (W : W.DynamicalFieldData) (O : W.V) d d' (C : HomogeneousConeEndomorphism d) (C' : HomogeneousConeEndomorphism d') y y', 2 ≤ d → 2 ≤ d' → Bound2.W.HasDenseRange O → IsProjectivelyCompatibleOrbitPoint W C y → IsProjectivelyCompatibleOrbitPoint W C' y' → embed2 y' ⊆ Bound2.W.algebraicClosureOfSet (embed2 y) →
  ∀ j j' D, y j ≠ 0 → y' j' ≠ 0 → IsValuationCenter O (Sum.elim (y · / y j) (y' · / y' j')) D → ∃ c : ℝ, ∀ δ > 0, ∀ᶠ z in gen D, logHeight2 A C' (z ∘ .inr) ≤ c * logHeight2 A C (z ∘ .inl) + δ
def ConeAndEscapeRateProperties : Prop := ∀ S : Scheme2 ℂ, (∀ x ∈ zeroLocus6 S.I, ∀ c : ℂ, c • x ∈ zeroLocus6 S.I) ∧ Set.MapsTo (ev S.F) (zeroLocus6 S.I) (zeroLocus6 S.I) ∧ (∀ x ∈ zeroLocus6 S.I, ev S.F x = 0 → x = 0) ∧
  ∀ G, IsLogHomogeneousGreenFunction S G → ∀ x ∈ puncturedCone S, G x = inducedMap S.F S.d x
def GenericSmallPointsOfHeightComparison : Prop := GenericFilterBasicFacts → GenericFilterMapOfRationalEvaluation → HeightBasicProperties → CanonicalHeightAndIterateProperties → ConeAndEscapeRateProperties → EventualHeightComparison → SmallApproximationsImplyGenericSmallPoints
def DenseSmallHeightImpliesModelSmall : Prop := ∀ (A : HeightStructureWithFiniteness) N d (f : Coordinates4.ProjectiveEndomorphism ℂ N d) Y W O a b x, 2 ≤ d → Coordinates4.IsConeVariety Y → hasDenseSmallPoints A f Y → IsSplitModelOfIterateImage f Y W O a b x → Bound2.W.IsAdmissible18 (fun _ _ x => A.h x) O
def ModelSmallFromHeightFacts : Prop := GenericFilterBasicFacts → GenericFilterMapOfRationalEvaluation → HeightBasicProperties → CanonicalHeightAndIterateProperties → ConeAndEscapeRateProperties → EventualHeightComparison → DenseSmallHeightImpliesModelSmall
def TwistedSumMeasureIdentity : Prop := ForAllNontrivialScaleChains fun A _ _ _ _ d p r C s => ∀ δ σ μ, σ ∉ p → (∀ i, ∀ x ∈ zeroLocus6 p, eval x σ ≠ 0 → ev (s i) x ≠ 0) → HasDominatingPower p (toTensor2 C s 0) → HasAsymptoticDegree (toFamily2 p (toTensor2 C s 0)) r δ →
  IsEquidistributionLimit A p (scaleChain A p C s) μ → ∀ᵐ τ ∂A.P, let Y := {x ∈ zeroLocus6 (conjIdeal τ p) | eval x (map (τ : ℂ →+* ℂ) σ) ≠ 0}; let u := fun i z => inducedMap (slotDegree τ (C i).F) d (ev (slotDegree τ (s i)) z)
    Z.CoordIndex r Y ∧ (∀ i, Z.IsAdmissibleWeight4 Y (u i)) ∧ (Z.mixedMeasure Y fun (_ : Fin r) z => ∑ i, u i z) = δ • μ τ
def IteratedChartIdealsDefinedOverFinset : Prop := ∀ (ι : Type) [Fintype ι] (F : ι → Place2 ι) (p : Ideal (Place2 ι)) o, ∃ c, ∀ n, isDefinedOverFinset c ((Ideal.comap (bind₁ F))^[n] p ⊔ .span {X o - 1})
def CesaroEquidistributionAlongSubseq : Prop := ∀ (A : HeightStructureWithFiniteness) d (C : HomogeneousConeEndomorphism d) o r N (p : Ideal (Place2 C.κ)), 2 ≤ d → Z.IsProjectivePrimeOfDimension r p o → Z.IsProjectivePrimeOfDimension N C.J o → (∀ a, ∀ b > 0, ⨅ j, (Ideal.comap (bind₁ C.F))^[a + b * j] p = C.J) →
  (∀ ε > 0, ∃ᶠ x in gen p, logHeight2 A C x < ε) → ∀ᵐ τ ∂A.P, let G := inducedMap (slotDegree τ C.F) d
    let μ := fun r p => (Z.mixedMeasure (Z.affineChart3 (conjIdeal τ p) o) (fun _ : Fin r => G) Set.univ)⁻¹ • Z.mixedMeasure (Z.affineChart3 (conjIdeal τ p) o) fun _ : Fin r => G
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ K.TendstoVaguelyOn Set.univ atTop
      (fun M => (φ M : ENNReal)⁻¹ • ∑ n ∈ Finset.range (φ M), (μ r p).map fun x => Z.normalizeAt o ((ev (slotDegree τ C.F))^[n] x)) (μ N C.J)
def CesaroEquidistributionFromFacts : Prop := GenericFilterBasicFacts → GenericFilterMapOfRationalEvaluation → HeightBasicProperties → CanonicalHeightAndIterateProperties → boundedCommonFieldExtension → DominanceIffAlgebraic → GradedSpanGrowth → OrbitMembershipHasDensityZero → InvariantMeasureProperties → EquidistributionHeightAndPushforward → FiniteApproximationPrinciple → TwistedSumMeasureIdentity → IteratedChartIdealsDefinedOverFinset → K.StandardMongeAmpereDensityAndMoments → K.MeasureStatement → K.PlurisubharmonicExamples → CesaroEquidistributionAlongSubseq
def PeriodicIdealCurrentFromFacts : Prop := GenericFilterBasicFacts → HeightBasicProperties → CanonicalHeightAndIterateProperties → IdealConjugationInvariance → ConeAndEscapeRateProperties → K.MeasureStatement → Z.GreenFunctionAdmissible → CesaroEquidistributionAlongSubseq → AveragedPushforwardsOfGenericSmallPoints
def IterateSystemSameGreenFunction : Prop := ∀ d (C : HomogeneousConeEndomorphism d), 2 ≤ d → ∀ a > 0, ∃ F : C.κ → Place2 C.κ, (∀ k, (F k).IsHomogeneous (d ^ a)) ∧ (∀ τ, ev (slotDegree τ F) = (ev (slotDegree τ C.F))^[a]) ∧
  ∀ x ∈ zeroLocus6 C.J, x ≠ 0 → (∀ τ : ComplexRingAut, inducedMap (slotDegree τ F) (d ^ a) (τ ∘ x) = inducedMap (slotDegree τ C.F) d (τ ∘ x)) ∧
    ∀ A : HeightStructureWithFiniteness, Tendsto (fun l => A.h ((ev F)^[l] x) / (d ^ a : ℕ) ^ l) atTop (nhds (logHeight2 A C x))
def TwistedProportionalityFromFacts : Prop := IterateSystemSameGreenFunction → IdealConjugationInvariance → GenericFilterBasicFacts → HeightBasicProperties → CanonicalHeightAndIterateProperties → jacobianBoundUnderEmbedding → GradedSpanGrowth → ScaleChainInvariantUnderReindexing → InvariantMeasureProperties → ConeAndEscapeRateProperties → TwistedSumMeasureIdentity → K.StandardMongeAmpereDensityAndMoments → K.MeasureStatement → K.PlurisubharmonicExamples → K.MixedMeasureProportionality → Z.LocalMeasureComparison → TwistedCurrentsProportional
end Bound2.A
