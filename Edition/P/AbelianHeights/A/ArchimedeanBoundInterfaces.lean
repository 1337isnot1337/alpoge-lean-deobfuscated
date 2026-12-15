/- Reading edition
Defines tangent specialization data, invertibility within a generated subring, and the
propositions for kernel gaps, form polynomials and archimedean trace coordinate bounds,
along with the reductions linking them.
-/

module
public import P.AbelianHeights.P.ProjectionLiftInterfaces

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
open MvPolynomial ArithmeticCore.V.Vojta NumberField Height Module Fintype Matrix

def IsClosureUnit {ι K : Type} [Field K] (w : ι → K) (a : K) : Prop := a ≠ 0 ∧ a⁻¹ ∈ Subring.closure (Set.range w)

structure TangentSpecialization2 {𝒞 : Cone} {g : ℕ} (𝓗 : ConePolynomialData 𝒞 g) {r k : ℕ} (σ : Fin r ⊕ Fin k ≃ Fin g) {ι K : Type} [Field K]
    (w : ι → K) (τ : Type) [DecidableEq τ] where
  point : 𝒞.θ ⊕ 𝒞.η → ι
  free : τ → 𝒞.θ
  tangent : τ → 𝒞.θ ⊕ 𝒞.η → ι
  frame : Fin g → 𝓗.E
  ν : Fin r → Fin g → ι
  u : (Fin k → 𝓗.E) → ι
  target : (Fin g → 𝓗.E) × 𝒞.Φ → ι
  relations : ∀ G ∈ 𝒞.I, aeval (w ∘ point) G = 0
  units : ∃ α f, IsClosureUnit w (aeval (w ∘ point) (𝓗.U α * 𝒞.W f * 𝓗.D frame))
  isTangent : ∀ t, ConePolynomialData.IsConeTangent 𝒞 (w ∘ point) (w ∘ tangent t)
  simple : ∀ c, ∃ P : MvPolynomial (Option τ) ℤ, let z := fun o : Option τ => w (point (.inl (o.elim c free)))
    aeval z P = 0 ∧ IsClosureUnit w (aeval z (pderiv none P)) ∧
      ∀ t, aeval z (pderiv none P) * w (tangent t (.inl c)) + aeval z (pderiv (some t) P) = 0
  kernel : ∃ a, w (point (.inl a)) = 1 ∧
    ∀ i t e, ∑ j, w (ν i j) * 𝓗.relationPairing (w ∘ point) a (w ∘ tangent t) (frame j) e = 0
  split : ∀ i i', w (ν i (σ (.inl i'))) = if i = i' then 1 else 0
  u_eq : ∀ I, aeval (w ∘ point) (𝓗.D frame) ^ k * w (u I) = aeval (w ∘ point) (𝓗.D frame) * (Matrix.of fun i j =>
    Sum.elim (fun i => w ∘ ν i) (fun i => 𝓗.coordinate8 (w ∘ point) frame (I i)) i (σ j)).det
  target_eq : ∀ q, w (target q) = aeval (w ∘ point) (𝓗.D q.1 * 𝒞.W q.2 ^ r)

def SpecializedKernelBound : Prop := ∀ (𝒞 : Cone) (g r k b s : ℕ) (𝓗 : ConePolynomialData 𝒞 g) (σ : Fin r ⊕ Fin k ≃ Fin g) (ι K τ : Type)
  [Field K] [CharZero K] [Fintype τ] [DecidableEq τ] (w : ι → K) (Λ : TangentSpecialization2 𝓗 σ w τ), 𝓗.BoxEstimates →
    𝓗.HasWeightedFrobeniusRelations b s → wittValuationBound s (r * (𝒞.k₁ + 1)) (r * b) w (Λ.point ∘ .inl) Λ.u Λ.target

variable (G : ℕ → ℕ)

def FormPolynomialExists : Prop := ∀ (s g k : ℕ) (E τ F : Type) [Fintype E] [Fintype τ] [DecidableEq τ] [Nonempty τ]
  [Field F] [CharZero F] (H : E → Fin g → F) (B : τ → Matrix (Fin g) (Fin g) F) (col : Fin k → τ × E),
  card E + g ≤ s → (∀ t, (B t).IsSymm) → LinearIndependent F B → Submodule.span F (Set.range H) = ⊤ →
  let N := fun e (q : τ × E) => H e ⬝ᵥ B q.1 *ᵥ H q.2
  isMaximalNonzeroMinor N col → 0 < k ∧ ∃ Ψ : MvPolynomial (Fin (4 * g ^ 4) × Fin g) F, Ψ ≠ 0 ∧
    Ψ.IsHomogeneous ((2 * card τ - 2) * k) ∧ ∀ I I' m, ∃ Q : MvPolynomial (τ → E × E) ℤ, Q.IsHomogeneous k ∧
      Bounded2 (G s) Q ∧ minorDet N col I * minorDet N col I' * (aeval (fun q => ∑ e, C (H e q.2) * X (q.1, e)) Ψ :
        MvPolynomial (Fin (4 * g ^ 4) × E) F).coeff m = aeval (determinantValue B H) Q

def ConeMetricHeightBound : Prop := ∀ (s g N k : ℕ) (𝒞 : Cone) (𝓗 : ConePolynomialData 𝒞 g) (τ L L' : Type) [Fintype τ] [DecidableEq τ]
  [Nonempty τ] [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L'] (y : 𝒞.θ → L)
  (x : 𝒞.θ ⊕ 𝒞.η → L') a₀ E₀ (T : τ → 𝒞.θ) (v : τ → 𝒞.θ ⊕ 𝒞.η → L') (col : Fin k → τ × 𝓗.E), 𝓗.Sized2 s → 𝓗.BoxEstimates →
  𝓗.Good N s y x a₀ E₀ → (∀ t, ConePolynomialData.IsConeTangent 𝒞 x (v t) ∧ v t (.inl a₀) = 0 ∧
    ∀ t', v t (.inl (T t')) = if t = t' then 1 else 0) →
  let A := fun e (q : τ × 𝓗.E) => 𝓗.relationPairing x a₀ (v q.1) e q.2
  isMaximalNonzeroMinor A col → k ≤ g ∧ 2 * logHeight (minorDet A col) + (k * (card τ - 1) - 1 / (N + 1 : ℝ)) * logHeight (x ∘ .inl) ≤
    k * logHeight (auxiliaryValue2 (x ∘ .inl) fun t => v t ∘ .inl) + G s * finrank ℚ L'

def SectionsReduction : Prop := pDerivationChainRule → SpecializedKernelBound
def FormPolynomialLift : Prop := symmetricPencilNondegenerate → ∀ G G', Lift G G' → FormPolynomialExists G'
def FormToPointReduction : Prop := ∀ G G', Lift G G' → FormPolynomialExists G → minorHeightBound G'
def ConeMetricHeightReduction : Prop := ∀ G G', Lift G G' → metricVolumeHeightBound G → minorHeightBound G → ConeMetricHeightBound G'
def ConeHeightReduction : Prop := SpecializedKernelBound → ∀ G G', Lift G G' → QuantitativeInputs G → GradedFamilyHeightBound G → ConeCoordinateHeightBound G'
def ForwardStepReduction3 : Prop := ∀ G G', Lift G G' → QuantitativeInputs G → ConeMetricHeightBound G → ConeCoordinateHeightBound G → relativeHeightBound G → genericSequenceOrExceptional G →
  ForwardStep G'

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
