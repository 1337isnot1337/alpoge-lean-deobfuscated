/- Reading edition
Defines logarithmically homogeneous potentials on complex cones, analytic parametrizations
intertwining iterates, and symmetry conditions used in reductions to field automorphism
statements.
-/

import P.AdditionalResults.W.WeightedDynamicsAndInfinitesimalSymmetries
import P.AdditionalResults.G.GaloisStableOrbitDescentData

set_option autoImplicit false
noncomputable section
namespace ComplexConeDynamics.approxClosure
open Filter Topology Metric MvPolynomial BoundContext IntermediateField

variable (S : Scheme2 ℂ)
def puncturedCone : Set (S.ι → ℂ) := {x | S.On2 x ∧ x ≠ 0}
def IsLogHomogeneousGreenFunction (G : (S.ι → ℂ) → ℝ) : Prop := ContinuousOn G (puncturedCone S) ∧ ∃ C : ℝ, ∀ x ∈ puncturedCone S, S.map_mem2 x ∈ puncturedCone S ∧ G (S.map_mem2 x) = S.d * G x ∧
  |G x - Real.log ‖x‖| ≤ C ∧ ∀ c : ℂ, c ≠ 0 → G (c • x) = G x + Real.log ‖c‖
def IsLocalAnalyticChart (χ : E S.n → S.ι → ℂ) (z : E S.n) : Prop := AnalyticAt ℂ χ z ∧ Function.Bijective (fderiv ℂ (fun u => χ u ∘ Sum.inl) z) ∧
  map χ (𝓝 z) = 𝓝[puncturedCone S] χ z
def ConePotentialAndCharts : Prop := ∀ S : Scheme2 ℂ, (∃ G, IsLogHomogeneousGreenFunction S G) ∧ ∃ Δ ∉ S.I, IsPreconnected {x ∈ puncturedCone S | eval x Δ ≠ 0} ∧ ∀ x ∈ puncturedCone S, eval x Δ ≠ 0 →
  ∃ χ, χ (x ∘ Sum.inl) = x ∧ IsLocalAnalyticChart S χ (x ∘ Sum.inl)
structure LocalRealization (h : S.R) where
  π : ℕ
  w : Fin S.n → ℝ
  A : E S.n ≃ E S.n
  ψ : E S.n → S.ι → ℂ
  hPeriodPos2 : 0 < π ∧ HasSubexponentialNormalizedIterates w A
  hDifferentiable6 : Differentiable ℂ ψ ∧ IsLocalAnalyticChart S ψ 0 ∧ ∀ z, ψ z ∈ puncturedCone S ∧ S.map_mem2^[π] (ψ z) = ψ (A z)
  off : ∀ j, eval (S.map_mem2^[j] (ψ 0)) h ≠ 0
  den : ∀ q : E S.n → ℂ, AnalyticAt ℂ q 0 → (∀ᶠ z in 𝓝 0, (∃ i, ψ (A^[i] z) = ψ 0 ∧ IsLocalAnalyticChart S ψ (A^[i] z)) → q z = 0) → q =ᶠ[𝓝 0] 0
def CompatibleGaloisLiftExistence : Prop := ∀ S : Scheme2 ℂ, ∀ h ∉ S.I, Nonempty (LocalRealization S h)

variable {S} {Ω : Type} [Field Ω] [Algebra ℂ Ω] (y : ℤ → S.ι → Ω) {h : S.R} (l : LocalRealization S h) (G : (S.ι → ℂ) → ℝ)
def orbitCoordinateAlgebra : Subalgebra ℂ Ω := Algebra.adjoin ℂ {a | ∃ σ ∈ S.admissibleAutomorphismSubgroup y, ∃ b i, a = σ (y b i)}
structure AnalyticLiftRealization where
  ι : orbitCoordinateAlgebra y →ₐ[ℂ] E S.n → ℂ
  s : Ω ≃ₐ[ℂ] Ω
  r : ℕ
  β : E S.n → E r
  inj : Function.Injective ι ∧ ∀ a, Differentiable ℂ (ι a)
  hShift10 : ∀ a i, a.1 = y 0 i → ι a = (l.ψ · i)
  sh : (∀ b, s ∘ y (b + l.π) = y b) ∧ ∀ a a', a'.1 = s a.1 → ι a' = ι a ∘ l.A
  sub : (∀ j, ∃ (a : ℝ) (P : MvPolynomial _ ℂ), P.IsWeightedHomogeneous l.w a ∧ ∀ z, β z j = eval z P) ∧
    (∀ z, Function.Surjective (fderiv ℂ β z)) ∧ (∀ z z', β z = β z' ↔ β (l.A z) = β (l.A z')) ∧ ∀ c, IsConnected (β ⁻¹' {c})
  hCountRel : translateWitt (S.automorphicFunctionSpace y) (Set.range (y 0)) + r = S.n ∧ ∀ a a', a.1 / a'.1 ∈ S.automorphicFunctionSpace y → ∀ z z', β z = β z' → ι a z * ι a' z' = ι a z' * ι a' z
  cast_val_of_dvd : ∃ U ∈ 𝓝 (0 : E r), ∃ W, IsOpen W ∧ IsPreconnected (W ∩ puncturedCone S) ∧ l.ψ 0 ∈ W ∧
    (∀ z, β z ∈ U → (l.ψ z ∈ W ↔ eval (l.ψ z) h ≠ 0) ∧ (l.ψ z ∈ W → IsLocalAnalyticChart S l.ψ z)) ∧ W ∩ puncturedCone S ⊆ l.ψ '' (β ⁻¹' U) ∧
    IsCoveringMapOn (fun z : β ⁻¹' U => (⟨l.ψ z, (l.hDifferentiable6.2.2 z).1⟩ : puncturedCone S)) (Subtype.val ⁻¹' W)
def ForAllAdmissibleData4 (P : ∀ (S : Scheme2 ℂ) (Ω : Type) [Field Ω] [Algebra ℂ Ω], (ℤ → S.ι → Ω) → Prop) : Prop :=
  ∀ (S : Scheme2 ℂ) (Ω : Type) [Field Ω] [Algebra ℂ Ω] [IsAlgClosed Ω] y, S.IsAlgebraicallyClosedUnderAction Ω → S.isGenericBackwardOrbit y → P S Ω y
def CompatibleLiftRefinement : Prop := ForAllAdmissibleData4 fun S _ _ _ y => ∀ g ∉ S.I, ∃ h ∉ S.I, ∀ l : LocalRealization S (h * g), ∃ l' : LocalRealization S h, l'.ψ = l.ψ ∧ l'.A = l.A ∧ Nonempty (AnalyticLiftRealization y l')
variable {y l} (e : AnalyticLiftRealization y l)
def IsLocalEquivariantSymmetry (U : Set (E S.n)) (k : E S.n → E S.n) : Prop := DifferentiableOn ℂ k U ∧ (∀ z ∈ U, G (l.ψ (k z)) = G (l.ψ z) ∧ e.β (k z) = e.β z) ∧
  ∀ z ∈ U, ∀ᶠ p : ℂ × E S.n in 𝓝 (1, z), l.ψ p.2 = p.1 • l.ψ z → l.ψ (k p.2) = p.1 • l.ψ (k z)
def SubmoduleModel : Set (Equiv.Perm (E S.n)) := {k | IsLocalEquivariantSymmetry G e Set.univ k ∧ IsLocalEquivariantSymmetry G e Set.univ k.symm}
def analyticFlowSubgroup : Subgroup (Equiv.Perm (E S.n)) := Subgroup.closure {k | ∃ φ : ℝ → Equiv.Perm (E S.n), φ 0 = 1 ∧ φ 1 = k ∧
  (∀ t, φ t ∈ SubmoduleModel G e ∧ ∀ t', φ (t + t') = φ t * φ t') ∧ AnalyticOnNhd ℝ (fun p : ℝ × E S.n => φ p.1 p.2) Set.univ}
def ForAllAdmissibleData5 (P : ∀ {S : Scheme2 ℂ} {Ω : Type} [Field Ω] [Algebra ℂ Ω] {y : ℤ → S.ι → Ω} {h : S.R} {l : LocalRealization S h},
    ((S.ι → ℂ) → ℝ) → AnalyticLiftRealization y l → Prop) : Prop :=
  ForAllAdmissibleData4 fun S _ _ _ y => ∀ h (l : LocalRealization S h) G (e : AnalyticLiftRealization y l), IsLogHomogeneousGreenFunction S G → P G e
def LocalBoundsAndWeightedDecomposition : Prop := ForAllAdmissibleData5 fun {S _ _ _ _ _ l} G e => (∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ C : ℝ, ∀ k, IsLocalEquivariantSymmetry G e (ball 0 r) k → ‖k 0‖ < ρ →
    ∀ z ∈ ball (0 : E S.n) (r / 2), ‖k z‖ ≤ C) ∧ (∃ C : ℝ, ∀ k ∈ SubmoduleModel G e, k 0 = 0 → IsWeightedHomogeneousMap l.w 0 k ∧ (fderiv ℂ k 0 = 1 → k = 1) ∧
      ∀ z, ‖z‖ ≤ 1 → ‖k z‖ ≤ C) ∧ ∀ k ∈ SubmoduleModel G e, ∃ k₀ ∈ SubmoduleModel G e, k₀ 0 = 0 ∧ ∃ (s : Finset ℝ) (η : ℝ → _), (∀ a ∈ s, a < 0 ∧ IsWeightedHomogeneousMap l.w a (η a)) ∧
        ∀ z, k z = k₀ z + ∑ a ∈ s, η a z
def NearIdentitySymmetryExtension : Prop := ForAllAdmissibleData5 fun G e => ∀ r > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ k, IsLocalEquivariantSymmetry G e (ball 0 r) k → (∀ z ∈ ball 0 r, ‖k z - z‖ < δ) →
  ∃ k' ∈ analyticFlowSubgroup G e, Set.EqOn k k' (ball 0 r) ∧ ∀ z, ‖z‖ ≤ ε⁻¹ → ‖k' z - z‖ < ε
def FiniteApproximationPrinciple : Prop := ForAllAdmissibleData5 fun {S Ω _ _ y _ _} G e => ∃ T : Finset (Ω ≃ₐ[ℂ] Ω), ∀ σ ∈ S.admissibleAutomorphismSubgroup y, ∃ τ ∈ T, τ ∈ S.admissibleAutomorphismSubgroup y ∧ ∃ k ∈ analyticFlowSubgroup G e,
  ∀ i a a', a.1 = σ (y 0 i) → a'.1 = τ (y 0 i) → e.ι a = e.ι a' ∘ k
def StabilizerMembershipCriterion : Prop := ForAllAdmissibleData4 fun S Ω _ _ y => ∀ σ : Ω ≃ₐ[ℂ] Ω, (∀ a ∈ S.automorphicFunctionSpace y, σ a = a) → σ ∘ y 0 = y 0 → σ ∈ S.admissibleAutomorphismSubgroup y
def StabilizerCriterionFromInputs : Prop := ConePotentialAndCharts → CompatibleGaloisLiftExistence → CompatibleLiftRefinement → LocalBoundsAndWeightedDecomposition → NearIdentitySymmetryExtension → FiniteApproximationPrinciple → StabilizerMembershipCriterion
def OrbitStructureProperties : Prop := ForAllAdmissibleData4 fun S Ω _ _ y => ∃ (π : ℕ) (s : Ω ≃ₐ[ℂ] Ω) (C : Subgroup (Ω ≃ₐ[ℂ] Ω)) (F' : IntermediateField (S.automorphicFunctionSpace y) Ω),
  0 < π ∧ (∀ b, s ∘ y (b + π) = y b) ∧ C ≤ S.admissibleAutomorphismSubgroup y ∧ (∀ c, c ∈ C ↔ s * c * s⁻¹ ∈ C) ∧ embed2 (y 0) ⊆ F' ∧
  0 < (adjoin (S.automorphicFunctionSpace y) (embed2 (y 0))).relfinrank F' ∧ (∀ a ∈ F', s a ∈ F' ∧ ∀ c ∈ C, c a ∈ F' ∧ ∀ c' ∈ C, c (c' a) = c' (c a)) ∧
  (∀ σ : Ω ≃ₐ[ℂ] Ω, (∀ a ∈ S.automorphicFunctionSpace y, σ a = a) → σ ∘ y 0 = y 0 → ∀ c ∈ C, ∃ c' ∈ C, ∀ a ∈ F', σ a ∈ F' ∧ σ (c a) = c' (σ a)) ∧
  (translateWitt (S.automorphicFunctionSpace y) (embed2 (y 0)) ≠ 0 → ∃ a ∈ embed2 (y 0), {a' | ∃ c ∈ C, a' = c a}.Infinite)
def OrbitStructureDerivation : Prop := ConePotentialAndCharts → CompatibleGaloisLiftExistence → CompatibleLiftRefinement → LocalBoundsAndWeightedDecomposition → WeightedMatrixGroupDecomposition → StabilizerMembershipCriterion → OrbitStructureProperties

end ComplexConeDynamics.approxClosure
