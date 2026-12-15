/- Reading edition
Defines marked Laurent filtrations, their coordinate systems and analytic models, then
combines the specified algebraic and analytic inputs to obtain uniform marked height
bounds.
-/

import P.GeometricBounds.P.PointedReductionHeightStatements
import P.GeometricBounds.G.GenusSystemsAndPointHeightBounds

noncomputable section

open MvPolynomial Metric ArithmeticCore.V.Vojta
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.StepBounds
open Cone Genus2

section
variable {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ}

def nonpositiveCoeffPairing (p : ℕ → R) (y : R⸨X⸩) : R := ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) * p l

def IsPoint2 (C : SaturatedFiltration R g) (p : ℕ → R) : Prop :=
  p 0 = 1 ∧ (∀ j ∈ C.order_nonpos_and_gap_encard_eq, p j = 0) ∧ ∀ a b, p a * p b = nonpositiveCoeffPairing p (C.f a * C.f b)

structure PointedFiltration (R : Type) [CommRing R] (g n : ℕ) extends SaturatedFiltration R g where
  val : Fin n → ℕ → R

abbrev PointedFiltrationCoord (n : ℕ) : Type := (ℕ × ℤ) ⊕ (Fin n × ℕ)

def PointedFiltrationCoord.lossWeight : PointedFiltrationCoord n → ℤ := Sum.elim Prod.snd fun q => q.2

def coordinateBox (g n : ℕ) : Finset (PointedFiltrationCoord n) := (Genus2.coordinateBox g).disjSum (Finset.univ ×ˢ Finset.Icc 1 (4 * g + 1))

def scalingBox (g n : ℕ) : Finset (PointedFiltrationCoord n) := (Genus2.scalingBox g).disjSum (Finset.univ ×ˢ Finset.Icc (2 * g) (4 * g + 1))

namespace PointedFiltration
variable (M : PointedFiltration R g n)

def coordinate9 : PointedFiltrationCoord n → R := Sum.elim (fun p => M.c p.1 p.2) fun q => M.val q.1 q.2

def IsStandard : Prop := M.toSaturatedFiltration.IsStandard ∧ ∀ i, IsPoint2 M.toSaturatedFiltration (M.val i)

def map (ρ : R →+* R') : PointedFiltration R' g n := ⟨M.toSaturatedFiltration.map ρ, fun i => ρ ∘ M.val i⟩

def EquivariantBasisChanges (M' : PointedFiltration R g n) (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : Prop :=
  M.toSaturatedFiltration.EquivariantBasisChanges M'.toSaturatedFiltration μ Φ ∧ ∀ i j, M.val i j = nonpositiveCoeffPairing (M'.val i) (Φ (M.f j))

def IsWeightedScaling (μ : Rˣ) (M' : PointedFiltration R g n) : Prop := M'.order_nonpos_and_gap_encard_eq = M.order_nonpos_and_gap_encard_eq ∧ ∀ p, M'.coordinate9 p = (μ ^ p.lossWeight : Rˣ) * M.coordinate9 p

def errorSubspace : Prop := ∃ T : R⸨X⸩, IsMonicPole 1 T ∧ ∀ j ≥ 2 * g, T ^ j ∈ M.ring ∧ ∀ i, nonpositiveCoeffPairing (M.val i) (T ^ j) = 0

def IsAdmissible4 : Prop := IsIntegrallyClosed M.ring ∧ Function.Injective M.val

def IsForm2 (S : Finset ℕ) : Prop := M.toSaturatedFiltration.IsForm2 S ∧ M.IsStandard

def IsGlobalSection (S : Finset ℕ) (b : Fin (2 * g) → R) (M' : PointedFiltration R g n) : Prop := M.toSaturatedFiltration.IsGlobalSection S b M'.toSaturatedFiltration ∧
  M'.IsStandard ∧ ∃ Φ, M.EquivariantBasisChanges M' 1 Φ ∧ Φ (M.subst_computed_inputs b) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1

def IsCompleteSectionFamily {ι : Type} (M' : ι → PointedFiltration R g n) : Prop := (∀ a, ∃ b, M.IsGlobalSection (M' a).order_nonpos_and_gap_encard_eq b (M' a)) ∧
  ∀ (L : Type) [Field L] (ρ : R →+* L) S b (D : PointedFiltration L g n), (M.map ρ).IsGlobalSection S b D → ∃ a, D = (M' a).map ρ

def DetectsGeometricGoodReduction {ι : Type} (δ : ι → R) : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] (ρ : R →+* L),
  (∃ l, ρ (δ l) ≠ 0) ↔ (M.map ρ).IsAdmissible4

def mass2 (M : PointedFiltration ℂ g n) : ℝ := ∑ p ∈ coordinateBox g n with 0 < p.lossWeight, ‖M.coordinate9 p‖ ^ (2 * (small g / p.lossWeight.toNat))

end PointedFiltration
end

def PointEvaluationProperties2 : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : SaturatedFiltration R g), C.IsStandard →
  (∀ χ : C.ring →ₐ[R] R, ∃ p, IsPoint2 C p ∧ ∀ y, χ y = nonpositiveCoeffPairing p y.1) ∧ ∀ p, IsPoint2 C p →
    (∃ χ : C.ring →ₐ[R] R, ∀ y, χ y = nonpositiveCoeffPairing p y.1) ∧ (∀ j, nonpositiveCoeffPairing p (C.f j) = p j) ∧
    (∀ p', IsPoint2 C p' → (∀ j ∈ Set.Icc 1 (4 * g + 1), p' j = p j) → p' = p) ∧
    (∀ S : Subring R, (∀ j w, C.c j w ∈ S) → (∀ j ∈ Set.Icc 1 (4 * g + 1), p j ∈ S) → ∀ j, p j ∈ S) ∧
    (∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), IsPoint2 (C.map ρ) (ρ ∘ p) ∧ ∀ y, nonpositiveCoeffPairing (ρ ∘ p) (y.map ρ) = ρ (nonpositiveCoeffPairing p y)) ∧
    ∀ C' μ Φ, C'.IsStandard → C.EquivariantBasisChanges C' μ Φ → (∃! p', IsPoint2 C' p' ∧ ∀ j, p j = nonpositiveCoeffPairing p' (Φ (C.f j))) ∧
      ∀ p', IsPoint2 C' p' → (∀ j, p j = nonpositiveCoeffPairing p' (Φ (C.f j))) → ∀ y ∈ C.ring, nonpositiveCoeffPairing p y = nonpositiveCoeffPairing p' (Φ y)

def MarkedSectionAndScalingProperties : Prop := (∀ (R ι : Type) [CommRing R] (g n : ℕ) (M : PointedFiltration R g n) (C' : ι → SaturatedFiltration R g), 0 < g →
    IsUnit (small g : R) → M.IsStandard → M.toSaturatedFiltration.IsCompleteSectionFamily C' →
      ∃ p : ι → Fin n → ℕ → R, M.IsCompleteSectionFamily fun a => ⟨C' a, p a⟩) ∧
  ∀ (O K ι : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]
    (g n : ℕ) (M : PointedFiltration K g n) (M' : ι → PointedFiltration K g n) (μ : Kˣ), 0 < g → IsUnit (small g : O) → M.IsStandard →
    M.IsCompleteSectionFamily M' → (∃ a, ∀ p ∈ scalingBox g n, (μ : K) ^ p.lossWeight * (M' a).coordinate9 p ∈ (algebraMap O K).range) →
    (∀ a, ∃ p ∈ scalingBox g n, (μ : K) ^ p.lossWeight * (M' a).coordinate9 p ∉ algebraMap O K '' IsLocalRing.maximalIdeal O) →
      ∃ (a : ι) (D : PointedFiltration O g n), D.IsStandard ∧ (M' a).IsWeightedScaling μ (D.map (algebraMap O K)) ∧
        ¬ (D.map (IsLocalRing.residue O)).errorSubspace

variable {g n : ℕ}

def importedIsModel (M : ℂ → PointedFiltration ℂ g n) (N : ℕ) (e : ℤ) (M' : ℂ → PointedFiltration ℂ g n) : Prop := 0 < N ∧ ∃ r > (0 : ℝ),
  (∀ p, DifferentiableOn ℂ (fun s => (M' s).coordinate9 p) (ball 0 r)) ∧
  (∀ s ∈ ball (0 : ℂ) r, (M' s).order_nonpos_and_gap_encard_eq = (M' 0).order_nonpos_and_gap_encard_eq ∧ (M' s).IsStandard) ∧ ∃ Φ : ℂ → ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩,
    (∀ j l, ContinuousOn (fun s => (Φ s ((M (s ^ N)).f j)).coeff l) (ball 0 r \ {0})) ∧
    ∀ s : ℂˣ, ‖(s : ℂ)‖ < r → (M (s ^ N)).EquivariantBasisChanges (M' s) (s ^ e) (Φ s)

def AdaptedLiftModelGrowth {X : Type} [TopologicalSpace X] {m : ℕ} (U : BranchedDomain X m) (M : X → PointedFiltration ℂ g n) (ψ θ : X → ℝ) : Prop :=
  ∀ σ, U.IsMeromorphicPuncturedDisk σ → (∃ N e M', importedIsModel (M ∘ σ) N e M' ∧ ¬ (M' 0).errorSubspace ∧ HasLogGrowth σ ψ (-e / N) ∧
      (e = 0 → (M' 0).IsAdmissible4 → HasLogGrowth σ θ 0)) ∧ (HasLogGrowth σ θ 0 → ∃ N M', importedIsModel (M ∘ σ) N 0 M' ∧ (M' 0).IsAdmissible4)

def TowerFromMarkedModelGrowth : Prop := ∀ (g n : ℕ) (R : Type) [CommRing R] [IsDomain R] [CharZero R] [Countable R]
  (M : PointedFiltration R g n), 0 < g → M.IsStandard → M.IsGeometricallyNormal → Function.Injective M.val → ∃ h ≠ (0 : R), ∀ (m : ℕ) (X : Type)
    [TopologicalSpace X] (U : BranchedDomain X m) (ρ : X → R →+* ℂ) (ψ θ : X → ℝ), (∀ a, Continuous fun x => ρ x a) →
    (∀ x, ρ x h ≠ 0) → U.IsConnectedFiniteCover → (∀ a, U.IsRegularFunction fun x => ρ x a) → AdaptedLiftModelGrowth U (fun x => M.map (ρ x)) ψ θ →
      ∃ A : TowerConstants2 X, A.MonodromyTranslatesByGrowth U ψ ∧ A.TrivialMonodromyIffZeroSlope U θ

structure MarkedSystemPresentation (g n : ℕ) (S₀ : Finset ℕ) (Q : System) (co : Fin Q.N → PointedFiltrationCoord n) (cell : Fin Q.r → Finset ℕ) :
    Prop where
  box : Set.range co = coordinateBox g n ∧ (∀ p, Q.wt p = (co p).lossWeight) ∧ ∀ p, p ∈ Q.additional_joint_input_proof ↔ co p ∈ scalingBox g n
  weightEq2 : Q.W = small g ∧ Q.E = small g * (1 + ∑ i ∈ S₀, i)
  cells : cell Q.base = S₀ ∧ Function.Injective cell ∧ Set.range cell = {S | IsGapSet g S}
  point : ∀ (L : Type) [Field L] [CharZero L] (x : Fin Q.N → L),
    (∀ i, aeval x (Q.eqn i) = 0) ↔ ∃ M : PointedFiltration L g n, M.IsForm2 S₀ ∧ M.coordinate9 ∘ co = x
  forms2 : ∀ (L : Type) [Field L] [CharZero L] (M : PointedFiltration L g n), M.IsForm2 S₀ → ∀ z,
    z ∈ Q.forms2 (M.coordinate9 ∘ co) ↔ ∃ b D, M.IsGlobalSection (cell z.1) b D ∧ D.coordinate9 ∘ co = z.2
  pullback_unique : ∀ (L : Type) [Field L] [CharZero L] (M : PointedFiltration L g n) S b, M.IsForm2 S₀ → Q.IsGlobalSection (M.coordinate9 ∘ co) S b →
    ∀ v : Fin Q.N ⊕ Fin Q.A → L,
      (∀ i, ∑ l, v l * aeval (Sum.elim (M.coordinate9 ∘ co) b) (pderiv (Sum.inr l) (Q.presentedSubmodule S i)) = 0) → v = 0
  discr : ∀ (R : Type) [CommRing R] (D : PointedFiltration R g n) S, IsUnit (small g : R) → D.IsStandard → D.MatchedGenerated → D.order_nonpos_and_gap_encard_eq = cell S →
    D.DetectsGeometricGoodReduction fun l => aeval (D.coordinate9 ∘ co) (Q.δ S l)

def ExistsBoundedSystem : Prop := ∀ G G', IteratedLift 1 G G' → ∀ (g n : ℕ) (S₀ : Finset ℕ), 0 < g → IsGapSet g S₀ →
  ∃ Q co cell, MarkedSystemPresentation g n S₀ Q co cell ∧ Q.Size2 (G' (g + n))

def ForAllMarkedSystems (P : System → Prop) : Prop := ∀ g n S₀ Q co cell, 0 < g → MarkedSystemPresentation g n S₀ Q co cell → P Q

def ModelGrowthFromLocalMap : Prop := ∀ g n S₀ Q co cell, 0 < g → MarkedSystemPresentation g n S₀ Q co cell → ∀ (R : Type) [CommRing R]
  [Algebra ℚ R] [Algebra.FiniteType ℚ R] (M : PointedFiltration R g n) (len m k : ℕ) (w : Fin 5 → Fin len → R) (X : Type)
  [TopologicalSpace X] (U : BranchedDomain X k) (ρ : X → R →+* ℂ), M.IsForm2 S₀ → 0 < m → IsValuativeCertificate Q (M.coordinate9 ∘ co) w m →
  U.IsFiniteCover → (∀ a, U.IsRegularFunction fun x => ρ x a) → AdaptedLiftModelGrowth U (fun x => M.map (ρ x))
    ((m : ℝ)⁻¹ • (lossWeight ρ (w 0) - lossWeight ρ (w 1))) (lossWeight ρ (w 2) - lossWeight ρ (w 3))

def MarkedMassEffectivityAndRigidity : Prop := ∀ (g n k : ℕ) (S₀ : Finset ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X k)
  (M : X → PointedFiltration ℂ g n) (ψ : X → ℝ), 0 < g → U.IsConnectedFiniteCover → U.IsAdmissibleFunction ψ → (∀ p, U.IsRegularFunction fun x => (M x).coordinate9 p) →
  (∀ x ∈ U.Ω, (M x).IsForm2 S₀ ∧ IsIntegrallyClosed (M x).ring) →
  (∀ σ, U.IsMeromorphicPuncturedDisk σ → ∃ N e M', importedIsModel (M ∘ σ) N e M' ∧ HasLogGrowth σ ψ (-e / N)) →
    (∀ ε > (0 : ℝ), U.Vojta ((small g * (1 + ∑ i ∈ S₀, i) : ℕ) • ψ - (fun x => Real.log (M x).mass2) + ε • U.α)) ∧
    (k = 1 → U.Le ψ 0 → U.Le 0 ψ → ∃ D, ∀ x ∈ U.Ω, M x = D)

def MarkedHeightFromSystemHeights : Prop := ∀ (g n r : ℕ) (ε B : ℝ), 0 < g →
  (∀ S₀, IsGapSet g S₀ → ∃ Q co cell, MarkedSystemPresentation g n S₀ Q co cell ∧ Q.PlaceSumBound r ε B) →
    MarkedHeightAt2 g n r ε (B + r * (2 ^ (4 * g + 4) ^ 2 + 2 * small g))

def WeightedFormFromModelEstimates : Prop := ForAllMarkedSystems System.BoxEstimates → FiniteTypeValuationData → ModelGrowthFromLocalMap → TowerFromMarkedModelGrowth → MarkedMassEffectivityAndRigidity →
  ForAllMarkedSystems System.HasWeightedFormRepresentation

def UniformMarkedHeightBound : Prop := ∀ G, Good G → UniformConeHeightBound G → ∀ s g n : ℕ, 0 < g → g + n ≤ s →
  MarkedHeightAt2 g n s (1 / (s + 1)) (jump2 (jump2 G) s)

def UniformMarkedHeightAssembly : Prop := ExistsBoundedSystem → ForAllMarkedSystems System.BoxEstimates → ForAllMarkedSystems System.Approximation3 → MarkedHeightFromSystemHeights → UniformMarkedHeightBound

def UnmarkedHeightFromMarkedHeight : Prop := ∀ (g r : ℕ) (ε B : ℝ), MarkedHeightAt2 g 0 r ε B → PointHeightAt2 g r ε B

theorem assemble_uniform_marked_height_bound (Lemmas2 : ExistsBoundedSystem) (additionLawsExistIff : ForAllMarkedSystems System.BoxEstimates) (valuationData7 : FiniteTypeValuationData) (modelGrowth : ModelGrowthFromLocalMap)
    (expTower : TowerFromMarkedModelGrowth) (genus_bound_theorem : MarkedMassEffectivityAndRigidity) (weights : WeightedFormFromModelEstimates) (forms2 : SystemBoundFromWeightedForms)
    (closing : MarkedHeightFromSystemHeights) (last : UniformMarkedHeightAssembly) : UniformMarkedHeightBound :=
  last Lemmas2 additionLawsExistIff (fun g n S Q co cell hg h => forms2 Q (additionLawsExistIff g n S Q co cell hg h)
    (weights additionLawsExistIff valuationData7 modelGrowth expTower genus_bound_theorem g n S Q co cell hg h)) closing

end ArithmeticCore.MilnorWood2.StepBounds
