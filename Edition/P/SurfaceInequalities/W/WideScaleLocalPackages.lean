/- Reading edition
Defines scaled valuation-ring spans, local membership packages, consistency and growth
predicates, weight constraints, and finitely bounded divisors used for wide-scale local
drop estimates.
-/

import P.SurfaceInequalities.L.LocalDropAssemblyStatements
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts
import P.SurfaceInequalities.W.WeightedLocalDropAndGlobalEstimates

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.IsAdmissible9

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ}

def scaledSpan {W : Type} [AddCommGroup W] [Module F W] (V : ValuationSubring F) (a : F) (S : Set W) : Submodule V W :=
  .span V ((a • ·) '' S)

structure Loc (V : ValuationSubring F) (N : ℕ) (κ : Fin ρ → Ω) (E G G' : Set (SubFamily F ρ)) (Λ : Set (F × F))
    (p l : SubFamily F ρ) (u ξ z m : F) : Prop where
  mem7 : ξ ∈ V
  sqMem : z ^ N * ξ ^ 2 ∈ V
  mm : m ^ N / ξ ∈ V
  one : l.2 = 1
  sec : ∀ g ∈ G, g - g.2 • l ∈ scaledSpan V (u * ξ) (insert (z • p) E)
  log : ∀ g ∈ G, contractPair κ g ∈ scaledSpan V (u * ξ) Λ
  hLogP5 : contractPair κ p ∈ scaledSpan V m Λ
  sub : ∀ v ∈ G', v ∈ scaledSpan V u {p} ⊔ scaledSpan V (u * ξ) E
  gen : u • p ∈ Submodule.span V G' ⊔ scaledSpan V (u * ξ) E

section Good

variable (t : Ω) (E : Ext Ω F ρ r) (n N : ℕ) (b : Valuation Ω ℝ≥0) (d d' : Finset (GeneratorDatum Ω F ρ))

def pencilGeneratorSet : Set (F × F) := {ω | ∃ i ∈ d, ω = logDerivativePair E.a E.X.D i.φ}

def LocalSpanValuationCondition (V : ValuationSubring F) : Prop := ∃ (u ξ z m : F) (p : Fin ρ → Ω) (l : SubFamily F ρ), u ≠ 0 ∧ ξ ≠ 0 ∧
  V.valuation u = supScalarValuation d V ∧ supSecondValuation d V ^ 3 * baseValuationPower t E V = V.valuation (ξ * u) ^ 3 * E.l.sup V.valuation ∧ p ∈ coefficientLattice b d ∧
  (∃ c : Ω, ∃ p₀ ∈ hNegS d, p = c • p₀) ∧ Loc V N E.κ (up F '' coefficientLattice b d) (auxiliaryImage d) (auxiliaryImage d')
    (pencilGeneratorSet E d) (up F p) l u ξ z m

def ContainsScaledCoordinateLifts : Prop := ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → ∀ i ∈ d, ∀ e : Fin ρ → Ω,
  i.s • up F e ∈ unitSubmodule (auxiliaryImage d') V

variable (L) in
structure AdmissibleLocalExtensionData : Prop where
  adm : PreservesConstantsAndValuation E n d
  fill : ContainsScaledCoordinateLifts d d ∧ ContainsScaledCoordinateLifts d d'
  span5 : ∀ V, IsUnitBounded b V → LocalSpanValuationCondition t E N b d d' V
  hPreserved3 : ∃ c : L, ∀ v ∈ coefficientLattice b d, b (E.κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1

variable (L) in
def Good (y : ℝ) : Prop :=
  AdmissibleLocalExtensionData L t E n N b d d' ∧ ∃ z μ 𝒱, determinantDropBound E b d z y ∧ Count2 t E n b d μ 𝒱 (N ^ 2 * z)

def IsLocallySpanned (i : GeneratorDatum Ω F ρ) : Prop := ∀ V : ValuationSubring F, IsUnitBounded b V → i.g ∈ unitSubmodule (auxiliaryImage d) V

end Good

section Model

variable {S : NodalConfiguration L} (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (M : GaussianRayAgreement Ω F S) (P : Finset S.ComponentPlace)

def localDropBound (ω : Ω) (ξ : Fin r → F →ₗ[Ω] Ω) : ℝ := (2 * genus2 Ω F - 2) * drop (spanGauge b (constrainedQuadraticSections X b M P ω))
  (spanGauge b (constrainedQuadraticSections X b M P ω) ⊔ fun η => Finset.univ.sup fun a => b (ξ a η)) (X.R 2 0) +
    3 * ∑ β ∈ P, size2 (b ω) ^ 2 / M.branchLength β

structure WittWeightAtLeast (ω : Ω) (N : ℕ) (k : S.ComponentPlace → ℕ) : Prop where
  other4 : ∀ β, k (S.other4 β) = k β
  one : ∀ β, 1 ≤ k β ∧ k β ≤ N
  pow : ∀ β ∈ P, ω ≠ 0 ∧ b ω ^ N = M.v (S.other4 β).1 (M.par β) ^ k β

structure NodeScalingConditions (ω : Ω) (io : S.ComponentPlace → Fin ρ) (la : Fin ρ → Ω) : Prop where
  node : ∀ β ∈ P, la (io β) • (M.par β * M.par (S.other4 β)) = algebraMap Ω F ω
  one : ∀ j, (∀ β ∈ P, io β ≠ j) → la j = 1
  size : ∀ j, 1 ≤ b (la j)

def DominatesBranchChart (β : S.ComponentPlace) (V : ValuationSubring F) : Prop := (∀ a ∈ M.CoordPolynomial β, a ∈ V) ∧ selectedParameter M P (S.other4 β) / selectedParameter M P β ∈ V

def selectedCoordinateVector (io : S.ComponentPlace → Fin ρ) (la : Fin ρ → Ω) (β : S.ComponentPlace) : Fin ρ → Ω :=
  if β ∈ P ∨ S.other4 β ∈ P then Pi.single (io β) (la (io β)) else 0

variable (F) in
def scaledCoordinateLifts (la : Fin ρ → Ω) : Set (SubFamily F ρ) := .range fun j => up F (Pi.single j (la j))

structure LocalGeneratorPackage (τ : Ω) (lam : S.ComponentPlace → Fin ρ → F) (G : S.ComponentPlace → F) (k : S.ComponentPlace → ℕ) (io : S.ComponentPlace → Fin ρ) (la : Fin ρ → Ω)
    (d d' : Finset (GeneratorDatum Ω F ρ)) : Prop where
  normalizedCoords : (∀ i ∈ d, i.c = 1) ∧ (hNegS d : Set (Fin ρ → Ω)) = insert 0 (.range fun j => Pi.single j (la j))
  includeDirections : ∃ d₀, LocalGeneratorSystem X M P τ lam G d₀ ∧ (∀ V, supScalarValuation d V = supScalarValuation d₀ V) ∧ ∀ i ∈ d₀, ∃ i' ∈ d, i'.φ = i.φ
  top : ∀ β V, DominatesBranchChart M P β V → supSecondValuation d V = V.valuation (G β * selectedParameter M P β ^ k β / M.gen X β)
  sec : ∀ β V, DominatesBranchChart M P β V → ∀ g ∈ auxiliaryImage d, g - g.2 • (lam β, 1) ∈
    scaledSpan V (G β * selectedParameter M P β ^ k β) (insert ((selectedParameter M P β ^ 2)⁻¹ • up F (selectedCoordinateVector P io (1 : Fin ρ → Ω) β)) (scaledCoordinateLifts F la))
  fill : ∀ β V, DominatesBranchChart M P β V → scaledSpan V (G β * selectedParameter M P β ^ k β) (scaledCoordinateLifts F la) ≤ unitSubmodule (auxiliaryImage d) V ⊓ unitSubmodule (auxiliaryImage d') V
  sub : ∀ β V, DominatesBranchChart M P β V →
    unitSubmodule (auxiliaryImage d') V = scaledSpan V (G β) {up F (selectedCoordinateVector P io la β)} ⊔ scaledSpan V (G β * selectedParameter M P β ^ k β) (scaledCoordinateLifts F la)

end Model

section Auxiliary60

variable {K : Type} [Field K] [Algebra Ω K]

def IsPolarizedBound (D : RationalDivisor K) : Prop := ∃ S : Finset K, ∀ V, budget7.divisorValue D V = S.sup V.valuation

structure WideScaleLogarithmicData {t : Ω} (A A' : Derivation ℤ K K) (κ : Fin r → Ω) (ν : NormalizedPlace L t → (Fin r → Ω) → ℝ≥0)
    (P : Finset (Fin r → Ω)) (G G' : Finset (SubFamily K r)) (Ψ : Finset K) (N : ℕ) (D baseVec2 orthVec : RationalDivisor K) : Prop where
  degreeSub : HasGaloisOrthonormalBasis ν (⊤ : Submodule Ω (Fin r → Ω))
  hPreserved3 : boundedByFiniteCentres ν κ
  pos : 0 < N
  loc : ∀ b V, IsUnitBounded b.1 V → ∃ u θ x z m p l, RepresentsDivisorValuation D V u ∧ RepresentsDivisorValuation baseVec2 V θ ∧ RepresentsDivisorValuation (-orthVec) V x ∧ ν b p ≤ 1 ∧
    (∃ c : Ω, ∃ p₀ ∈ P, p = c • p₀) ∧ (G.sup fun g => V.valuation g.2) = V.valuation (u * θ * x ^ N) ∧
      Loc V N κ (up K '' {v | ν b v ≤ 1}) G G' (logDerivativePair A A' '' Ψ) (up K p) l u (x ^ N) z m
  flat : AlmostEverywhereOnPlaces fun b : NormalizedPlace L t => ∀ V, IsUnitBounded b.1 V → RepresentsDivisorValuation orthVec V 1

variable (L Ω) in
def Sub (G G' : Finset (SubFamily K r)) (D D' : RationalDivisor K) : Prop := ∀ V, Over L Ω V → ∀ u u', RepresentsDivisorValuation D V u → RepresentsDivisorValuation D' V u' →
  ∀ w : SubFamily K r, u' • w ∈ unitSubmodule G' V ↔ w.2 = 0 ∧ u • w ∈ unitSubmodule G V

end Auxiliary60

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.IsAdmissible9
