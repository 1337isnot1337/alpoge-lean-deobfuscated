/- Reading edition
Defines a framework of statements holding with explicitly bounded constants and formulates
Chevalley relations, Iwasawa and Cartan decompositions, Hensel lifting, Jordan conjugacy,
Lang type surjectivity and twisted cocycle triviality within it.
-/

import P.PureShimura.C.ChevalleyGroupStructureStatements
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra
open Matrix IsLocalRing
open Transfer4 (WeightedLieData Lower2 Eqv realMatrix)
open Lie (isAutomorphismMatrix monoElt)
variable {n l : ℕ} (H : WeightedLieData n l) {R : Type} [CommRing R]
variable (Λ : AuxVar2 l) (A : Subring R)
def boundedConstantStatement (degree18 : ℕ) (Sₜ : PureShimuraBounds2.Y.KernelTestBounds) (P : ∀ {n l : ℕ}, WeightedLieData n l → ℕ → AuxVar2 l → Prop) : Prop := ∀ n l (H : WeightedLieData n l), Std H → PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.Y.Condition n).conj2 ((PureShimuraBounds2.Y.Condition l).conj2 ((PureShimuraBounds2.Y.Condition H).conj2 (Sₜ)))) degree18 PureShimuraBounds2.Y.Condition fun c => 0 < c ∧ ∀ Λ, P H c Λ
theorem boundedConstantStatement.up {sourceLevel degree18 targetLevel : ℕ} {Sₜ sourceBounds : PureShimuraBounds2.Y.KernelTestBounds} {P} (hSource2 : boundedConstantStatement (degree18 := sourceLevel) (Sₜ := sourceBounds) P) [approachInst : PureShimuraBounds2.Y.Control Sₜ sourceBounds targetLevel]
    [PureShimuraBounds2.Y.Le (Nat.add sourceLevel targetLevel) degree18] : boundedConstantStatement (degree18 := degree18) (Sₜ := Sₜ) P := @fun x0 x1 hRel01 hRel10 => (@hSource2 x0 x1 hRel01 hRel10).lift approachInst
def chevalleyRelationsStatement : Prop := boundedConstantStatement (degree18 := (PureShimuraBounds2.Y.affineLineGrading 1)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun H c Λ => ∀ (R : Type) [CommRing R] (A : Subring R), withinBounds c A → H.K A = G H ⊤ A ∧
  (∀ g ∈ G H Λ A, isAutomorphismMatrix H.L g ∧ (∀ i j, g i j ∈ A) ∧ ∃ g' ∈ G H Λ A, g * g' = 1) ∧ ∀ i, H.wt i ≠ 0 →
    (∀ a b : R, x H i a * x H i b = x H i (a + b)) ∧ (∃ j, H.wt i + H.wt j = 0) ∧
    (∀ ν (u : Rˣ) (a : R), H.scale2 ν u * x H i a = x H i ((u ^ (H.wt i ⬝ᵥ ν) : Rˣ) * a) * H.scale2 ν u) ∧ ∀ j, H.wt j ≠ 0 →
      (H.wt i + H.wt j ≠ 0 → ∀ a ∈ A, ∀ b ∈ A, ∃ y ∈ U H A {v | ∃ p q : ℕ, v = (p + 1) • H.wt i + (q + 1) • H.wt j},
        x H i a * x H j b = x H j b * x H i a * y) ∧
      (H.wt i + H.wt j = 0 → ∃ (m : ℤ) (ν : _), m ∣ c.factorial ∧ H.wt i ⬝ᵥ ν = 2 ∧ ∀ (a b : R) (u : Rˣ),
        2 * u.1 = 2 + m * a * b → x H i a * x H j b = x H j (b * u⁻¹.1) * H.scale2 ν u * x H i (a * u⁻¹.1))
def automorphismDecompStatement : Prop := boundedConstantStatement (degree18 := (PureShimuraBounds2.Y.affineLineGrading 1)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun H c _ => ∃ 𝒟 : Finset (SquareMatrix _ ℤ), (∀ δ ∈ 𝒟, ∀ i j, δ i j ≠ 0 → H.wt i ⬝ᵥ 1 = H.wt j ⬝ᵥ 1) ∧
  ∀ (R : Type) [CommRing R] [IsLocalRing R], withinBounds c (⊤ : Subring R) → ∀ g : SquareMatrix _ R,
    isAutomorphismMatrix H.L g ↔ ∃! δ, δ ∈ 𝒟 ∧ ∃ k ∈ H.K (⊤ : Subring R), (c.factorial : R) • g = δ.map (Int.cast : ℤ → R) * k
def iwasawaDecompStatement : Prop := boundedConstantStatement (degree18 := (PureShimuraBounds2.Y.affineLineGrading 1)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F), withinBounds c O.toSubring →
  ∀ g ∈ G H Λ (⊤ : Subring F), ((∀ i j, g i j ∈ O) → g ∈ G H Λ O.toSubring) ∧
    ∃ u ∈ Upper H Λ (⊤ : Subring F) 1, ∃ t ∈ T H (⊤ : Subring F), ∃ k ∈ G H Λ O.toSubring, g = u * t * k
def cartanDecompStatement : Prop := boundedConstantStatement (degree18 := (PureShimuraBounds2.Y.affineLineGrading 1)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) ϖ, IsDVRWithUniformizer O ϖ → withinBounds c O.toSubring →
  ∀ g ∈ G H Λ (⊤ : Subring F), ∃! ν, (∀ i, H.wt i ∈ Λ → 0 ≤ H.wt i → 0 ≤ H.wt i ⬝ᵥ ν) ∧
    ∃ k ∈ G H Λ O.toSubring, ∃ k' ∈ G H Λ O.toSubring, g = k * H.scale2 ν ϖ * k'
def boundedDenominatorStatement : Prop := boundedConstantStatement (degree18 := (PureShimuraBounds2.Y.affineLineGrading 1)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F), withinBounds c O.toSubring → ∀ d ∈ O,
  ∀ η ∈ T H (⊤ : Subring F), (∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → ∃ b ∈ O, b * (η i i - 1) = d) → ∀ g ∈ G H Λ (⊤ : Subring F),
    ∀ k ∈ G H Λ O.toSubring, η * g = g * k → ∃ t ∈ T H (⊤ : Subring F), ∀ i j, d ^ c * (t * g) i j ∈ O ∧ d ^ c * (t * g)⁻¹ i j ∈ O
def henselLiftingStatement : Prop := boundedConstantStatement (degree18 := (PureShimuraBounds2.Y.affineLineGrading 1)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun H c Λ => ∀ (O : Type) [CommRing O] (I : Ideal O) [IsAdicComplete I O] [IsLocalRing O],
  withinBounds c (⊤ : Subring O) → (∀ t₀ ∈ T H (⊤ : Subring O), (∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (t₀ i i - 1)) →
    ∀ g ∈ G H Λ (⊤ : Subring O), EntrywiseCongrMod I g t₀ → ∃ k ∈ G H Λ (⊤ : Subring O), ∃ t ∈ T H (⊤ : Subring O), EntrywiseCongrMod I k 1 ∧ k * g = t * k) ∧
  ∀ y₀ y : Vec2 _ O, IsZeroWeightSupported H y₀ → (∀ i, H.wt i ≠ 0 → IsUnit (ad H.L O y₀ i i)) → (∀ i, (y - y₀) i ∈ I) →
    ∃ k ∈ H.K (⊤ : Subring O), EntrywiseCongrMod I k 1 ∧ IsZeroWeightSupported H (k *ᵥ y)
def algClosedJordanStatement : Prop := boundedConstantStatement (degree18 := (PureShimuraBounds2.Y.affineLineGrading 1)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun H c Λ => ∀ (k : Type) [Field k] [IsAlgClosed k], withinBounds c (⊤ : Subring k) →
  (∀ g ∈ G H Λ (⊤ : Subring k), ∃ h ∈ G H Λ (⊤ : Subring k), ∃ t ∈ T H (⊤ : Subring k), ∃ u ∈ Upper H Λ (⊤ : Subring k) 1, h * g = t * u * h ∧ t * u = u * t) ∧
  (∀ y : Vec2 _ k, Module.End.IsSemisimple (toLin' (ad H.L k y)) → ∃ h ∈ H.K (⊤ : Subring k), IsZeroWeightSupported H (h *ᵥ y)) ∧
  ∀ t ∈ T H (⊤ : Subring k), ∀ t' ∈ T H (⊤ : Subring k), ∀ h ∈ G H Λ (⊤ : Subring k), h * t = t' * h → ∃ w ∈ N H Λ (⊤ : Subring k), w * t = t' * w
def langLemmaStatement : Prop := boundedConstantStatement (degree18 := (PureShimuraBounds2.Y.affineLineGrading 1)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun H c Λ => ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
  [IsAdicComplete (maximalIdeal O) O] [IsAlgClosed (ResidueField O)] (σ : O →+* O) (q : ℕ) (θ : SquareMatrix _ O), 2 ≤ q →
  withinBounds c (⊤ : Subring O) → (∀ a, σ a - a ^ q ∈ maximalIdeal O) → isAutomorphismMatrix H.L θ →
  (∀ i j, θ i j ≠ 0 → (H.wt i ∈ Λ ↔ H.wt j ∈ Λ)) → ∀ g ∈ G H Λ (⊤ : Subring O), ∃ h ∈ G H Λ (⊤ : Subring O), h * g * θ = θ * h.map σ
def twistedCocycleStatement : Prop := boundedConstantStatement (degree18 := (PureShimuraBounds2.Y.affineLineGrading 1)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun H c Λ => ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
  [IsAlgClosed (ResidueField O)] (τ : O →+* O) (e : ℕ) (ζ : Oˣ), withinBounds c (⊤ : Subring O) → IsUnit (e : O) →
  IsPrimitiveRoot (residue O ζ) e → ζ ^ e = 1 → τ ^ e = 1 → (∀ a, τ a - a ∈ maximalIdeal O) → ∀ g ∈ G H Λ (⊤ : Subring O),
    ((List.range e).map fun j => g.map (τ ^ j : O →+* O)).prod = 1 → ∃ k ∈ G H Λ (⊤ : Subring O), ∃ ν, k * g = H.scale2 ν ζ * k.map τ
end PureShimura2.FiniteGrowthAlgebra
