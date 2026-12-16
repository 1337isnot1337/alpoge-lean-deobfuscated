/- Reading edition
Defines bounded representation data, uniform statements over arithmetic descent
parameters, and an implication packaging four imported inputs (adjoint bounds, torsion
generation, prime extensions, height estimates) into the final dyadic theta dependence
statement.
-/

import P.AdditionalResults.D.DynamicalHeightDescentFramework
set_option autoImplicit false

namespace ValuationHeights3.P
end ValuationHeights3.P
namespace DynamicalHeightDescent.P
open ValuationHeights3 ValuationHeights3.P
variable [HeightEliminationData]
open MvPolynomial IntermediateField BoundContext ArithmeticBackground Matrix DerivationHeights SupplementaryConsequences ArithmeticCore.V.Vojta
open Fintype (card)
noncomputable section
def hFixedPair {A : Type} [CommRing A] {M e : ℕ} (c : (Fin (M + 1) → Fin (e + 1)) → A) (x : Fin (M + 1) → A) : A :=
  ∑ μ, c μ * if ∑ l, (μ l : ℕ) = e then ∏ l, x l ^ (μ l : ℕ) else 0
variable {M κ δ k j G : ℕ} {U : ℝ} {D : depth4 M κ δ} (R : ArithmeticDescentData D k j G U)
def intStep {A : Type} [CommRing A] {m : ℕ} (w ν : ℕ) (v : Fin R.s ⊕ Fin m × Fin (M + 1) → A) (o : Option (Fin R.s) × (Fin m → Fin (M + 1))) : A :=
  o.1.elim 1 (v ∘ .inl) ^ ((R.s + 1) * δ ^ ν) * ∏ i, (fun x l => hFixedPair (v ∘ .inl ∘ R.f l) x)^[ν] (fun l => v (.inr (i, l))) (o.2 i) ^ w
def finiteIndex (m : ℕ) : Fin R.q ⊕ Fin m × Fin κ → Fin R.s ⊕ Fin m × Fin (M + 1) := Sum.map R.S fun p => (p.1, R.e p.2.succ)
structure BoundedRepresentation (m g₁ g : ℕ) where
  L : Type
  [kerFixedField : Field L]
  [cl : IsAlgClosed L]
  [tailWittPolynomial : CharZero L]
  v : Fin R.s ⊕ Fin m × Fin (M + 1) → L
  n : ℕ
  IsUniformizingCoord : Fin (n + 1) → Derivation ℚ L L
  S : Fin (n + 1) ≃ Fin R.q ⊕ Fin m × Fin κ
  boundedPolyCount_bound : DualTranscendenceBasis ℚ IsUniformizingCoord (v ∘ finiteIndex R m ∘ S)
  weightedColumnBlocks : B.StructuralData g (v ∘ finiteIndex R m ∘ S) v
  spec : ∀ z : Fin m → ProjCoords M, (∀ i, D.I ≤ defectIdeal Qbar (z i) ∧ z i (R.e 0) = 1 ∧ eval (z i) R.Δ ≠ 0) →
    Specialises2 v (Sum.elim (fun i => (R.b i : Qbar)) z.uncurry)
  E : ℕ
  (r w : Fin 2 → ℕ)
  le : E + r 0 + r 1 ≤ g₁
  pos : 0 < r 0
  coeff_weight_le : ∀ a, w a ≤ (M + 1) * (R.t + δ + 3)
  c : ∀ a, Fin (r a) → (Fin (M + 1) → Fin (E + 1 + a + 1)) → MvPolynomial (Fin R.s) ℚ
  P : ∀ a, Fin (r a) → Fin m → L
  hP : ∀ a l i, P a l i = hFixedPair (fun μ => aeval (v ∘ .inl) (c a l μ)) fun l => v (.inr (i, l))
  i₀ : Fin m
  selectionMatrix : Fin (r 1) → Fin (M + 1) × Fin (r 0)
  hSupport20 : ∀ l, P 1 l i₀ = v (.inr (i₀, (selectionMatrix l).1)) * P 0 (selectionMatrix l).2 i₀
  d : Fin (M + 1) × Fin (r 0) → Option (Fin (r 1)) → MvPolynomial (Fin R.s) ℚ
  hd : ∀ u, aeval (v ∘ .inl) (d u none) ≠ 0 ∧ aeval (v ∘ .inl) (d u none) * (v (.inr (i₀, u.1)) * P 0 u.2 i₀) =
    ∑ l, aeval (v ∘ .inl) (d u (some l)) * P 1 l i₀
  em : ∀ a, Fin (r a) → Fin m
  ind : ∀ a, (of fun i l => P a l (em a i)).det ≠ 0
  C : ∀ a, (Fin m → Fin (r a)) → (Fin m → Fin (r a)) → MvPolynomial (Fin R.s) ℚ
  det : ∀ a, (of fun J J' => aeval (v ∘ .inl) (C a J J')).det ≠ 0
  p : Option (Σ a, Fin m → Fin (r a)) → MvPolynomial (Fin R.s ⊕ Fin m × Fin (M + 1)) ℚ
  ne : ∀ o, aeval v (p o) ≠ 0
  prop : ∀ a J J', aeval v (p (some ⟨a, J⟩)) * ∑ T, aeval (v ∘ .inl) (C a J' T) * ∏ i, P a (T i) i =
    aeval v (p (some ⟨a, J'⟩)) * ∑ T, aeval (v ∘ .inl) (C a J T) * ∏ i, P a (T i) i
  deg : (∀ a l μ, (c a l μ).totalDegree ≤ g) ∧ (∀ u o, (d u o).totalDegree ≤ g) ∧ (∀ a J J', (C a J J').totalDegree ≤ g) ∧
    ∀ o, (p o).totalDegree ≤ g
  reg : ∀ a J, weightedSimplex IsUniformizingCoord (aeval v (p (some ⟨a, J⟩)) / aeval v (p none)) (δ ^ m) (maxValuation2 · (intStep R (w a) m v))
attribute [instance] BoundedRepresentation.kerFixedField BoundedRepresentation.cl BoundedRepresentation.tailWittPolynomial
def hRelation3 (e l : ℕ) (x : Fin l → ProjCoords M) : Prop := ∃ (c : Fin l → Qbar) (z : Fin l → Fin (M + 1) → BaseField), (∀ i, c i ≠ 0 ∧
  (x i = c i • fun l => (z i l : Qbar)) ∧ (fun l => (z i l : Qbar)) ∈ D.P e ∧ z i (R.e 0) = 1 ∧ eval (fun l => (z i l : Qbar)) R.Δ ≠ 0) ∧
    ¬ Exceptional2 e (Sum.elim R.b z.uncurry ∘ finiteIndex R l)
def ForAllAdmissibleSetups (P : ∀ {M κ δ k j G : ℕ} {U : ℝ} {D : depth4 M κ δ}, ArithmeticDescentData D k j G U → Prop) : Prop :=
  ∀ M κ δ k j G U (D : depth4 M κ δ) (R : ArithmeticDescentData D k j G U), M + δ ≤ k → k ≤ j → P R
def HasBoundedIntegralAdjoints (g : ℕ) : Prop := ∃ (A : IncidenceData R.I) (w : Fin 2 → ℕ), A.e + A.r 0 + A.r 1 ≤ g ∧ (∀ a, w a ≤ (M + 1) * (R.t + δ + 3)) ∧
  (∀ a l α, ∃ p : MvPolynomial (Fin R.s) ℚ, p.totalDegree ≤ g ∧ (A.P a l).coeff α = aeval R.β p) ∧ (∀ l, ∃ i l', A.P 1 l = X i * A.P 0 l') ∧
  ∀ a m ν, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) R.Ω, C.det ≠ 0 ∧ ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra R.Ω L]
    [CharZero L] n IsUniformizingCoord (y : Fin (n + 1) → L) (x : Fin m → Fin (M + 1) → L), DualTranscendenceBasis ℚ IsUniformizingCoord y → AlgIndependent R.I κ x →
    (∀ i, y i ∈ adjoin R.Ω (Set.range x.uncurry)) → ∃ η ∈ adjoin R.Ω (Set.range x.uncurry), η ≠ 0 ∧ ∀ J,
      weightedSimplex IsUniformizingCoord (η * (C.map (algebraMap R.Ω L) *ᵥ toTensor2 (A.P a) x) J) (δ ^ ν) (maxValuation2 · (intStep R (w a) ν (Sum.elim (algebraMap R.Ω L ∘ R.β) x.uncurry)))
def UniformIntegralAdjointsBound : Prop := ForAllAdmissibleSetups fun {_ _ _ _ j _ _ _} R => HasBoundedIntegralAdjoints R (T 50 j)
def BoundedRepresentationExists : Prop := ForAllAdmissibleSetups fun {_ _ _ _ j _ _ _} R => ∀ m, T 50 j ≤ m → HasBoundedIntegralAdjoints R (T 50 j) → Nonempty (BoundedRepresentation R m (T 50 j) (T (9 * m + 120) m))
def AdaptedPointExtension : Prop := ForAllAdmissibleSetups fun {M _ _ k _ G _ D} R => ∀ e ≤ G, hRelation3 R e 0 Fin.elim0 ∧ ∀ l x, hRelation3 R e l x →
  ∃ H, D.IsAdapted (T 14 (e + k + (l + 1) * M)) H ∧ ∀ z ∈ D.P e, eval z H ≠ 0 → hRelation3 R e (l + 1) (Fin.snoc x z)
def AffineHeightComparison : Prop := ∀ (L κ B₀ A₁ A₂ ι 𝒜 τ : Type) (ρ : 𝒜 → Type) [Field L] [IsAlgClosed L] [CharZero L] [Fintype κ] [Fintype B₀] [Fintype A₁]
  [Fintype A₂] [Finite ι] [Fintype 𝒜] [Fintype τ] [∀ a, Fintype (ρ a)] (n g e : ℕ) D (w : B₀ ⊕ κ → L) (S : Fin (n + 1) → B₀ ⊕ κ)
  (π₁ : A₁ → MvPolynomial B₀ ℚ) (π₂ : A₂ → MvPolynomial (B₀ ⊕ κ) ℚ) (F : Option ι → MvPolynomial ((B₀ ⊕ κ) ⊕ A₁ ⊕ A₂) ℤ)
  (p : ∀ a, ρ a → A₂) (q : A₂) (s : 𝒜 → τ → MvPolynomial (B₀ ⊕ κ) ℤ) (b : B₀ → BaseField), Module.finrank ℚ BaseField + SupplementaryConditions.logDiscr BaseField ≤ HeightEliminationData.ω → DualTranscendenceBasis ℚ D (w ∘ S) → B.StructuralData g (w ∘ S) w →
  card A₁ + card A₂ + e + ∑ a, (card (ρ a) + card τ) ≤ g → 0 < e → (∀ a, (π₁ a).totalDegree ≤ g) → (∀ a, (π₂ a).totalDegree ≤ g) →
  (∀ a, Bounded2 g (F a)) → (∀ a i, Bounded2 g (s a i)) →
  (∀ a, aeval (Sum.elim w (Sum.elim (fun a => aeval (w ∘ .inl) (π₁ a)) fun a => aeval w (π₂ a))) (F a) = 0 ↔ a ≠ none) → aeval w (π₂ q) ≠ 0 →
  (∀ a i, weightedSimplex D (aeval w (π₂ (p a i)) / aeval w (π₂ q)) e (maxValuation2 · fun k => aeval w (s a k))) →
  ∃ (c : A₁ → Qbar) (φ : (κ → BaseField) → A₂ → Qbar), ∀ (x : κ → BaseField) (u : (B₀ ⊕ κ) ⊕ A₁ ⊕ A₂ → Qbar),
    u = Sum.elim (fun l => ((Sum.elim b x l : BaseField) : Qbar)) (Sum.elim c (φ x)) → Specialises2 w (u ∘ .inl) → (∀ a, aeval u (F (some a)) = 0) ∧
      ∀ H : ℝ, 1 ≤ H → ¬ Exceptional2 (W (T 9 g)) (Sum.elim b x ∘ S) → (∀ l, algebraicTupleLogHeight ![1, u (.inl l)] ≤ H) → aeval u (F none) ≠ 0 ∧ ∀ a,
        (∀ O : ValuationSubring BaseField, (∀ l, b l ∈ O) → ∃ ξ : MvPolynomial (B₀ ⊕ κ) ℤ,
          maxValuation2 O (fun k => aeval (Sum.elim b x) (s a k)) = O.valuation (aeval (Sum.elim b x) ξ) ^ e) →
        e * algebraicTupleLogHeight (φ x ∘ p a) ≤ algebraicTupleLogHeight (fun k => aeval (u ∘ .inl) (s a k)) + e * ((card B₀ + 1) * H + (W (T 9 g) : ℕ) * HeightEliminationData.ω)
def special_conjugation_invariance : Prop := UniformIntegralAdjointsBound → BoundedRepresentationExists → AdaptedPointExtension → AffineHeightComparison → hErrorNonneg2

end
end DynamicalHeightDescent.P
