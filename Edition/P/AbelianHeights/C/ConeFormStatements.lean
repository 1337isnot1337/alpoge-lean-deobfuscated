/- Reading edition
Defines propositional statements on degree reduction, weight-zero roots, positive-weight
vanishing, form degree bounds, off-diagonal nonvanishing, weight raising and root-fibre
forms for cones over Witt vectors.
-/

module
public import P.AbelianHeights.Z.ZeroLevelWittLifts

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.WittVectors2

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial SlotRelation

def degreeReductionStatement : Prop :=
  ∀ (σ k : Type) [CommRing k] (w w' : σ → ℕ) (q : σ → Polynomial ℤ) (s : Finset σ),
    (∀ v, w v = 0 → v ∈ s ∧ (q v).Monic ∧ w' v = 0) →
    ∀ (d : ℕ) (G : MvPolynomial σ k), G.IsWeightedHomogeneous w d →
      ∃ G' : MvPolynomial σ k, G'.IsWeightedHomogeneous w d ∧
        G'.totalDegree ≤ d + ∑ v ∈ s, (q v).natDegree ∧
        G'.weightedTotalDegree w' ≤ G.weightedTotalDegree w' ∧
        ∀ (A : Type) [CommRing A] [Algebra k A] (z : σ → A),
          (∀ v, w v = 0 → Polynomial.aeval (z v) (q v) = 0) → aeval z G' = aeval z G

def weightZeroRootStatement : Prop :=
  ∀ (𝒞 : Cone) (y : 𝒞.η) (q : Polynomial (MvPolynomial 𝒞.θ ℤ)), 𝒞.wt y = 0 →
    q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ 𝒞.I →
    ∀ (A : Type) [CommRing A] (z : 𝒞.θ ⊕ 𝒞.η → A), (∀ G ∈ 𝒞.I, aeval z G = 0) →
      Polynomial.aeval (z (.inr y)) (q.map constantCoeff) = 0

def positiveWeightVanishingStatement : Prop :=
  ∀ (𝒞 : Cone) (k : Type) [Field k] (z : 𝒞.θ ⊕ 𝒞.η → k), (∀ G ∈ 𝒞.I, aeval z G = 0) →
    (∀ m, z (.inl m) = 0) → ∀ y, 0 < 𝒞.wt y → z (.inr y) = 0

def formDegreeBoundStatement : Prop :=
  ∀ (𝒞 : Cone) (c : ℕ), 𝒞.hasWeightZeroDegreeBound c →
    ∀ (p : ℕ) [Fact p.Prime] (k D : Type) [Field k] (x : D → CoordinateFamily p (𝒞.θ ⊕ 𝒞.η) k) (g w : ℕ)
      (P : 𝒞.Φ → CoordPolynomial k 𝒞.depth), (∀ j, 𝒞.IsPoint2 (x j)) → 𝒞.RegularWittPolynomialFamily x g w P →
      ∃ P' : 𝒞.Φ → CoordPolynomial k 𝒞.depth, 𝒞.RegularWittPolynomialFamily x g w P' ∧ ∀ f, (P' f).totalDegree ≤ w + c

def formDegreeBoundReduction : Prop := degreeReductionStatement → weightZeroRootStatement → formDegreeBoundStatement

def offDiagonalNonvanishingStatement : Prop :=
  ∀ (𝒞 : Cone) (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (x : CoordinateFamily p (𝒞.θ ⊕ 𝒞.η) k) (g w : ℕ)
    (P : CoordPolynomial k 𝒞.depth), (∀ G ∈ 𝒞.I, aeval x G = 0) →
    P.IsWeightedHomogeneous (fun v => 𝒞.lossWeight v.1.1 * p ^ v.1.2) w →
    weightedTotalDegree (fun v => v.1.2) P ≤ g → ev k _ x P ≠ 0 → ¬ p ∣ w ∨ p * g < w →
      ∃ m, (x (.inl m)).coeff 0 ≠ 0

def offDiagonalReduction : Prop := positiveWeightVanishingStatement → offDiagonalNonvanishingStatement

def weightRaiseStatement : Prop :=
  ∀ (𝒞 : Cone) (p : ℕ) [Fact p.Prime] (k D : Type) [Field k] [Infinite k] [Finite D]
    (x : D → CoordinateFamily p (𝒞.θ ⊕ 𝒞.η) k) (g w m : ℕ) (P : 𝒞.Φ → CoordPolynomial k 𝒞.depth),
    (∀ j, ∃ a, (x j (.inl a)).coeff 0 ≠ 0) → 𝒞.RegularWittPolynomialFamily x g w P →
      ∃ P' : 𝒞.Φ → CoordPolynomial k 𝒞.depth, 𝒞.RegularWittPolynomialFamily x g (w + m) P'

def weightRaiseReduction : Prop := GenericLinearCombinationNonzero → weightRaiseStatement

def rootFiberFormsStatement : Prop :=
  ∀ (𝒞 : Cone) (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k]
    (root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (q : Polynomial ℤ) (g w c : ℕ),
    root.IsWeightedHomogeneous 𝒞.lossWeight 0 → q.Monic → Polynomial.aeval root q ∈ 𝒞.I →
    (q.map (Int.castRingHom k)).Separable →
    (∀ ω : k, Polynomial.aeval ω q = 0 → 𝒞.hasWittNonvanishingFamily p (𝒞.rootIdeal root ω) g w c) →
    ∀ (D : Type) [Finite D] (x : D → CoordinateFamily p (𝒞.θ ⊕ 𝒞.η) k), (∀ j, 𝒞.IsPoint2 (x j)) →
      ∃ P : 𝒞.Φ → CoordPolynomial k 𝒞.depth, 𝒞.RegularWittPolynomialFamily x g w P

end ArithmeticCore.AbelianHeights2.WittVectors2
