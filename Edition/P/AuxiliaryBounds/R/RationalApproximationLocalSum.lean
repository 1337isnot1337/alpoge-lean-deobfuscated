/- Reading edition
Derives a bound on a weighted local sum over prime pairs from an equivariant polar family
whose values have nearby rational approximants with small fixed projections and bounded
norms.
-/

module
public import P.AuxiliaryBounds.L.LocalPointDataFromStageMaps
public import P.AuxiliaryBounds.S.SimultaneousFixedPolarApproximation
public import P.Auxiliary.T.TwistedEnergyUnderRenamingAction

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

theorem local_sum_bound_of_rat_approx (hI : AdaptedPathDistanceIdentity w.toLocalExpansionData) {Γ Index11 : Type} [Fintype Γ] [Fintype Index11] (Θ : Place2 L → Type)
    [∀ p, Fintype (Θ p)] [∀ p, Nonempty (Θ p)] (Ps : Finset (Place2 L))
    (evalMap8 : (SampleDomain → Γ) → w.W.M.F) (hEquivariant4 : Eqv evalMap8) (hVanish31 : ∀ X, Uniform2 X → InFixedPolar (evalMap8 X))
    {R D ε' ζ δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hy₀ : ∀ X, Uniform2 X → ∃ y₀, w.IsRat y₀ R D ∧ dist y₀ (evalMap8 X) ≤ ε' ∧ norm2 (fixedProj y₀) ≤ δ) (hζ : ∀ X, Uniform2 X → norm2 (evalMap8 X) ≤ ζ)
    (t : Place2 L → (SampleDomain → Γ × Index11) → w.W.M.F) (ht : ∀ p, EquivariantPolarFamily (t p))
    (htp : ∀ p E, Uniform2 E → InAdaptedPathRange w.toLocalExpansionData (t p E))
    (r : (p : Place2 L) → (SampleDomain → Θ p) → w.W.M.F) (hr : ∀ p, Eqv (r p))
    (hr0 : ∀ p G, Uniform2 G → InFixedPolar (r p G)) (γ ϱ : Place2 L → ℝ)
    (hγ : ∀ p ∈ Ps, ∀ (X : SampleDomain → Γ) (Rx : SampleDomain → Index11) (G : SampleDomain → Θ p), Uniform2 (pair2 (pair2 X Rx) G) →
      γ p ≤ (w.stageFactor p).b (evalMap8 X) ((w.stageFactor p).nu2 (t p (pair2 X Rx) ⊞₂ r p G)))
    (hGammaLe10 : ∀ p ∈ Ps, ∀ (X : SampleDomain → Γ) (Rx : SampleDomain → Index11) (G : SampleDomain → Θ p), Uniform2 (pair2 (pair2 X Rx) G) →
      norm2 (t p (pair2 X Rx) ⊞₂ r p G) ≤ ϱ p ∧ norm2 (r p G) ≤ ϱ p)
    {N : ℕ} (hN : 1 ≤ N) (inputVars : Fin N → SampleDomain → Γ) (auxVar2 : Fin N → SampleDomain → Index11)
    (hU : Uniform2 fun ω i => (inputVars i ω, auxVar2 i ω))
    (I : Fin N → Finset CoordSlot) (hIn : ∀ i, DependsOn (pair2 (inputVars i) (auxVar2 i)) (I i : Set CoordSlot))
    (hId : Pairwise fun i j => Disjoint (I i) (I j)) (ν : w.LocalPointData) (hν : ν.supp = Ps)
    (hNuEq8 : ∀ p ∈ Ps, ν.n p = (w.stageFactor p).nu2 (coneSum Finset.univ fun i => t p (pair2 (inputVars i) (auxVar2 i)))) :
    let S : ℝ := N * (R + 2)
    let exponent_le_vanishing_bound : ℝ := N * w.supportedSet * S * Real.log (2 * S / δ)
    ∃ y : w.W.M.F, w.IsRat y (2 * S) (N * D + exponent_le_vanishing_bound) ∧
      dist y (coneSum Finset.univ fun i => evalMap8 (inputVars i)) ≤ √N * ε' + 5 * N * δ ∧
      w.adjustedD ν y ≤ N * D - ∑ p ∈ Ps, w.logPrimeWeight p *
        (N * (γ p - ε' * ϱ p) - (√N * (ζ + ε') + 32 * N ^ 2 * δ) * ϱ p) + exponent_le_vanishing_bound := by
  intro S exponent_le_vanishing_bound
  obtain ⟨y, x, hRhoNonneg, hy, -, hyb, hb, hx0, hxb, hxn, hxApprox⟩ := exists_fixed_polar_busemann_witnesses w hI Θ Ps evalMap8 hEquivariant4 hVanish31 hy₀ hζ t ht
    htp r hr hr0 γ ϱ hγ hGammaLe10 hN inputVars auxVar2 hU I hIn hId ν hNuEq8
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hSqrtNonneg : 0 ≤ √(N : ℝ) := Real.sqrt_nonneg _
  have hSqrtMulSelf : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt (by positivity)
  have hSqrtLeN : √(N : ℝ) ≤ N := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  set ε₁ : ℝ := ε' + √(N : ℝ) * δ with hε₁
  have hEpsLe : ε' ≤ ε₁ := by rw [hε₁]; have := mul_nonneg hSqrtNonneg hδ.le; linarith
  have hDistLe : dist (coneSum Finset.univ y) (coneSum Finset.univ fun i => evalMap8 (inputVars i)) ≤ √(N : ℝ) * ε₁ := by
    rw [hε₁, mul_add, ← mul_assoc, hSqrtMulSelf]; exact hyb
  have hLowerBound : ∀ p ∈ Ps, ∀ i, γ p - ε₁ * ϱ p ≤ (w.stageFactor p).b (y i) ((w.stageFactor p).nu2 (x p)) := by
    intro p hp i
    have := hxb p hp i
    have := mul_le_mul_of_nonneg_right hEpsLe (hRhoNonneg p hp)
    linarith
  obtain ⟨v, hv, hMulAux, hValEq⟩ := local_point_estimate w hN Ps ν hν hR hδ hδ1 γ ϱ hRhoNonneg _ y hy hDistLe hb x hx0 hLowerBound hxn hxApprox
  refine ⟨v, hv, ?_, ?_⟩
  · have : √(N : ℝ) * ε₁ + 4 * N * δ = √(N : ℝ) * ε' + 5 * N * δ := by
      rw [hε₁, mul_add, ← mul_assoc, hSqrtMulSelf]; ring
    linarith
  · refine hValEq.trans ?_
    have hWeightedLe : ∀ p ∈ Ps, w.logPrimeWeight p * (N * (γ p - ε' * ϱ p) - (√(N : ℝ) * (ζ + ε') + 32 * N ^ 2 * δ) * ϱ p) ≤
        w.logPrimeWeight p * (N * (γ p - ε₁ * ϱ p) - (√(N : ℝ) * (ζ + ε₁) + 16 * N ^ 2 * δ) * ϱ p) := by
      intro p hp
      have hl : 0 ≤ w.logPrimeWeight p :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast (p.1.P.2.one_lt).le)) (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_left _ hl
      have hRhoP := hRhoNonneg p hp
      have hNSqrtLe : (N : ℝ) * √(N : ℝ) ≤ N ^ 2 := by nlinarith
      have hNN : (N : ℝ) ≤ N ^ 2 := by nlinarith
      have hk : 0 ≤ δ * ϱ p := mul_nonneg hδ.le hRhoP
      have e1 : N * (γ p - ε₁ * ϱ p) - (√(N : ℝ) * (ζ + ε₁) + 16 * N ^ 2 * δ) * ϱ p =
          N * (γ p - ε' * ϱ p) - (√(N : ℝ) * (ζ + ε') + 32 * N ^ 2 * δ) * ϱ p
            + (16 * N ^ 2 - N * √(N : ℝ) - N) * (δ * ϱ p) := by
        rw [hε₁]; linear_combination (-(δ * ϱ p)) * hSqrtMulSelf
      rw [e1]
      have : 0 ≤ (16 * N ^ 2 - N * √(N : ℝ) - N) * (δ * ϱ p) :=
        mul_nonneg (by nlinarith) hk
      linarith
    have := Finset.sum_le_sum hWeightedLe
    linarith

end ZeroEstimates.Field.Quantitative2
