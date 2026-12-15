/- Reading edition
Proves a triangle inequality for norm from zero, shows scaled partition elements of local
compositions are stabilizer-fixed, and bounds sums of affine error and norm sequences over
finite indices.
-/

module

public import P.Zeta.T.TruncationScaleThresholds
public import P.Zeta.G.GenericFiberPerturbationBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.StabilizerAndSumHelpers

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta

theorem normFromZero_le_add_dist {w : ZeroEstimates.Setup2} (x y : w.A.M.F) : norm2 x ≤ norm2 y + dist x y := by
  show dist x 0 ≤ dist y 0 + dist x y
  linarith [dist_triangle x y 0]

theorem loc_comp {Γ Δ : Type} {Z : SampleDomain → Γ} (h : Loc Z) (f : Γ → Δ) : Loc fun o => f (Z o) := by
  obtain ⟨I, hI⟩ := h
  refine ⟨I, ?_⟩
  intro x y hxy
  exact congrArg f (hI hxy)

theorem determined_comp {Γ Δ : Type} (Z : SampleDomain → Γ) (f : Γ → Δ) : determinedBy (fun o => f (Z o)) Z :=
  fun o o' h => by simp only [h]

theorem fixedByStabilizer_smul_partitionElem {w : ZeroEstimates.Setup2} {Γ Δ : Type} {Z : SampleDomain → Γ} (h : Loc Z) (f : Γ → Δ) (t : ℝ≥0) :
    Invariant2 Z (t • partitionValue w.A.toEquivariantModel fun o => f (Z o)) :=
  (stabilizer_fixed_closed_subcone Z).1.smul t _ (Invariant2.mono (partitionElement_fixedByStabilizer (loc_comp h f)) (determined_comp Z f))

theorem sum_delta_and_norm_le {k : ℕ} (δ n : Fin (k + 1) → ℝ) {σ' ε T lo : ℝ} (hσ : 0 ≤ σ') (hε : 0 ≤ ε) (hT : 0 ≤ T)
    (hLoPos3 : 0 ≤ lo) (hlo : 4 * lo ≤ k * σ') (h1 : ∀ u : Fin k, δ u.castSucc = 1 + 3 * σ' * ε)
    (h2 : δ (Fin.last k) = 1 + 4 * lo * ε) (hn1 : ∀ u : Fin k, n u.castSucc ≤ δ u.castSucc + 2 * σ' * T)
    (hn2 : n (Fin.last k) ≤ δ (Fin.last k) + 2 * lo * T) :
    ∑ u, δ u ≤ ((k + 1 : ℕ) : ℝ) + 4 * k * σ' * ε ∧ ∑ u, n u ≤ ∑ u, δ u + 3 * k * σ' * T := by
  have hSumDeltaEq : ∑ u, δ u = k * (1 + 3 * σ' * ε) + (1 + 4 * lo * ε) := by
    rw [Fin.sum_univ_castSucc, h2]
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have en : ∑ u, n u ≤ ∑ u : Fin k, (δ u.castSucc + 2 * σ' * T) + (δ (Fin.last k) + 2 * lo * T) := by
    rw [Fin.sum_univ_castSucc]
    exact add_le_add (Finset.sum_le_sum fun u _ => hn1 u) hn2
  have hSumEq10 : ∑ u : Fin k, (δ u.castSucc + 2 * σ' * T) = k * (1 + 3 * σ' * ε) + k * (2 * σ' * T) := by
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hLoEpsLe : 4 * lo * ε ≤ k * σ' * ε := mul_le_mul_of_nonneg_right hlo hε
  have hTwoLoTLeKSigmaT : 2 * lo * T ≤ k * σ' * T := by nlinarith
  push_cast
  constructor
  · rw [hSumDeltaEq]; nlinarith
  · rw [hSumEq10, h2] at en
    rw [hSumDeltaEq]
    nlinarith

end ZetaTheory.IsAdmissibleZeta.StabilizerAndSumHelpers
