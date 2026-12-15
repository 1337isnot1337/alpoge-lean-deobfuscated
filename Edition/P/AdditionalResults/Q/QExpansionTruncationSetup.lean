/- Reading edition
With the radius fixed, Taylor dominance persists when the degree μ or constant κ increases.
The file defines the Taylor coefficient matrix for q-combinations and its truncated
q-expansion, then states the error estimate for the truncation.
-/

import Mathlib
import P.AdditionalResults.T.TaylorDominanceStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.A

open Complex Metric

noncomputable section

def TaylorDominatedMono : Prop :=
  ∀ (μ μ' : ℕ) (κ κ' ρ : ℝ) (f : ℂ → ℂ) (ζ : ℂ),
    IsTaylorDominated μ κ ρ f ζ → μ ≤ μ' → κ ≤ κ' → IsTaylorDominated μ' κ' ρ f ζ

theorem taylorDominated_mono : TaylorDominatedMono := by
  intro μ μ' κ κ' ρ f ζ h hμ hκ
  obtain ⟨h1, hd, l, hl, ha, hb⟩ := h
  refine ⟨h1.trans hκ, hd, l, hl.trans hμ, ha, fun t ht => ?_⟩
  have hρ : 0 ≤ ρ := le_trans dist_nonneg (mem_closedBall.1 ht)
  calc ‖f t‖ ≤ κ * ‖taylorCoeff l f ζ‖ * ρ ^ l := hb t ht
    _ ≤ κ' * ‖taylorCoeff l f ζ‖ * ρ ^ l := by gcongr

theorem one_le_kappa_of_dominated {μ : ℕ} {κ ρ : ℝ} {f : ℂ → ℂ} {ζ : ℂ} (h : IsTaylorDominated μ κ ρ f ζ) : 1 ≤ κ := h.1

def coeffCombination {N δ : ℕ} (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) (i : Fin (δ + 1)) (q : ℂ) :
    ℂ :=
  ∑ j, w i j * g j q

def taylorCoeffMatrix {N δ : ℕ} (K : ℕ) (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) :
    Fin (K + 1) → Fin (δ + 1) → ℂ :=
  fun k i => taylorCoeff (k : ℕ) (coeffCombination g w i) 0

def truncatedQExpansion {δ K : ℕ} (e : Fin (K + 1) → Fin (δ + 1) → ℂ) (u : ℂ) : ℂ :=
  ∑ k : Fin (K + 1), ∑ i : Fin (δ + 1), e k i * u ^ (i : ℕ) * expTwoPiI ((k : ℂ) * u)

def truncatedExponentialPolynomial {N δ : ℕ} (K : ℕ) (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) (u : ℂ) : ℂ :=
  truncatedQExpansion (taylorCoeffMatrix K g w) u

def QExpansionTruncation : Prop :=
  ∀ (N δ : ℕ) (g : Fin N → ℂ → ℂ), (∀ j, DifferentiableOn ℂ (g j) (ball 0 1)) →
    ∃ (K : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ w : Fin (δ + 1) → Fin N → ℂ,
      (∀ u : ℂ, ‖expTwoPiI u‖ ≤ 1 / 4 →
        ‖polyQCombination g w u - truncatedExponentialPolynomial K g w u‖ ≤
          C * ‖taylorCoeffMatrix K g w‖ * ‖expTwoPiI u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ) ∧
      ((∃ u ∈ upperHalf, polyQCombination g w u ≠ 0) → taylorCoeffMatrix K g w ≠ 0)

theorem polyQCombination_eq_sum {N δ : ℕ} (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) (u : ℂ) :
    polyQCombination g w u = ∑ i : Fin (δ + 1), u ^ (i : ℕ) * coeffCombination g w i (expTwoPiI u) := rfl

theorem expTwoPiI_nat_mul3 (k : ℕ) (u : ℂ) : expTwoPiI ((k : ℂ) * u) = expTwoPiI u ^ k := by
  unfold expTwoPiI
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

theorem taylorCoeffMatrix_zero {N δ : ℕ} (K : ℕ) (g : Fin N → ℂ → ℂ) :
    taylorCoeffMatrix K g (0 : Fin (δ + 1) → Fin N → ℂ) = 0 := by
  funext k i
  have h0 : coeffCombination g (0 : Fin (δ + 1) → Fin N → ℂ) i = 0 := by
    funext q
    simp [coeffCombination]
  simp only [taylorCoeffMatrix, h0, taylorCoeff, Pi.zero_apply]
  rw [iteratedDeriv_eq_iteratedFDeriv]
  simp

theorem taylorCoeffMatrix_example_ne_zero :
    taylorCoeffMatrix 0 (fun _ : Fin 1 => fun _ : ℂ => (1 : ℂ)) (fun _ _ => (1 : ℂ)) ≠ (0 : Fin 1 → Fin 1 → ℂ) := by
  intro h
  have h0 := congrFun (congrFun h 0) 0
  simp [taylorCoeffMatrix, coeffCombination, taylorCoeff] at h0

end

end ModularUnlikelyIntersections.A
