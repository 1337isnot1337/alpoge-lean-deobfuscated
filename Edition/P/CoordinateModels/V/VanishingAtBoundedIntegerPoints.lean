/- Reading edition
Shows that for large primes, a weight-bounded polynomial vanishing to high order at all
small integer Witt points is zero, and transfers such vanishing to all integer points.
-/

module
public import P.CoordinateModels.W.WittWeightFiltrationsAndTruncatedDuality
public import Q.SpecialSubvarieties.L.LowWeightPolynomialsUseBaseVariables
import P.CoordinateModels.W.WittDegreeBoundsUnderPolynomialEvaluation

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials
open MvPolynomial

theorem exists_grid_bound_for_vanishing (d n M : ℕ) : ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime], B < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : CoordPolynomial K fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ weightAtMost p _ K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → Q ∈ translatedWeightAbove _ K (integerWittPoint p K ω) 1 θ) → Q = 0 :=
  FiltrationTransfer.exists_bounded_coeffs_det_ne_zero d n M

theorem exists_combination_of_coefficients (d n M : ℕ) : ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime], B < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : CoordPolynomial K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈ weightAtMost p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) →
        Q ∈ translatedWeightAbove dep K (integerWittPoint p K fun l => eval ω (Ξ l)) (indicatorWeight2 T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ translatedWeightAbove dep K (integerWittPoint p K fun l => eval z (Ξ l)) (indicatorWeight2 T) θ' := by
  obtain ⟨B, hB⟩ := FiltrationTransfer.exists_bounded_coeffs_det_ne_zero d n M
  refine ⟨B, fun p _ hPCondition K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn hTCondition hθ hN hQ hω z =>
    mem_vanishing_iff_ev_diff_eq_zero.2 fun I hI => ?_⟩
  have hT : ∀ l, indicatorWeight2 T l ≤ (1 : ι → ℝ) l := fun l => by unfold indicatorWeight2; split_ifs <;> norm_num
  have hR : D p K I Q ∈ weightAtMost p dep K 1 N := mem_weightAtMost_iff.2 fun a ha => by
    have := mem_weightAtMost_iff.1 (deriv_mem_weightedDegLe I hQ) a ha
    linarith [indexWeight_nonneg (p := p) (ω := (1 : ι → ℝ)) (fun _ => zero_le_one) I]
  have hBoundedOmega : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) →
      D p K I Q ∈ translatedWeightAbove dep K (integerWittPoint p K fun l => eval ω (Ξ l)) 1 θ := fun ω h => by
    refine mem_vanishing_iff_ev_diff_eq_zero.2 fun J hJ => ?_
    refine mem_vanishing_iff_ev_diff_eq_zero.1 (diff_mem_vanishing_space I (hω ω h)) J ?_
    linarith [indexWeight_mono (p := p) hT J]
  have h0 := hB p hPCondition K (e₀ * N) θ _ hθ hN (FiltrationTransfer.substitution_weightAtMost hn hTCondition hR)
    fun ω h => FiltrationTransfer.substitution_translatedWeightAbove hn ω (hBoundedOmega ω h)
  rw [← FiltrationTransfer.ev_substitution_integer hn z, h0, map_zero]

end AuxiliaryTheory.CoordinateModels.WittPolynomials
