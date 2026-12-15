/- Reading edition
Shows that for small parameters relative to p there is a nonzero homogeneous bivariate
polynomial of bounded degree whose Frobenius lift lies in the auxiliary product space.
-/

module
public import P.CoordinateModels.N.NonzeroAuxiliaryPolynomialExistencePart2
public import P.CoordinateModels.F.FrobeniusDepthReductionAndDerivativeIdeals

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials
open MvPolynomial

theorem exists_homogeneous_frobenius_lift_mem : ∃ s₀ : ℕ, ∀ l : ℕ, ∃ m κ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [Infinite K] [CharP K p] (r : ℕ), r < p → κ < p → ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ),
      h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      wittFrobeniusSubstitution p _ K h ∈ auxiliaryProductSpace p K m r l (8 * (m + 1) ^ 2 : ℕ) s₀ δ := by
  obtain ⟨s, hs⟩ := exists_nonzero_auxiliary_poly
  refine ⟨s + 1, fun l => ?_⟩
  obtain ⟨m, hm⟩ := hs l
  have hOneLe : ∀ i : Fin 2, 1 ≤ constantDepth 2 (m + 1) i := fun _ => Nat.succ_pos m
  obtain ⟨κ, hκ⟩ := exists_bounded_homogeneous_lift (2 * m) (2 * (8 * (m + 1) ^ 2 * (l + s)))
  refine ⟨m, κ, fun p _ K _ _ _ r hr hRBound => ?_⟩
  obtain ⟨P, hP0, hP⟩ := hm p K r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨Q, γ, hQProp, hQ, hQBound⟩ := exists_nonzero_homogeneous_auxiliary hP hP0
  have hγ : γ ≤ ((2 * (8 * (m + 1) ^ 2 * (l + s)) : ℕ) : ℝ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 hQProp
    have hle := mem_weightAtMost_iff.1 (auxiliary_space_le_weight_le hQ) a ha
    have heq := mem_exactWeight_iff.1 hQBound a ha
    push_cast at hle ⊢
    linarith
  obtain ⟨h, δ, hHProp, hh, hδ, hI⟩ :=
    hκ p hRBound K (Fin 2) (constantDepth 2 (m + 1)) Q γ hOneLe (by simp) hQProp hQBound hγ
  refine ⟨h, δ, hHProp, hh, hδ, Submodule.span_mono ?_ (mem_span_derivative_products hQBound (homogeneous_lift_exactWeight hOneLe hh) hI)⟩
  rintro _ ⟨I, hIc, A, hA, rfl⟩
  have hI' : 2 * (m + 1) * indexWeight p 1 I ≤ ((8 * (m + 1) ^ 2 : ℕ) : ℝ) := by
    push_cast at hIc ⊢
    have hm0 : (0 : ℝ) ≤ 2 * (m + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hIc hm0]
  have hD := diff_mem_auxiliary_space hQ hI'
  exact ⟨_, by exact_mod_cast hD, A, hA, rfl⟩

end AuxiliaryTheory.CoordinateModels.WittPolynomials
