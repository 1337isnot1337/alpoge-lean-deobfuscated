/- Reading edition
Finds s₀ and, for each l, some m and κ. For every prime p > max(r, κ) and
infinite field K of characteristic p, a nonzero homogeneous binary polynomial of
degree δ ≤ κ then has wittFrobeniusSubstitution in auxiliaryProductSpace.
-/

module
public import P.CoordinateModels.N.NonzeroAuxiliaryPolynomialExistence
public import P.CoordinateModels.F.FrobeniusDescentForWittPolynomials

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials
open MvPolynomial

theorem exists_homogeneous_frobenius_lift_mem : ∃ s₀ : ℕ, ∀ l : ℕ, ∃ m κ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K]
    [CharP K p] (r : ℕ), r < p → κ < p → ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      wittFrobeniusSubstitution p _ K h ∈ auxiliaryProductSpace p K m r l (8 * (m + 1) ^ 2 : ℕ) s₀ δ := by
  obtain ⟨s₀, hs⟩ := exists_nonzero_auxiliary_poly
  refine ⟨s₀ + 1, fun l => ?_⟩
  obtain ⟨m, hm⟩ := hs l
  obtain ⟨κ, hκ⟩ := exists_bounded_homogeneous_lift (2 * m) (2 * (8 * (m + 1) ^ 2 * (l + s₀)))
  refine ⟨m, κ, fun p _ K _ _ _ r hr hp => ?_⟩
  obtain ⟨P, hP0, hP⟩ := hm p K r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := exists_nonzero_homogeneous_auxiliary hP hP0
  have hGammaBound : γ ≤ (2 * (8 * (m + 1) ^ 2 * (l + s₀)) : ℕ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := mem_weightAtMost_iff.1 (auxiliary_space_le_weight_le h1) a ha
    rw [mem_exactWeight_iff.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  obtain ⟨h, δ, hhNeZero, hh, hδ, hI⟩ := hκ p hp K (Fin 2) (constantDepth 2 (m + 1)) P₁ γ (fun _ => Nat.succ_pos m)
    (by simp) h0 hγ hGammaBound
  refine ⟨h, δ, hhNeZero, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (mem_span_derivative_products hγ (homogeneous_lift_exactWeight (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hI, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have := diff_mem_auxiliary_space h1 (I := I) (by
    push_cast at hI ⊢
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith)
  simpa using this

end AuxiliaryTheory.CoordinateModels.WittPolynomials
