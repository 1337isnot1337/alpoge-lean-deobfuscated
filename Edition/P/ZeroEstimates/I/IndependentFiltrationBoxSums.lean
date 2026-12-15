/- Reading edition
Shows that for centered filtrations fixed by mutually independent coordinate stabilizers,
squared distances and Gram pairings add and box sums distribute coordinatewise.
-/

module
public import P.ZeroEstimates.P.PathApproximationBoxSumsAndReductions
import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

theorem independent_boxSum_identities (A : ArithmeticModel) {σ : Type} [Fintype σ] {Γ : σ → Type} {coords4 : ∀ α, SampleDomain → Γ α} (h : mutuallyIndep coords4)
    {x x' : σ → A.M.F} (hx : ∀ α, Invariant2 (coords4 α) (x α) ∧ (x α).mean2 = 0)
    (hx' : ∀ α, Invariant2 (coords4 α) (x' α) ∧ (x' α).mean2 = 0) :
    dist (coneSum Finset.univ x) (coneSum Finset.univ x') ^ 2 = ∑ α, dist (x α) (x' α) ^ 2 ∧
      pairing2 (coneSum Finset.univ x) (coneSum Finset.univ x') = ∑ α, pairing2 (x α) (x' α) ∧
      coneSum Finset.univ x ⊞₂ coneSum Finset.univ x' = coneSum Finset.univ fun α => x α ⊞₂ x' α := by
  have hcone : ∀ α, IsBoxCone {y : A.M.F | Invariant2 (coords4 α) y ∧ y.mean2 = 0} := by
    intro α
    refine ⟨⟨fun g _ => action_zero g, Filtration2.first_moment_eq_zero2⟩, ?_, ?_⟩
    · rintro c y ⟨hy, hm⟩
      refine ⟨fun g hg => ?_, ?_⟩
      · rw [smul_comm, hy g hg]
      · rw [Filtration2.degree_smul, hm, mul_zero]
    · rintro y ⟨hy, hm⟩ z ⟨hz, hz'⟩
      refine ⟨fun g hg => ?_, ?_⟩
      · rw [smul_box2, hy g hg, hz g hg]
      · rw [Filtration2.degree_box, hm, hz', add_zero]
  have hN : ∀ α, ∀ y ∈ {y : A.M.F | Invariant2 (coords4 α) y ∧ y.mean2 = 0}, InFixedPolar y ∧ Invariant2 (coords4 α) y :=
    fun α y hy => ⟨polar_of_firstMoment_eq_zero hy.2, hy.1⟩
  have h0 : Invariant2 (fun _ : SampleDomain => ()) (0 : A.M.F) := fun g _ => action_zero g
  obtain ⟨-, hd, hip, hFinalBound⟩ := indep_sum_with_extra_factor (W := A.toEquivariantModel) h (FiniteProbability.indep_const_unit (Loc.stack h.1)) hcone hN hx hx' h0 h0
  simp only [box_zero, dist_self, inner_zero_right2] at hd hip
  exact ⟨by simpa using hd, by simpa using hip, hFinalBound⟩

end ZeroEstimates
