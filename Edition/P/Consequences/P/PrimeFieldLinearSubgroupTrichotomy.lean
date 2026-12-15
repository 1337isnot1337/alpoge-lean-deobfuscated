/- Reading edition
Shows that a subgroup of GL2(𝔽ₚ) contains SL2, has order prime to p and projective order
at most 60, or preserves a nonzero traceless matrix line under conjugation.
-/

module

public import P.Consequences.I.InvariantLineOrSpecialLinearSubgroup
public import P.Consequences.B.BorelSubgroupTracelessTwist
public import P.Consequences.C.CoprimeGL2SubgroupDichotomy

@[expose] public section

namespace ArithmeticResults

open scoped MatrixGroups

theorem gl2_prime_field_subgroup_trichotomy (p : ℕ) [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod p))) :
    (∀ s : SL(2, ZMod p), (s : GL (Fin 2) (ZMod p)) ∈ G) ∨
    (¬ p ∣ Nat.card G ∧ (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ≤ 60) ∨
    ∃ ψ : Matrix (Fin 2) (Fin 2) (ZMod p), ψ ≠ 0 ∧ ψ.trace = 0 ∧
      ∀ g ∈ G, ∃ c : ZMod p, (g : Matrix (Fin 2) (Fin 2) (ZMod p)) * ψ = c • (ψ * g) := by
  by_cases hp : p ∣ Nat.card G
  · rcases invariant_line_or_contains_SL2 G hp with hWitness | hSL
    · exact Or.inr (Or.inr (exists_traceless_twisted_commuting_of_eigenvector hWitness))
    · exact Or.inl hSL
  · rcases coprime_gl2_subgroup_cartan_or_exceptional p G hp with ⟨J, hIndexJ, hDetAux4, hcomm⟩ | ⟨hidx, -⟩
    · refine Or.inr (Or.inr ⟨J, fun h => hDetAux4 (by simp [h]), hIndexJ, fun g hg => ?_⟩)
      rcases hcomm g hg with h | h
      · exact ⟨1, by rw [one_smul]; exact h⟩
      · exact ⟨-1, by rw [neg_one_smul]; exact h⟩
    · refine Or.inr (Or.inl ⟨hp, ?_⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hidx
      omega

end ArithmeticResults
