/- Reading edition
Shows that conditional entropy is unchanged when conditioning variables determine each
other or when the measured variables determine each other given the conditioning variable.
-/

module
public import P.Consequences.S.SumProductProofArchitecture
public import P.Consequences.U.UniformEntropySubsetDecomposition

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.ConditionalEntropyDetermination
open Finset Real

variable {Ω α α' β γ : Type}

theorem cond_entropy_eq_of_mutual_condition (hL : EntropyBasics) {μ : FiniteDistribution Ω} (hμ : μ.IsProbability) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) (hZ3 : μ.IsDeterminedBy Y Z) (hScaledBound12 : μ.IsDeterminedBy Z Y) : μ.condEntropy X Y = μ.condEntropy X Z :=
  le_antisymm ((hL μ X Z Y hμ).2.2.2.1 hZ3) ((hL μ X Y Z hμ).2.2.2.1 hScaledBound12)

theorem cond_entropy_pair_swap (μ : FiniteDistribution Ω) (X : Ω → α) (X' : Ω → α') (Y : Ω → β) :
    μ.condEntropy (fun ω => (X ω, X' ω)) Y = μ.condEntropy (fun ω => (X' ω, X ω)) Y := by
  unfold FiniteDistribution.condEntropy
  congr 1
  exact (UniformSubsetEntropy.partition_entropy_comp_injective3 μ (fun ω => ((X' ω, X ω), Y ω))
    (f := fun p : (α' × α) × β => ((p.1.2, p.1.1), p.2)) fun p q h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Prod.ext h.1.2 h.1.1) h.2)

theorem cond_entropy_eq_of_mutual_given (hL : EntropyBasics) {μ : FiniteDistribution Ω} (hμ : μ.IsProbability) (X : Ω → α) (X' : Ω → α')
    (Y : Ω → β) (h₁ : μ.IsDeterminedBy (fun ω => (Y ω, X ω)) X') (h₂ : μ.IsDeterminedBy (fun ω => (Y ω, X' ω)) X) :
    μ.condEntropy X Y = μ.condEntropy X' Y := by
  have e₁ := (hL μ X Y X' hμ).2.2.2.2.2
  have e₂ := (hL μ X' Y X hμ).2.2.2.2.2
  have z₂ : μ.condEntropy X (fun ω => (Y ω, X' ω)) = 0 := (hL μ X (fun ω => (Y ω, X' ω)) X hμ).2.2.2.2.1 h₂
  have z₁ : μ.condEntropy X' (fun ω => (Y ω, X ω)) = 0 := (hL μ X' (fun ω => (Y ω, X ω)) X' hμ).2.2.2.2.1 h₁
  have hs := cond_entropy_pair_swap μ X X' Y
  linarith

end ArithmeticResults.SumProduct2.ConditionalEntropyDetermination
