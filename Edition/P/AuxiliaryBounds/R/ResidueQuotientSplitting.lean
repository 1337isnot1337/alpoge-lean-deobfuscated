/- Reading edition
Proves a union bound for probabilities, an integer lift decomposition into residue and
quotient parts, and the existence of an independent residue-quotient splitting failing
only with small probability.
-/

module
public import P.ZeroEstimates.M.ModularBasisEvaluationMap
public import P.AuxiliaryBounds.D.DigitSplittingIndependentLift

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroEstimates.Field.ResidueSplit
open AuxiliaryTheory PrimeCoordinates

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

theorem prob_exists_le_sum4 {ι : Type} (s : Finset ι) (A : ι → SampleDomain → Prop) :
    prob (fun o => ∃ j ∈ s, A j o) ≤ ∑ j ∈ s, prob (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (FiniteProbability.prob_eq_zero_of_impossible fun _ ⟨_, hj, _⟩ => by simp at hj).le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (FiniteProbability.event_measure_le_add_of_imp_or (B := A a) (C := fun o => ∃ j ∈ s, A j o) ?_).trans (by linarith)
    intro o h1 h2 h3
    obtain ⟨j, hj, hA⟩ := h3
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact h1 hA
    · exact h2 ⟨j, hj, hA⟩

theorem integerLift_eq_add_smul (b : Module.Basis D ℤ O) {q : ℕ} (x : ResidueVector D q) (y : ResidueVector D m) (c : D → ℕ)
    (h : ∀ j, ((x j).val : ℤ) = ((y j).val : ℤ) + (m : ℤ) * (c j : ℤ)) :
    lift2 b x = lift2 b y + (m : ℤ) • ∑ j, ((c j : ℕ) : ℤ) • b j := by
  simp only [ZeroEstimates.Field.lift2, h, add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul]

theorem exists_residue_quotient_split {σ : Type} [Fintype σ] [DecidableEq σ] [NeZero m] (b : σ → Module.Basis D ℤ O)
    {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → SampleDomain → ResidueVector D (q α)} (hX : Uniform2 fun o α => X α o)
    {Δ : Type} {Z : SampleDomain → Δ} (hDataZ : Loc Z) (hXZ : Indep (fun o α => X α o) Z) (hm : ∀ α, m ≤ q α) :
    ∃ (F : σ → SampleDomain → ResidueVector D m) (Q : (α : σ) → SampleDomain → (D → Fin (q α / m))),
      Uniform2 (fun o α => (F α o, Q α o)) ∧
        Indep (fun o => ((fun α => X α o), (fun α => F α o), (fun α => Q α o))) Z ∧
        ∀ α, prob (fun o => lift2 (b α) (X α o) ≠
          lift2 (b α) (F α o) + (m : ℤ) • ∑ j, ((Q α o j : ℕ) : ℤ) • b α j) ≤
            Fintype.card D * (m : ℝ) / q α := by
  classical
  haveI : ∀ p : σ × D, NeZero (q p.1) := fun p => inferInstance
  let X' : (p : σ × D) → SampleDomain → ZMod (q p.1) := fun p o => X p.1 o p.2
  let e : ((α : σ) → ResidueVector D (q α)) ≃ ((p : σ × D) → ZMod (q p.1)) :=
    { toFun := fun f p => f p.1 p.2
      invFun := fun g α j => g (α, j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hX' : Uniform2 fun o p => X' p o := Locality.nondegenerate_comp_equiv hX e
  have hIndepXPrimeZ : Indep (fun o p => X' p o) Z := by
    refine FiniteProbability.indep_of_determined_left hXZ ?_
    intro o o' h
    funext p
    exact congrFun (congrFun h p.1) p.2
  obtain ⟨E, Q, hU, hI, hE⟩ := exists_independent_residue_decoder (q := fun p : σ × D => q p.1) hX' hDataZ hIndepXPrimeZ (m := m)
    (fun p => hm p.1)
  let e' : ((p : σ × D) → ZMod m × Fin (q p.1 / m)) ≃ ((α : σ) → ResidueVector D m × (D → Fin (q α / m))) :=
    { toFun := fun g α => (fun j => (g (α, j)).1, fun j => (g (α, j)).2)
      invFun := fun f p => ((f p.1).1 p.2, (f p.1).2 p.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨fun α o j => E (α, j) o, fun α o j => Q (α, j) o, ?_, ?_, ?_⟩
  · exact Locality.nondegenerate_comp_equiv hU e'
  · refine FiniteProbability.indep_of_determined_left hI ?_
    intro o o' h
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · funext α j
      exact congrFun h1 (α, j)
    · funext α j
      exact congrFun h2 (α, j)
    · funext α j
      exact congrFun h3 (α, j)
  · intro α
    have hsub : ∀ o, lift2 (b α) (X α o) ≠
        lift2 (b α) (fun j => E (α, j) o) + (m : ℤ) • ∑ j, (((Q (α, j) o : Fin (q α / m)) : ℕ) : ℤ) • b α j →
        ∃ j ∈ (Finset.univ : Finset D), AuxiliaryTheory.PrimeCoordinates.lift2 (X' (α, j)) o ≠
          AuxiliaryTheory.PrimeCoordinates.lift2 (E (α, j)) o + (m : ℤ) * (((Q (α, j) o : Fin (q α / m)) : ℕ) : ℤ) := by
      intro o hO
      by_contra imported_bound_spec
      push_neg at imported_bound_spec
      exact hO (integerLift_eq_add_smul (b α) (X α o) (fun j => E (α, j) o) (fun j => (Q (α, j) o : ℕ))
        (fun j => imported_bound_spec j (Finset.mem_univ j)))
    calc _ ≤ _ := FiniteProbability.prob_mono hsub
      _ ≤ ∑ j : D, prob (fun o => AuxiliaryTheory.PrimeCoordinates.lift2 (X' (α, j)) o ≠
            AuxiliaryTheory.PrimeCoordinates.lift2 (E (α, j)) o + (m : ℤ) * (((Q (α, j) o : Fin (q α / m)) : ℕ) : ℤ)) :=
          prob_exists_le_sum4 _ _
      _ ≤ ∑ _j : D, (m : ℝ) / q α := Finset.sum_le_sum fun j _ => hE (α, j)
      _ = Fintype.card D * (m : ℝ) / q α := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

end ZeroEstimates.Field.ResidueSplit
