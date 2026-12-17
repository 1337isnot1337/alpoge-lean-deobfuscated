/- Reading edition
Splits modular coordinates `X` into residues `F₀` modulo `m` and quotients `Q` in
`Fin (q / m)`, preserving joint `Uniform2` uniformity with `T` and bounding each
reconstruction failure probability by `m / q`. Despite its name,
`exists_nondegenerate_digit_split` concerns `Uniform2` uniformity, not a separate
nondegeneracy condition. The imported `nondegenerate_pair_iff` and
`Locality.nondegenerate_comp_equiv` carry the same naming for `Uniform2` statements.
-/

module

public import P.PrimeCoordinates.F.FiniteSampleProbabilityAndBlocksPart2
public import P.ZeroEstimates.B.BalancedSplittingIntoResiduesAndQuotients

@[expose] public section

noncomputable section

namespace ZetaTheory.GridApproximation

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

theorem exists_nondegenerate_digit_split {ι Θ D : Type} [Fintype ι] [DecidableEq ι] [Fintype Θ] [Fintype D] [DecidableEq D]
    {q m : ℕ} [NeZero q] [NeZero m] (hm : m ≤ q) {X : ι → SampleDomain → D → ZMod q} {T : SampleDomain → Θ}
    (hU : Uniform2 (pair2 (fun o x => X x o) T)) :
    ∃ (F₀ : ι → SampleDomain → D → ZMod m) (Q : ι → SampleDomain → D → Fin (q / m)),
      Uniform2 (pair2 (pair2 (fun o x => F₀ x o) fun o x => Q x o) T) ∧
      ∀ x j, prob (fun o => (((X x o j).val : ℕ) : ℤ) ≠ (((F₀ x o j).val : ℕ) : ℤ) + (m : ℤ) * ((Q x o j : ℕ) : ℤ)) ≤
        (m : ℝ) / q := by
  classical
  obtain ⟨hX, hT, hIndepXT⟩ := nondegenerate_pair_iff.1 hU
  have hX' : Uniform2 fun o (α : ι × D) => X α.1 o α.2 :=
    Locality.nondegenerate_comp_equiv hX (Equiv.curry ι D (ZMod q)).symm
  have hIndepUncurried : Indep (fun o (α : ι × D) => X α.1 o α.2) T :=
    hIndepXT.mono (fun o o' h => by
      funext α
      exact congrFun (congrFun h α.1) α.2) (Locality.factors_through_self T)
  obtain ⟨E, auxFamily, hUniformPair, hind, hb⟩ := ZeroEstimates.exists_independent_residue_decoder (σ := ι × D) (q := fun _ => q)
    (X := fun α o => X α.1 o α.2) hX' hT.1 hIndepUncurried (m := m) (fun _ => hm)
  let e : ((ι × D) → ZMod m × Fin (q / m)) ≃ (ι → D → ZMod m) × (ι → D → Fin (q / m)) :=
    { toFun := fun g => (fun x j => (g (x, j)).1, fun x j => (g (x, j)).2)
      invFun := fun p α => (p.1 α.1 α.2, p.2 α.1 α.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hUniformPairFamily : Uniform2 (pair2 (fun o x j => E (x, j) o) fun o x j => auxFamily (x, j) o) :=
    Locality.nondegenerate_comp_equiv hUniformPair e
  have hPairIndepT2 : Indep (pair2 (fun o x j => E (x, j) o) fun o x j => auxFamily (x, j) o) T := by
    refine hind.mono (fun o o' h => ?_) (Locality.factors_through_self T)
    have h1 : (fun α => E α o) = fun α => E α o' := congrArg (fun p => p.2.1) h
    have h2 : (fun α => auxFamily α o) = fun α => auxFamily α o' := congrArg (fun p => p.2.2) h
    simp only [pair2, Prod.mk.injEq]
    exact ⟨funext fun x => funext fun j => congrFun h1 (x, j), funext fun x => funext fun j => congrFun h2 (x, j)⟩
  refine ⟨fun x o j => E (x, j) o, fun x o j => auxFamily (x, j) o, nondegenerate_pair_iff.2 ⟨hUniformPairFamily, hT, hPairIndepT2⟩, fun x j => ?_⟩
  exact hb (x, j)

end ZetaTheory.GridApproximation
