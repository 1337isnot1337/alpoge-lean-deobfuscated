import RationalAbc.BoxRenaming

/-!
# Matching equal sample laws exactly

Archive P.M12605:14–27. A local map reads a finite set of digits.
On a common support each digit tuple has the same mass by the product
measure calculation in `probability_eq_countOn`. Equal probabilities
therefore give equal fiber sizes. Combine bijections of the fibers
into one permutation and extend it by the identity off the support.

The convention follows P.M27058:27. A permutation acts on an observable
by precomposition with its inverse. The action here records the
permutation and the finite support explicitly.
-/

noncomputable section
namespace RationalAbcReading.Preliminary.ResidueSampling.Coordinates
variable {Γ : Type} {Z Z' : Outcome → Γ}

theorem align_equal_law {I : Finset Index}
    (h : DependsOn Z (I : Set Index)) (h' : DependsOn Z' (I : Set Index))
    (law : ∀ c, probability (fun ω => Z ω = c) = probability (fun ω => Z' ω = c)) :
    ∃ g : Equiv.Perm Outcome, Renaming g I ∧ Z ∘ g.symm = Z' := by
  classical
  let f := fun x : Values I => Z (extend I x)
  let f' := fun x : Values I => Z' (extend I x)
  have card (c : Γ) : Fintype.card {x // f x = c} = Fintype.card {x // f' x = c} := by
    have eq := law c
    have first : DependsOn (fun ω => Z ω = c) (I : Set Index) :=
      fun _ _ same => congrArg (· = c) (h same)
    have second : DependsOn (fun ω => Z' ω = c) (I : Set Index) :=
      fun _ _ same => congrArg (· = c) (h' same)
    rw [probability_eq_countOn first, probability_eq_countOn second, countOn, countOn,
      FiniteLaw.probability, FiniteLaw.probability,
      div_left_inj' (Nat.cast_ne_zero.2 Fintype.card_ne_zero), Nat.cast_inj] at eq
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact eq
  let fibers := fun c => Fintype.equivOfCardEq (card c)
  let e := Equiv.ofFiberEquiv (f := f) (g := f') fibers
  let g := renameValues I e
  refine ⟨g, renameValues_supported e, ?_⟩
  have swap (ω : Outcome) : Z' (g ω) = Z ω := by
    have read_g : read I (g ω) = e (read I ω) := read_replace e ω
    calc
      Z' (g ω) = Z' (extend I (read I (g ω))) := (extend_read h' _).symm
      _ = f' (e (read I ω)) := by rw [read_g]
      _ = f (read I ω) := Equiv.ofFiberEquiv_map (f := f) (g := f') fibers _
      _ = Z ω := extend_read h ω
  exact funext fun ω => by simpa using (swap (g.symm ω)).symm
/-- For a finite target, uniformity gives equality of every point mass. -/
theorem align_uniform [Fintype Γ] (h : Uniform Z) (h' : Uniform Z') :
    ∃ (g : Equiv.Perm Outcome) (I : Finset Index), Renaming g I ∧ Z ∘ g.symm = Z' := by
  obtain ⟨I, hI, hI'⟩ := common_support h.1 h'.1
  obtain ⟨g, hg, eq⟩ := align_equal_law hI hI' fun c => (h.2 c).trans (h'.2 c).symm
  exact ⟨g, I, hg, eq⟩

end RationalAbcReading.Preliminary.ResidueSampling.Coordinates
