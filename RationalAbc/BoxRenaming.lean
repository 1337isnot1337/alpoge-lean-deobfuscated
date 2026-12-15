import RationalAbc.FiniteRenaming
import RationalAbc.FiniteBoxLaw

/-!
# Align two box samples on their common support

Reading edition of Alpöge–Anonymous–Claude, project 11. An optimal
permutation on the finite observation space lifts to a renaming of
the original product space. The inverse acts by precomposition.
-/

noncomputable section
namespace RationalAbcReading.Preliminary.ResidueSampling
namespace Coordinates

variable {I : Finset Index}

-- P.M75839:77–93, P.M85227:58–60. Apply the permutation only to coordinates in I.
def replaceValues (I : Finset Index) (e : Equiv.Perm (Values I)) (ω : Outcome) : Outcome :=
  fun n => if h : n ∈ I then e (read I ω) ⟨n, h⟩ else ω n

theorem read_replace (e : Equiv.Perm (Values I)) (ω : Outcome) :
    read I (replaceValues I e ω) = e (read I ω) :=
  funext fun n => dite_eq_left n.2

theorem replace_inverse (e : Equiv.Perm (Values I)) (ω : Outcome) :
    replaceValues I e.symm (replaceValues I e ω) = ω := by
  funext n
  by_cases hn : n ∈ I
  · rw [replaceValues, dite_eq_left hn, read_replace, e.symm_apply_apply]; rfl
  · rw [replaceValues, dite_eq_right hn, replaceValues, dite_eq_right hn]

def renameValues (I : Finset Index) (e : Equiv.Perm (Values I)) : Equiv.Perm Outcome where
  toFun := replaceValues I e
  invFun := replaceValues I e.symm
  left_inv := replace_inverse e
  right_inv := replace_inverse e.symm

theorem renameValues_supported (e : Equiv.Perm (Values I)) : Renaming (renameValues I e) I := by
  refine ⟨fun _ _ hn => dite_eq_right hn, fun ω ω' eq => ?_⟩
  exact (read_replace e ω).trans ((congrArg e eq).trans (read_replace e ω').symm)

-- P.M12605:70–85. A one-sided bound on all events suffices.
theorem align_local {Γ : Type} {Z Z' : Outcome → Γ}
    (h : DependsOn Z (I : Set Index)) (h' : DependsOn Z' (I : Set Index)) {ε : ℝ}
    (bound : ∀ S : Set Γ, probability (fun ω => Z ω ∈ S) - probability (fun ω => Z' ω ∈ S) ≤ ε) :
    ∃ g : Equiv.Perm Outcome, Renaming g I ∧ Renaming g.symm I ∧
      probability (fun ω => Z (g.symm ω) ≠ Z' ω) ≤ ε := by
  obtain ⟨e, S, he⟩ := match_by_permutation (fun x => Z (extend I x)) fun x => Z' (extend I x)
  let g := renameValues I e
  have hg : Renaming g I := renameValues_supported e
  have hi : Renaming g.symm I := renameValues_supported e.symm
  have dep : DependsOn (fun ω => Z ω ≠ Z' (g ω)) (I : Set Index) := by
    intro ω ω' eq
    have same := hg.2 ω ω' (funext fun n => eq n n.2)
    exact congrArg₂ (· ≠ ·) (h eq) (h' (fun n hn => congrFun same ⟨n, hn⟩))
  have move : (fun ω => Z (g.symm ω) ≠ Z' ω) = (fun ω => Z ω ≠ Z' (g ω)) ∘ g.symm :=
    funext fun ω => by simp
  have event : DependsOn (fun ω => Z ω ∈ S) (I : Set Index) := fun _ _ eq => congrArg (· ∈ S) (h eq)
  have event' : DependsOn (fun ω => Z' ω ∈ S) (I : Set Index) := fun _ _ eq => congrArg (· ∈ S) (h' eq)
  refine ⟨g, hg, hi, le_trans (le_of_eq ?_) (bound S)⟩
  rw [move, probability_rename ⟨I, dep⟩ hi, probability_eq_countOn dep,
    probability_eq_countOn event, probability_eq_countOn event']
  unfold countOn
  rw [← he]
  refine congrArg FiniteLaw.probability (funext fun x => ?_)
  have er : read I (g (extend I x)) = e x := (read_replace e _).trans (congrArg e (read_extend I _))
  change (Z (extend I x) ≠ Z' (g (extend I x))) = _
  rw [← extend_read h' (g _), er]

end Coordinates

-- P.M84161:222–227. Each box test contributes at most J⁻⁵.
theorem Experiment.align_box {X : Experiment} (h : X = Coordinates.experiment)
    {J z : ℝ} {L L' : X.Ω → ℤ} (a : X.BoxTest J z L) (b : X.BoxTest J z L') :
    ∃ r : Equiv.Perm X.Ω, Reindexes h r ∧ Reindexes h r.symm ∧
      X.probability (fun ω => L (r ω) ≠ L' ω) ≤ 2 * J⁻¹ ^ 5 := by
  subst X
  obtain ⟨I, e, f⟩ := Coordinates.common_support a.1 b.1
  obtain ⟨g, hg, hi, small⟩ := Coordinates.align_local e f (ε := 2 * J⁻¹ ^ 5) fun S => by
    have h₁ : |Coordinates.probability (fun ω => L ω ∈ S) - boxFraction z S| ≤ J⁻¹ ^ 5 := a.2 S
    have h₂ : |Coordinates.probability (fun ω => L' ω ∈ S) - boxFraction z S| ≤ J⁻¹ ^ 5 := b.2 S
    linarith [abs_sub_le_iff.1 h₁, abs_sub_le_iff.1 h₂]
  exact ⟨g.symm, ⟨g.symm, I, hi, rfl⟩, ⟨g, I, hg, rfl⟩, small⟩

end RationalAbcReading.Preliminary.ResidueSampling
