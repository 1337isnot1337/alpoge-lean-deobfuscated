import RationalAbc.LocalEstimate.ShearPowers
import RationalAbc.LocalEstimate.OppositeDirections
import RationalAbc.LocalEstimate.GridInputs

/-!
# A small stable subspace containing both weight tails

Apply the lower shear of parameter one to the upper tail. Take the
join of its projections to each weight. Over an infinite field we can
exchange the shears and start from the lower tail instead. By the
divided-power calculation in ShearPowers, the result is stable under
both shear coefficient families and the projections. Bound 2N middle
weights separately. Tail symmetry also uses infinitude via swap_cut.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Filter Topology Matrix
open RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel Coordinates.GaussianGrid ValuedSpace
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.WeightAction

open GapFrame ProjectiveScore
variable {K : Type} [Field K] {M : ValuedSpace.{0} K}
  {P : IntegerResolution M}
  {ρ : SpecialLinearGroup (Fin 2) K →* M.toSubmoduleModel.endomorphismAlgebraˣ}

-- Project 11 · P.M38698 · lines 14–22
private theorem length_join_le {J : Type} (s : Finset J) (F : J → M.Sub Unit) {c : ℝ}
    (h : ∀ j, subspaceLength (F j) ≤ c) : subspaceLength (s.sup F) ≤ s.card * c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dim_bot]
  | insert j s hj ih =>
    rw [Finset.sup_insert, Finset.card_insert_of_notMem hj]
    push_cast
    linarith [length_sup_le (F j) (s.sup F), h j]

-- Project 11 · P.M38698 · line 27
def tailSpace (P : IntegerResolution M)
    (ρ : SpecialLinearGroup (Fin 2) K →* M.toSubmoduleModel.endomorphismAlgebraˣ)
    (N : ℕ) : M.Sub Unit :=
  ⨆ i, ((P.atLeast N).mapEnd (ρ (lower 1)).1).mapEnd (P.π i)

variable (A : WeightAction P ρ) (N : ℕ)
include A

-- Project 11 · P.M38698 · line 29
theorem tailSpace_down :
    tailSpace P ρ N = ⨆ l ∈ Set.Ici (N : ℤ), ⨆ m, operatorImage (A.down m * P.π l) := by
  rw [tailSpace, P.atLeast_eq_image]
  exact A.downShear.generated _

variable [Infinite K]

/-- P.M33961 line 31, field join. The sheared tails agree because
both frames send the reference line to the line through (1,1). -/
theorem join_at_one (k : ℤ) :
    (P.atLeast k).mapEnd (ρ (lower 1)).1 = (P.below (-k)).mapEnd (ρ (upper 1)).1 := by
  let g := upper (1 : K) * targetFrame (K := K) OnePoint.infty
  have ratio_one : ratio (g 0 0) (g 1 0) = ((1 : K) : OnePoint K) := by
    let A : Matrix (Fin 2) (Fin 2) K := !![1, 1; 0, 1] * !![0, -1; 1, 0]
    change ratio (A 0 0) (A 1 0) = _; simp [A, ratio]
  have h := A.direction (weightDirection P ρ) weightDirection_step g (k + 1 / 2)
  rw [ratio_one, weightDirection_step, add_sub_cancel_right, Int.ceil_intCast] at h
  unfold g at h
  rw [map_mul, Units.val_mul, Sub.mapEnd_mul, A.swap_cut] at h
  exact h

-- Project 11 · P.M38698 · lines 31–42
theorem tailSpace_up :
    tailSpace P ρ N = ⨆ l ∈ Set.Iio (-N : ℤ), ⨆ m, operatorImage (A.up m * P.π l) := by
  rw [tailSpace, A.join_at_one, P.below_eq_image]
  exact A.upShear.generated _

theorem tailSpace_admissible : A.Admissible (tailSpace P ρ N) := by
  refine ⟨fun i => ?_, fun l => ⟨?_, ?_⟩⟩
  · rw [A.tailSpace_down]
    exact (A.downShear.generated_stable _).1 i
  · rw [A.tailSpace_down]
    exact (A.downShear.generated_stable _).2 l
  rw [A.tailSpace_up]
  exact (A.upShear.generated_stable _).2 l

-- Project 11 · P.M38698 · lines 44–54
omit [Infinite K] in
theorem upper_tail_le : P.atLeast N ≤ tailSpace P ρ N := by
  rw [A.tailSpace_down]
  exact iSup₂_mono fun l _ => le_iSup_of_le 0 (by rw [A.downShear.zero, one_mul])

theorem lower_tail_le : P.below (-N) ≤ tailSpace P ρ N := by
  rw [A.tailSpace_up]
  exact iSup₂_mono fun l _ => le_iSup_of_le 0 (by rw [A.upShear.zero, one_mul])

theorem tail_lengths (i : ℤ) : subspaceLength (P.below (-i)) = subspaceLength (P.atLeast i) := by
  rw [← A.swap_cut, length_mapEnd_unit]

-- Project 11 · P.M38698 · lines 56–71
theorem tailSpace_length :
    subspaceLength (tailSpace P ρ N) ≤ (2 * N + 2) * subspaceLength (P.atLeast N) := by
  let F : ℤ → M.Sub Unit := fun i => ((P.atLeast N).mapEnd (ρ (lower 1)).1).mapEnd (P.π i)
  have bound : tailSpace P ρ N ≤ P.atLeast N ⊔ P.below (-N) ⊔ (Finset.Ico (-N : ℤ) N).sup F := by
    refine iSup_le fun i => ?_
    have im : F i ≤ operatorImage (P.π i) := Sub.mapEnd_mono _ le_top
    rcases le_or_gt (N : ℤ) i with high | hi
    · exact le_sup_of_le_left (le_sup_of_le_left (im.trans (P.image_le_atLeast high)))
    rcases lt_or_ge i (-N : ℤ) with low | lo
    · exact le_sup_of_le_left (le_sup_of_le_right (im.trans (P.image_le_below low)))
    exact le_sup_of_le_right (Finset.le_sup (f := F) (Finset.mem_Ico.2 ⟨lo, hi⟩))
  have middle := length_join_le (Finset.Ico (-N : ℤ) N) F fun i =>
    (length_mapEnd_le _ _).trans (length_mapEnd_le _ _)
  rw [Int.card_Ico, show (N - -N : ℤ).toNat = 2 * N by omega] at middle
  push_cast at middle
  linarith [length_mono bound, length_sup_le (P.atLeast N ⊔ P.below (-N)) ((Finset.Ico (-N : ℤ) N).sup F),
    length_sup_le (P.atLeast N) (P.below (-N)), A.tail_lengths N]

-- Project 11 · P.M38698 · lines 73–79
theorem tailSpace_small {ε : ℝ} (hε : 0 < ε) :
    ∃ N, subspaceLength (tailSpace P ρ N) ≤ ε := by
  obtain ⟨n, hn, h⟩ := ((eventually_ge_atTop 1).and
    (P.tendsto_mul_length_atLeast.eventually (eventually_le_nhds (show (0 : ℝ) < ε / 4 by positivity)))).exists
  have one : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have nonneg := length_nonneg (P.atLeast n)
  exact ⟨n, by nlinarith [A.tailSpace_length n]⟩

-- Project 11 · P.M83922 · lines 23–26
theorem small_stable_tails {ε : ℝ} (hε : 0 < ε) :
    ∃ (O : M.Sub Unit) (n : ℕ), A.Admissible O ∧ subspaceLength O ≤ ε ∧
      P.atLeast n ≤ O ∧ P.below (-n) ≤ O := by
  obtain ⟨n, h⟩ := A.tailSpace_small hε
  exact ⟨_, n, A.tailSpace_admissible n, h, A.upper_tail_le n, A.lower_tail_le n⟩

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.WeightAction
