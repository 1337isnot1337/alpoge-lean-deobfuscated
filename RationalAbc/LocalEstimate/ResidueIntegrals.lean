import RationalAbc.LocalEstimate.ResidueBlocks
import RationalAbc.LocalEstimate.FiltrationApproximation

/-!
# Integrability of the finite jet test

Subtract the zero test before integrating over the threshold. Intersecting
with the jet space can only decrease lattice distance. For products the
distance is the sum of the coordinate distances. In each coordinate the
zero step is either top or bottom, so its distance from the given step
is the absolute centered value. This gives an integrable majorant even
when the given filtration is unbounded.
-/

open scoped NNReal
open MeasureTheory RationalAbcReading.LocalGeometry.LinearSystems
open LatticeFiltration ValuedLattice SubmoduleModel ValuedSpace
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.Pullback

open JetSteps GapFrame
variable {K : Type} [Field K] {M : ValuedSpace.{0} K} {m : ℕ}

private theorem product_value (A : Fin m → M.Sub Unit) :
    val (productSpace (M := M) A) = ∑ j, val (A j) := by
  have h : productSpace (M := M) A =
      (Sub.stack A).comap2 (selectionMatrix K (Equiv.punitProd (Fin m))) := by
    refine Sub.ext2 fun x => ?_
    rw [product_test, Sub.mem_comap_reindex, Sub.mem_pi]
    rfl
  change subspaceLength (M := M) (productSpace A) = ∑ j, subspaceLength (M := M) (A j)
  rw [h, length_comap_selection_equiv, length_stack]

private theorem product_rel (A B : Fin m → M.Sub Unit) :
    rel (productSpace (M := M) A) (productSpace B) = ∑ j, rel (A j) (B j) := by
  have h : productSpace (M := M) A ⊓ productSpace B =
      productSpace (M := M) (fun i => A i ⊓ B i) := by
    refine Sub.ext2 fun x => ?_
    simp only [Sub.mem_inf2, product_test]
    change _ ↔ ∀ i, x i ∈ slotSubspace (A i) ∧ x i ∈ slotSubspace (B i)
    exact forall_and.symm
  simp only [rel, h, product_value, Finset.sum_sub_distrib]

theorem product_distance (A B : Fin m → M.Sub Unit) :
    latticeDistance (productSpace (M := M) A) (productSpace B) =
      ∑ j, latticeDistance (A j) (B j) := by
  simp only [distance_eq_sum, product_rel, Finset.sum_add_distrib]

private theorem zero_distance (z : M.UnitFiltration) :
    Integrable fun a => latticeDistance (z.step a) ((0 : M.UnitFiltration).step a) := by
  refine (integrable_centered_inf_step ⊤ z).abs.congr (.of_forall fun a => ?_)
  dsimp only
  rw [top_inf_eq, step_zero]
  split
  · rw [abs_of_nonpos (sub_nonpos.2 (ValuedLattice.val_mono le_top)), neg_sub, valDist_of_le le_top]
  · rw [abs_of_nonneg (sub_nonneg.2 (by
      simpa only [CompleteValuedLattice.val_bot] using ValuedLattice.val_mono (bot_le : ⊥ ≤ z.step a))),
      valDist_comm, valDist_of_le bot_le, CompleteValuedLattice.val_bot]

private theorem test_anti (B : ∀ m : ℕ, M.Sub (Fin m)) (m : ℕ) (z : M.UnitFiltration) :
    Antitone (profile (tests B) m z) := by
  intro a b h
  let X := fun t : ℝ => productSpace (M := M) fun j : Fin m => z.step (t - j)
  change val (B m ⊓ X b) ≤ val (B m ⊓ X a)
  unfold X
  apply ValuedLattice.val_mono
  refine inf_le_inf_left _ fun x hx => product_test.2 fun j => ?_
  have le := z.anti (sub_le_sub_right h (j : ℝ))
  change (fun _ : Unit => x j) ∈ (z.step (a - j)).1
  exact le (product_test.1 hx j)

-- Project 11 · P.M17947 · lines 94–98, at z' = 0.
-- Here we use a sum of distances in place of the product filtration.
theorem integrable_tests (B : ∀ m : ℕ, M.Sub (Fin m)) (m : ℕ) (z : M.UnitFiltration) :
    Integrable fun a => profile (tests B) m z a - profile (tests B) m 0 a := by
  have bound := integrable_finsetSum (Finset.univ : Finset (Fin m))
    (fun j _ => (zero_distance z).comp_sub_right (j : ℝ))
  refine bound.mono' (((test_anti B m z).measurable.sub
    (test_anti B m 0).measurable).aestronglyMeasurable) (.of_forall fun a => ?_)
  let X := fun w : M.UnitFiltration => productSpace (M := M) fun j : Fin m => w.step (a - j)
  rw [Real.norm_eq_abs]
  change |val (B m ⊓ X z) - val (B m ⊓ X 0)| ≤ _
  rw [inf_comm (B m), inf_comm (B m)]
  exact (abs_val_sub_le_valDist _ _).trans
    ((distance_inf_right _ _ _).trans_eq (product_distance (M := M)
      (fun j : Fin m => z.step (a - j)) (fun j => (0 : M.UnitFiltration).step (a - j))))

-- Project 11 · P.M75561 · lines 75–81, with the limits supplied
theorem probe_eq_of_blocks {q : ℕ} (hq : 0 < q) {A B : ∀ m : ℕ, M.Sub (Fin m)}
    (block : ∀ m, A (q * m) = interleave (fun _ : Fin q => B m))
    {b a : M.UnitFiltration → ℝ} (base : ReadsProbe (tests B) b) (pull : ReadsProbe (tests A) a)
    (z : M.UnitFiltration) : a ((q : ℝ≥0) • z) = q * b z :=
  probe_eq hq (tests_split block) (integrable_tests B) base pull z

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.Pullback
