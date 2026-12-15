import RationalAbc.LocalEstimate.SectionDivision
import RationalAbc.LocalEstimate.SectionCuts

/-!
# The dimension jump at a finite query

Project 11, the affine case of P.M49581:78–82 and P.M64247:42–45.
In the basis at q, multiplication by X−q inserts an initial zero.
Thus it identifies the shorter space with the kernel of evaluation,
before any constraints. Division at each node (all distinct from q) carries
the constraints back to those of the shorter space. Rank-nullity
now calculates the length of the evaluated space as a difference.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
open LinearSystems LinearSystems.ValuedSpace LinearSystems.SubmoduleModel.Sub Polynomial
open Preliminary.Exchange.ProjectiveInterpolation
open JetSteps

variable {K : Type} [Field K] {M : ValuedSpace.{0} K} {W : Type} [AddCommGroup W]
  [Module K W] {e k : ℕ}

private theorem expand_basis (q : ℤ) (x : Fin e → W) :
    ∃ u, matrixAction W (changeMatrix (nodeMatrix ((q : K) : OnePoint K)) e) u = x := by
  refine ⟨matrixAction W (localMatrix K q e) x, ?_⟩
  rw [← matrixAction_mul_apply, (local_inverse (K := K) q e).2, matrixAction_one_apply]

private theorem shift_zero (u : Fin e → W) :
    matrixAction W (bidiagonal (0 : K) e) u 0 = 0 := by
  rw [bidiagonal_apply]
  simp

private theorem shift_succ (u : Fin e → W) (j : Fin e) :
    matrixAction W (bidiagonal (0 : K) e) u j.succ = u j := by
  rw [bidiagonal_apply]
  simp

theorem multiply_kernel (M : ValuedSpace.{0} K) (q : ℤ) (e : ℕ) :
    comap2 (multiply (X - C (q : K)) e (e + 1)) (⊥ : M.Sub (Fin (e + 1))) = ⊥ := by
  refine ext2 fun x => ?_
  rw [mem_comap2, mem_bot2, mem_bot2]
  constructor
  · obtain ⟨u, rfl⟩ := expand_basis (K := K) q x
    rw [← matrixAction_mul_apply, multiply_origin, sub_self, matrixAction_mul_apply]
    intro h
    have eq := basis_injective (K := K) (W := M.W) q (e + 1) (h.trans (map_zero _).symm)
    have zero : u = 0 := funext fun j => (shift_succ (K := K) u j).symm.trans (congrFun eq j.succ)
    rw [zero, map_zero]
  · rintro rfl
    exact map_zero _

theorem evaluation_kernel (M : ValuedSpace.{0} K) (q : ℤ) (e : ℕ) :
    comap2 (evaluation ((q : K), 1) (e + 1)) (⊥ : M.Sub Unit) =
      (⊤ : M.Sub (Fin e)).map (multiply (X - C (q : K)) e (e + 1)) := by
  refine ext2 fun x => ?_
  obtain ⟨v, rfl⟩ := expand_basis (K := K) q x
  rw [mem_comap2, mem_bot2, mem_map2, ← matrixAction_mul_apply, evaluate_origin,
    matrixAction_selection_apply]
  constructor
  · intro h
    let u := fun j : Fin e => v j.succ
    refine ⟨matrixAction M.W (changeMatrix (nodeMatrix ((q : K) : OnePoint K)) e) u,
      mem_top2 _, ?_⟩
    rw [← matrixAction_mul_apply, multiply_origin, sub_self, matrixAction_mul_apply]
    refine congrArg (matrixAction M.W (changeMatrix (nodeMatrix ((q : K) : OnePoint K)) (e + 1))) ?_
    funext i
    refine Fin.cases ?_ (fun j => shift_succ (K := K) u j) i
    exact (shift_zero (K := K) u).trans (congrFun h ()).symm
  · rintro ⟨x, _, eq⟩
    obtain ⟨u, rfl⟩ := expand_basis (K := K) q x
    rw [← matrixAction_mul_apply, multiply_origin, sub_self, matrixAction_mul_apply] at eq
    have shift := basis_injective (K := K) (W := M.W) q (e + 1) eq
    funext i
    exact (congrFun shift 0).symm.trans (shift_zero (K := K) u)

theorem evaluation_length (q : ℤ) (A : M.Sub (Fin (e + 1))) :
    subspaceLength (M := M) (A.map (evaluation ((q : K), 1) (e + 1))) =
      subspaceLength A - subspaceLength (M := M) (A.comap2 (multiply (X - C (q : K)) e (e + 1))) := by
  let L := multiply (X - C (q : K)) e (e + 1)
  have div := length_eq_map_add_kernel L (A.comap2 L)
  unfold L at div
  rw [multiply_kernel, inf_bot_eq, dim_bot, add_zero, map_comap_eq2] at div
  have count := length_eq_map_add_kernel (evaluation ((q : K), 1) (e + 1)) A
  rw [evaluation_kernel, inf_comm, ← div] at count
  exact eq_sub_of_add_eq count.symm

theorem dimension_jump (N : Fin k → ℤ) (ρ : ℕ) (q : ℤ)
    {T : Finset (OnePoint K)} {z : OnePoint K → LatticeFiltration (M.Sub Unit)}
    {x : LatticeFiltration (M.Sub Unit)}
    (inj : Function.Injective (fun v => (N v : K)))
    (cover : ∀ v, v ∈ T ↔ ∃ i, ((N i : K) : OnePoint K) = v)
    (levels : ∀ i, IntegralLevels (z (N i : K)) ρ)
    (away : ∀ i, (q : K) ≠ (N i : K)) (jet : ReadsJet T z (q : K) ρ x) (j : ℕ) :
    val (x.step (((k * ρ : ℕ) : ℝ) - j)) =
      subspaceLength (M := M) ((cutBox N ρ z).comap2 ((rows N ρ (j + 1)).map (Int.castRingHom K))) -
      subspaceLength (M := M) ((cutBox N ρ z).comap2 ((rows N ρ j).map (Int.castRingHom K))) := by
  rw [output_cut N ρ q inj cover levels away jet, val_eq_dim, valueRow_cast,
    ← constraints_eq N ρ z cover levels (j + 1), ← constraints_eq N ρ z cover levels j,
    evaluation_length, divide_constraints N ρ _ z cover away]

end RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
