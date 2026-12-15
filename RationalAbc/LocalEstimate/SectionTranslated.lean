import RationalAbc.LocalEstimate.SectionColumns
import RationalAbc.LocalEstimate.SectionComparison

/-!
# A coefficient bound at shift ik

P.M66005:10–40 weakens the shift i(k−2) in P.M90125:160–162 to ik.
We prove the ik bound directly. In cleared_constraints, j is the
Hasse order and e the length. In coefficient_step, use order i and
length j+1. The cleared derivative preserves constraints as length
grows to j+1+ik. At an off-node query its value is a nonzero scalar
multiple of coefficient i. For distinct nodes and this query, output_cut
identifies the step at kρ−j−ik with evaluation of the longer space.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
open LinearSystems LinearSystems.SubmoduleModel
open Preliminary.Exchange.ProjectiveInterpolation
open JetSteps GapFrame

variable {K : Type} [Field K] {M : ValuedSpace.{0} K} {k ρ : ℕ} {N : Fin k → ℤ} {q : ℤ}

theorem cleared_constraints (N : Fin k → ℤ) (ρ : ℕ)
    {T : Finset (OnePoint K)} (z : OnePoint K → LatticeFiltration (M.Sub Unit))
    (cover : ∀ v, v ∈ T ↔ ∃ i, ((N i : K) : OnePoint K) = v) (j e : ℕ) :
    (constraints T id ρ ⊥ (fun v => (z v).step) e).map (clearedRows (fun a => (N a : K)) j e) ≤
      constraints T id ρ ⊥ (fun v => (z v).step) (e + j * k) := by
  intro x hx
  obtain ⟨u, hu, rfl⟩ := Sub.mem_map2.mp hx
  rw [constraint_test (b := fun a => (N a : K)) (z := z) cover] at hu ⊢
  intro v
  obtain ⟨w, hw, eq⟩ := hu v
  let A := clearedRows (fun a => (N a : K)) j e
  refine ⟨matrixAction M.W (localMatrix K (N v) (e + j * k)) (matrixAction M.W A u), ?_, ?_⟩
  · intro r
    rw [← eq, ← matrixAction_mul_apply A, ← matrixAction_mul_apply, matrixAction_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    rcases le_or_gt i.val r.val with le | lt
    · have anti : Antitone (nodeLevels (fun a => (N a : K)) z v) :=
        fun _ _ h => Submodule.comap_mono ((z (N v : K)).anti (Int.cast_le.mpr h))
      exact Submodule.smul_mem _ _ (anti (sub_le_sub_left (Int.ofNat_le.mpr le) _) (hw i))
    · unfold A
      rw [triangular_entry N v j r i lt, zero_smul]
      exact Submodule.zero_mem _
  · rw [← matrixAction_mul_apply, (local_inverse (K := K) (N v) (e + j * k)).2,
      matrixAction_one_apply]

namespace AffineJet

variable (E : AffineJet M N ρ q)

theorem coefficient_step (inj : Function.Injective (fun a => (N a : K)))
    (away : ∀ a, (q : K) ≠ (N a : K)) (j : ℕ) (i : Fin (j + 1)) :
    ((cutBox N ρ E.z).comap2 ((rows N ρ (j + 1)).map (Int.castRingHom K))).map
      (selectionMatrix K (fun _ : Unit => i) * localMatrix K q (j + 1)) ≤
        E.x.step (((k * ρ : ℕ) : ℝ) - j - (i : ℕ) * k) := by
  rw [sub_sub, ← Nat.cast_mul, ← Nat.cast_add, output_cut N ρ q inj E.cover E.levels away E.read,
    show j + i.val * k + 1 = j + 1 + i.val * k by omega,
    ← constraints_eq N ρ E.z E.cover E.levels (j + 1),
    ← constraints_eq N ρ E.z E.cover E.levels (j + 1 + i.val * k), valueRow_cast]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Sub.mem_map2.mp hy
  let b := fun a => (N a : K)
  let c := (halfModulus b (fun _ => i.val)).eval (q : K)
  have nz : c ≠ 0 := nonzero_away (fun _ => i.val) away
  have mem : matrixAction M.W (clearedRows b i.val (j + 1)) x ∈
      (constraints E.nodes id ρ ⊥ (fun v => (E.z v).step) (j + 1 + i.val * k)).1 :=
    cleared_constraints N ρ E.z E.cover i.val (j + 1) (Sub.mem_map2.mpr ⟨x, hx, rfl⟩)
  refine Sub.mem_map2.mpr ⟨c⁻¹ • matrixAction M.W (clearedRows b i.val (j + 1)) x,
    Submodule.smul_mem _ _ mem, ?_⟩
  rw [map_smul, ← matrixAction_mul_apply, evaluate_cleared, matrixAction_smul_apply]
  exact inv_smul_smul₀ nz _

theorem translated_step (inj : Function.Injective (fun a => (N a : K)))
    (away : ∀ a, (q : K) ≠ (N a : K)) (j : ℕ) :
    ((cutBox N ρ E.z).comap2 ((rows N ρ (j + 1)).map (Int.castRingHom K))).comap2
      (changeMatrix (nodeMatrix ((q : K) : OnePoint K)) (j + 1)) ≤
      productSpace (M := M) fun i : Fin (j + 1) =>
        E.x.step (((k * ρ : ℕ) : ℝ) - j - (i : ℕ) * k) := by
  refine le_iInf fun i => Sub.map_le_iff_le_comap2.mp ?_
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Sub.mem_map2.mp hy
  rw [Sub.mem_comap2] at hx
  refine E.coefficient_step inj away j i (Sub.mem_map2.mpr ⟨_, hx, ?_⟩)
  rw [matrixAction_mul_apply, ← matrixAction_mul_apply (localMatrix K q (j + 1)),
    (local_inverse (K := K) q (j + 1)).1, matrixAction_one_apply]
  apply congrArg (fun t : Matrix Unit (Fin (j + 1)) K => matrixAction M.W t x)
  ext a b
  by_cases h : b = i <;> simp [selectionMatrix, h]

end AffineJet
end RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
