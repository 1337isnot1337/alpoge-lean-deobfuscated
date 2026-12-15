import RationalAbc.LocalEstimate.SectionMultiplication

/-!
# Dividing a constrained section by X−q

Project 11, P.M49581:34–45, in the affine off-node case. In the basis at
n the new coefficient of order i is uᵢ₋₁ + (n−q)uᵢ. The allowed subspace
grows with i. Subtract the already admissible predecessor and divide by
the nonzero diagonal n−q. This triangular argument works over the residue
field only while the query and node stay distinct.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
open LinearSystems LinearSystems.SubmoduleModel Polynomial
open Preliminary.Exchange.ProjectiveInterpolation
open JetSteps GapFrame

variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W] {e k ρ : ℕ}

theorem bidiagonal_test {a : K} (ha : a ≠ 0) {Z : ℕ → Submodule K W}
    (mono : Monotone Z) (u : Fin e → W) :
    (∀ i : Fin (e + 1), matrixAction W (bidiagonal a e) u i ∈ Z i) ↔
      ∀ i : Fin e, u i ∈ Z i := by
  constructor
  · intro h
    suffices step : ∀ j : ℕ, ∀ hj : j < e, u ⟨j, hj⟩ ∈ Z j from fun i => step i i.isLt
    intro j
    induction j with
    | zero =>
      intro hj
      have hj' := h ⟨0, by omega⟩
      rw [bidiagonal_apply] at hj'
      have v : a • u ⟨0, hj⟩ ∈ Z 0 := by simpa [hj] using hj'
      simpa [inv_smul_smul₀ ha] using (Z 0).smul_mem a⁻¹ v
    | succ j ih =>
      intro hj
      have hj' := h ⟨j + 1, by omega⟩
      rw [bidiagonal_apply] at hj'
      have v : u ⟨j, by omega⟩ + a • u ⟨j + 1, hj⟩ ∈ Z (j + 1) := by
        simpa [hj] using hj'
      have prev := mono (Nat.le_succ j) (ih (by omega))
      have curr := (Z (j + 1)).sub_mem v prev
      rw [add_sub_cancel_left] at curr
      simpa [inv_smul_smul₀ ha] using (Z (j + 1)).smul_mem a⁻¹ curr
  · intro h i
    rw [bidiagonal_apply]
    refine (Z i).add_mem ?_ ?_
    · split_ifs with hi
      · exact mono (Nat.sub_le i.val 1) (h ⟨i.val - 1, by omega⟩)
      · exact (Z i).zero_mem
    · split_ifs with hi
      · exact (Z i).smul_mem a (h ⟨i.val, hi⟩)
      · exact (Z i).zero_mem

theorem basis_injective (n : ℤ) (e : ℕ) :
    Function.Injective (matrixAction W (changeMatrix (nodeMatrix ((n : K) : OnePoint K)) e)) := by
  intro x y eq
  have h := congrArg (matrixAction W (localMatrix K n e)) eq
  rw [← matrixAction_mul_apply, ← matrixAction_mul_apply, (local_inverse n e).1,
    matrixAction_one_apply, matrixAction_one_apply] at h
  exact h

variable {M : ValuedSpace.{0} K}

theorem divide_constraints (N : Fin k → ℤ) (ρ : ℕ) (q : K)
    {T : Finset (OnePoint K)} (z : OnePoint K → LatticeFiltration (M.Sub Unit))
    (cover : ∀ v, v ∈ T ↔ ∃ i, ((N i : K) : OnePoint K) = v)
    (away : ∀ i, q ≠ (N i : K)) (e : ℕ) :
    (constraints T id ρ ⊥ (fun v => (z v).step) (e + 1)).comap2
      (multiply (X - C q) e (e + 1)) = constraints T id ρ ⊥ (fun v => (z v).step) e := by
  refine Sub.ext2 fun x => ?_
  rw [Sub.mem_comap2, constraint_test (b := fun i => (N i : K)) (z := z) cover,
    constraint_test (b := fun i => (N i : K)) (z := z) cover]
  refine forall_congr' fun v => ?_
  let u := matrixAction M.W (localMatrix K (N v) e) x
  have hx : matrixAction M.W (changeMatrix (nodeMatrix ((N v : K) : OnePoint K)) e) u = x := by
    unfold u
    rw [← matrixAction_mul_apply, (local_inverse (K := K) (N v) e).2, matrixAction_one_apply]
  have hx' : matrixAction M.W (changeMatrix (nodeMatrix ((N v : K) : OnePoint K)) (e + 1))
      (matrixAction M.W (bidiagonal ((N v : K) - q) e) u) =
      matrixAction M.W (multiply (X - C q) e (e + 1)) x := by
    rw [← matrixAction_mul_apply, ← multiply_origin, matrixAction_mul_apply, hx]
  let Z := nodeLevels (fun i => (N i : K)) z v
  have anti : Antitone Z := fun _ _ le => Submodule.comap_mono ((z (N v : K)).anti (Int.cast_le.2 le))
  have mono : Monotone (fun i : ℕ => Z (ρ - i : ℤ)) :=
    fun _ _ le => anti (sub_le_sub_left (Int.ofNat_le.mpr le) _)
  have test := bidiagonal_test (sub_ne_zero.mpr (away v).symm) mono u
  constructor
  · rintro ⟨w, hw, he⟩
    have h := basis_injective (K := K) (W := M.W) (N v) (e + 1) (he.trans hx'.symm)
    rw [h] at hw
    exact ⟨u, test.mp hw, hx⟩
  · rintro ⟨w, hw, he⟩
    have h := basis_injective (K := K) (W := M.W) (N v) e (he.trans hx.symm)
    rw [h] at hw
    exact ⟨_, test.mpr hw, hx'⟩

end RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
