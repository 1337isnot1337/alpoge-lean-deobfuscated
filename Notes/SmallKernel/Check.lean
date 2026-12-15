import Notes.SmallKernel.Proof
import P.Arithmetic.S.SmallIntegerKernelVector
import Lean

namespace SmallKernel
open Matrix ArithmeticCore.HeightUnderFieldExtension

-- Project 01 · P.M69166 · w959073 · lines 10–51
theorem source : type_of% @exists_small_int_kernel_vector := by
  intro α β _ _ A H entries dim cols
  obtain ⟨c, ne, ker, small⟩ := uniform A H entries dim cols
  refine ⟨c, ne, ker, fun j => (small j).trans ?_⟩
  rw [mul_add, mul_one]
  omega

def exampleMatrix : Matrix (Fin 2) (Fin 6) ℤ :=
  !![1, 0, 1, 1, 2, 1; 0, 1, 1, -1, 1, 2]

/-- The 64 binary inputs map into a set of 49 residue pairs. -/
theorem ternary :
    ∃ c : Fin 6 → ℤ, c ≠ 0 ∧ exampleMatrix *ᵥ c = 0 ∧ ∀ j, |c j| ≤ 1 := by
  apply exists_kernel exampleMatrix 1
  norm_num [Fin.prod_univ_two, rowWeight, Fin.sum_univ_succ, exampleMatrix]

/-- The row (1, K + 1) encodes pairs of integers from 0 to K. -/
def digitRow (K : ℕ) : Matrix (Fin 1) (Fin 2) ℤ := !![1, (K : ℤ) + 1]

theorem boundary (K : ℕ) :
    (∏ i, (K * rowWeight (digitRow K) i + 1)) = (K + 1) ^ 2 ∧
    ∀ c : Fin 2 → ℤ, digitRow K *ᵥ c = 0 → (∀ j, |c j| ≤ (K : ℤ)) → c = 0 := by
  constructor
  · have weight : ((K : ℤ) + 1).natAbs = K + 1 := by omega
    simp [rowWeight, digitRow, Fin.sum_univ_two, weight]
    ring
  intro c ker small
  have h : c 0 + ((K : ℤ) + 1) * c 1 = 0 := by
    simpa [mulVec, dotProduct, digitRow, Fin.sum_univ_two] using congrFun ker 0
  have hz : c 0 = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd (show (K : ℤ) + 1 ∣ c 0 from ⟨-c 1, by rw [mul_neg]; omega⟩)
    exact (small 0).trans_lt (by omega)
  rw [hz, zero_add] at h
  have hz' := (mul_eq_zero.mp h).resolve_left (by omega)
  exact funext (Fin.forall_fin_two.mpr ⟨hz, hz'⟩)

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let steps := [(``source, [``uniform]), (``uniform, [``two_columns]),
    (``two_columns, [``exists_kernel]), (``ternary, [``exists_kernel]),
    (``exists_kernel, [``row_bound, ``Fintype.exists_ne_map_eq_of_card_lt])]
  for name in [``exists_small_int_kernel_vector, ``source, ``ternary, ``boundary] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do throwError "Unexpected axioms in {name}: {axioms}"
  for (name, required) in steps do
    let deps := (← getConstInfo name).getUsedConstantsAsSet
    for step in required do
      unless deps.contains step do throwError "Missing {step} in {name}"
    for orig in [``exists_small_int_kernel_vector, ``Int.Matrix.exists_ne_zero_int_vec_norm_le] do
      if deps.contains orig then throwError "{name} uses {orig}"

end SmallKernel
