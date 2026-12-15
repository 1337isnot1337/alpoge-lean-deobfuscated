import Notes.CyclicCokernel.Proof
import P.Consequences.C.CyclicCokernelOfPrimitiveMatrix
import Lean

open Matrix ArithmeticResults.DegreeTheory CyclicCokernel

-- `type_of%` states each result with exactly the type of the source theorem.
theorem sourceCokernel : type_of% @exists_generator_primitive_cokernel := by
  intro A positive entries
  have primitive : Primitive A.adjugate := primitive_adjugate_fin_two.mpr entries
  have := isAddCyclic_of_primitive_adjugate positive.ne' primitive
  obtain ⟨g, generates⟩ := IsAddCyclic.exists_generator (α := Cokernel A)
  refine ⟨g, ?_, generates⟩
  rw [addOrderOf_eq_card_of_forall_mem_zmultiples generates, card_cokernel positive.ne',
    Int.natAbs_of_nonneg positive.le]

theorem sourceKernel : type_of% @exists_generator_of_primitive_kernel := by
  intro G _ A positive entries φ kernel
  obtain ⟨g, order, generates⟩ := CyclicCokernel.exists_generator positive.ne'
    (primitive_adjugate_fin_two.mpr entries) φ kernel
  exact ⟨g, by rw [order, Int.natAbs_of_nonneg positive.le], generates⟩

-- Two matrices of determinant 4.
def shear : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 0, 2]
def double : Matrix (Fin 2) (Fin 2) ℤ := !![2, 0; 0, 2]

theorem shear_cyclic : shear.det = 4 ∧ IsAddCyclic (Cokernel shear) := by
  have det : shear.det = 4 := by decide
  refine ⟨det, isAddCyclic_of_primitive_adjugate (by rw [det]; norm_num)
    (primitive_adjugate_fin_two.mpr fun d hd => isUnit_of_dvd_one ?_)⟩
  simpa [shear] using hd 0 1

theorem double_not_cyclic : double.det = 4 ∧ ¬ IsAddCyclic (Cokernel double) := by
  have det : double.det = 4 := by decide
  refine ⟨det, fun cyclic => ?_⟩
  have unit := primitive_adjugate_fin_two.mp
    (primitive_adjugate_of_isAddCyclic (by rw [det]; norm_num) cyclic) 2
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [double])
  exact absurd unit (by decide)

-- Three rows: the entries 1, 2, 2 have no common factor, but every minor is even.
def three : Matrix (Fin 3) (Fin 3) ℤ := diagonal ![1, 2, 2]

theorem three_not_cyclic : Primitive three ∧ three.adjugate = diagonal ![4, 2, 2] ∧
    ¬ IsAddCyclic (Cokernel three) := by
  have adj : three.adjugate = diagonal ![4, 2, 2] := by decide
  refine ⟨fun d hd => isUnit_of_dvd_one (by simpa [three] using hd 0 0), adj, fun cyclic => ?_⟩
  have unit := primitive_adjugate_of_isAddCyclic (by decide) cyclic 2
    (fun i j => by rw [adj]; fin_cases i <;> fin_cases j <;> simp [diagonal])
  exact absurd unit (by decide)

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let original := [``exists_generator_primitive_cokernel, ``exists_generator_of_primitive_kernel]
  for name in [``Primitive.dvd, ``kills_iff, ``card_cokernel, ``isAddCyclic_iff,
      ``primitive_adjugate_fin_two, ``CyclicCokernel.exists_generator, ``sourceCokernel,
      ``sourceKernel, ``shear_cyclic, ``double_not_cyclic, ``three_not_cyclic] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
    let value := ((← getConstInfo name).value? (allowOpaque := true)).get!
    for source in original do
      if value.getUsedConstants.contains source then
        throwError "{name} uses the original theorem {source}"
  for (name, steps) in [
      (``isAddCyclic_of_primitive_adjugate, [``Primitive.dvd, ``kills_iff, ``card_cokernel]),
      (``primitive_adjugate_of_isAddCyclic, [``kills_iff, ``card_cokernel]),
      (``CyclicCokernel.exists_generator, [``isAddCyclic_of_primitive_adjugate])] do
    let value := ((← getConstInfo name).value? (allowOpaque := true)).get!
    for step in steps do
      unless value.getUsedConstants.contains step do throwError "Missing step {step} in {name}"
