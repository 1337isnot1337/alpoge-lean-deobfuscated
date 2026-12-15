/- Reading edition
Shows that a compatible color twist automorphism leaves vertex actions unchanged and uses
this with cocycle facts to deduce the targeted retraction property for twisted elements.
-/

import P.GeometricBounds.M.MonodromyImplicationAssembly

namespace ArithmeticCore.MilnorWood2.Monodromy
open ArithmeticCore.MilnorWood2.Order

theorem twist_action_invariance : chainImpliesClosedColorsFixed := by
  intro hW hC hFrameAux d V _ _ ε φ col hφ hb
  have hSquareInv : ∀ v g, walkEndpoint ε v (φ g) = walkEndpoint ε v g := fun v g => (hφ.2 v g).1
  have hmul : ∀ v g h, exists_conjugating ε v (g * h) = exists_conjugating ε v g * exists_conjugating ε (walkEndpoint ε v g) h :=
    fun v g h => (((hW d V ε v).2.2.2.2 g).1 h).2
  have hOneEq : ∀ v, exists_conjugating ε v 1 = 1 := fun v => (hW d V ε v).2.2.1
  have hgen : ∀ i v, exists_conjugating ε v (φ (gen i)) = exists_conjugating ε v (gen i) := by
    intro i v
    have hmem : gen i ∈ sub2 (colorClass col i) := Subgroup.subset_closure ⟨i, by simp [colorClass], rfl⟩
    have hnot : ¬NotInPowerOrbit ε (colorClass col i) v (gen i) := fun hoff =>
      ((hFrameAux d V ε (colorClass col i) v).2 (gen i) hmem hoff).1 ((hb i).2 v)
    simp only [NotInPowerOrbit, not_forall, not_not] at hnot
    obtain ⟨n, hn⟩ := hnot
    have key := ((((hC d V ε).2.1 φ ε hφ).2.2 v (gen i)).1 (subsetWord (colorClass col i) ^ n)).mpr hn
    rw [key, map_zpow, (hb i).1, hn]
  intro v g
  have hg : g ∈ Subgroup.closure (Set.range (gen (d := d + 2))) := by
    rw [show Set.range (gen (d := d + 2)) = Set.range PresentedGroup.of from rfl,
      PresentedGroup.closure_range_of]
    exact Subgroup.mem_top g
  revert v
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hgen i
  | one => intro v; rw [map_one]
  | mul a b _ _ ha hb' =>
    intro v
    rw [map_mul, hmul, hmul, ha, hSquareInv, hb']
  | inv a _ ha =>
    intro v
    have e1 : exists_conjugating ε v (φ a⁻¹) * exists_conjugating ε (walkEndpoint ε v a⁻¹) a = 1 := by
      rw [← ha, ← hSquareInv v a⁻¹, ← hmul, ← map_mul, inv_mul_cancel, map_one, hOneEq]
    have e2 : exists_conjugating ε v a⁻¹ * exists_conjugating ε (walkEndpoint ε v a⁻¹) a = 1 := by
      rw [← hmul, inv_mul_cancel, hOneEq]
    rw [eq_inv_of_mul_eq_one_left e1, eq_inv_of_mul_eq_one_left e2]

end ArithmeticCore.MilnorWood2.Monodromy
