/- Reading edition
Bounds all three components of an auxiliary update by a common iteration level and bounds
the final scaled estimate by one growth function jump.
-/

import P.Periods.A.AuxiliaryHeightIterationLevels

namespace PeriodLatticeRealization.ConcreteEstimates.TranscendenceBasisAlgSize

open PeriodLatticeRealization.Closed2

variable {H : ℕ → ℕ} {E C : ℕ → ℕ → ℕ} {s x y z u v i j k l m : ℕ} [IterateBound H s x i] [IterateBound H s y j]
  [IterateBound H s z k] [IterateBound H s u l] [IterateBound H s v m] [BoundedEstimate H E] [BoundedBy H C]

theorem recursive_step_update_components : IterateBound H s (heightRecursionStep E C x y (z, u, v)).1 (max i (max j (max k (max l m))) + 1000) ∧
    IterateBound H s (heightRecursionStep E C x y (z, u, v)).2.1 (max i (max j (max k (max l m))) + 1000) ∧
    IterateBound H s (heightRecursionStep E C x y (z, u, v)).2.2 (max i (max j (max k (max l m))) + 1000) := by
  unfold heightRecursionStep
  exact ⟨.lift_five x y z u v fun _ => .mono35 inferInstance (by decide),
    .lift_five x y z u v fun _ => .mono35 inferInstance (by decide),
    .lift_five x y z u v fun _ => .mono35 inferInstance (by decide)⟩

omit [IterateBound H s x i] [IterateBound H s y j] [IterateBound H s z k] [IterateBound H s u l] [IterateBound H s v m] in
theorem scaled_final_bound_le_jump (hH : Good H) (a d : ℕ) : scaledFinalBound E C a d ≤ jump2 H (a + d) := by
  have ⟨_, _⟩ : IterateBound H (a + d) a 0 ∧ IterateBound H (a + d) d 0 := ⟨.base_proof le_self_add, .base_proof le_add_self⟩
  unfold scaledFinalBound iteratedHeightBound
  have o : IterateBound H (a + d) (8 * a) 10 := .mono35 inferInstance (by decide)
  have one : IterateBound H (a + d) 1 10 := .mono35 inferInstance (by decide)
  have it := (IterateBound.iterate (F := heightRecursionStep E C d (8 * a)) (a := (1, 1, 1)) (i := 10)
    (P := fun j (p : ℕ × ℕ × ℕ) => IterateBound H (a + d) p.1 j ∧ IterateBound H (a + d) p.2.1 j ∧ IterateBound H (a + d) p.2.2 j)
    1000 ⟨one, one, one⟩ (fun j p l ⟨_, _, _⟩ => ?_) (8 * a + 1)).2.2
  · have : IterateBound H (a + d) (128 * (d + 1) * ((heightRecursionStep E C d (8 * a))^[8 * a + 1] (1, 1, 1)).2.2)
        (10 + (8 * a + 1) * 1000 + 10) := .mono35 inferInstance (by omega)
    exact this.le_jump hH inferInstance (by decide)
  · have := o.mono35 l
    obtain ⟨p₁, p₂, p₃⟩ := recursive_step_update_components (H := H) (E := E) (C := C) (s := a + d) (x := d) (y := 8 * a)
      (z := p.1) (u := p.2.1) (v := p.2.2)
    exact ⟨p₁.mono35 (by omega), p₂.mono35 (by omega), p₃.mono35 (by omega)⟩

end PeriodLatticeRealization.ConcreteEstimates.TranscendenceBasisAlgSize
