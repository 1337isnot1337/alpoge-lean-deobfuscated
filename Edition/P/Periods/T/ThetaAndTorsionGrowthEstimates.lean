/- Reading edition
Combines explicit iteration levels for theta sampling, tangent heights, dense orbit
estimates, and matrix descent to bound the torsion estimate by one growth function jump.
-/

import P.Periods.I.IterationBoundsForPeriodEnumeration

namespace PeriodLatticeRealization.Closed2

open FieldOfDefinitionBounds HeightConstants Independence4 WeilHeight

variable {H e : ℕ → ℕ} {C E : ℕ → ℕ → ℕ} {s x y z u v w i j k l m n : ℕ} [IterateBound H s x i] [IterateBound H s y j]
  [IterateBound H s z k] [IterateBound H s u l] [IterateBound H s v m] [IterateBound H s w n] [BoundedEstimate H fun _ => e] [BoundedEstimate H E] [BoundedBy H C]

instance : IterateBound H s (thetaSectionDimBound x y z) (max i (max j k) + 6) := .lift₃ x y z fun _ => by
  unfold thetaSectionDimBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (thetaSupportAdjustedBound x y z u) (max i (max j (max k l)) + 26) := .lift_four x y z u fun _ => by
  unfold thetaSupportAdjustedBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (thetaHeightMultiplier x y) (max i j + 19) := .lift₂ x y fun _ => by
  unfold thetaHeightMultiplier
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (fieldDegreeHeightOverhead x) (i + 12) := .hTransport2 x fun _ => by
  unfold fieldDegreeHeightOverhead
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (thetaSamplingHeightFactor x y z) (max i (max j k) + 22) := .lift₃ x y z fun _ => by
  unfold thetaSamplingHeightFactor
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (thetaHeightBoundInput x y z) (max i (max j k) + 20) := .lift₃ x y z fun _ => by
  unfold thetaHeightBoundInput
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (thetaSamplingSumBound E C x y z) (max i (max j k) + 57) := .lift₃ x y z fun t => by
  intro _ _ _
  unfold thetaSamplingSumBound thetaSamplingDegree
  have : IterateBound H t (thetaSamplingHeightFactor x y z) _ := inferInstance
  have (q) (k : ImportedBelow H t q) := IterateBound.value2 (H := H) (s := t) (x := k.val) (y := thetaHeightBoundInput x y (thetaSamplingHeightFactor x y z))
    (C := fun k => Bound3.bound (E k))
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (thetaLowerLengthBound E C x y z) (max i (max j k) + 83) := .lift₃ x y z fun _ => by
  unfold thetaLowerLengthBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (traceModelDegreeBound x y z u) (max i (max j (max k l)) + 10) := .lift_four x y z u fun _ => by
  unfold traceModelDegreeBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (heightAssemblyConstant x y z u v w) (max i (max j (max k (max l (max m n)))) + 15) :=
    .lift_six x y z u v w fun _ => by
  unfold heightAssemblyConstant
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (tangentHeightConstant e C x y z u v) (max i (max j (max k (max l m))) + 57) :=
    .lift_five x y z u v fun t => by
  intro _ _ _ _ _
  unfold tangentHeightConstant
  extract_lets n'
  have : IterateBound H t n' _ := inferInstance
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (heightIterationBound x y z u) (max i (max j (max k l)) + 19) := .lift_four x y z u fun t => by
  intro _ _ _ _
  unfold heightIterationBound
  extract_lets B'
  have : IterateBound H t B' _ := inferInstance
  rw [sum_lengths_bounded_integer_lists]
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (denseOrbitThetaHeightConstant e C x y z u) (max i (max j (max k l)) + 128) := .lift_four x y z u fun t => by
  intro _ _ _ _
  unfold denseOrbitThetaHeightConstant
  extract_lets d' c'
  have : IterateBound H t d' _ := inferInstance
  have : IterateBound H t c' _ := inferInstance
  exact .mono35 inferInstance (by decide)

theorem recursive_step_matrix_descent_pair : IterateBound H s (boundStep e C x (y, z)).1 (max i (max j k) + 10 * 10) ∧
    IterateBound H s (boundStep e C x (y, z)).2 (max i (max j k) + 10 * 10) := by
  unfold boundStep
  exact ⟨.lift₃ x y z fun _ => .mono35 inferInstance (by decide), .lift₃ x y z fun _ => .mono35 inferInstance (by decide)⟩

theorem le_jump_add (g : Good H) (a d : ℕ) : torsionDimBound e C a d ≤ jump2 H (a + d) := by
  have ⟨_, _⟩ : IterateBound H (a + d) a 0 ∧ IterateBound H (a + d) d 0 := ⟨.base_proof le_self_add, .base_proof le_add_self⟩
  unfold torsionDimBound
  extract_lets G
  have o : IterateBound H (a + d) G 10 := .mono35 inferInstance (by decide)
  have one : IterateBound H (a + d) 1 10 := .mono35 inferInstance (by decide)
  refine (IterateBound.iterate (P := fun j (p : ℕ × ℕ) => IterateBound H (a + d) p.1 j ∧ IterateBound H (a + d) p.2 j) (10 * 10) ⟨one, one⟩
    (fun j p l ⟨_, _⟩ => ?_) (G + 1)).2.le_jump g inferInstance (by decide)
  have := o.mono35 l
  simpa only [max_self] using recursive_step_matrix_descent_pair (H := H) (e := e) (C := C) (s := a + d) (x := G) (y := p.1) (z := p.2)

end PeriodLatticeRealization.Closed2
