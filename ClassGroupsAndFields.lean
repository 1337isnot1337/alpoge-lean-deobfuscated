import ClassGroupsAndFields.Basic
import ClassGroupsAndFields.Statement
import ClassGroupsAndFields.FixedDiscriminant
import ClassGroupsAndFields.NearlyLinear
import ClassGroupsAndFields.RemoveCutoff
import ClassGroupsAndFields.MalleUpper
import ClassGroupsAndFields.TorsionClasses
import ClassGroupsAndFields.PowerClasses

/-!
# Counting number fields by their ramified primes

Teaching draft of project 11, `Statements.ClassGroupsAndFields`. The five-iteration proof in
`P.M76920` (lines 25–40) derives every count from one bound: the number of degree-`d` fields
unramified outside `m`. This file collects the reductions translated so far.

* [Definitions](ClassGroupsAndFields/Basic.lean) of the families, counts and reductions.
* [The published statement](ClassGroupsAndFields/Statement.lean).
* [A fixed discriminant](ClassGroupsAndFields/FixedDiscriminant.lean) and
  [the sum over discriminants](ClassGroupsAndFields/NearlyLinear.lean).
* [Removing the discriminant cutoff](ClassGroupsAndFields/RemoveCutoff.lean).
* [The Malle-type bound](ClassGroupsAndFields/MalleUpper.lean).
* [Class-group torsion from power classes](ClassGroupsAndFields/TorsionClasses.lean) and
  [the power-class count](ClassGroupsAndFields/PowerClasses.lean).

Still open here: the discriminant facts in `P.M41859` and the tuple count that supplies
`CutoffCount`.
-/

namespace ClassGroupsAndFieldsReading

-- Project 11 · P.M76920 · lines 32–33 · adapted
theorem multiplicity_and_nearlyLinear_of_unramifiedOutside {C : ℕ → ℕ → ℕ}
    (h : UnramifiedOutsideCount C) : DiscriminantMultiplicityCount C ∧ NearlyLinearCount C :=
  ⟨multiplicity_of_unramifiedOutside C h,
    nearlyLinear_of_multiplicity C (multiplicity_of_unramifiedOutside C h)⟩

end ClassGroupsAndFieldsReading
