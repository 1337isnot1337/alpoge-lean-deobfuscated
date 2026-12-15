/- Reading edition
Shows twisted coefficient spaces of a nodal configuration are finite dimensional and
proves the glued consequence step by computing the degree of twisted node divisors.
-/

import P.Arithmetic.G.GluingAndOrthonormalityStatements
import P.Arithmetic.G.GaussPointAndNodeFiberLemmas
import P.Arithmetic.R.ResidueReductionCalculus

namespace ArithmeticCore.ValuedFunctionFields.Statements3

open Module Conjugation
open scoped Classical NNReal

theorem DivisorFamily.fin (cl : FunctionFieldInputs) {L : Type} [Field L] (S : NodalConfiguration L) (n : ℤ) (E : ∀ i, Divisor2 L (S.K i)) :
    Module.Finite L (S.gluedDifferentials n E) :=
  have : Module.Finite L (Submodule.pi Set.univ fun i => (S.X i).R n (n • S.indicatorDivisor i + E i)) :=
    Module.Finite.iff_fg.2 (Submodule.fg_pi fun _ => Module.Finite.iff_fg.1 (cl.finiteDim _ _ _))
  Submodule.finiteDimensional_of_le (S₂ := Submodule.pi Set.univ fun i => (S.X i).R n (n • S.indicatorDivisor i + E i))
    (Submodule.span_le.2 fun _ hq i _ => hq.1 i)

theorem glued_consequence_step_holds : GluedConsequenceStep := by
  intro cl sk auxArg L _ S n E T hE h1 h2 h3
  have dg : ∀ i, (n • (S.X i).K + (n • S.indicatorDivisor i + E i)).indexWeight = n * S.d i + (E i).indexWeight := fun i => by
    rw [← add_assoc, ← smul_add, Divisor2.degree_add3, Divisor2.degree_zsmul, NodalConfiguration.d]
  refine ⟨DivisorFamily.fin cl S n E, (auxArg L S ((-1) ^ n) _ (fun β => S.gen β ^ n) T (by rw [← mul_zpow]; simp)
    (fun β hβ => ⟨zpow_ne_zero _ ((sk L S).2.2.1 β).1, ?_⟩) h2 (fun i hi => ?_) fun i hi => ?_).trans
    (Finset.sum_congr rfl fun i _ => ?_)⟩
  · rw [β.2.order_zpow2 cl.existence3 ((sk L S).2.2.1 β).1, ((sk L S).2.2.1 β).2]
    simp [hE β hβ, mul_add]
  · rw [dg, (h1 i hi).1, (h1 i hi).2.1]
    have := (h1 i hi).2.2
    omega
  · rw [dg]
    linarith [h3 i hi]
  · rw [dg]
    ring

end ArithmeticCore.ValuedFunctionFields.Statements3
