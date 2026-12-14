import Statements.EffectiveFaltingsDefinitions
import P.M74759
import P.M86270

/-!
The proof chooses a fivefold iterate as the computable coefficient bound and identifies
its evaluation at the sum of complexity and field degree with the second coefficient in
the height estimate outside infinite subgroup cosets. It verifies the Ackermann bound
and supplies the existence of addition laws.

Source · project-02 · Statements.EffectiveFaltingsProved · lines 1–31
-/

namespace ReadingEdition.EffectiveFaltingsAdapter

open w439130.V.w618655 renaming
  w126701 → heightBoundOperator
open w439130.w832602 renaming
  w048771 → initialHeightBound
open w630365 renaming
  w000626 → importedOffCosetsProof,
  w284056 → importedAdditionLawsExistProof
open w456112 renaming
  w517735 → offCosetsWithIffImported,
  w727006 → additionLawsExistIffImported
open w439130.w276051.w430892 renaming
  w329724 → iteratedBoundComputabilityResult
open w439130.w884085 renaming
  w581994 → iteratedBoundLeAckermann

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace EffectiveFaltingsProof

-- Identify the imported two-variable coefficient with evaluation of the unary bound at
-- the sum of its arguments.
open w439130.V.w618655 w439130.w832602 w387988.w430892 w439130.w276051.w430892 in
theorem degreeDependentBoundEqEvalAtSum (a : ℕ → ℕ) : w300917 a = fun g d => a (g + d) := rfl

-- Relate the public height estimate for the chosen fivefold iterate to the imported
-- theorem.
theorem offCosetsWithFiveIteratesIffImported : EffectiveFaltings.AbelianSetting.OffCosetsWith (heightBoundOperator^[5] initialHeightBound)
      (fun g d => heightBoundOperator^[5] initialHeightBound (g + d)) ↔
    (type_of% @importedOffCosetsProof) := by
  -- Rewrite the degree-dependent coefficient into the explicit form required by the
  -- public statement.
  rw [degreeDependentBoundEqEvalAtSum]
  -- Apply the general equivalence between the two formulations of the estimate outside
  -- cosets.
  exact offCosetsWithIffImported _ _

-- Establish computability, the height estimate, and the Ackermann upper bound for the
-- same witness.
theorem fiveIteratesSatisfyEffectiveFaltingsBounds : EffectiveFaltings.StatementWith (heightBoundOperator^[5] initialHeightBound) :=
  ⟨(iteratedBoundComputabilityResult 5).1, offCosetsWithFiveIteratesIffImported.mpr importedOffCosetsProof,
    -- Specialize the pointwise Ackermann estimate to five iterations.
    fun b => iteratedBoundLeAckermann 5 b⟩

-- Package the explicit witness existentially and transport the separate existence
-- theorem for addition laws.
theorem proveEffectiveFaltings : EffectiveFaltings.Statement :=
  ⟨⟨_, fiveIteratesSatisfyEffectiveFaltingsBounds⟩, additionLawsExistIffImported.mpr importedAdditionLawsExistProof⟩

end EffectiveFaltingsProof

end

end ReadingEdition.EffectiveFaltingsAdapter
