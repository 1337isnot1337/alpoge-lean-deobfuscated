/- Reading edition
Defines the statement that rationality of constant functions at each level implies a
further level-wise property, for every genus and positive level.
-/

module
public import P.AbelianHeights.T.ThetaModelArchimedeanAndLocalInputs
public import P.AbelianHeights.T.ThetaFunctionFieldDescent

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

def rationalConstantsReduction : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M), constantFunctionsRational g M hM → AlgebraicElementsAreRational g M hM

end ArithmeticCore.AbelianHeights2
