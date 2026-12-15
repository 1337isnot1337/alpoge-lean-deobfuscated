/- Reading edition
States that in characteristic zero the differentials of a transcendence basis are linearly
independent and span the Kähler differential module.
-/

module
public import P.AbelianHeights.M.ModularHypothesisChainStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
namespace TopFormCoordinates

def KaehlerBasisOfTranscendence : Prop := ∀ (L F : Type) [Field L] [Field F] [Algebra L F] [CharZero L]
  (ι : Type) (x : ι → F), IsTranscendenceBasis L x →
    LinearIndependent F (fun i => KaehlerDifferential.D L F (x i)) ∧
      Submodule.span F (Set.range fun i => KaehlerDifferential.D L F (x i)) = ⊤

end TopFormCoordinates
end ArithmeticCore.AbelianHeights2.Dual
