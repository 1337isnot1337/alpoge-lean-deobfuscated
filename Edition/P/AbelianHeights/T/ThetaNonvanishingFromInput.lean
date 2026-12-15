/- Reading edition
Derives the theta nonvanishing statement from the supplied derived condition by choosing
level two and extracting a suitable characteristic witness.
-/

module
public import P.AbelianHeights.G.GaloisDescentThetaIdeals

@[expose] public section

namespace ArithmeticCore.AbelianHeights2

theorem theta_nonvanishing_of_input_holds : thetaNonvanishingOfInput := by
  intro hInput g
  refine ⟨2, two_pos, fun M hM auxHeightParam τ hτ hInitialColumn => ?_⟩
  obtain ⟨c', -, hc'⟩ :=
    hInput g 2 M τ (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) le_rfl hM auxHeightParam hτ
  exact hc' (congrFun hInitialColumn c')

end ArithmeticCore.AbelianHeights2
