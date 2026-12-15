/- Reading edition
Proves the gauge-from-mass input by unpacking a three-part conclusion from the given mass
hypothesis for each field, degree and parameter choice.
-/

import P.SurfaceInequalities.D.DerivationChartsAndLatticeInputs
import P.SurfaceInequalities.T.TranscendentalPluriformReduction
noncomputable section
namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
open Module NumberField KaehlerDifferential SmoothCurveData
open Scheme (IsRegular3)
open scoped ENNReal NNReal
theorem gauge_from_mass_input_proof : GaugeFromMassInput := by
  intro _ hM hC E K _ _ _ _ hK d t m ht d1 hd hm σ n s
  obtain ⟨h1, h2, h3⟩ := hC E K hK d t m ht d1 hd hm σ n s
  refine ⟨h1, h2, fun hs => h3 hs.1 fun j => hM E K hK d t m ht d1 hd hm σ _ fun W hW => ?_⟩
  obtain ⟨z, hz, c, hc, h⟩ := (hs.2 (s j)).2 (Submodule.subset_span ⟨j, rfl⟩) W hW
  rw [h, mul_smul, ← Scheme.transcendental_pluriform_reduction_proof.power_smul2, ← hd z]
  exact Submodule.subset_span ⟨c, hc, fun _ => z, fun _ => hz, rfl⟩
end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
