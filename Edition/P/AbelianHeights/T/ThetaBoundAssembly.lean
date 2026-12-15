/- Reading edition
Combines scaled charts away from a finite set of places with scaled charts at each place
to establish the theta form ideal bound assembly statement.
-/

module
public import P.AbelianHeights.C.ChartDeterminantWedgeLemmas
public import P.AbelianHeights.E.EventuallyCombiningPlaces

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Neron2.thetaFormIdealBound
open NumberField IsDedekindDomain

theorem theta_bound_assembly_holds (hBaseHyp : scaledChartsAwayFromFinite) (hSmoothHeight : scaledChartsAtEachPlace) :
    thetaBoundAssembly := by
  intro hValuationLe hStepInput hFormTransfer hAdjoinRoot hUp hAdmissible hEulerBounds g M hM L _ _ y F _ _ ρ m m₀ a N₁ δ hRhoPos hy _ hInt
    hParam17 hScaledEq2 halg
  have hTransExists : ∃ x : Fin g → thetaFunctionField hM ρ, IsTranscendenceBasis L x :=
    ⟨fun i => (m₀.coord i : thetaFunctionField hM ρ), m₀.isTranscendenceBasis⟩
  obtain ⟨S, hS⟩ := hBaseHyp hValuationLe hStepInput hAdjoinRoot hUp g M hM L F ρ δ hRhoPos hParam17 halg hTransExists
  obtain ⟨L₁, _, _, a₁, h⟩ := eventually_combine_places L (thetaFunctionField hM ρ)
    (fun L' K' _ _ _ _ _ _ w' => hasScaledThetaChart hM ρ δ K' w') S hS
    (fun w _ => hSmoothHeight hStepInput hUp hAdmissible hEulerBounds g M hM L F ρ δ hRhoPos hParam17 halg hTransExists w)
  refine ⟨L₁, inferInstance, inferInstance, a₁, fun L' K' _ _ _ _ _ b hb c hc j hj w' => ?_⟩
  have hJEq : j = b.comp a₁ :=
    RingHom.ext fun x => (algebraMap L' K').injective (RingHom.congr_fun (hj.trans hb.1) x)
  subst hJEq
  exact SmoothMultiplierValuationBound.chart_energy_determinant_bound hFormTransfer g M hM L y F ρ m m₀ a N₁ δ hy hInt hScaledEq2 halg L' K' _ hb w'
    (h L' K' b hb _ hj w') c hc

end ArithmeticCore.AbelianHeights2.Neron2.thetaFormIdealBound
