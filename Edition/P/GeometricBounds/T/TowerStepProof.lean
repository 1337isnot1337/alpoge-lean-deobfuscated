/- Reading edition
Defines the subalgebra of continuous regular functions on a finite cover and uses it with
the other steps to derive the tower statement from marked model growth.
-/

import P.GeometricBounds.P.PresentationStepStatements
import P.GeometricBounds.T.TowerFromMarkedModelGrowthProof

noncomputable section

open Set Filter Topology Metric

namespace ArithmeticCore.MilnorWood2.StepBounds.AuxiliaryEstimates6
open Genus2

private def regularContinuousFunctions (l : BoxEstimates) {X : Type} [TopologicalSpace X] {m : ℕ} (U : BranchedDomain X m)
    (hU : U.IsFiniteCover) : Subalgebra ℂ (X → ℂ) where
  carrier := {f | Continuous f ∧ U.IsRegularFunction f}
  mul_mem' := fun hf hg => ⟨hf.1.mul hg.1, ((l.hData27 m X U hU).2.1 _ _ hf.2 hg.2).2⟩
  add_mem' := fun hf hg => ⟨hf.1.add hg.1, ((l.hData27 m X U hU).2.1 _ _ hf.2 hg.2).1⟩
  algebraMap_mem' := fun c => ⟨continuous_const, by
    have hc := (l.hData27 m X U hU).1 (MvPolynomial.C c)
    simp only [MvPolynomial.eval_C] at hc
    exact hc⟩

theorem tower_step_holds : TowerStep := by
  intro l al commuteProj logDetDefect mm restrictGeneric slotDegree g n R _ _ _ _ M hg hM hs hinj
  have hd : (4 * g + 3) + 2 + 1 = 2 * g + (2 * g + 6) := by ring
  obtain ⟨a, a', h, hh, hRestrict⟩ := restrictGeneric g n (2 * g + 6) ((4 * g + 3) + 2) R M hM hs hinj le_rfl hd
  refine ⟨h, hh, fun m X _ U ρ ψ θ hρ hPsi hU hCover hGrowthPullback => ?_⟩
  let S := regularContinuousFunctions l U hU.1
  have hS : ∀ r : R, (fun x => ρ x r) ∈ S := fun r => ⟨hρ r, hCover r⟩
  have hSaturated : ∀ x, (M.map (ρ x)).IsStandard := fun x =>
    ⟨((commuteProj.coordinateData3 g R M.toSaturatedFiltration hM.1).2.2.2.2 ℂ (ρ x)).1,
      fun i => ((commuteProj.points R g M.toSaturatedFiltration hM.1).2 _ (hM.2 i)).2.2.2.2.1 ℂ (ρ x) |>.1⟩
  obtain ⟨y, _, _, hy₁, hy₂, hyDefect, hy⟩ := logDetDefect g n (2 * g + 6) ((4 * g + 3) + 2) X S M.order_nonpos_and_gap_encard_eq (fun x => M.map (ρ x))
    (fun _ j => a j) (fun _ j => a' j) (by omega) (by omega) hd (fun x => ⟨hSaturated x, rfl⟩)
    (fun q => by rcases q with ⟨j, w⟩ | ⟨i, j⟩ <;> exact hS _) (fun _ => S.algebraMap_mem _)
    fun _ => S.algebraMap_mem _
  have hPairY : ∀ x, IsShiftPresentation (M.map (ρ x)) (fun j => a j) (fun j => a' j) (y x) := fun x => ((hy x).1 _).2 rfl
  have hyg : ∀ x, (y x).Good ∧ Function.Injective fun i => ((y x).2 i).2 := fun x => hRestrict (ρ x) (y x) (hPsi x) (hPairY x)
  refine slotDegree m (2 * g + 6) (4 * g + 3) n X U y ψ θ (by omega) (by omega) hU.2.isPreconnected
    (((continuous_pi fun i => (hy₁ i).1).prodMk (continuous_pi fun i => (hy₂ i).1)).prodMk
      (continuous_pi fun i => (hyDefect i).1.1.prodMk (hyDefect i).2.1)) (fun x => (hyg x).1) fun σ hσ => ?_
  have hSigmaHolo := ((al m X U hU.1).1 σ hσ).1
  have hmm := fun N e M' hm hb => mm g n (2 * g + 6) ((4 * g + 3) + 2) N e ((fun x => M.map (ρ x)) ∘ σ) M'
    (fun j => a j) (fun j => a' j) (y ∘ σ) hg (by omega) hd hm hb
    (fun i => ⟨hSigmaHolo _ (hyDefect i).1.2, hSigmaHolo _ (hyDefect i).2.2⟩) fun s => ⟨hSaturated _, hPairY _, hyg _⟩
  obtain ⟨⟨N, e, M', hm, hb, hψ, hθ⟩, hSigmaRest⟩ := hGrowthPullback σ hσ
  constructor
  · obtain ⟨u, hu, hn⟩ := hmm N e M' hm hb
    exact ⟨N, -e, u, hu, by simpa [neg_div] using hψ, fun he h₀ => hθ (neg_eq_zero.1 he) (hn.1 h₀)⟩
  · intro h₀
    obtain ⟨N, M', hm, hn⟩ := hSigmaRest h₀
    obtain ⟨r, hr, -, hBallSpec, -⟩ := hm.2
    have hnb : ¬ (M' 0).errorSubspace := fun ⟨T, hT, hTProp⟩ =>
      LaurentBasics.not_error_of_normal_pos_genus commuteProj.coordinates3 hg (hBallSpec 0 (mem_ball_self hr)).2.1 hn.1
        ⟨T, hT, fun j hj => (hTProp j hj).1⟩
    obtain ⟨u, hu, hn'⟩ := hmm N 0 M' hm hnb
    exact ⟨N, u, by simpa using hu, hn'.2 hn⟩

end ArithmeticCore.MilnorWood2.StepBounds.AuxiliaryEstimates6
