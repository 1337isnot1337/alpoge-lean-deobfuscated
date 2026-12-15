/- Reading edition
Characterizes membership in the residue image of a set through the graph subring, then
combines many earlier input statements to prove the main residue-transfer implication.
-/

import P.AdditionalResults.M.ModPSpanWitnessesAndAnalyticLifts
import P.AdditionalResults.R.ResidueGraphSubringAndTranscendence

set_option autoImplicit false
noncomputable section
namespace UniformBounds2.ResidueGraph
open IntermediateField GT BoundContext Submodule Set
open Coordinates4 (Qbar)

theorem mem_endoRange_iff {L S : Type} [Field L] [Field S] {O : ValuationSubring L} {φ : O →+* S} {G : Set L} {b : S} : b ∈ endoRange φ G ↔ ∃ g ∈ G, (g, b) ∈ inducedMap φ :=
  ⟨fun ⟨g, m, e⟩ => ⟨g.1, m, mem_split_iff.2 ⟨g.2, e⟩⟩, fun ⟨g, m, e⟩ => (mem_split_iff.1 e).elim fun h e => ⟨⟨g, h⟩, m, e⟩⟩

theorem residueGraph_main : UniformBounds2.AnalyticLiftAssembly := by
  intro hLeftSupp hBaseAux _ congSubgroup hHundredLeLam scaledPairConfig model fin step Ω L S τ κ _ _ _ _ _ _ _ _ _ _ _ _ t y i O φ s fg tb coordWeight isScalarSub lo hc hs gt
  have := charZero_of_algebra Qbar Ω
  have := charZero_of_algebra Qbar (adjoin Qbar (range s))
  have hc' := fun c => mem_split_iff.2 (hc c)
  have hs' := fun j => mem_split_iff.2 (hs j)
  obtain ⟨b, a, y', hy, b'⟩ := frames hBaseAux fg tb coordWeight isScalarSub hc' hs'
  obtain ⟨D, f, -⟩ := (hLeftSupp Ω L (fg.top Ω) κ y b).1
  obtain ⟨Δ, f', -⟩ := (hLeftSupp _ S gt.1 κ y' b').1
  obtain ⟨M, x', θ, e, N, hModel⟩ := model _ S gt.1 κ y' Δ f' gt
  choose x hx using fun m => isScalarSub (x' m)
  refine generalType_of_growth_bound congSubgroup hHundredLeLam scaledPairConfig fin f (fun m => (x m).1) (N + e * (Fintype.card κ + 1)) ((Fintype.card κ + 1) * e) fun J =>
    ⟨(Fintype.card κ * J + 1) * e, Nat.mul_pos (Nat.succ_pos _) hModel.pos, by nlinarith [Nat.zero_le (Fintype.card κ * e), Nat.zero_le (e * J)], ?_⟩
  obtain ⟨g, li, m⟩ := exists_linearIndependent_filtered_family (k := Qbar) (F := fun w => weightedDerivationSpace D w fun O => ht (fun m => (x m).1) O ^ (N + e * (Fintype.card κ + 1))) (kerFixedField hc' hs')
    (fun _ _ h => curve_valuation_ratio_cases hc' tb coordWeight.2.1 hs' a h) b'.1 hModel
    (fun c p => (base_proof (fun m => mem_split_iff.2 ⟨(x m).2, hx m⟩) _ c p).imp fun _ q => ⟨mem_weightedDerivationSpace_iff.2 fun O _ => heightConductorBound_zero_iff.2 (q.1 O), q.2⟩)
    (fun ρ w c h r p => (mem_endoRange_iff.1 (step Ω L S τ κ t y i O φ s y' D Δ fg tb coordWeight isScalarSub lo hc hs (fun j => mem_split_iff.1 (hy j)) f f' M _ x' ρ _ w c
      (fun r p => mem_endoRange_iff.2 ((h r p).imp fun _ q => ⟨mem_weightedDerivationSpace_iff.1 q.1, q.2⟩)) r p)).imp fun _ q => ⟨mem_weightedDerivationSpace_iff.2 q.1, q.2⟩) J
  exact ⟨g, li, fun α => mem_weightedDerivationSpace_iff.1 (m α)⟩
end UniformBounds2.ResidueGraph
