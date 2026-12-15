/- Reading edition
Combines torsion bounds, place regularity, ideal norm comparisons, and height comparisons
to prove the criterion relating model multiplier degree bounds to eventual bounds over
extensions.
-/

module
public import P.AbelianHeights.R.ReductionStepStatementsPart2
public import P.AbelianHeights.D.DifferentialFormIntegrality
public import P.AbelianHeights.C.ConductorSubmoduleHeightBound
public import P.AbelianHeights.S.SmoothLocalRingsOfModels
public import P.AbelianHeights.R.RegularTopFormsLocalGlobal

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2
open Dual
open scoped NNReal ENNReal
open NumberField Neron2 Module

public theorem trailing_coeff_criterion : DistanceBoundsReduction := by
  intro K₀ hB hG hD hU K _ A m 𝒩 hm h H
  obtain ⟨F, _, _, ψ, hψ, hPsiBound, bound⟩ := hB K A m hm
  have : IsLocalization (⊥ : Submonoid (𝓞 K)) (𝓞 K) := IsLocalization.self bot_le
  have loc := local_rings_smooth K (𝓞 K) ⊥ A 𝒩
  obtain ⟨B, -⟩ := DifferentialFormIntegrality.exists_kaehler_basis_of_trdeg _ m.isTranscendenceBasis.1
    (IntermediateField.isAlgebraic_adjoin_iff_top.2 m.isTranscendenceBasis.isAlgebraic)
  have sub : smoothMultipliers2 K (𝓞 K) (m.formIn2 K A.functionField2) ⊆ 𝒩.multiplierSet (m.formIn2 K A.functionField2) :=
    fun c hc z => by
      obtain ⟨O, hO, e, hR⟩ := loc z
      rw [e]
      exact regular_top_form_local_global K _ _ O _ (by rw [finrank_eq_card_basis B, Fintype.card_fin]) hO fun O' hOLe le =>
        hc O' hOLe fun r => le (hR r)
  have ne := hG K _ F _ ψ hψ _ m hPsiBound
  refine ⟨hU _ K _ m _ H (K₀.dual_points_reduction_bound K _ F _ ψ hψ _ m hPsiBound) ne sub, fun st => ?_⟩
  let 𝔞 : Submodule (𝓞 K) K :=
    { carrier := 𝒩.multiplierSet (m.formIn2 K A.functionField2)
      zero_mem' := fun z => by rw [map_zero, zero_smul]; exact heightBoundOfLocalArchBounds.regular_on_zero _
      add_mem' := fun ha hb z => by rw [map_add, add_smul]; exact heightBoundOfLocalArchBounds.add5 (ha z) (hb z)
      smul_mem' := fun r c hc z => by
        obtain ⟨O, -, e, hR⟩ := loc z
        have := hc z
        rw [Algebra.smul_def, map_mul, mul_smul]
        rw [e] at this ⊢
        exact heightBoundOfLocalArchBounds.smul_of_mem (fun _ hx _ hy => O.mul_mem hx hy) (hR r) this }
  obtain ⟨c, hc, c₀⟩ := ne
  exact hD K _ F _ ψ hψ _ m 𝔞 H ((Submodule.ne_bot_iff _).2 ⟨c, sub hc, c₀⟩) (bound 𝒩 h) st

end ArithmeticCore.AbelianHeights2.Semistable2
