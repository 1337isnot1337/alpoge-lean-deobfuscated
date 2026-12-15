/- Reading edition
Combines compatible Laurent expansions, preservation of dimension under reduction, and
geometric filtration hypotheses to establish the required reduction model statement.
-/

import P.GeometricBounds.R.RigidityOfLaurentAlgebrasByGaps
import P.GeometricBounds.G.GeometricNormalityOverValuationRings
import P.GeometricBounds.I.IntegralMonicLaurentSeriesExistence

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Field
open Genus2 Genus2.LaurentFiltrations

theorem filtration_reduction_of_expansion : ImportedModelFromSeries := by
  intro c pl gp ge hGrowth hExtend ex F K _ _ _ _ g D j hg hj
  obtain ⟨μ, Φ, τ, j', hΦ, hτ, hj', hE⟩ := ex F K g D j hj
  replace hE : D.IsCompatibleExpansion j Φ τ j' := hE
  have := (hGrowth F K g D).1
  obtain ⟨h1, h2, -⟩ := gp F K g j D.genus2.1 hj.1
  obtain ⟨hFirstPart, h2', -⟩ := gp _ _ g j' D.genus2.2 hj'
  have hA := genus_map_of_leading_scaled hΦ h1
  obtain ⟨C, hC, -, e⟩ := (c.order_zero_constant_coeff.hMinimalVectors F g _).1 hA.1 hA.2
  have off : ∀ y ∈ C.ring, ∃ f, IsRegularAwayFromCenter j f ∧ y = Φ (j f) := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := e ▸ hy
    obtain ⟨f, hf, rfl⟩ := ((pl F K g j D.genus2.1 hj.1).1 x).1 hx
    exact ⟨f, hf, rfl⟩
  obtain ⟨C₀, h₀, e₀, -⟩ := c.model D.O F g C hg hC
    (fun d hd => e ▸ hE.exists_supported_monic_pole c pl gp hGrowth hExtend hΦ hτ hj.1 hj' hd.1) fun h _ => by
      obtain ⟨f, hf, e⟩ := off _ (Algebra.subset_adjoin ⟨h, rfl⟩)
      exact e ▸ hE.exists_nonzero_smul_supported hGrowth hf
  refine ⟨C₀, μ, Φ, h₀, geometric_normality_of_both_fibers (F := F) c ge τ hτ C₀ h₀ ?_ ?_, hΦ, (e₀.trans e).symm⟩
  · rw [e₀, e]
    exact IsIntegrallyClosed.of_equiv (Φ.subalgebraMap (regularOff2 j)).toRingEquiv
  · have hReduceFirst := ((c.order_zero_constant_coeff.hReduce _ g C₀ h₀).2.2.2.2.2.1 _ τ).1
    have hB := (c.order_zero_constant_coeff.hMinimalVectors D.κ g _).2 _ hReduceFirst rfl
    rwa [eq_of_le_of_same_genus (A := (C₀.map τ).ring) (Algebra.adjoin_le ?_) ⟨hB.1, hB.2.1⟩ hFirstPart]
    rintro _ ⟨i, rfl⟩
    obtain ⟨f, hf, e⟩ := off _ (e₀.le (Algebra.subset_adjoin ⟨i, rfl⟩))
    exact hE.map_mem_of_generators hGrowth hτ hf e

end ArithmeticCore.MilnorWood2.Field
