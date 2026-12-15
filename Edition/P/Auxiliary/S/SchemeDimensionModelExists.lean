/- Reading edition
Shows every positively homogeneous form admits a scheme dimension model, by combining a
limit relation, its filtration properties and an associated rank realization.
-/

module

public import P.Auxiliary.L.LimitRelationGaussianRealizability
public import P.Auxiliary.L.LimitRelationSchemeAsymptotics
public import P.Auxiliary.P.ProductExtensionExistence
public import P.Auxiliary.S.StepRealizationDimensions
public import P.Auxiliary.S.SchemeValueIntegralLimit
public import P.Auxiliary.O.OrderedRankRealizationExists

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation

theorem exists_witness_of_pos_homogeneous (F : Flat) (hF : F.PositivelyHomogeneous) : Nonempty (SchemeDimensionModel F) := by
  obtain ⟨r, hr, hRInit⟩ := exists_eigen_rank_limit F
  have h0 : PartitionFiltrationModel r := ⟨hRInit, hr.move, hr.chain_of_normal, hr.add⟩
  obtain ⟨ρ⟩ := r.nonempty_associated_structure
  obtain ⟨m⟩ := h0.exists_filtration_model ρ
  refine ⟨⟨m.W.N, h0.mass2 m, m.F, h0.dim_column_span_move_eq m, h0.exists_gaussian_dim m, h0.add' m,
    imported_chain_of_disjoint_realizations h0 m fun _ _ hd => nonempty_disjoint_index_witness hF hr h0 hd, ?_⟩⟩
  intro σ κ _ _ _ s I E hs U hU
  obtain ⟨w⟩ := nonempty_disjoint_index_witness hF hr h0 (disjoint_empty_right I)
  obtain ⟨V, hVU, hV, hmem⟩ := mem_nhds_iff.1 hU
  refine mem_of_superset (eventually_curry_iff.2 ?_) (Set.preimage_mono hVU)
  filter_upwards [tendsto_log_scheme_integrated_dim h0 m w.A s ⟨fun i => ⟨(hs.1 i).1, (hs.1 i).2.1⟩, hs.2⟩
    (hV.mem_nhds hmem), eventually_gt_atTop 0] with L hL hLPos7
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · simp only [Fintype.card_eq_zero, Nat.cast_zero, zero_mul] at hL
    exact .of_forall fun j => by simpa [normalizedSchemeValue] using hL
  have t := ((hr.schemeTensor hF s I E hs (Nat.cast_pos.2 hLPos7)).sub_const
    ((L : ℝ) * Real.log (Fintype.card σ))).const_mul (Fintype.card σ : ℝ)
  rw [← mul_sub] at t
  exact (t.congr fun j => by simp only [normalizedSchemeValue]; ring) (hV.mem_nhds hL)

end AuxiliaryTheory.PlanarValuation
