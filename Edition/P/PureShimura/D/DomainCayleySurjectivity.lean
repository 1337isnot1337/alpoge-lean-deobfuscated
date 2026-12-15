/- Reading edition
Shows that every point of the connected domain is a Cayley translate of some ball element,
and uses this to establish a bounded Frobenius prime property.
-/

import P.PureShimura.C.ComplexStructureEigenspaces

set_option autoImplicit false
noncomputable section
namespace PureShimura2.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
variable {n : ℕ} {D : Datum2} {y b : Vec2 D.n ℝ} {w : Vec2 D.n ℂ}

theorem bounded_frobenius_prime_holds : N.BoundedFrobeniusPrime := fun D => ⟨fun y h => by
  have p := mem_periods_of_mem_domain h
  have k : ∀ x ∈ D.X, ∃ b ∈ shiftedVertexProduct D.L y, twistedBlock D.L y b = x := fun x m => (hermitianDomain_complexModel_eq_image p).1.le ((component_eq_domain h).ge m)
  have c : Continuous D.pm := by
    have : Continuous D.complexAdjoint := continuous_ad2.comp (complexifyLinear _).continuous_of_finiteDimensional
    unfold Datum2.pm
    fun_prop
  refine ⟨fun x m => ?_, fun x m => ?_⟩ <;> obtain ⟨b, q, rfl⟩ := k x m
  · have a := ContinuousAt.comp (f := fun x => D.pm x * D.pm y + (1 - D.pm x) * (1 - D.pm y))
      (continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt (projector_mix_det_ne_zero p q).isUnit.unit)) (by fun_prop)
    exact (((Continuous.matrix_mulVec continuous_fst continuous_snd).continuousAt.comp
      (a.prodMk (c.matrix_mulVec continuous_const).continuousAt)).const_smul I).continuousWithinAt
  rw [coord_cayley_eq_residue p q]
  refine ⟨lowerProj_on_negI_eigen (residue_eigen_negI q.1), cayley_coordinate_relation h q, projector_mix_det_ne_zero p q, fun O o => ?_⟩
  obtain ⟨O', o', s⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 o
  have r : Filter.Tendsto (fun (ξ : Vec2 D.n ℂ) i => (ξ i).re) (𝓝 (Lie.residue_partition_sum_mem D.L y b)) (𝓝 b) :=
    Continuous.tendsto' (by fun_prop) _ _ (residue_re_eq y b)
  filter_upwards [nhdsWithin_le_nhds (r ((continuousAt_cayley2 q).preimage_mem_nhds o')), nhdsWithin_le_nhds (r (anti_fixed_ball_mem_nhds p q)),
    self_mem_nhdsWithin] with ξ a1 a2 a3
  obtain ⟨u, v⟩ := odd_realPart_of_eigen_neg_I (eigen_neg_I_of_lowerProj_fixed p a3)
  exact ⟨_, s ⟨a1, (cayley_coordinate_relation h (a2 u)).1⟩, (coord_cayley_eq_residue p (a2 u)).trans v⟩, exp_ad_preserves_domain D⟩


end PureShimura2.L
