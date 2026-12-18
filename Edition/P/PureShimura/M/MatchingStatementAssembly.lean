/- Reading edition
Combines inverse matching, pair compatibility, symplectic diagonalization, and graph
transport hypotheses to assemble a further matching statement whose content depends on
externally defined predicates.
-/

import P.PureShimura.L.LieHomomorphismTransport

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.LinearGroup.SubmoduleModel
open Matrix Module PureShimura2.L PureShimura2.Datum2

theorem height_properties_of_number_field_eq (m0 : FrobeniusNorm) (pair_matching_compatibility : MatrixTransportAxioms) (sp : BoundedSymplecticDiagonalization) (hx : LinearLeafMapIntoTarget) (inducedMap : PairedLeafTransport) (comm : IsogenyImageLevelCompatibility) : ProjectiveHeightLaws := by
  intro D D' T T' σ α y y' y'' u v pa h m m'
  obtain ⟨U, c, c', t⟩ := (sp D).1
  have hd : ∀ a ∈ D.lieCenter U, ∀ x ∈ D'.X, IsKilledByAd D' x (α *ᵥ a) := fun a p x q => by
    obtain ⟨z, s, rfl⟩ := (basis_change_bijective_surjective h).2 q
    exact operator_model_map_hom h.2.2.1 ((c' a).1 p z s)
  obtain ⟨β, hBetaSpec, rk, li, -, z, r⟩ := exists_transported_adjoint_intertwiner m0 pair_matching_compatibility hx inducedMap pa h.2.2 m m' c c' t fun a p => ⟨_, share_channel_self_of_annihilated m' (hd a p)⟩
  obtain ⟨-, a', -, hLeftWitness, -⟩ := T.wf _ _ _ _ m
  obtain ⟨-, b', -, hTargetCondition, -⟩ := T'.wf _ _ _ _ m'
  obtain ⟨β', i, -⟩ := exists_inverse_of_rank_eq (rk.trans h.1) h.2.1
  have e : y'' = realMatrix β *ᵥ y' := sub_eq_zero.1 (eq_zero_of_ad_eq_zero D'.mem (matrix_ext_of_dot_mul_vec fun s x => by
    rw [show _ *ᵥ x = 0 from ad_mulVec_mem_of_generators (W := ⊥) (fun x _ => ?_) x mem_realSpan_top, zero_mulVec]
    obtain ⟨a, p, b, q, f⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := β' *ᵥ x)))
    have g : α *ᵥ b = β *ᵥ b := ratVecEmbed_injective (by
      rw [← (transports_iff_limMatrix hTargetCondition).1 (share_channel_self_of_annihilated m' (hd b q)), ← ratEmbed_mulVec, mulVec_mulVec, (ratCongr_iff_limMatrix_intertwines hLeftWitness hTargetCondition).1 li, ← mulVec_mulVec,
        (transports_iff_limMatrix hLeftWitness).1 (share_channel_self_of_annihilated m ((c' b).1 q)), ratEmbed_mulVec])
    rw [← one_mulVec x, ← i, ← mulVec_mulVec, ← f, mulVec_add, ratCast_add, mulVec_add, show _ *ᵥ countable_algebraicClosure_rat _ = 0 from z a p, ad_sub,
      sub_mulVec, show _ *ᵥ countable_algebraicClosure_rat _ = 0 from operator_model_map_hom hBetaSpec ((c' b).1 q y' a'), ← g, show _ *ᵥ countable_algebraicClosure_rat _ = 0 from hd b q y'' b', sub_zero,
      add_zero]
    exact zero_mem _))
  obtain ⟨hb, r⟩ := r e
  have iso : D.EquivariantBasisChanges D' β := ⟨rk.trans h.1, h.2.1, hb⟩
  refine ⟨β, iso, li, e, fun M p => ?_⟩
  obtain ⟨M', p', d, k⟩ := (comm D D' β iso).2 (3 * M) (by omega)
  have d3 : 3 ∣ M' := (Dvd.intro _ rfl).trans d
  refine ⟨M', p', fun x x' q => ?_⟩
  obtain ⟨x₁, hLiftedXCondition, hLiftedXSpec⟩ := r M' p' x (T.wf _ _ _ _ q.choose_spec.1).1
  obtain ⟨γ, g, _, rfl, rfl⟩ := (((m0 D T σ y y' u m).2.2.2 M' x x₁ p' d3 hLiftedXCondition).2 x x' q).1 (PrimeFiltrationFamily.subset_arithmetic_saturation _ _ rfl)
  obtain ⟨γ', g', f⟩ := k γ g
  obtain ⟨w, n, s⟩ := ((m0 D' T' σ _ _ v m').2.2.2 M' _ _ p' d3 hLiftedXSpec).1 M ((Dvd.intro_left _ rfl).trans d)
  obtain ⟨g1, g2⟩ := ((canonical_heights_holds3 D' _).1 γ').1 g'
  rw [← PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast, mulVec_mulVec, ← ratMatrixToReal_mul, ← f, ratMatrixToReal_mul, ← mulVec_mulVec, PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast]
  refine ⟨_, ((m0 D' T' σ _ _ w n).2.2.1 γ' (((canonical_heights_holds3 D' 3).1 γ').2 ⟨g1, sameValueAt_of_dvd (Dvd.intro _ rfl) g2⟩)).1, ?_⟩
  rw [← one_mul (v M)]
  exact sameValueAt_mul2 (sameValueAt_of_dvd (Dvd.intro_left _ rfl) g2) s

end PureShimura2.LinearGroup.SubmoduleModel
