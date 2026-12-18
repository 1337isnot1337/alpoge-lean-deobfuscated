/- Reading edition
Combines many previously established hypotheses on matchings, subspaces, and symplectic
structure to assemble a principal matching statement for pairs of domains.
-/

import P.PureShimura.L.LieHomomorphismTransport

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.LinearGroup.SubmoduleModel
open Matrix Module PureShimura2.L PureShimura2.Datum2

theorem solveDeterminedBy : PairedTransportReduction := by
  intro hPrecond m0 k hKSpec pair_matching_compatibility sp hx pc graphSubgroup hGraphProp rc D D' C C' σ α y y' y'' u v h m m'
  obtain ⟨U, c, c', t⟩ := (sp D).1
  obtain ⟨a, a', -, hAA, -⟩ := C.wf _ _ _ _ m
  obtain ⟨b, b', -⟩ := C'.wf _ _ _ _ m'
  have ho := fun x => hGraphProp D' (correspondenceOfDatum C') σ _ _ v x (pc D' D' C' C') m'
  obtain ⟨β, hBetaSpec, -, li, hBetaProp, z, r⟩ := exists_transported_adjoint_intertwiner (T := correspondenceOfDatum C) (T' := correspondenceOfDatum C') m0 pair_matching_compatibility hx graphSubgroup (pc D D' C C') h m m' c c' t fun x p =>
    (ho _ (operator_model_map_hom h.1 ((c' x).1 p y a))).imp fun _ => And.right
  obtain ⟨v', w, -⟩ := (m0 D' (correspondenceOfDatum C') σ _ _ v m').1
  have d := ((hPrecond D U y).2 (t y a).1).2.1
  have im : ∀ (γ : weights5 D'.n D.n ℚ), ∀ x ∈ D.X, realMatrix γ *ᵥ x ∈ project2 (U.map γ.mulVecLin) := fun γ x p => by
    rw [map_real_span_mem]; exact ⟨x, (t x p).2.1, rfl⟩
  have c1 : IsModularlyIntertwined v (U.map α.mulVecLin) (U.map β.mulVecLin) := mapsSubspace_of_ratVectors w.c (by
    rintro _ ⟨x, p, rfl⟩
    rw [mulVecLin_apply, ← ratEmbed_mulVec, mulVec_mulVec, (ratCongr_iff_limMatrix_intertwines hAA w.c).1 li, ← mulVec_mulVec]
    exact ratEmbed_mulVec_mem_baseChange (fun z q => Submodule.mem_map_of_mem q) ((mapsSubspace_iff_baseChange hAA).1 hBetaProp _ (ratEmbed_mem_baseChange_iff.2 p)))
  let W := LinearMap.ker (toBilin' (killingMatrix2 D'.L ℝ) y'')
  have c2 := (hKSpec D' v v' w).2.1 (D'.lieCenter (U.map α.mulVecLin)) ((W.restrictScalars ℚ).comap
      ((Algebra.linearMap ℚ ℝ).compLeft _)) fun x p => by
    have q : IsKilledByAd D' (realMatrix α *ᵥ y) x := mem_realSpan_centralizer_iff.1 (cast_mem_realSpan p) _ (im α y a)
    obtain ⟨x', -, l⟩ := ho x q
    have := rc D' C' σ (realMatrix α *ᵥ y) _ v x x' m' q l
    rw [((sp D').2 _ b).2.2 _ (hom_map_shift_stable h.1 d) _ (im α y a) _ (cast_mem_realSpan p), Complex.ofReal_zero, mul_zero, map_zero] at this
    exact ⟨x', (toBilin'_apply' _ _ _).trans (Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left
      Complex.I_ne_zero)), l⟩
  have hSpanLe : project2 (D'.lieCenter (U.map β.mulVecLin)) ≤ W := realSpan_le_iff.2 fun x p => by
    have := (mapsSubspace_iff_baseChange w.c).1 c2 _ ((mapsSubspace_iff_baseChange w.symm.c).1 (k D' v v' w _ _ c1).2.2.2.1 _ (ratEmbed_mem_baseChange_iff.2 p))
    rwa [w.nonsing_inv_mul_eq_one, ratEmbed_mem_baseChange_iff] at this
  have zc : y'' - realMatrix β *ᵥ y' ∈ project2 (D'.lieCenter (U.map β.mulVecLin)) := mem_realSpan_centralizer_iff.2 fun x p => by
    rw [ad_mul_vec_antisymm, neg_eq_zero]
    exact ad_mulVec_mem_of_generators (W := ⊥) (by rintro _ ⟨x, p, rfl⟩; exact z x p) x p
  have e : y'' = realMatrix β *ᵥ y' := sub_eq_zero.1 (((sp D').2 _ b').2.1 _ (by
    have := ad_mulVec_self (L := D'.L) (y'' - realMatrix β *ᵥ y')
    rwa [ad_sub, sub_mulVec, mem_realSpan_centralizer_iff.1 zc _ (im β y' a'), sub_zero] at this) (by
    rw [bounded_generated_field_properties, sub_dotProduct, ← toBilin'_apply', hSpanLe zc]
    exact (sub_eq_zero.2 (((sp D').2 _ b).2.2 _ (hom_map_shift_stable hBetaSpec d) _ (im β y' a') _ zc).symm).ge))
  exact ⟨β, (r e).1, li, e⟩

end PureShimura2.LinearGroup.SubmoduleModel
