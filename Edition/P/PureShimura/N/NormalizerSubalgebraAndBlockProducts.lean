/- Reading edition
Constructs the Lie normalizer of a subspace as a subalgebra and uses it with perturbation
bounds to establish the block Lie product properties of compatible slices.
-/

import P.PureShimura.R.RationalSubspaceRealSpans

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.L
open Matrix Module

theorem exists_normalizer_subalgebra {n : ℕ} (L : LieLattice2 n) {R : Type} [Field R] (U : Submodule R (Vec2 n R)) :
    ∃ N : Submodule R (Vec2 n R), Lie.Sub L N ∧ ∀ z, z ∈ N ↔ ∀ x ∈ U, ad L R z *ᵥ x ∈ U :=
  ⟨⟨⟨⟨{z | ∀ x ∈ U, ad L R z *ᵥ x ∈ U}, fun a b x c => by
      rw [ad_add, add_mulVec]; exact add_mem (a x c) (b x c)⟩, fun x c => by
      rw [ad_zero, zero_mulVec]; exact zero_mem _⟩, fun t z a x c => by
      rw [ad_smul, smul_mulVec]; exact U.smul_mem t (a x c)⟩, fun z a w b x c =>
    (congrArg (· ∈ U) (eq_sub_of_add_eq (base_scale_input z w x).symm)).mpr (sub_mem (a _ (b x c)) (b _ (a x c))), fun _ => Iff.rfl⟩

theorem block_lie_products_hold (hc : Lie.Comparison2) (co : Lie.PeriodDomainCompatibility) (overflow_le_bucket_capacity : F.SpecialLieStructure) : F.BlockLieProducts := by
  refine fun D U y => ⟨fun h => ⟨fun x a => ⟨a.1, h.2.1, sub_add_cancel x y ▸ add_mem a.2 h.2.2⟩, Nat.div_le_div_right
    (Submodule.finrank_mono (inf_le_inf_right _ (realSpan_le_realSpan_iff.2 (sInf_le h.2)))), fun x a _ => ⟨a.1, ?_⟩⟩, fun h => ?_⟩
  · obtain ⟨b, hBCondition, hBCompat⟩ := exists_rep_mem_iff_invariant hc co h.1 a.1
    obtain ⟨N, hNPos4, N2⟩ := exists_normalizer_subalgebra D.L (project2 U)
    have s := realSpan_isSub h.2.1 y h.2.2
    have k := s _ ((N2 b).1 ((hBCompat N hNPos4 (hNPos4 y ((N2 y).2 s))).1 (sub_mem ((N2 x).2 (ad_mulVec_mem_of_generators a.2.2)) ((N2 y).2 s))) y h.2.2)
    rw [Lie.monoElt, ad_mul_vec_antisymm b, mulVec_neg, ad_sq_on_pp_eq_neg h.1 hBCondition, neg_neg] at k
    exact (hBCompat _ (realSpan_isSub h.2.1) s).2 k
  obtain ⟨N, hNPos4, N2⟩ := exists_normalizer_subalgebra D.L U
  have M := admissible_minimal_subspace h.1
  have m : D.partner y ≤ N := sInf_le ⟨hNPos4, mem_real_span_iff_rho_add_central.2 fun φ => (N2 _).2 fun x a => functional_comp_ad_mulVec φ y x ▸ mem_real_span_iff_rho_add_central.1 (h.2.2 x a) φ⟩
  have A : D.IsAdmissibleExtension (U ⊔ D.partner y) y := ⟨h.1, fun x a z b => by
    obtain ⟨x, x1, x', hXPrimeMemRight, rfl⟩ := Submodule.mem_sup.1 a
    obtain ⟨z, hZMemLeft, z', hZPrimeMemRight, rfl⟩ := Submodule.mem_sup.1 b
    rw [ad_add, add_mulVec, mulVec_add, mulVec_add, ← add_assoc, ad_mul_vec_antisymm x z']
    exact Submodule.add_mem_sup (add_mem (add_mem (h.2.1 x x1 z hZMemLeft) (neg_mem ((N2 _).1 (m hZPrimeMemRight) x x1)))
      ((N2 _).1 (m hXPrimeMemRight) z hZMemLeft)) (M.2.1 x' hXPrimeMemRight z' hZPrimeMemRight), realSpan_le_realSpan_iff.2 le_sup_right M.2.2⟩
  have I := compatible_inf h (compatible_of_admissible M)
  have e := Submodule.finrank_sup_add_finrank_inf_eq (project2 U ⊓ D.pp y) (project2 (D.partner y) ⊓ D.pp y)
  rw [← inf_inf_distrib_right, ← realSpan_inf, le_antisymm (sup_le (inf_le_inf_right (D.pp y) (realSpan_le_realSpan_iff.2 (le_sup_left (b := D.partner y))))
    (inf_le_inf_right _ (realSpan_le_realSpan_iff.2 le_sup_right))) fun w a => ?_, finrank_inf_pp_eq_two_mul (compatible_of_admissible A), finrank_inf_pp_eq_two_mul I,
    finrank_inf_pp_eq_two_mul h, finrank_inf_pp_eq_two_mul (compatible_of_admissible M), ← (overflow_le_bucket_capacity D _ y I).2.2.2.2.2.2.1, Datum2.slice, complexSpan_inf, inf_inf_distrib_right] at e
  · exact ⟨A, by unfold Datum2.sd Datum2.slice; omega⟩
  obtain ⟨u, u1, v, v1, rfl⟩ := Submodule.mem_sup.1 (realSpan_sup.le a.1)
  rw [← neg_mem_iff, ← ad_sq_on_pp_eq_neg h.1 a.2, mulVec_add, mulVec_add]
  exact Submodule.add_mem_sup ⟨ad_mulVec_mem_of_generators h.2.2 _ (ad_mulVec_mem_of_generators h.2.2 u u1), _, rfl⟩
    ⟨ad_mulVec_mem_of_generators (compatible_of_admissible M).2.2 _ (ad_mulVec_mem_of_generators (compatible_of_admissible M).2.2 v v1), _, rfl⟩

end PureShimura2.L
