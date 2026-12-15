/- Reading edition
Proves that rational basis changes intertwining two adjoint representations pull period
points back, act bijectively on the domains, and hence transport the Lie domain data
between isomorphic structures.
-/

import P.PureShimura.R.RationalSubspaceRealSpans

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.L
open Matrix Module

theorem mem_periodPoints_of_conj {n : ℕ} {L L' : LieLattice2 n} {g g' : SquareMatrix n ℝ} (e : g * g' = 1) (h : ∀ x, g * ad L ℝ x = ad L' ℝ (g *ᵥ x) * g)
    {x : Vec2 n ℝ} (a : g *ᵥ x ∈ periodPoints2 L') : x ∈ periodPoints2 L := by
  have e' := mul_eq_one_comm.1 e
  have k : gᵀ * killingMatrix2 L' ℝ * g = killingMatrix2 L ℝ := matrix_ext_of_dot_mul_vec fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, killing_eq_trace_ad_mul, killing_eq_trace_ad_mul, ← mul_one (_ * _), ← e,
      ← mul_assoc, trace_mul_comm, mul_assoc, ← h, ← mul_assoc _ g, ← h, mul_assoc g, ← mul_assoc g', e', one_mul]
  have p := fun m => (SemiconjBy.pow_right (h x) m).eq
  have u : IsUnit g := ⟨⟨g, g', e, e'⟩, rfl⟩
  refine ⟨u.mul_left_cancel (by rw [p, a.1, mul_neg, h, neg_mul]), ?_⟩
  convert a.2.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2 u) using 1
  rw [conjTranspose_eq_transpose_of_trivial, ← k]
  simp only [mul_neg, neg_mul, mul_assoc, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, p, mul_one, one_mul]

variable {D D' : Datum2} {α : Matrix (Fin D'.n) (Fin D.n) ℚ}
theorem realMatrix_mul_ad_eq_ad_mul (h : D.Hom D' α) (x : Vec2 D.n ℝ) : realMatrix α * ad D.L ℝ x = ad D'.L ℝ (realMatrix α *ᵥ x) * realMatrix α := by
  induction (mem_realSpan_top : x ∈ _) using Submodule.span_induction with
  | mem x a =>
    obtain ⟨x, -, rfl⟩ := a
    rw [realMatrix_mulVec_cast, ad_rat_cast_real, ad_rat_cast_real, ← ratMatrixToReal_mul, h.1, ratMatrixToReal_mul]
  | zero => simp [ad_zero]
  | add x z _ _ a b => rw [mulVec_add, ad_add, ad_add, Matrix.mul_add, Matrix.add_mul, a, b]
  | smul c x _ a => rw [mulVec_smul, ad_smul, ad_smul, Matrix.mul_smul, Matrix.smul_mul, a]
theorem basis_change_bijective_surjective (h : D.EquivariantBasisChanges D' α) : Function.Bijective (realMatrix α).mulVec ∧ D'.X ⊆ (realMatrix α).mulVec '' D.X := by
  have k := realMatrix_mul_ad_eq_ad_mul h.2.2
  obtain ⟨⟨n, L, y, hy⟩, n', L', y', hy'⟩ := D, D'
  obtain ⟨h1, rfl : n = n', -, h2⟩ := h
  obtain ⟨u, hu⟩ := (mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq
    (h1.trans (finrank_fin_fun ℚ).symm)))).map (Rat.castHom ℝ).mapMatrix
  replace hu : realMatrix α = u.1 := hu.symm
  replace h2 : realMatrix α *ᵥ y ∈ hermitianDomain2 L' y' := h2 y (mem_connectedComponentIn hy)
  rw [hu] at k h2 ⊢
  have e : ∀ x, u.1 *ᵥ u⁻¹.1 *ᵥ x = x := fun x => by rw [mulVec_mulVec, u.mul_inv, one_mulVec]
  exact ⟨⟨mulVec_injective_iff_isUnit.2 u.isUnit, mulVec_surjective_iff_isUnit.2 u.isUnit⟩, fun x a =>
    ⟨_, (isPreconnected_connectedComponentIn.image (u⁻¹.1 *ᵥ ·) (continuous_const.matrix_mulVec
      continuous_id).continuousOn).subset_connectedComponentIn (F := periodPoints2 L) ⟨_, h2, (mulVec_mulVec _ _ _).trans (by
        rw [u.inv_mul, one_mulVec])⟩ (Set.image_subset_iff.2 fun z b => mem_periodPoints_of_conj u.mul_inv k
          ((e z).symm ▸ connectedComponentIn_subset _ _ b :)) ⟨x, a, rfl⟩, e x⟩⟩

theorem lie_domain_transport_by_isomorphism2 : F.LieDomainTransportByIsomorphism := by
  intro D D' α U y h hU
  obtain ⟨⟨inj, hBracket⟩, on⟩ := basis_change_bijective_surjective h
  have k : ∀ x z, realMatrix α *ᵥ ad D.L ℝ x *ᵥ z = ad D'.L ℝ (realMatrix α *ᵥ x) *ᵥ realMatrix α *ᵥ z := fun x z => by
    rw [mulVec_mulVec, realMatrix_mul_ad_eq_ad_mul h.2.2, mulVec_mulVec]
  have k' : ∀ x z, α *ᵥ ad D.L ℚ x *ᵥ z = ad D'.L ℚ (α *ᵥ x) *ᵥ α *ᵥ z := fun x z => by
    rw [mulVec_mulVec, h.2.2.1, mulVec_mulVec]
  have s1 : ∀ U, D.Sub U → D'.Sub (U.map α.mulVecLin) := by
    rintro U a _ ⟨x, b, rfl⟩ _ ⟨z, c, rfl⟩
    exact ⟨_, a x b z c, k' x z⟩
  have s2 : ∀ U, D'.Sub U → D.Sub (U.comap α.mulVecLin) := fun U a x b z c =>
    (congrArg (· ∈ U) (k' x z)).mpr (a _ b _ c)
  have m : ∀ U x, realMatrix α *ᵥ x ∈ project2 (Submodule.map α.mulVecLin U) ↔ x ∈ project2 U := fun U x => by
    rw [map_real_span_mem]
    exact ⟨fun ⟨z, a, b⟩ => inj b ▸ a, fun a => ⟨x, a, rfl⟩⟩
  have p : project2 (U.map α.mulVecLin) ⊓ D'.pp (realMatrix α *ᵥ y) = (project2 U ⊓ D.pp y).map (realMatrix α).mulVecLin := by
    rw [Submodule.map_inf _ inj, map_real_span_mem]
    refine congrArg _ (le_antisymm ?_ ?_)
    · rintro _ ⟨z, rfl⟩
      obtain ⟨z, rfl⟩ := hBracket z
      exact ⟨_, ⟨z, rfl⟩, k y z⟩
    · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨_, (k y z).symm⟩
  have N : D'.TorsionMatrixCompatibility (U.map α.mulVecLin) (realMatrix α *ᵥ y) := ⟨h.2.2.2 y hU.1, s1 U hU.2.1, by
    rintro _ ⟨x, a, rfl⟩
    rw [mulVecLin_apply, ← realMatrix_mulVec_cast, ← k, m]
    exact hU.2.2 x a⟩
  refine ⟨N, Set.Subset.antisymm ?_ fun x a => ?_, by
    rw [Datum2.hFinMod, p, ← (Submodule.equivMapOfInjective (realMatrix α).mulVecLin inj _).finrank_eq, Datum2.hFinMod],
    le_antisymm (sInf_le ⟨s1 _ (admissible_minimal_subspace hU.1).2.1, (m _ _).2 (admissible_minimal_subspace hU.1).2.2⟩) (Submodule.map_le_iff_le_comap.2
      (sInf_le ⟨s2 _ (admissible_minimal_subspace N.1).2.1, mem_realSpan_comap_iff.2 (admissible_minimal_subspace N.1).2.2⟩)), fun t => ⟨N, fun U' a b =>
        Submodule.map_le_iff_le_comap.2 (t.2 _ (s2 _ a) fun x c => mem_realSpan_comap_iff.2 (b (p.ge ⟨x, c, rfl⟩)))⟩⟩
  · rintro _ ⟨x, a, rfl⟩
    exact ⟨h.2.2.2 x a.1, mulVec_sub (realMatrix α) x y ▸ (m _ _).2 a.2⟩
  · obtain ⟨x, b, rfl⟩ := on a.1
    exact ⟨x, ⟨b, (m _ _).1 ((mulVec_sub (realMatrix α) x y).symm ▸ a.2)⟩, rfl⟩

end PureShimura2.L
