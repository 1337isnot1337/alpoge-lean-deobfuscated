/- Reading edition
Studies eigenspaces of ad h for a split gadget, showing eigenvalues lie in {0, ±1/2, ±1},
Killing orthogonality, involution symmetry, and an exponential factorization of points in
the domain.
-/

import P.PureShimura.T.TensorPowerMatrixMinors
import P.PureShimura.E.ExponentialAdjointAutomorphisms
import P.PureShimura.S.SpectralCalculusForQSymmetricMatrices
set_option autoImplicit false
noncomputable section
namespace PureShimura2.EntrywiseAnalyticAt.G
open Matrix Complex Filter Topology Metric
open PureShimura2.L NormedSpace
theorem mulVec_eq_zero_of_exp_fixed {a : Type} [Fintype a] [DecidableEq a] {M x : Matrix a a ℝ} (hM : M.PosDef) (h : xᵀ * M = M * x)
    {v : a → ℝ} (e : exp x *ᵥ v = v) : x *ᵥ v = 0 := by
  by_contra h0
  have hd := hasDerivAt_bilinear_exp_smul x (M *ᵥ x *ᵥ v) v
  obtain ⟨t, -, ht⟩ := exists_hasDerivAt_eq_zero (f := fun s : ℝ => (M *ᵥ x *ᵥ v) ⬝ᵥ exp (s • x) *ᵥ v) one_pos
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (by simp only [zero_smul, NormedSpace.exp_zero, one_mulVec, one_smul, e]) fun t _ => hd t
  have h1 : exp (t • x) = exp ((t / 2) • x) * exp ((t / 2) • x) := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul, add_halves]
  have h2 : (exp ((t / 2) • x))ᵀ * M = M * exp ((t / 2) • x) := by
    rw [← Matrix.exp_transpose, show ((t / 2) • x)ᵀ = M * ((t / 2) • x) * M⁻¹ by
      rw [Matrix.mul_smul, ← h, Matrix.smul_mul, mul_nonsing_inv_cancel_right _ _ hM.det_pos.ne'.isUnit, transpose_smul],
      Matrix.exp_conj _ _ hM.isUnit, nonsing_inv_mul_cancel_right _ _ hM.det_pos.ne'.isUnit]
  have h4 := mulVec_injective_iff_isUnit.2 (Matrix.isUnit_exp ((t / 2) • x))
  rw [h1] at ht
  clear hd h1 e
  generalize exp ((t / 2) • x) = g at h2 h4 ht
  generalize x *ᵥ v = w at h0 ht
  have h3 := hM.dotProduct_mulVec_pos (x := g *ᵥ w) fun h5 => h0 (h4 (h5.trans (mulVec_zero _).symm))
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h2, ← mulVec_mulVec, dotProduct_comm] at ht
  exact h3.ne' ht
variable {n : ℕ} {L : LieLattice2 n} {x y h u v : Fin n → ℝ} {a b : ℝ}
variable (L) in
abbrev LaurentPoly (h : Fin n → ℝ) (a : ℝ) : Submodule ℝ (Fin n → ℝ) := Module.End.eigenspace (ad L ℝ h).mulVecLin a
theorem mem_eigenspace_iff3 : v ∈ LaurentPoly L h a ↔ ad L ℝ h *ᵥ v = a • v := Module.End.mem_eigenspace_iff
theorem ad_mem_eigenspace_add (hu : u ∈ LaurentPoly L h a) (hWitness : v ∈ LaurentPoly L h b) : ad L ℝ u *ᵥ v ∈ LaurentPoly L h (a + b) := by
  rw [mem_eigenspace_iff3] at *
  rw [base_scale_input, hu, hWitness, ad_smul, smul_mulVec, mulVec_smul, add_smul]
theorem killing_eigenspace_orthogonal (hu : u ∈ LaurentPoly L h a) (hWitness : v ∈ LaurentPoly L h b) (e : a + b ≠ 0) : u ⬝ᵥ killingMatrix2 L ℝ *ᵥ v = 0 := by
  have := killing_ad_mulVec_left (L := L) h u v
  rw [mem_eigenspace_iff3.1 hu, mem_eigenspace_iff3.1 hWitness, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
  exact (mul_eq_zero.1 (by linear_combination this)).resolve_left e
theorem eq_zero_of_twisted_killing_zero (hy : y ∈ periodPoints2 L) (e : v ⬝ᵥ killingMatrix2 L ℝ *ᵥ twistMatrix L y *ᵥ v = 0) : v = 0 := by_contra fun h0 => by
  have := hy.2.dotProduct_mulVec_pos h0
  rw [star_trivial, neg_mulVec, ← mulVec_mulVec, dotProduct_neg] at this
  exact this.ne' (neg_eq_zero.2 e)
theorem consequence_of_common_and_shared (hy : y ∈ periodPoints2 L) (W : Submodule ℝ (Fin n → ℝ)) (v : Fin n → ℝ) :
    ∃ w ∈ W, ∀ u ∈ W, u ⬝ᵥ killingMatrix2 L ℝ *ᵥ twistMatrix L y *ᵥ (v - w) = 0 := by
  let B : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ := (Matrix.toLinearMap₂' ℝ (killingMatrix2 L ℝ * twistMatrix L y)).flip
  have hB : ∀ w u, B w u = u ⬝ᵥ killingMatrix2 L ℝ *ᵥ twistMatrix L y *ᵥ w := fun w u => by
    rw [mulVec_mulVec]; exact Matrix.toLinearMap₂'_apply' (killingMatrix2 L ℝ * twistMatrix L y) u w
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := B.domRestrict₁₂ W W)
    Subspace.dual_finrank_eq.symm).1 ((injective_iff_map_eq_zero _).2 fun w hw =>
      Subtype.ext (eq_zero_of_twisted_killing_zero hy ((hB _ _).symm.trans (LinearMap.congr_fun hw w)))) ((B v).domRestrict W)
  exact ⟨w, w.2, fun u hu => by
    rw [← hB, map_sub, LinearMap.sub_apply, sub_eq_zero]; exact (LinearMap.congr_fun hw ⟨u, hu⟩).symm⟩
theorem involution_mulVec_involution (hy : y ∈ periodPoints2 L) (v : Fin n → ℝ) : twistMatrix L y *ᵥ twistMatrix L y *ᵥ v = v := by
  rw [mulVec_mulVec, involution_mul_self hy.1, one_mulVec]
theorem ad_transpose_twisted_killing (hy : y ∈ periodPoints2 L) (e : twistMatrix L y *ᵥ h = -h) :
    (ad L ℝ h)ᵀ * -(killingMatrix2 L ℝ * twistMatrix L y) = -(killingMatrix2 L ℝ * twistMatrix L y) * ad L ℝ h := by
  rw [mul_neg, neg_mul, ← mul_assoc, ad_transpose_killing, mul_assoc (killingMatrix2 L ℝ) (twistMatrix L y), isAut_involution hy.1 h, e, ad_neg]
  simp only [neg_mul, mul_neg, mul_assoc]
theorem involution_mem_eigenspace_neg (hy : y ∈ periodPoints2 L) (e : twistMatrix L y *ᵥ h = -h) (hWitness : v ∈ LaurentPoly L h a) : twistMatrix L y *ᵥ v ∈ LaurentPoly L h (-a) := by
  have := (isAut_involution hy.1).monoElt h v
  rw [mem_eigenspace_iff3.1 hWitness, e, ad_neg, neg_mulVec, mulVec_smul] at this
  rw [mem_eigenspace_iff3, neg_smul, this, neg_neg]

theorem involution_conj_exp_neg_ad (hy : y ∈ periodPoints2 L) (e : twistMatrix L y *ᵥ v = -v) : twistMatrix L y * exp (-ad L ℝ v) * twistMatrix L y = exp (ad L ℝ v) := by
  have h2 := involution_mul_self hy.1
  have := Matrix.exp_conj (twistMatrix L y) (-ad L ℝ v) (IsUnit.of_mul_eq_one _ h2)
  rw [inv_eq_right_inv h2] at this
  rw [← this, ← ad_neg, ← (isAut_involution hy.1).ad_mulVec_eq_conj h2, mulVec_neg, e, neg_neg]

variable (L) in
structure IsSplitGadget (x h : Fin n → ℝ) : Prop where
  mem : x ∈ periodPoints2 L
  p : twistMatrix L x *ᵥ h = -h
  degree_blockSum_ge : ad L ℝ h ^ 3 *ᵥ x = ad L ℝ h *ᵥ x
  binaryValuation : ad L ℝ h * (ad L ℝ h ^ 2 - 1) * ((4 : ℝ) • ad L ℝ h ^ 2 - 1) = 0
variable (L) in
def traceOrthogonalCenter (h : Fin n → ℝ) : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ {w | ∃ u ∈ LaurentPoly L h 1, ∃ z, w = ad L ℝ u *ᵥ z}
namespace IsSplitGadget
variable (t : IsSplitGadget L x h)
include t
theorem up (hWitness : v ∈ LaurentPoly L h a) (ha : 0 < a) : v = 0 ∨ a = 1 ∨ a = 2⁻¹ := by
  have h1 := congrArg (· *ᵥ v) t.binaryValuation
  have h2 : (a * (a + 1) * (2 * a + 1) * ((a - 1) * (2 * a - 1))) • v = 0 := by
    simp only [← mulVec_mulVec, sub_mulVec, smul_mulVec, sq, one_mulVec, mem_eigenspace_iff3.1 hWitness, mulVec_smul, mulVec_sub,
      zero_mulVec] at h1
    rw [← h1]
    module
  rcases smul_eq_zero.1 h2 with h3 | h3
  · exact Or.inr ((mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (by positivity))).imp (fun h => by linarith)
      fun h => by linarith)
  · exact Or.inl h3
theorem hundred_le_lam (hWitness : v ∈ LaurentPoly L h a) (ha : 1 < a) : v = 0 :=
  (t.up hWitness (by linarith)).resolve_right (by rintro (h | h) <;> linarith)
theorem huPos2 (hWitness : v ∈ LaurentPoly L h a) (ha : 0 < a) : v ∈ LaurentPoly L h 1 ⊔ LaurentPoly L h 2⁻¹ := by
  rcases t.up hWitness ha with rfl | rfl | rfl
  exacts [zero_mem _, Submodule.mem_sup_left hWitness, Submodule.mem_sup_right hWitness]
theorem exists_lattice_matrix_factorization : ad L ℝ x *ᵥ ad L ℝ h *ᵥ x = h := by
  have := t.p
  rw [twistMatrix, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, ad_mul_vec_antisymm x h, mulVec_neg] at this
  linear_combination (norm := module) (-2⁻¹ : ℝ) • this
theorem taggedConsistencyRows : ∃ p ∈ LaurentPoly L h 1, ∃ m ∈ LaurentPoly L h (-1), ad L ℝ h *ᵥ x = p + m ∧ h = (2 : ℝ) • ad L ℝ p *ᵥ m := by
  have h1 := t.degree_blockSum_ge
  have h2 := t.exists_lattice_matrix_factorization
  rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at h1
  set r := ad L ℝ h *ᵥ x with hr
  have hp : (2⁻¹ : ℝ) • (r + ad L ℝ h *ᵥ r) ∈ LaurentPoly L h 1 := by
    rw [mem_eigenspace_iff3, mulVec_smul, mulVec_add, h1]; module
  have hm : (2⁻¹ : ℝ) • (r - ad L ℝ h *ᵥ r) ∈ LaurentPoly L h (-1) := by
    rw [mem_eigenspace_iff3, mulVec_smul, mulVec_sub, h1]; module
  refine ⟨_, hp, _, hm, by module, ?_⟩
  have h3 := base_scale_input (L := L) h x r
  rw [h2, ← hr, ad_mulVec_self, ad_mulVec_self, zero_add] at h3
  have h4 := base_scale_input (L := L) h x (ad L ℝ h *ᵥ r)
  rw [← h3, mulVec_zero, h1, h2, ← hr] at h4
  simp only [ad_smul, ad_add, smul_mulVec, add_mulVec, mulVec_smul, mulVec_sub, ad_mulVec_self, ad_mul_vec_antisymm (ad L ℝ h *ᵥ r) r]
  linear_combination (norm := module) (-1 : ℝ) • h4
theorem cellsFromWires (hWitness : v ∈ LaurentPoly L h 2⁻¹) : v ∈ traceOrthogonalCenter L h := by
  obtain ⟨p, hp, m, hm, -, e⟩ := t.taggedConsistencyRows
  have h1 := base_scale_input (L := L) p m v
  have h2 := mem_eigenspace_iff3.1 hWitness
  rw [t.hundred_le_lam (ad_mem_eigenspace_add hp hWitness) (by norm_num), mulVec_zero, add_zero] at h1
  rw [e, ad_smul, smul_mulVec, ← h1] at h2
  exact (Submodule.smul_mem_iff _ (by norm_num : (2⁻¹ : ℝ) ≠ 0)).1
    (h2 ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, hp, _, rfl⟩))
theorem norm2 (hy : y ∈ periodPoints2 L) (e : ad L ℝ h *ᵥ twistMatrix L y *ᵥ h = 0) : twistMatrix L y *ᵥ h = -h := by
  obtain ⟨c⟩ := nonempty_of_posDef_selfAdjoint t.mem.2 (ad_transpose_twisted_killing t.mem t.p)
  refine ad_injective hy ((c.ext' fun a _ v hWitness => ?_).trans (ad_neg h).symm)
  rw [neg_mulVec, hWitness, ← add_eq_zero_iff_eq_neg]
  have h1 : ad L ℝ (twistMatrix L y *ᵥ h) *ᵥ v + a • v ∈ LaurentPoly L h a := add_mem
    (by simpa using ad_mem_eigenspace_add (mem_eigenspace_iff3.2 (e.trans (zero_smul ℝ _).symm)) (mem_eigenspace_iff3.2 hWitness)) (Submodule.smul_mem _ _ (mem_eigenspace_iff3.2 hWitness))
  refine eq_zero_of_twisted_killing_zero hy ?_
  have h2 := killing_ad_mulVec_left (L := L) h (ad L ℝ (twistMatrix L y *ᵥ h) *ᵥ v + a • v) (twistMatrix L y *ᵥ v)
  rw [mem_eigenspace_iff3.1 h1, smul_dotProduct] at h2
  rw [mulVec_add, (isAut_involution hy.1).monoElt, involution_mulVec_involution hy, mulVec_smul, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, h2,
    add_neg_cancel]
theorem sigma_equivariant (hy : y ∈ hermitianDomain2 L x) : ∃ b ∈ traceOrthogonalCenter L h, ∃ a ∈ traceOrthogonalCenter L h, ∃ y' ∈ hermitianDomain2 L x, twistMatrix L y' *ᵥ h = -h ∧
    y = exp (ad L ℝ b) *ᵥ exp (ad L ℝ a) *ᵥ y' := by
  have hy0 : y ∈ periodPoints2 L := connectedComponentIn_subset _ _ hy
  obtain ⟨c⟩ := nonempty_of_posDef_selfAdjoint t.mem.2 (ad_transpose_twisted_killing t.mem t.p)
  obtain ⟨_, hw, hk⟩ := consequence_of_common_and_shared hy0 (LaurentPoly L h 1 ⊔ LaurentPoly L h 2⁻¹) h
  obtain ⟨b, hb, a, ha, rfl⟩ := Submodule.mem_sup.1 hw
  set k := twistMatrix L y *ᵥ (h - (b + a)) with hk'
  have h1 : ∀ s, s < 0 → c.E s *ᵥ k = 0 := fun s hs => eq_zero_of_twisted_killing_zero t.mem (by
    have h2 := involution_mem_eigenspace_neg t.mem t.p (mem_eigenspace_iff3.2 (c.mulVec_proj_eigen s k))
    have h3 := hk _ (t.huPos2 h2 (neg_pos.2 hs))
    rw [← c.sum_proj_mulVec k, mulVec_sum (killingMatrix2 L ℝ), dotProduct_sum, c.sum_proj_mulVec, Finset.sum_eq_single s
      (fun s' _ e => killing_eigenspace_orthogonal h2 (mem_eigenspace_iff3.2 (c.mulVec_proj_eigen s' k)) fun h => e (by linarith))
      fun e => by rw [c.proj_eq_zero_of_not_mem e, zero_mulVec, mulVec_zero (killingMatrix2 L ℝ), dotProduct_zero]] at h3
    rwa [killing_symm])
  have h2 : ad L ℝ (h - (b + a)) *ᵥ k ∈ LaurentPoly L h 1 ⊔ LaurentPoly L h 2⁻¹ := by
    rw [← c.sum_proj_mulVec k, mulVec_sum]
    refine sum_mem fun s _ => ?_
    have h3 := mem_eigenspace_iff3.2 (c.mulVec_proj_eigen s k)
    rcases lt_or_ge s 0 with hs | hs
    · rw [h1 s hs, mulVec_zero]
      exact zero_mem _
    rw [ad_sub, ad_add, sub_mulVec, add_mulVec, c.mulVec_proj_eigen]
    refine sub_mem ?_ (add_mem (t.huPos2 (ad_mem_eigenspace_add hb h3) (by linarith)) (t.huPos2 (ad_mem_eigenspace_add ha h3) (by linarith)))
    rcases hs.eq_or_lt with rfl | hs
    exacts [by rw [zero_smul]; exact zero_mem _, Submodule.smul_mem _ _ (t.huPos2 h3 hs)]
  have h3 : ad L ℝ (h - (b + a)) *ᵥ k = 0 := eq_zero_of_twisted_killing_zero hy0 (by
    rw [(isAut_involution hy0.1).monoElt, ← hk', show twistMatrix L y *ᵥ k = _ from involution_mulVec_involution hy0 _, ad_mul_vec_antisymm k]
    obtain ⟨p, hp, q, hq, e⟩ := Submodule.mem_sup.1 h2
    rw [← e]
    simp only [mulVec_neg, dotProduct_neg, mulVec_add, add_dotProduct, dotProduct_add, killing_eigenspace_orthogonal hp hp (by norm_num),
      killing_eigenspace_orthogonal hp hq (by norm_num), killing_eigenspace_orthogonal hq hp (by norm_num), killing_eigenspace_orthogonal hq hq (by norm_num), add_zero, neg_zero])
  have e1 : ad L ℝ ((2 : ℝ) • a) *ᵥ h = -a := by rw [ad_mul_vec_antisymm, mulVec_smul, mem_eigenspace_iff3.1 ha]; module
  have e2 : ad L ℝ b *ᵥ (h + -a) = -b := by
    rw [mulVec_add, mulVec_neg, t.hundred_le_lam (ad_mem_eigenspace_add hb ha) (by norm_num), ad_mul_vec_antisymm, mem_eigenspace_iff3.1 hb]; module
  have hExpMulVec : (exp (ad L ℝ b) * exp (ad L ℝ ((2 : ℝ) • a))) *ᵥ h = h - (b + a) := by
    rw [← mulVec_mulVec, exp_mulVec_of_sq_nilpotent (v := h) (by rw [e1, mulVec_neg, ad_smul, smul_mulVec, ad_mulVec_self]; simp), e1,
      exp_mulVec_of_sq_nilpotent (by rw [e2, mulVec_neg, ad_mulVec_self, neg_zero]), e2]
    abel
  have hν := (exp_ad_intertwines_ad (L := L) b).mul (exp_ad_intertwines_ad ((2 : ℝ) • a))
  have hExpInv : exp (ad L ℝ b) * exp (ad L ℝ ((2 : ℝ) • a)) * (exp (ad L ℝ (-((2 : ℝ) • a))) * exp (ad L ℝ (-b))) = 1 := by
    rw [ad_neg, ad_neg, mul_assoc, ← mul_assoc (exp (ad L ℝ ((2 : ℝ) • a))), exp_mul_exp_neg, one_mul, exp_mul_exp_neg]
  have hy' := exp_ad_mem_hermitianDomain (-((2 : ℝ) • a)) (exp_ad_mem_hermitianDomain (-b) hy)
  have hy1 := connectedComponentIn_subset _ _ hy'
  refine ⟨b, Submodule.subset_span ⟨b, hb, -h, by rw [mulVec_neg, ad_mul_vec_antisymm, mem_eigenspace_iff3.1 hb]; module⟩, _,
    Submodule.smul_mem _ 2 (t.cellsFromWires ha), _, hy', t.norm2 hy1 ?_, by simp only [mulVec_mulVec, ← mul_assoc] at hExpInv ⊢; rw [hExpInv, one_mulVec]⟩
  have hInvComm := mul_eq_one_comm.1 hExpInv
  have hTransport := (hν.inv2 hExpInv).monoElt (h - (b + a)) k
  rw [h3, mulVec_zero, ← hExpMulVec, mulVec_mulVec h, hInvComm, one_mulVec] at hTransport
  rw [mulVec_mulVec y, (hν.inv2 hExpInv).twistMatrix hInvComm, ← mulVec_mulVec h, ← mulVec_mulVec, hExpMulVec, ← hk', ← hTransport]
theorem exists_decomp4 (hc : ∀ y ∈ hermitianDomain2 L x, ∃ Y, twistMatrix L x *ᵥ Y = -Y ∧ y = exp (ad L ℝ Y) *ᵥ x) (hy : y ∈ hermitianDomain2 L x) :
    ∃ b ∈ traceOrthogonalCenter L h, ∃ a ∈ traceOrthogonalCenter L h, ∃ l ∈ traceOrthogonalCenter L h, ∃ Y, twistMatrix L x *ᵥ Y = -Y ∧ (∀ u ∈ LaurentPoly L h 1, ad L ℝ Y *ᵥ u = 0) ∧
      ad L ℝ Y *ᵥ h = 0 ∧ ad L ℝ Y *ᵥ ad L ℝ h *ᵥ x = 0 ∧
      y = (exp (ad L ℝ b) * exp (ad L ℝ a) * exp (ad L ℝ l) * exp (ad L ℝ Y)) *ᵥ x := by
  obtain ⟨b, hb, a, ha, y', hy', e, rfl⟩ := t.sigma_equivariant hy
  obtain ⟨Z, hZMem, rfl⟩ := hc y' hy'
  have hθ := isAut_involution t.mem.1
  have hSpecMem := involution_mul_self t.mem.1
  have h1 := involution_conj_exp_neg_ad t.mem hZMem
  have h2 : Z ∈ LaurentPoly L h 0 := by
    have h3 := mulVec_eq_zero_of_exp_fixed t.mem.2 (x := ad L ℝ (Z + Z)) (v := h) (ad_transpose_twisted_killing t.mem (by rw [mulVec_add, hZMem, neg_add])) (by
      rw [ad_add, Matrix.exp_add_of_commute _ _ (Commute.refl _)]
      nth_rw 2 [← h1]
      rw [← mul_assoc, ← mul_assoc, ← (exp_ad_intertwines_ad Z).twistMatrix (exp_mul_exp_neg _), ← mulVec_mulVec, t.p, mulVec_neg, e, neg_neg])
    rw [ad_mul_vec_antisymm, mulVec_add] at h3
    rw [mem_eigenspace_iff3]
    linear_combination (norm := module) (-2⁻¹ : ℝ) • h3
  let 𝔩 := Submodule.span ℝ {w | ∃ u ∈ LaurentPoly L h 1, ∃ z ∈ LaurentPoly L h 1, w = ad L ℝ u *ᵥ twistMatrix L x *ᵥ z}
  have l1 : 𝔩 ≤ 𝔩.comap (twistMatrix L x).mulVecLin ⊓ (LaurentPoly L h 0 ⊓ traceOrthogonalCenter L h) := Submodule.span_le.2 (by
    rintro _ ⟨u, hu, z, hz, rfl⟩
    refine ⟨?_, by simpa using ad_mem_eigenspace_add hu (involution_mem_eigenspace_neg t.mem t.p hz), Submodule.subset_span ⟨u, hu, _, rfl⟩⟩
    show twistMatrix L x *ᵥ _ ∈ 𝔩
    rw [hθ.monoElt, involution_mulVec_involution t.mem, ad_mul_vec_antisymm]
    exact neg_mem (Submodule.subset_span ⟨z, hz, u, hu, rfl⟩))
  obtain ⟨l, hl, h3⟩ := consequence_of_common_and_shared t.mem 𝔩 Z
  have hPreservesForm : ∀ u v, (twistMatrix L x *ᵥ u) ⬝ᵥ killingMatrix2 L ℝ *ᵥ twistMatrix L x *ᵥ v = u ⬝ᵥ killingMatrix2 L ℝ *ᵥ v := fun u v => by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hθ.killingMatrix2 hSpecMem]
  have h4 : ∀ u ∈ 𝔩, u ⬝ᵥ killingMatrix2 L ℝ *ᵥ (Z - l) = 0 := fun u hu => (hPreservesForm _ _).symm.trans (h3 _ (l1 hu).1)
  have h5 : twistMatrix L x *ᵥ (Z - l) = -(Z - l) := eq_neg_of_add_eq_zero_left (eq_zero_of_twisted_killing_zero t.mem (by
    have hm : twistMatrix L x *ᵥ (Z - l) + (Z - l) ∈ 𝔩 := by
      rw [mulVec_sub, hZMem, show -Z - twistMatrix L x *ᵥ l + (Z - l) = -(twistMatrix L x *ᵥ l + l) by abel]
      exact neg_mem (add_mem (l1 hl).1 hl)
    rw [mulVec_add, involution_mulVec_involution t.mem, mulVec_add, dotProduct_add, h4 _ hm, h3 _ hm, add_zero]))
  have hAdZero : ∀ u ∈ LaurentPoly L h 1, ad L ℝ (Z - l) *ᵥ u = 0 := fun u hu => eq_zero_of_twisted_killing_zero t.mem (by
    have h7 := h4 _ (Submodule.subset_span ⟨u, hu, _, zero_add (1 : ℝ) ▸ ad_mem_eigenspace_add (sub_mem h2 (l1 hl).2.1) hu, rfl⟩)
    rw [killing_ad_mulVec_left, killing_symm, ad_mul_vec_antisymm u, neg_dotProduct, neg_neg] at h7
    exact h7)
  have h7 : ∀ u ∈ LaurentPoly L h 1, ad L ℝ (Z - l) *ᵥ twistMatrix L x *ᵥ u = 0 := fun u hu => by
    have := hθ.monoElt (Z - l) u
    rwa [hAdZero u hu, mulVec_zero, h5, ad_neg, neg_mulVec, eq_comm, neg_eq_zero] at this
  have hAdZeroL : ad L ℝ (Z - l) *ᵥ l = 0 := Submodule.span_le (p := LinearMap.ker (ad L ℝ (Z - l)).mulVecLin) |>.2 (by
    rintro _ ⟨u, hu, z, hz, rfl⟩
    show ad L ℝ (Z - l) *ᵥ _ = 0
    rw [base_scale_input, hAdZero u hu, h7 z hz, ad_zero, zero_mulVec, mulVec_zero, add_zero]) hl
  obtain ⟨p, hp, m, hm, e1, -⟩ := t.taggedConsistencyRows
  refine ⟨b, hb, a, ha, l, (l1 hl).2.2, Z - l, h5, hAdZero, ?_, ?_, ?_⟩
  · rw [ad_mul_vec_antisymm, mem_eigenspace_iff3.1 (sub_mem h2 (l1 hl).2.1), zero_smul, neg_zero]
  · rw [e1, mulVec_add, hAdZero p hp, ← involution_mulVec_involution t.mem m, h7 _ (neg_neg (1 : ℝ) ▸ involution_mem_eigenspace_neg t.mem t.p hm), add_zero]
  · rw [mul_assoc _ (exp (ad L ℝ l)), ← Matrix.exp_add_of_commute _ _
      (sub_eq_zero.1 ((ad_bracket_eq_commutator (Z - l) l).symm.trans (by rw [hAdZeroL, ad_zero]))).symm, ← ad_add, add_sub_cancel, mulVec_mulVec,
      mulVec_mulVec]
end IsSplitGadget

end PureShimura2.EntrywiseAnalyticAt.G
