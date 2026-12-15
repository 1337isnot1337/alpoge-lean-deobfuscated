/- Reading edition
Studies matrices with a³ = −a, building eigenprojections and their commutation identities,
and defines an equivariant bilinear tensor pairing built from adjoint maps and the Killing
form.
-/

import P.PureShimura.S.SplitGadgetEigenspaceDecomposition
import P.PureShimura.A.AutomorphicFormGrowthInputs
set_option autoImplicit false
noncomputable section
namespace PureShimura2.EntrywiseAnalyticAt.G
open Matrix Complex Filter Topology Metric
open PureShimura2.L
section
variable {m : Type} [Fintype m] [DecidableEq m] {a U Z W : Matrix m m ℂ} {c : ℂ}
theorem left_eigen_zero_of_cube_neg (h : a ^ 3 = -a) (e : a * W = c • W) (hc : c ^ 3 + c ≠ 0) : W = 0 := by
  have := congrArg (· * W) h
  simp only [pow_three, mul_assoc, e, mul_smul_comm, neg_mul] at this
  exact (smul_eq_zero.1 (show (c ^ 3 + c) • W = 0 by linear_combination (norm := module) this)).resolve_left hc
theorem right_eigen_zero_of_cube_neg (h : a ^ 3 = -a) (e : W * a = c • W) (hc : c ^ 3 + c ≠ 0) : W = 0 := by
  have := congrArg (W * ·) h
  simp only [pow_three, ← mul_assoc, e, smul_mul_assoc, mul_neg] at this
  exact (smul_eq_zero.1 (show (c ^ 3 + c) • W = 0 by linear_combination (norm := module) this)).resolve_left hc
def blockProjectionMatrix (s : ℂ) (a : Matrix m m ℂ) : Matrix m m ℂ := -((2 : ℂ)⁻¹ • (s • a + a ^ 2))
theorem projection_eigen_mul (h : a ^ 3 = -a) {s : ℂ} (hs : s ^ 2 = -1) : blockProjectionMatrix s a * a = s • blockProjectionMatrix s a ∧ a * blockProjectionMatrix s a = s • blockProjectionMatrix s a := by
  have h1 : a * (a * a) = -a := (pow_three a).symm.trans h
  simp only [blockProjectionMatrix, sq a, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_assoc, h1, and_self]
  linear_combination (norm := module) ((2 : ℂ)⁻¹ * hs) • a
theorem mul_eq_self_of_eigen {s : ℂ} (hs : s ^ 2 = -1) (e : a * W = s • W) : blockProjectionMatrix s a * W = W := by
  simp only [blockProjectionMatrix, sq a, neg_mul, smul_mul_assoc, mul_smul_comm, add_mul, mul_assoc, e]
  linear_combination (norm := module) (-hs) • W
theorem cube_add_ne_zero_of_sq_eq_neg_one {s : ℂ} (hs : s ^ 2 = -1) : (2 * s) ^ 3 + 2 * s ≠ 0 := fun h => by
  have : s = 0 := by linear_combination (-1 / 6 : ℂ) * h + (4 / 3 : ℂ) * s * hs
  simp [this] at hs
theorem shift_mul_projection_zero (h : a ^ 3 = -a) {s : ℂ} (hs : s ^ 2 = -1) (e : a * U - U * a = s • U) : U * blockProjectionMatrix s a = 0 ∧ blockProjectionMatrix (-s) a * U = 0 := by
  have hs' : (-s) ^ 2 = -1 := by rw [neg_sq, hs]
  refine ⟨left_eigen_zero_of_cube_neg h ?_ (cube_add_ne_zero_of_sq_eq_neg_one hs), right_eigen_zero_of_cube_neg h ?_ (cube_add_ne_zero_of_sq_eq_neg_one hs')⟩
  · rw [← mul_assoc, sub_eq_iff_eq_add.1 e, add_mul, mul_assoc, (projection_eigen_mul h hs).2, smul_mul_assoc, mul_smul_comm]
    module
  · rw [mul_assoc, show U * a = a * U - s • U by rw [← e, sub_sub_cancel], mul_sub, ← mul_assoc, (projection_eigen_mul h hs').1,
      smul_mul_assoc, mul_smul_comm]
    module
theorem projection_commutator_invariant (h : a ^ 3 = -a) (e : a * U - U * a = -I • U) (g1 : a ^ 2 * Z * a = a * Z * a ^ 2)
    (g2 : a ^ 2 * Z * a ^ 2 = -(a * Z * a)) : blockProjectionMatrix I a * (U * Z - Z * U) = blockProjectionMatrix I a * (U * Z - Z * U) * blockProjectionMatrix I a := by
  have hs : (-I) ^ 2 = -1 := by rw [neg_sq, I_sq]
  obtain ⟨h1, h2⟩ := shift_mul_projection_zero h hs e
  rw [neg_neg] at h2
  have h3 : a * (1 - blockProjectionMatrix I a) = -I • blockProjectionMatrix (-I) a := by
    rw [mul_sub, mul_one, (projection_eigen_mul h I_sq).2, blockProjectionMatrix, blockProjectionMatrix]
    linear_combination (norm := module) I_sq • a
  have h4 := mul_eq_self_of_eigen (W := U * (1 - blockProjectionMatrix I a)) hs (by
    rw [← mul_assoc, sub_eq_iff_eq_add.1 e, add_mul, mul_assoc U a, h3, mul_smul_comm, h1, smul_zero, add_zero,
      smul_mul_assoc])
  have h5 : blockProjectionMatrix I a * Z * blockProjectionMatrix (-I) a = 0 := by
    simp only [blockProjectionMatrix, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, g1, g2]
    linear_combination (norm := module) ((-4⁻¹ : ℂ) * I_sq) • (a * Z * a)
  rw [← sub_eq_zero, ← mul_one_sub, mul_sub (blockProjectionMatrix I a), ← mul_assoc, h2, zero_mul, zero_sub, neg_mul, ← mul_assoc, mul_assoc _ U,
    ← h4, ← mul_assoc, h5, zero_mul, neg_zero]
end
variable {n : ℕ} {L : LieLattice2 n} {κ : Type} [Fintype κ] [DecidableEq κ]
theorem trace_projection_ad_killing {x : Fin n → ℝ} (hx : x ∈ periodPoints2 L) {T u : Fin n → ℂ} (e : ad L ℂ T *ᵥ u = -I • u) (z : Fin n → ℂ) :
    2 * (blockProjectionMatrix I (ad L ℂ T) * ad L ℂ (ad L ℂ u *ᵥ z)).trace + u ⬝ᵥ killingMatrix2 L ℂ *ᵥ z = 0 := by
  have h1 := killing_ad_mulVec_left (L := L) u T z
  rw [ad_mul_vec_antisymm u T, e, killing_eq_trace_ad_mul T] at h1
  generalize ad L ℂ u *ᵥ z = y at h1 ⊢
  have h2 : (ad L ℂ T ^ 2 * ad L ℂ y)ᵀ * killingMatrix2 L ℂ = -(killingMatrix2 L ℂ * (ad L ℂ y * ad L ℂ T ^ 2)) := by
    simp only [sq, transpose_mul, mul_assoc, ad_transpose_killing, mul_neg]
    simp only [← mul_assoc, ad_transpose_killing, neg_mul, mul_neg, neg_neg]
  have hk : IsUnit (killingMatrix2 L ℂ).det := (killing_det_ne_zero hx).isUnit
  have h3 := congrArg (fun M => (M * (killingMatrix2 L ℂ)⁻¹).trace) h2
  simp only [mul_nonsing_inv_cancel_right _ _ hk, trace_transpose, neg_mul, trace_neg] at h3
  rw [trace_mul_cycle, nonsing_inv_mul _ hk, one_mul, trace_mul_comm (ad L ℂ y)] at h3
  simp only [blockProjectionMatrix, neg_mul, smul_mul_assoc, add_mul, trace_neg, trace_smul, trace_add, smul_eq_mul, neg_smul, neg_neg,
    smul_dotProduct] at h1 ⊢
  linear_combination (-I) * h1 - 2⁻¹ * h3 + (u ⬝ᵥ killingMatrix2 L ℂ *ᵥ z) * I_sq
variable (L κ) in
def killingTensorPairing (R : Type) [CommRing R] : (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] Matrix (κ → Fin n) (κ → Fin n) R :=
  LinearMap.mk₂ R (fun u z => (2 : R) • tensorDerivation κ (ad L R (ad L R u *ᵥ z)) + (u ⬝ᵥ killingMatrix2 L R *ᵥ z) • 1)
    (fun _ _ _ => by simp only [ad_add, add_mulVec, map_add, add_dotProduct]; module)
    (fun _ _ _ => by simp only [ad_smul, smul_mulVec, map_smul, smul_dotProduct, smul_eq_mul]; module)
    (fun _ _ _ => by simp only [ad_add, mulVec_add, map_add, dotProduct_add]; module)
    (fun _ _ _ => by simp only [ad_smul, mulVec_smul, map_smul, dotProduct_smul, smul_eq_mul]; module)
theorem ad_map_ringHom {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (u : Fin n → R) :
    (ad L R u).map f = ad L S (f ∘ u) := by
  ext i j
  simp [ad, Matrix.sum_apply]
theorem map_killingTensorPairing {S : Type} [CommRing S] (f : ℤ →+* S) (u z : Fin n → ℤ) :
    (killingTensorPairing L κ ℤ u z).map f = killingTensorPairing L κ S (f ∘ u) (f ∘ z) := by
  have h1 : f ∘ (ad L ℤ u *ᵥ z) = ad L S (f ∘ u) *ᵥ (f ∘ z) := funext fun i => by
    rw [← ad_map_ringHom]; exact RingHom.map_mulVec f _ _ i
  have h2 : f (u ⬝ᵥ killingMatrix2 L ℤ *ᵥ z) = (f ∘ u) ⬝ᵥ killingMatrix2 L S *ᵥ (f ∘ z) := by simp [dotProduct, mulVec, killingMatrix2]
  rw [killingTensorPairing, killingTensorPairing, LinearMap.mk₂_apply, LinearMap.mk₂_apply, ← h1, ← h2, ← ad_map_ringHom, ← tensorDerivation_map]
  ext I J
  simp only [map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, map_ofNat, one_apply,
    apply_ite f, map_one, map_zero]
theorem tensor_pairing_equivariant {R : Type} [CommRing R] {g g' : Matrix (Fin n) (Fin n) R} (h : harm L g) (e : g * g' = 1) (u z : Fin n → R) :
    rho2 κ g * killingTensorPairing L κ R u z = killingTensorPairing L κ R (g *ᵥ u) (g *ᵥ z) * rho2 κ g := by
  have h1 : (g *ᵥ u) ⬝ᵥ killingMatrix2 L R *ᵥ g *ᵥ z = u ⬝ᵥ killingMatrix2 L R *ᵥ z := by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h.killingMatrix2 e]
  simp only [killingTensorPairing, LinearMap.mk₂_apply, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, h1, ← h.monoElt,
    tensorPow_mul_derivation_comm (h _)]
theorem kills_all_of_kills_basis {R p : Type} [CommRing R] {W : Matrix p (κ → Fin n) R} {u : Fin n → R}
    (h : ∀ i, W * killingTensorPairing L κ R u (Pi.single i 1) = 0) (z : Fin n → R) : W * killingTensorPairing L κ R u z = 0 := by
  rw [pi_eq_sum_univ' z, map_sum, Matrix.mul_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul, Matrix.mul_smul, h, smul_zero]

theorem e2_neg_mul_self (D : Datum2) {Z : Vec2 D.n ℂ} (h : ad D.L ℂ Z ^ 3 = 0) : D.e2 Z * D.e2 (-Z) = 1 := by
  have h1 : ad D.L ℂ Z * (ad D.L ℂ Z * ad D.L ℂ Z) = 0 := (pow_three _).symm.trans h
  simp only [Datum2.e2, ad_neg, sq, neg_mul, mul_neg, neg_neg, add_mul, mul_add, mul_one, one_mul, smul_mul_assoc,
    mul_smul_comm, mul_assoc, h1, mul_zero, smul_zero]
  module
theorem complexify_add3 (u v : Fin n → ℝ) : permutationTags (u + v) = permutationTags u + permutationTags v := funext fun _ => ofReal_add _ _
theorem complexify_ad (u v : Fin n → ℝ) : ad L ℂ (permutationTags u) *ᵥ permutationTags v = permutationTags (ad L ℝ u *ᵥ v) := by rw [ad_complexify, complexify_mulVec2]
theorem preservesLie_complexify {g : Matrix (Fin n) (Fin n) ℝ} (h : harm L g) : harm L (g.map ofRealHom) := fun x => by
  have h1 : ∀ v, g.map ofRealHom * ad L ℂ (permutationTags v) = ad L ℂ (g.map ofRealHom *ᵥ permutationTags v) * g.map ofRealHom := fun v => by
    have := congrArg (·.map ofRealHom) (h v)
    simp only [Matrix.map_mul] at this
    rw [show g.map ofRealHom *ᵥ permutationTags v = _ from (complexify_mulVec2 g v).symm, ad_complexify, ad_complexify]
    exact this
  rw [show x = permutationTags (fun i => (x i).re) + I • permutationTags fun i => (x i).im from funext fun i => by simp [permutationTags, mul_comm I]]
  simp only [ad_add, ad_smul, mulVec_add, mulVec_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h1]

theorem exists_uniform_bound8 (aut : N.domainAutomorphismProperties) (D : Datum2) {x h : Vec2 D.n ℝ} (t : IsSplitGadget D.L x h) : ∃ η : Vec2 D.n ℂ, ad D.L ℂ η ^ 3 = 0 ∧
    D.e2 (-η) * D.bracket2 x = D.bracket2 x ∧ η = permutationTags h + I • permutationTags (ad D.L ℝ h *ᵥ x) ∧
    ∀ u ∈ LaurentPoly D.L h 1, ad D.L ℂ (D.e2 η *ᵥ permutationTags x) *ᵥ permutationTags u = -I • permutationTags u := by
  obtain ⟨η, hη⟩ : ∃ η, η = permutationTags h + I • permutationTags (ad D.L ℝ h *ᵥ x) := ⟨_, rfl⟩
  have cn : ∀ v : Vec2 D.n ℝ, permutationTags (-v) = -permutationTags v := fun v => funext fun _ => ofReal_neg _
  have h1 : ad D.L ℂ (permutationTags x) *ᵥ η = I • η := by
    rw [hη, mulVec_add, mulVec_smul, complexify_ad, complexify_ad, t.exists_lattice_matrix_factorization, ad_mul_vec_antisymm x h, cn]
    linear_combination (norm := module) (-I_sq) • permutationTags (ad D.L ℝ h *ᵥ x)
  have hm : -x ∈ periodPoints2 D.L := ⟨by rw [ad_neg, Odd.neg_pow (n := 3) ⟨1, rfl⟩, t.mem.1], by rw [ad_neg, neg_sq]; exact t.mem.2⟩
  have h2 : ad D.L ℂ η ^ 3 = 0 := ((aut ⟨D.n, D.L, -x, hm⟩).2.2 _ (mem_connectedComponentIn hm)).2.1 η (by
    simp only [Datum2.pm, Datum2.complexAdjoint, cn, ad_neg, sq, smul_mulVec, sub_mulVec, ← mulVec_mulVec, neg_mulVec, h1, mulVec_neg,
      mulVec_smul]
    linear_combination (norm := module) (-I_sq) • η)
  have h3 := (shift_mul_projection_zero (ad_complex_cube t.mem) I_sq (U := ad D.L ℂ η) (by rw [← ad_bracket_eq_commutator, h1, ad_smul])).1
  refine ⟨η, h2, ?_, hη, ?_⟩
  · show _ * blockProjectionMatrix I _ = blockProjectionMatrix I _
    simp only [Datum2.e2, Datum2.complexAdjoint, ad_neg, sq, add_mul, one_mul, neg_mul, smul_mul_assoc, mul_assoc, h3, neg_zero, mul_zero,
      smul_zero, add_zero]
  have h4 : D.e2 η *ᵥ permutationTags x = permutationTags (x + ad D.L ℝ h *ᵥ x) - I • permutationTags h := by
    rw [Datum2.e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, ad_mul_vec_antisymm η, h1, mulVec_neg,
      mulVec_smul, ad_mulVec_self, complexify_add3, hη]
    linear_combination (norm := module) (-I_sq) • permutationTags (ad D.L ℝ h *ᵥ x)
  have e := e2_neg_mul_self D h2
  have h5 : ad D.L ℂ (D.e2 η *ᵥ permutationTags x) ^ 3 = -ad D.L ℂ (D.e2 η *ᵥ permutationTags x) := by
    rw [harm.ad_mulVec_eq_conj ((aut D).1 η h2).2 e, ← neg_mul, ← mul_neg, ← ad_complex_cube t.mem]
    simp only [pow_three, mul_assoc, ← mul_assoc (D.e2 (-η)) (D.e2 η), mul_eq_one_comm.1 e, one_mul]
  rw [h4] at h5 ⊢
  obtain ⟨p, hp, q, hq, e1, -⟩ := t.taggedConsistencyRows
  have hEigen : ∀ u ∈ LaurentPoly D.L h 1, ad D.L ℝ (x + ad D.L ℝ h *ᵥ x) *ᵥ u ∈ LaurentPoly D.L h 1 ∧
      ad D.L ℂ (permutationTags (x + ad D.L ℝ h *ᵥ x) - I • permutationTags h) *ᵥ permutationTags u = permutationTags (ad D.L ℝ (x + ad D.L ℝ h *ᵥ x) *ᵥ u) - I • permutationTags u :=
    fun u hu => ⟨by
      rw [mem_eigenspace_iff3, base_scale_input, mem_eigenspace_iff3.1 hu, mulVec_smul, mulVec_add (ad D.L ℝ h), add_eq_right, e1, mulVec_add, mem_eigenspace_iff3.1 hp,
        mem_eigenspace_iff3.1 hq, show p + q + ((1 : ℝ) • p + (-1 : ℝ) • q) = (2 : ℝ) • p by module, ad_smul, smul_mulVec,
        t.hundred_le_lam (ad_mem_eigenspace_add hp hu) (by norm_num), smul_zero], by
      rw [ad_sub, ad_smul, sub_mulVec, smul_mulVec, complexify_ad, complexify_ad, mem_eigenspace_iff3.1 hu, one_smul]⟩
  intro u hu
  have h7 := congrArg (· *ᵥ permutationTags u) h5
  obtain ⟨a1, hDepthA1⟩ := hEigen u hu
  obtain ⟨a2, hDepthA2⟩ := hEigen _ a1
  simp only [pow_three, ← mulVec_mulVec, neg_mulVec, mulVec_sub, mulVec_smul, hDepthA1, hDepthA2, (hEigen _ a2).2] at h7
  generalize ad D.L ℝ (x + ad D.L ℝ h *ᵥ x) = S at *
  have hSSZero : S *ᵥ S *ᵥ u = 0 := funext fun i => by
    have := congrArg im (congrFun h7 i)
    simp only [permutationTags, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, sub_im, mul_im, neg_im, sub_re, mul_re, I_re,
      I_im, ofReal_re, ofReal_im] at this
    show _ = (0 : ℝ)
    linarith
  have hSZero : S *ᵥ u = 0 := funext fun i => by
    have := congrArg re (congrFun h7 i)
    simp only [hSSZero, mulVec_zero, Pi.zero_apply, permutationTags, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, sub_im, mul_im,
      neg_re, sub_re, mul_re, I_re, I_im, ofReal_re, ofReal_im] at this
    show _ = (0 : ℝ)
    linarith
  rw [hDepthA1, hSZero, show permutationTags (0 : Vec2 D.n ℝ) = 0 from funext fun _ => ofReal_zero, zero_sub, neg_smul]

end PureShimura2.EntrywiseAnalyticAt.G
