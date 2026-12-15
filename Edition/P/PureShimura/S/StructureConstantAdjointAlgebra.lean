/- Reading edition
Develops the adjoint representation from integer structure constants. Covers linearity,
Killing form symmetry and invariance, injectivity, and automorphisms. Defines the
involution 1 + 2·ad(y)² and its properties.
-/

import P.PureShimura.A.ArithmeticPeriodDomainDatum

set_option autoImplicit false
noncomputable section
namespace PureShimura2.L
open Matrix Complex Finset
variable {n : ℕ} {L : LieLattice2 n} {J₀ : Fin n → ℝ}

section
variable {R : Type} [CommRing R]

theorem matrix_ext_of_dot_mul_vec {κ : Type} [Fintype κ] [DecidableEq κ] {A B : Matrix κ κ R} (h : ∀ u v, u ⬝ᵥ A *ᵥ v = u ⬝ᵥ B *ᵥ v) : A = B := by
  ext i j
  simpa using h (Pi.single i 1) (Pi.single j 1)

theorem sum_ad_smul_eq_commutator {κ : Type} [Fintype κ] [DecidableEq κ] (M : Fin n → Matrix κ κ R)
    (h : ∀ i j, M i * M j - M j * M i = ∑ k, (L.c i k j : R) • M k) (x y : Fin n → R) :
    ∑ k, (ad L R x *ᵥ y) k • M k = (∑ i, x i • M i) * (∑ j, y j • M j) - (∑ j, y j • M j) * ∑ i, x i • M i := by
  have e : (∑ i, x i • M i) * (∑ j, y j • M j) - (∑ j, y j • M j) * ∑ i, x i • M i =
      ∑ i, ∑ j, (x i * y j) • (M i * M j - M j * M i) := by
    simp only [sum_mul_sum, smul_sub, sum_sub_distrib, smul_mul_smul_comm]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm (y j)]
  rw [e]
  simp only [h, smul_sum, smul_smul, mulVec, dotProduct, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul,
    sum_mul, sum_smul]
  refine ((sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)).trans sum_comm).trans ?_
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [mul_right_comm]

variable (L R) in
def adLinear : (Fin n → R) →ₗ[R] Matrix (Fin n) (Fin n) R := Fintype.linearCombination R fun i => (L.c i).map (Int.cast : ℤ → R)
theorem ad_eq_ad_linear (x : Fin n → R) : ad L R x = adLinear L R x := rfl

theorem ad_bracket_eq_commutator (x y : Fin n → R) : ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x :=
  sum_ad_smul_eq_commutator _ (fun i j => by
    have := congrArg (Int.castRingHom R).mapMatrix (L.jac i j)
    rw [map_sub, map_mul, map_mul, map_sum] at this
    exact this.trans (sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul R _ _).symm)) x y

theorem ad_mul_vec_antisymm (x y : Fin n → R) : ad L R x *ᵥ y = -(ad L R y *ᵥ x) := funext fun k => by
  simp only [mulVec, dotProduct, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, sum_mul, Pi.neg_apply,
    ← sum_neg_distrib]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [L.alt i j k]; push_cast; ring

theorem killing_eq_trace_ad_mul (x y : Fin n → R) : x ⬝ᵥ killingMatrix2 L R *ᵥ y = (ad L R x * ad L R y).trace := by
  have e : ∀ i j, killingMatrix2 L R i j = ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)).trace := fun i j => by
    simp [killingMatrix2, trace, mul_apply]
  rw [ad, ad, sum_mul_sum]
  simp only [smul_mul_smul_comm, trace_sum, trace_smul]
  simp only [mulVec, dotProduct, mul_sum, e, smul_eq_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem killing_matrix_transpose : (killingMatrix2 L R)ᵀ = killingMatrix2 L R := Matrix.ext fun i j => congrArg Int.cast (trace_mul_comm _ _)

theorem ad_skew_killing (x : Fin n → R) : (ad L R x)ᵀ * killingMatrix2 L R + killingMatrix2 L R * ad L R x = 0 := matrix_ext_of_dot_mul_vec fun u v => by
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, killing_eq_trace_ad_mul, killing_eq_trace_ad_mul,
    ad_bracket_eq_commutator, ad_bracket_eq_commutator, zero_mulVec, dotProduct_zero, sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc, trace_mul_comm (ad L R x),
    mul_assoc, mul_assoc]
  ring

variable (R) in
abbrev hgZero2 (γ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) R := γ.1.map (Int.cast : ℤ → R)
theorem cast_integral_matrix_mul (γ δ : GL (Fin n) ℤ) : hgZero2 R (γ * δ) = hgZero2 R γ * hgZero2 R δ := Matrix.map_mul (f := Int.castRingHom R)
theorem cast_integral_matrix_one : hgZero2 R (1 : GL (Fin n) ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem cast_integral_matrix_inv_products (γ : GL (Fin n) ℤ) : hgZero2 R γ * hgZero2 R γ⁻¹ = 1 ∧ hgZero2 R γ⁻¹ * hgZero2 R γ = 1 :=
  ⟨by rw [← cast_integral_matrix_mul, mul_inv_cancel, cast_integral_matrix_one], by rw [← cast_integral_matrix_mul, inv_mul_cancel, cast_integral_matrix_one]⟩

theorem cast_matrix_intertwines_ad {γ : GL (Fin n) ℤ} (h : IsAut2 L J₀ γ) (x : Fin n → R) :
    hgZero2 R γ * ad L R x = ad L R (hgZero2 R γ *ᵥ x) * hgZero2 R γ := by
  have mp : ∀ y : Fin n → ℤ, (ad L ℤ y).map (Int.cast : ℤ → R) = ad L R fun i => y i := fun y => by
    ext p q
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_id]
  have e : ∀ i, hgZero2 R γ * adLinear L R (Pi.single i 1) = adLinear L R (hgZero2 R γ *ᵥ Pi.single i 1) * hgZero2 R γ := fun i => by
    have := congrArg (Int.castRingHom R).mapMatrix (h.1 (Pi.single i 1))
    rw [map_mul, map_mul] at this
    refine (congrArg _ ((congrArg _ (funext fun k => ?_)).trans (mp _).symm)).trans
      (this.trans (congrArg (· * hgZero2 R γ) ((mp _).trans (congrArg _ (funext fun k => ?_)))))
    · simp [Pi.single_apply]
    · simp
  rw [ad_eq_ad_linear, ad_eq_ad_linear, pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]

theorem ad_mul_vec_eq_conjugate {γ : GL (Fin n) ℤ} (h : IsAut2 L J₀ γ) (x : Fin n → R) :
    ad L R (hgZero2 R γ *ᵥ x) = hgZero2 R γ * ad L R x * hgZero2 R γ⁻¹ := by rw [cast_matrix_intertwines_ad h, mul_assoc, (cast_integral_matrix_inv_products γ).1, mul_one]

theorem cast_matrix_preserves_killing {γ : GL (Fin n) ℤ} (h : IsAut2 L J₀ γ) : (hgZero2 R γ)ᵀ * killingMatrix2 L R * hgZero2 R γ = killingMatrix2 L R := matrix_ext_of_dot_mul_vec fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, killing_eq_trace_ad_mul, killing_eq_trace_ad_mul, ad_mul_vec_eq_conjugate h u, mul_assoc,
    ad_mul_vec_eq_conjugate h v, ← mul_assoc (hgZero2 R γ⁻¹), ← mul_assoc (hgZero2 R γ⁻¹), (cast_integral_matrix_inv_products γ).2, one_mul, ← mul_assoc, trace_mul_comm,
    ← mul_assoc, ← mul_assoc, (cast_integral_matrix_inv_products γ).2, one_mul]
end

variable {R : Type} [Field R] [CharZero R]

theorem killing_det_ne_zero (h : J₀ ∈ periodPoints2 L) : (killingMatrix2 L R).det ≠ 0 := by
  have e : ∀ (S : Type) [CommRing S], (killingMatrix2 L S).det = ((killingMatrix2 L ℤ).det : ℤ) := fun S _ => (Int.cast_det (killingMatrix2 L ℤ)).symm
  have := h.2.det_pos.ne'
  rw [det_neg, det_mul, e] at this
  rw [e]
  exact Int.cast_ne_zero.2 (Int.cast_ne_zero.1 (left_ne_zero_of_mul (right_ne_zero_of_mul this)))

theorem eq_zero_of_ad_eq_zero (h : J₀ ∈ periodPoints2 L) {x : Fin n → R} (e : ad L R x = 0) : x = 0 :=
  eq_zero_of_mulVec_eq_zero (killing_det_ne_zero h) (funext fun i => by
    have := killing_eq_trace_ad_mul (L := L) (Pi.single i 1) x
    rwa [e, mul_zero, trace_zero, single_dotProduct, one_mul] at this)

theorem ad_injective (h : J₀ ∈ periodPoints2 L) : Function.Injective (ad L R) := (injective_iff_map_eq_zero (adLinear L R)).2 fun _ => eq_zero_of_ad_eq_zero h
theorem exists_ad_of_derivation (h : J₀ ∈ periodPoints2 L) {δ : Matrix (Fin n) (Fin n) R} (d : ∀ x, ad L R (δ *ᵥ x) = δ * ad L R x - ad L R x * δ) :
    ∃ y, δ = ad L R y := by
  have u := (killing_det_ne_zero (R := R) h).isUnit
  let φ : (Fin n → R) →ₗ[R] R := traceLinearMap _ R R ∘ₗ LinearMap.mulRight R δ ∘ₗ adLinear L R
  obtain ⟨y, e⟩ : ∃ y, ∀ x, x ⬝ᵥ killingMatrix2 L R *ᵥ y = (ad L R x * δ).trace := ⟨(killingMatrix2 L R)⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun x => by
    rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
    exact ((congrArg φ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).symm⟩
  refine ⟨y, ((isUnit_iff_isUnit_det _).2 u).mul_left_cancel (matrix_ext_of_dot_mul_vec fun a b => ?_)⟩
  have := e (ad L R b *ᵥ a)
  rw [killing_eq_trace_ad_mul, ad_bracket_eq_commutator] at this
  rw [← mulVec_mulVec, ← mulVec_mulVec, killing_eq_trace_ad_mul, killing_eq_trace_ad_mul, d, ad_bracket_eq_commutator]
  simp only [mul_sub, sub_mul, trace_sub, ← mul_assoc, trace_mul_cycle (ad L R a) _ (ad L R b)] at this ⊢
  exact this.symm

section
variable {R : Type} [CommRing R]
theorem ad_add (x y : Fin n → R) : ad L R (x + y) = ad L R x + ad L R y := (adLinear L R).map_add x y
theorem ad_sub (x y : Fin n → R) : ad L R (x - y) = ad L R x - ad L R y := (adLinear L R).map_sub x y
theorem ad_neg (x : Fin n → R) : ad L R (-x) = -ad L R x := (adLinear L R).map_neg x
theorem ad_smul (c : R) (x : Fin n → R) : ad L R (c • x) = c • ad L R x := (adLinear L R).map_smul c x
theorem ad_zero : ad L R 0 = 0 := (adLinear L R).map_zero
theorem ad_sum {ι : Type} (s : Finset ι) (x : ι → Fin n → R) : ad L R (∑ i ∈ s, x i) = ∑ i ∈ s, ad L R (x i) := map_sum (adLinear L R) x s
theorem base_scale_input (x y z : Fin n → R) :
    ad L R x *ᵥ ad L R y *ᵥ z = ad L R (ad L R x *ᵥ y) *ᵥ z + ad L R y *ᵥ ad L R x *ᵥ z := by
  rw [ad_bracket_eq_commutator, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_add_cancel]
theorem killing_symm (x y : Fin n → R) : x ⬝ᵥ killingMatrix2 L R *ᵥ y = y ⬝ᵥ killingMatrix2 L R *ᵥ x := by rw [killing_eq_trace_ad_mul, killing_eq_trace_ad_mul, trace_mul_comm]
theorem ad_transpose_killing (x : Fin n → R) : (ad L R x)ᵀ * killingMatrix2 L R = -(killingMatrix2 L R * ad L R x) := eq_neg_of_add_eq_zero_left (ad_skew_killing x)
theorem killing_ad_mulVec_left (x u v : Fin n → R) : (ad L R x *ᵥ u) ⬝ᵥ killingMatrix2 L R *ᵥ v = -(u ⬝ᵥ killingMatrix2 L R *ᵥ ad L R x *ᵥ v) := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, ad_transpose_killing, neg_mulVec, dotProduct_neg, mulVec_mulVec]
variable (L) in
def harm (g : Matrix (Fin n) (Fin n) R) : Prop := ∀ x, g * ad L R x = ad L R (g *ᵥ x) * g
variable {g g' : Matrix (Fin n) (Fin n) R}
theorem harm.monoElt (h : harm L g) (x y : Fin n → R) : g *ᵥ ad L R x *ᵥ y = ad L R (g *ᵥ x) *ᵥ g *ᵥ y := by
  rw [mulVec_mulVec, h, mulVec_mulVec]
theorem harm.mul (h : harm L g) (h' : harm L g') : harm L (g * g') := fun x => by
  rw [mul_assoc, h', ← mul_assoc, h, mulVec_mulVec, mul_assoc]
theorem harm.ad_mulVec_eq_conj (h : harm L g) (e : g * g' = 1) (x : Fin n → R) : ad L R (g *ᵥ x) = g * ad L R x * g' := by
  rw [h, mul_assoc, e, mul_one]
theorem harm.inv2 (h : harm L g) (e : g * g' = 1) : harm L g' := fun x => by
  have := h.ad_mulVec_eq_conj e (g' *ᵥ x)
  rw [mulVec_mulVec, e, one_mulVec] at this
  rw [this, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
theorem harm.killingMatrix2 (h : harm L g) (e : g * g' = 1) : gᵀ * killingMatrix2 L R * g = killingMatrix2 L R := matrix_ext_of_dot_mul_vec fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, killing_eq_trace_ad_mul, killing_eq_trace_ad_mul, h.ad_mulVec_eq_conj e v, ← mul_assoc,
    ← mul_assoc, ← h, trace_mul_comm, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
end
theorem ad_mulVec_self (x : Fin n → R) : ad L R x *ᵥ x = 0 := by
  have := ad_mul_vec_antisymm (L := L) x x
  rw [eq_neg_iff_add_eq_zero, ← two_smul R] at this
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero
theorem scaled_pair_bound_of_family_equation {y : Fin n → R} (h : ad L R y ^ 3 = -ad L R y) (x : Fin n → R) :
    ad L R y ^ 2 * ad L R x * ad L R y = ad L R y * ad L R x * ad L R y ^ 2 := by
  have a := congrArg (fun M => ad L R (M *ᵥ x)) h
  simp only [pow_three, ← mulVec_mulVec, neg_mulVec, ad_neg, ad_bracket_eq_commutator] at a
  refine smul_right_injective _ (three_ne_zero : (3 : R) ≠ 0) ?_
  simp only [show (3 : R) = 1 + 1 + 1 by norm_num, add_smul, one_smul]
  linear_combination (norm := noncomm_ring) h * ad L R x - ad L R x * h - a
theorem scaled_pair_bound_of_coordinate_change {y : Fin n → R} (h : ad L R y ^ 3 = -ad L R y) (x : Fin n → R) :
    ad L R y ^ 2 * ad L R x * ad L R y ^ 2 = -(ad L R y * ad L R x * ad L R y) := by
  linear_combination (norm := noncomm_ring) h * ad L R x * ad L R y - ad L R y * scaled_pair_bound_of_family_equation h x
variable (L) in
def twistMatrix (y : Fin n → R) : Matrix (Fin n) (Fin n) R := 1 + (2 : R) • ad L R y ^ 2
section
variable {y : Fin n → R} (h : ad L R y ^ 3 = -ad L R y)
theorem involution_mulVec_self : twistMatrix L y *ᵥ y = y := by
  rw [twistMatrix, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, ad_mulVec_self, mulVec_zero, smul_zero, add_zero, one_mulVec]
theorem harm.twistMatrix {g g' : Matrix (Fin n) (Fin n) R} (a : harm L g) (e : g * g' = 1) : twistMatrix L (g *ᵥ y) = g * twistMatrix L y * g' := by
  have := mul_eq_one_comm.1 e
  simp only [PureShimura2.L.twistMatrix, a.ad_mulVec_eq_conj e, two_smul]
  linear_combination (norm := noncomm_ring) 2 * (g * ad L R y * this * ad L R y * g') - e
include h
theorem involution_mul_self : twistMatrix L y * twistMatrix L y = 1 := by
  simp only [twistMatrix, two_smul]
  linear_combination (norm := noncomm_ring) 4 * (ad L R y * h)
theorem involution_mul_ad : twistMatrix L y * ad L R y = -ad L R y := by
  simp only [twistMatrix, two_smul]
  linear_combination (norm := noncomm_ring) 2 * h
theorem ad_mul_involution : ad L R y * twistMatrix L y = -ad L R y := by
  simp only [twistMatrix, two_smul]
  linear_combination (norm := noncomm_ring) 2 * h
theorem isAut_involution : harm L (twistMatrix L y) := fun x => by
  have : ad L R (twistMatrix L y *ᵥ x) = twistMatrix L y * ad L R x * twistMatrix L y := by
    simp only [twistMatrix, add_mulVec, one_mulVec, two_smul, pow_two, ← mulVec_mulVec, ad_add, ad_bracket_eq_commutator]
    linear_combination (norm := noncomm_ring) -4 * scaled_pair_bound_of_coordinate_change h x
  rw [this, mul_assoc, involution_mul_self h, mul_one]
end
theorem ad_complexify (x : Fin n → ℝ) : ad L ℂ (permutationTags x) = (ad L ℝ x).map ofReal := by
  ext p q; simp [ad, permutationTags, Matrix.sum_apply]
theorem complexify_mulVec2 {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) : permutationTags (A *ᵥ x) = A.map ofReal *ᵥ permutationTags x := by
  ext i; simp [permutationTags, mulVec, dotProduct]
theorem killing_complexify : killingMatrix2 L ℂ = (killingMatrix2 L ℝ).map ofReal := by ext i j; simp [killingMatrix2]
theorem ad_complex_cube {y : Fin n → ℝ} (h : y ∈ periodPoints2 L) : ad L ℂ (permutationTags y) ^ 3 = -ad L ℂ (permutationTags y) := by
  have := congrArg ofRealHom.mapMatrix h.1
  rw [map_pow, map_neg] at this
  rw [ad_complexify]; exact this
theorem harm.periodPoints2 {g g' : Matrix (Fin n) (Fin n) ℝ} (a : harm L g) (e : g * g' = 1) {y : Fin n → ℝ} (h : y ∈ periodPoints2 L) : g *ᵥ y ∈ periodPoints2 L := by
  have e' := mul_eq_one_comm.1 e
  refine ⟨?_, ?_⟩
  · rw [a.ad_mulVec_eq_conj e]
    linear_combination (norm := noncomm_ring) g * h.1 * g' + g * ad L ℝ y * e' * ad L ℝ y * g' * g * ad L ℝ y * g' +
      g * ad L ℝ y * ad L ℝ y * e' * ad L ℝ y * g'
  · have := h.2.conjTranspose_mul_mul_same (B := g') (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ e'))
    change (g'ᵀ * -(PureShimura2.killingMatrix2 L ℝ * PureShimura2.L.twistMatrix L y) * g').PosDef at this
    change (-(PureShimura2.killingMatrix2 L ℝ * PureShimura2.L.twistMatrix L (g *ᵥ y))).PosDef
    convert this using 1
    rw [a.twistMatrix e]
    linear_combination (norm := noncomm_ring) (a.inv2 e).killingMatrix2 e' * g * PureShimura2.L.twistMatrix L y * g' - g'ᵀ * PureShimura2.killingMatrix2 L ℝ * e' * PureShimura2.L.twistMatrix L y * g'

end PureShimura2.L
