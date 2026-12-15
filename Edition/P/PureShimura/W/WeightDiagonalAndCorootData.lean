/- Reading edition
Defines diagonal degree matrices from weights, proves their adjoint commutator identity
and weight-zero membership, and develops coroot data with a quadratic pairing formula and
existence results.
-/

import P.PureShimura.U.UnipotentFiltrationAndProductCoordinates
import P.PureShimura.S.Sl2WeightIntegrality
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra
open Matrix PureShimura2.L
open Transfer4 (WeightedLieData)
variable {n l : ℕ} {H : WeightedLieData n l} {R : Type} [CommRing R]

variable (H) in
def degree4 (t : Fin l → R) : SquareMatrix n R := diagonal fun a => (fun k => (H.wt a k : R)) ⬝ᵥ t
theorem ad_degree_commutator (t : Fin l → R) (i) : ad H.L R (degree4 H t *ᵥ Pi.single i 1) = degree4 H t * ad H.L R (Pi.single i 1) - ad H.L R (Pi.single i 1) * degree4 H t := by
  rw [degree4, diagonal_mulVec_single, ← smul_eq_mul, Pi.single_smul, ad_smul, coeff_operator_eigen_eq]
  ext a b
  by_cases e : H.L.c i a b = 0
  · simp [e]
  · simp [H.inducedMap _ _ _ e, dotProduct, mul_add, Finset.sum_add_distrib, mul_comm]
theorem degree_mem_weightZero (t : Fin l → R) : degree4 H t ∈ TaggedSlotIndex H R {0} := fun _ _ h => diagonal_apply_ne _ fun e => h (by simp [e])
theorem Std.real_taggedIndex (σ : Std H) : TaggedIndex H ℝ := σ.hRelation3 le_rfl (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
theorem Std.ratio_scalar_descends (σ : Std H) {y : Vec2 n ℝ} (hy : IsZeroWeightSupported H y) : ∃ t, ad H.L ℝ y = degree4 H t := by
  choose z hz using fun k => σ.real_taggedIndex.tripleUltrafilter (ad_degree_commutator (Pi.single k 1))
  have h1 : ∀ t : Fin l → ℝ, ad H.L ℝ (∑ k, t k • z k) = degree4 H t := fun t => by
    simp only [ad_sum, ad_smul, ← hz]
    ext a b
    by_cases e : a = b <;> simp [degree4, Matrix.sum_apply, e, dotProduct, Pi.single_apply, mul_comm]
  let ζ := LinearMap.funLeft ℝ ℝ (Subtype.val : {i // H.wt i = 0} → Fin n) ∘ₗ Fintype.linearCombination ℝ z
  have h2 : ∀ (t : Fin l → ℝ) (y : Vec2 n ℝ), IsZeroWeightSupported H y → (ζ t = fun i => y i.1) → ad H.L ℝ y = degree4 H t := fun t y a b => by
    rw [← h1]
    refine congrArg _ (funext fun i => ?_)
    by_cases e : H.wt i = 0
    · exact (congrFun b ⟨i, e⟩).symm
    · rw [a i e, σ.real_taggedIndex.apply_eq_zero_of_ad_mem (S := {0}) (y := ∑ k, t k • z k) (by rw [h1]; exact degree_mem_weightZero t) e]
  obtain ⟨t, ht⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := ζ) (by
    simp [Fintype.card_subtype, σ.rank])).1 ((injective_iff_map_eq_zero _).2 fun t h => funext fun k => by
      obtain ⟨i, hi⟩ := σ.base.1 k
      simpa [ad_zero, degree4, hi, dotProduct, Pi.single_apply, eq_comm] using congrFun₂ (h2 t 0 (fun _ _ => rfl) h) i i) fun i => y i.1
  exact ⟨t, h2 t y hy ht⟩
theorem Std.of_equiv2 (σ : Std H) (i) : ∃ j, H.wt i + H.wt j = 0 ∧ PureShimura2.killingMatrix2 H.L ℝ i j ≠ 0 := by
  obtain ⟨j, hj⟩ : ∃ j, PureShimura2.killingMatrix2 H.L ℝ i j ≠ 0 := not_forall.1 fun h => σ.real_taggedIndex.killingMatrix2.ne_zero (det_eq_zero_of_row_eq_zero i h)
  refine ⟨j, by_contra fun e => hj ?_, hj⟩
  have := killing_eq_trace_ad_mul (L := H.L) (R := ℝ) (Pi.single i 1) (Pi.single j 1)
  rw [single_one_dotProduct, mulVec_single_one] at this
  exact this.trans (Finset.sum_eq_zero fun a _ => mul_mem_graded_of_add_mem (S'' := {H.wt i + H.wt j}) (ad_single_mem_graded (S := {H.wt i}) rfl)
    (ad_single_mem_graded (S := {H.wt j}) rfl) (by rintro _ rfl _ rfl; rfl) a a (by simpa [eq_comm] using e))

variable (H) in
structure LocalPowers (i j : Fin n) (m : ℤ) (ν : Fin l → ℤ) : Prop where
  of_equiv2 : H.wt i + H.wt j = 0
  ne : m ≠ 0
  two : H.wt i ⬝ᵥ ν = 2
  monoElt : (2 : ℤ) • (H.L.c i * H.L.c j - H.L.c j * H.L.c i) = m • diagonal fun a => H.wt a ⬝ᵥ ν
  rowSchedule : ∀ a, -2 ≤ H.wt a ⬝ᵥ ν ∧ H.wt a ⬝ᵥ ν ≤ 2
  form : ∀ k, 2 * ∑ a, H.wt a ⬝ᵥ ν * H.wt a k = (∑ a, (H.wt a ⬝ᵥ ν) ^ 2) * H.wt i k
theorem Std.coordStepRel_spec (σ : Std H) {i j} (hi : H.wt i ≠ 0) (e : H.wt i + H.wt j = 0) : ∃ m ν, LocalPowers H i j m ν := by
  have γ := σ.real_taggedIndex
  have hj : H.wt j ≠ 0 := fun a => hi (by simpa [a] using e)
  obtain ⟨j', e', hjSpec⟩ := σ.of_equiv2 i
  obtain rfl := H.one j j' (add_left_cancel (e.trans e'.symm)) hj
  obtain ⟨t, ht⟩ := σ.ratio_scalar_descends (y := ad H.L ℝ (Pi.single i 1) *ᵥ Pi.single j 1) fun a b => by
    simpa using ad_single_mem_graded (H := H) (R := ℝ) (S := {H.wt i}) rfl a j fun c => b ((sub_eq_iff_eq_add.1 c).trans e)
  let w : Fin n → (Fin l → ℝ) → ℝ := fun a s => (fun k => (H.wt a k : ℝ)) ⬝ᵥ s
  have hWeightNeg : ∀ {a b}, H.wt a + H.wt b = 0 → ∀ s, w b s = -w a s := fun h s => by
    simp [w, eq_neg_of_add_eq_zero_right h, dotProduct]
  have hDegreeSingle : ∀ s a, degree4 H s *ᵥ Pi.single a 1 = w a s • Pi.single a 1 := fun s a => by
    rw [degree4, diagonal_mulVec_single, ← smul_eq_mul, Pi.single_smul]
  have f1 : ∀ s, ∑ a, w a t * w a s = w i s * PureShimura2.killingMatrix2 H.L ℝ i j := fun s => by
    obtain ⟨z, hz⟩ := γ.tripleUltrafilter (ad_degree_commutator s)
    have := killing_eq_trace_ad_mul (L := H.L) (ad H.L ℝ (Pi.single i 1) *ᵥ Pi.single j 1) z
    rw [ht, ← hz, killing_ad_mulVec_left, ad_mul_vec_antisymm, ← hz, hDegreeSingle, mulVec_neg, dotProduct_neg, neg_neg, killing_symm, degree4, degree4, diagonal_mul_diagonal,
      trace_diagonal] at this
    rw [← this]; simp
  have m0 : w i t ≠ 0 := fun a => hi (funext fun k => by
    have b := f1 t
    rw [a, zero_mul, Finset.sum_mul_self_eq_zero_iff] at b
    have c := f1 (Pi.single k 1)
    rw [Finset.sum_eq_zero fun a h => by rw [b a h, zero_mul]] at c
    simpa [w] using (mul_eq_zero.1 c.symm).resolve_right hjSpec)
  have hAdAdSingle : ∀ a, ad H.L ℝ (ad H.L ℝ (Pi.single i 1) *ᵥ (-(2 * w i t)⁻¹ • Pi.single j 1)) *ᵥ Pi.single a 1 =
      (-(2 * w a t / w i t) / 4) • Pi.single a 1 := fun a => by
    rw [mulVec_smul, ad_smul, ht, smul_mulVec, hDegreeSingle, smul_smul]
    congr 1; field_simp; ring
  have hAdFormula := fun a => weight_bound_of_nilpotent (L := H.L) (e := Pi.single i 1) (f := -(2 * w i t)⁻¹ • Pi.single j 1) rfl
    (by rw [mulVec_smul _ _ (Pi.single j 1), hAdAdSingle, smul_comm, hWeightNeg e]; congr 1; field_simp; ring)
    (by rw [ad_smul, smul_pow, γ.ResidueVector j hj, smul_zero]) (by rw [hAdAdSingle]; congr 1; field_simp; ring) (γ.ResidueVector i hi)
    (by simp) (hAdAdSingle a)
  choose s hs using σ.base.1
  choose ν hν using fun k => (hAdFormula (s k)).2.1
  have n1 : ∀ a, ((H.wt a ⬝ᵥ ν : ℤ) : ℝ) = 2 * w a t / w i t := fun a => by
    have : ∀ k, w (s k) t = t k := fun k => by simp [w, hs, dotProduct, Pi.single_apply]
    generalize w i t = m at hν
    simp only [dotProduct, Int.cast_sum, Int.cast_mul, ← hν, this]
    simp only [w, dotProduct, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hCommutatorEq : ∀ a b, (((H.L.c i * H.L.c j - H.L.c j * H.L.c i) a b : ℤ) : ℝ) = degree4 H t a b := fun a b => by
    rw [← ht, ad_bracket_eq_commutator, coeff_operator_eigen_eq, coeff_operator_eigen_eq]; simp [Matrix.mul_apply]
  have hWeightDotLe : ∀ a, H.wt a ⬝ᵥ ν ≤ 2 := fun a => by exact_mod_cast (n1 a).trans_le (hAdFormula a).1
  refine ⟨(H.L.c i * H.L.c j - H.L.c j * H.L.c i) i i, ν, e, fun a => m0 (by simpa [a, degree4] using (hCommutatorEq i i).symm),
    by exact_mod_cast (n1 i).trans (mul_div_cancel_right₀ _ m0), Matrix.ext fun a b => Int.cast_injective (α := ℝ) ?_,
    fun a => ⟨?_, hWeightDotLe a⟩, fun k => Int.cast_injective (α := ℝ) ?_⟩
  · rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, Int.cast_mul, Int.cast_mul, hCommutatorEq, hCommutatorEq, degree4, diagonal_apply_eq,
      diagonal_apply, diagonal_apply]
    split_ifs
    · rw [n1]; exact (mul_div_cancel₀ _ m0).symm
    · simp
  · obtain ⟨b, h, -⟩ := σ.of_equiv2 a
    have := hWeightDotLe b
    rw [eq_neg_of_add_eq_zero_right h, neg_dotProduct] at this
    omega
  · have a1 := f1 (Pi.single k 1)
    have a2 := f1 t
    simp only [show ∀ a, w a (Pi.single k 1) = H.wt a k by simp [w]] at a1
    simp only [Int.cast_mul, Int.cast_sum, Int.cast_pow, n1, show ∀ a b : ℝ, 2 * a / w i t * b = 2 / w i t * (a * b) by intros; ring,
      show ∀ a : ℝ, (2 * a / w i t) ^ 2 = (2 / w i t) ^ 2 * (a * a) by intros; ring, ← Finset.mul_sum, a1, a2]
    field_simp
    norm_num
theorem LocalPowers.weight_sum2 {i j m ν} (c : LocalPowers H i j m ν) (s : Fin l → ℤ) :
    2 * ∑ a, H.wt a ⬝ᵥ ν * H.wt a ⬝ᵥ s = (∑ a, (H.wt a ⬝ᵥ ν) ^ 2) * H.wt i ⬝ᵥ s := by
  simp only [dotProduct.eq_1 _ s, Finset.mul_sum _ _ (_ ⬝ᵥ ν), ← mul_assoc]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_mul, ← mul_assoc, c.form, mul_assoc]
theorem LocalPowers.scaled_adjoint_product_nonneg {i j m ν} (c : LocalPowers H i j m ν) : 0 < ∑ a, (H.wt a ⬝ᵥ ν) ^ 2 := by
  have := Finset.single_le_sum (fun a _ => sq_nonneg (H.wt a ⬝ᵥ ν)) (Finset.mem_univ i)
  rw [c.two] at this; omega
theorem Std.cellsFromWires (σ : Std H) {i j} (hi : H.wt i ≠ 0) (hj : H.wt j ≠ 0) (e : H.wt i + H.wt j ≠ 0) :
    ∃ ν, 0 < H.wt i ⬝ᵥ ν ∧ 0 < H.wt j ⬝ᵥ ν := by
  obtain ⟨_, ν, c⟩ := σ.coordStepRel_spec hi (σ.of_equiv2 i).choose_spec.1
  obtain ⟨_, μ, d⟩ := σ.coordStepRel_spec hj (σ.of_equiv2 j).choose_spec.1
  have h1 := (c.rowSchedule j).1
  have h2 := (d.rowSchedule i).1
  by_cases h : H.wt j ⬝ᵥ ν = -2 ∧ H.wt i ⬝ᵥ μ = -2
  · have a1 := c.weight_sum2 μ
    have a2 := d.weight_sum2 ν
    rw [h.2] at a1
    rw [h.1, Finset.sum_congr rfl fun a _ => mul_comm _ _] at a2
    have a3 := fun a => pow_eq_zero_iff two_ne_zero |>.1 <| (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      sq_nonneg (H.wt a ⬝ᵥ ν + H.wt a ⬝ᵥ μ)).1 (by
      simp only [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; omega) a (Finset.mem_univ a)
    refine (e (funext fun k => mul_left_cancel₀ c.scaled_adjoint_product_nonneg.ne' ?_)).elim
    rw [Pi.add_apply, mul_add, ← c.form, show ∑ a, (H.wt a ⬝ᵥ ν) ^ 2 = ∑ a, (H.wt a ⬝ᵥ μ) ^ 2 by omega, ← d.form, ← mul_add,
      ← Finset.sum_add_distrib]
    simp [← add_mul, a3]
  · by_cases k : H.wt j ⬝ᵥ ν = -2
    · exact ⟨(2 : ℤ) • ν + (3 : ℤ) • μ, by simp only [dotProduct_add, dotProduct_smul, c.two, d.two, smul_eq_mul]; omega⟩
    · exact ⟨(3 : ℤ) • ν + (2 : ℤ) • μ, by simp only [dotProduct_add, dotProduct_smul, c.two, d.two, smul_eq_mul]; omega⟩

end PureShimura2.FiniteGrowthAlgebra
