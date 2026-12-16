/- Reading edition
Proves norm and support estimates for weight pushforwards and products of Laurent
polynomials, closure properties of bounded-rank factorizations, rank subadditivity for
rational matrices, and height facts for flat frames.
-/

module
public import P.Auxiliary.L.LowRankTensorDecompositions

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open Fintype (card)
noncomputable section
variable {D lo hi : ℕ}

section
variable {Y X : Type} [Fintype Y]
def weightPushforward (w : Y → LaurentPoly) (r : Y → X) (x : X) : LaurentPoly := ∑ y, indicator2 (x = r y) * w y

lemma support_range_weight_pushforward {w : Y → LaurentPoly} (h : ∀ y, VarsInRange lo hi (w y)) (r : Y → X) (x : X) : VarsInRange lo hi (weightPushforward w r x) := by
  exact VarsInRange.sum2 fun y _ => (IsSign.indicator2 _).varsInRange.mul (h y)

variable [Fintype X]
lemma sum_weight_pushforward_mul (w : Y → LaurentPoly) (r : Y → X) (G : X → LaurentPoly) : ∑ x, weightPushforward w r x * G x = ∑ y, w y * G (r y) := by
  simp only [weightPushforward, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp_rw [mul_assoc]
  exact sum_indicator_eq_mul_right (r y) fun x => w y * G x

lemma sum_norm_weight_pushforward_le (w : Y → LaurentPoly) (r : Y → X) : ∑ x, norm2 D (weightPushforward w r x) ≤ ∑ y, norm2 D (w y) := by
  refine (Finset.sum_le_sum fun x _ => norm_sum_le2 _ _).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (r y) (fun x _ hx => by rw [bool_indicator_of_false hx, zero_mul, norm_from_zero_zero]) (by simp),
    bool_indicator_of_true rfl, one_mul]
end

lemma sum_norm_mul_le_pow_add {A B : Type} [Fintype A] [Fintype B] {c m : ℕ} {L : A → LaurentPoly} {M : A → B → LaurentPoly}
    (hL : ∑ a, norm2 D (L a) ≤ 2 ^ c) (hM : ∀ a, ∑ b, norm2 D (M a b) ≤ 2 ^ m) :
    ∑ a, ∑ b, norm2 D (L a * M a b) ≤ 2 ^ (c + m) := by
  calc ∑ a, ∑ b, norm2 D (L a * M a b) ≤ ∑ a, norm2 D (L a) * ∑ b, norm2 D (M a b) := by
        simp_rw [Finset.mul_sum]; gcongr; exact norm_mul_le2
    _ ≤ ∑ a, norm2 D (L a) * 2 ^ m := by gcongr with a; exacts [normOf_nonneg _ _, hM a]
    _ = (∑ a, norm2 D (L a)) * 2 ^ m := by rw [Finset.sum_mul]
    _ ≤ 2 ^ c * 2 ^ m := by gcongr
    _ = 2 ^ (c + m) := (pow_add _ _ _).symm

lemma sum_norm_le_of_card_bound {A : Type} [Fintype A] {g m : ℕ} {f : A → LaurentPoly} (hA : card A ≤ 2 ^ g)
    (hf : ∀ a, norm2 D (f a) ≤ 2 ^ m) : ∑ a, norm2 D (f a) ≤ 2 ^ (g + m) := by
  calc ∑ a, norm2 D (f a) ≤ ∑ _a : A, (2 : ℝ) ^ m := Finset.sum_le_sum fun a _ => hf a
    _ = card A * 2 ^ m := by simp
    _ ≤ 2 ^ g * 2 ^ m := by gcongr; exact_mod_cast hA
    _ = 2 ^ (g + m) := (pow_add _ _ _).symm

lemma norm_mul_le_pow_add {a b : LaurentPoly} {c m : ℕ} (ha : norm2 D a ≤ 2 ^ c) (hb : norm2 D b ≤ 2 ^ m) :
    norm2 D (a * b) ≤ 2 ^ (c + m) := by
  exact norm_mul_le2.trans (by rw [pow_add]; exact mul_le_mul ha hb (normOf_nonneg _ _) (by positivity))

lemma sum_prod_norm_le_pow_mul {Q A B : Type} [Fintype Q] [Fintype A] [Fintype B] {n m : ℕ} {M : Q → A → B → LaurentPoly}
    (hQ : card Q ≤ n) (hM : ∀ q, ∑ a, ∑ b, norm2 D (M q a b) ≤ 2 ^ m) :
    ∑ y : (Q → A) × (Q → B), ∏ q, norm2 D (M q (y.1 q) (y.2 q)) ≤ 2 ^ (n * m) := by
  rw [Fintype.sum_prod_type]
  have e1 (a : Q → A) : ∑ b : Q → B, ∏ q, norm2 D (M q (a q) (b q)) = ∏ q, ∑ b, norm2 D (M q (a q) b) :=
    (Fintype.prod_sum fun q b => norm2 D (M q (a q) b)).symm
  rw [Finset.sum_congr rfl fun a _ => e1 a, ← Fintype.prod_sum fun q a => ∑ b, norm2 D (M q a b)]
  calc ∏ q, ∑ a, ∑ b, norm2 D (M q a b) ≤ ∏ _q : Q, (2 : ℝ) ^ m :=
        Finset.prod_le_prod₀ (fun q _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => normOf_nonneg _ _)
          fun q _ => hM q
    _ = 2 ^ (m * card Q) := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul]
    _ ≤ 2 ^ (n * m) := pow_le_pow_right₀ one_le_two (by rw [mul_comm]; exact Nat.mul_le_mul_right m hQ)

section
variable {K Z A T T' : Type} [AddCommMonoid K] [Fintype Z] [Fintype A] [Fintype T] [Fintype T']
lemma sum_rotate_three (G : Z → A → T → K) : ∑ z, ∑ a, ∑ b, G z a b = ∑ a, ∑ b, ∑ z, G z a b := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

lemma sum_extract_paired_coordinates (G : (Z × (T' × T) × (T' × T)) × A → K) :
    ∑ q, G q = ∑ a, ∑ b, ∑ q : (Z × T' × T') × A, G ((q.1.1, (q.1.2.1, a), (q.1.2.2, b)), q.2) := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun x => ((x.1.2.1.2, x.1.2.2.2), ((x.1.1, x.1.2.1.1, x.1.2.2.1), x.2))
      invFun := fun y => ((y.2.1.1, (y.2.1.2.1, y.1.1), (y.2.1.2.2, y.1.2)), y.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl
end

namespace HasRankAtMost
variable {X Y Y' J : Type} {n : ℝ}
lemma nonneg2 {T : X → Y → LaurentPoly} (h : HasRankAtMost n T) : 0 ≤ n := by
  obtain ⟨M, _, A, B, hc, -⟩ := h
  exact (Nat.cast_nonneg _).trans hc

lemma sum_right_coordinate [Fintype Y'] {T : X → Y × Y' → LaurentPoly} (h : HasRankAtMost n T) : HasRankAtMost n fun x y => ∑ b, T x (y, b) := by
  obtain ⟨M, _, A, B, hc, hT⟩ := h
  refine ⟨M, inferInstance, A, fun m y => ∑ b, B m (y, b), hc, fun x y => ?_⟩
  simp only [hT, Finset.mul_sum]
  exact Finset.sum_comm

lemma mul_right2 {T : X → Y → LaurentPoly} (h : HasRankAtMost n T) (f : Y → LaurentPoly) : HasRankAtMost n fun x y => T x y * f y := by
  obtain ⟨M, _, A, B, hc, hT⟩ := h
  exact ⟨M, inferInstance, A, fun m y => B m y * f y, hc, fun x y => by simp only [hT, Finset.sum_mul, mul_assoc]⟩

lemma index [Fintype J] (A : J → X → LaurentPoly) (B : Y → LaurentPoly) (j : Y → J) : HasRankAtMost (card J) fun x y => A (j y) x * B y := by
  refine ⟨J, inferInstance, A, fun m y => indicator2 (m = j y) * B y, le_rfl, fun x y => ?_⟩
  exact (sum_indicator_eq_mul_right (j y) fun m => A m x * B y).symm.trans (Finset.sum_congr rfl fun m _ => by ring)
end HasRankAtMost

lemma matrix_rank_add_le {X Y : Type} [Fintype Y] (A B : Matrix X Y ℚ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma Frame.Flat.height_bounds {Frame2 : Frame} {i i' j h : ℕ} (hF : Frame2.Flat i i' h) (e : i ≤ j) (e' : j < i') :
    1 ≤ j ∧ Frame2.H (j - 1) ≤ h ∧ h ≤ Frame2.H j := by
  obtain ⟨h1, h2, h3⟩ := hF.sub2 e e'.le le_rfl
  exact ⟨h1, h2, (h3 j le_rfl e').ge⟩

lemma evaluation_eq_of_flat_interval {Frame2 : Frame} {i k h : ℕ} {w : LaurentPoly} (hF : Frame2.Flat i (i + k) h) (he : VarsInRange 0 i w) :
    frameEval Frame2.H (i + k) w = frameEval Frame2.H i w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := hF.height_bounds (j := i + k) (by omega) (by omega)
    rw [← add_assoc, truncEval_succ_eq h1 (he.mono le_rfl (by omega)) (h2.trans h3),
      ih (hF.sub2 le_rfl (by omega) (by omega))]

end
end AuxiliaryTheory.SignedSumProduct
