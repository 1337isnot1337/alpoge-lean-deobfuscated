/- Reading edition
Collects closure rules for bounded integer polynomials and for quotients of bounded
polynomial values, ring-homomorphism compatibility of subfamilies, and place-wise absolute
value estimates, then assembles a specialized logarithmic height comparison.
-/

import P.AdditionalResults.E.EffectiveAlgebraicAndHeightConditions
import P.AdditionalResults.D.DerivationHeightBoundsViaPartialDerivatives
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupplementaryConsequences.B.FrameRouting
open MvPolynomial Module BoundContext ArithmeticBackground ArithmeticCore.V.Vojta Height NumberField
open ArithmeticCore.V (RationalPoint2)
open Fintype (card)
noncomputable section

variable {σ τ L F : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
theorem encoding_of_combined_input {j k n x y : ℕ} (h : y ≤ T k x) (e : j + k + 1 ≤ n := by omega) : T j y ≤ T n x := le_T_of_le_T (T_comp_le h) e le_rfl
theorem add_sq_le_tower_one (g : ℕ) : (g + 65536) * (g + 65536) ≤ T 1 g := succ_sq_le_twice_width_mul (large_T 0 g)
attribute [local irreducible] T
theorem bounded_mono183 (a : Bounded2 g P) (h : g ≤ g') : Bounded2 g' P := (shiftedVertexProduct σ σ g g' P P).1 h a
theorem bounded_X7 (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) := (shiftedVertexProduct σ σ 0 0 0 0).2.2.1 i
theorem b1 : Bounded2 g (1 : MvPolynomial σ ℤ) := (shiftedVertexProduct σ σ g g 0 0).2.2.2.1 1 Nat.one_le_two_pow
theorem bounded_add6 (a : Bounded2 g P) (b : Bounded2 g Q) : Bounded2 (g + 1) (P + Q) := (shiftedVertexProduct σ σ g g P Q).2.2.2.2.2.1 a b
theorem bounded_mul49 (a : Bounded2 g P) (b : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) := (shiftedVertexProduct σ σ g g' P Q).2.2.2.2.2.2.1 a b
theorem bounded_pderiv3 (a : Bounded2 g P) (i : σ) : Bounded2 (2 * g) (pderiv i P) := (shiftedVertexProduct σ σ g g P P).2.2.2.2.2.2.2.2.1 a i
theorem bounded_rename23 (a : Bounded2 g P) (e : σ → τ) : Bounded2 g (rename e P) := (shiftedVertexProduct σ τ g g P P).2.2.2.2.2.2.2.2.2.1 a e
variable [Field L] [Field F] {w : τ → L} {x y : L} {c d : F} {z : RationalPoint2 L F}
theorem quotOfSize_mono8 (a : QuotOfSize2 g w x) (h : g ≤ g') : QuotOfSize2 g' w x := let ⟨p, q, a, b, e⟩ := a; ⟨p, q, bounded_mono183 a h, bounded_mono183 b h, e⟩
theorem quotOfSize_aeval3 (a : Bounded2 g P) (e : σ → τ) : QuotOfSize2 g w (aeval (w ∘ e) P) := ⟨_, 1, bounded_rename23 a e, b1, by simp, by simp [aeval_rename]⟩
theorem quotOfSize_one : QuotOfSize2 g w 1 := ⟨1, 1, b1, b1, by simp, by simp⟩
theorem quotOfSize_mul : QuotOfSize2 g w x → QuotOfSize2 g' w y → QuotOfSize2 (g + g') w (x * y) := fun ⟨_, _, a, b, n, e⟩ ⟨_, _, a', b', n', e'⟩ =>
  ⟨_, _, bounded_mul49 a a', bounded_mul49 b b', by rw [map_mul]; exact mul_ne_zero n n', by rw [map_mul, map_mul, mul_mul_mul_comm, e, e']⟩
theorem quotOfSize_inv (h : QuotOfSize2 g w x) : QuotOfSize2 g w x⁻¹ := by
  obtain rfl | n := eq_or_ne x 0
  · rwa [inv_zero]
  obtain ⟨p, q, a, b, m, e⟩ := h
  exact ⟨q, p, b, a, e ▸ mul_ne_zero m n, by rw [← e, mul_inv_cancel_right₀ n]⟩
theorem quotOfSize_neg : QuotOfSize2 g w x → QuotOfSize2 g w (-x) := fun ⟨p, q, a, b, n, e⟩ =>
  ⟨-p, q, (shiftedVertexProduct τ τ g g p p).2.2.2.2.1 a, b, n, by rw [mul_neg, e, map_neg]⟩
theorem quotOfSize_add : QuotOfSize2 g w x → QuotOfSize2 g' w y → QuotOfSize2 (g + g' + 1) w (x + y) := fun ⟨_, _, a, b, n, e⟩ ⟨_, _, a', b', n', e'⟩ =>
  ⟨_, _, bounded_add6 (bounded_mul49 a b') (bounded_mul49 b a'), bounded_mono183 (bounded_mul49 b b') (Nat.le_succ _), by rw [map_mul]; exact mul_ne_zero n n', by
    rw [map_add, map_mul, map_mul, map_mul, ← e, ← e']; ring⟩
theorem quotOfSize_prod {f : σ → L} (h : ∀ i, QuotOfSize2 g w (f i)) (s : Finset σ) : QuotOfSize2 (s.card * g) w (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact quotOfSize_one
  | cons i s n ih => rw [Finset.prod_cons, Finset.card_cons, add_one_mul, mul_comm (f i)]; exact quotOfSize_mul ih (h i)
theorem quotOfSize_pow (h : QuotOfSize2 g w x) (n : ℕ) : QuotOfSize2 (n * g) w (x ^ n) := by simpa using quotOfSize_prod (fun _ => h) (Finset.range n)
theorem quotOfSize_sum {f : σ → L} (h : ∀ i, QuotOfSize2 g w (f i)) (s : Finset σ) : QuotOfSize2 (s.card * (g + 1)) w (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, 1, (shiftedVertexProduct τ τ _ 0 0 0).2.1, b1, by simp, by simp⟩
  | cons i s n ih => rw [Finset.sum_cons, Finset.card_cons, add_one_mul, add_comm (f i)]; exact quotOfSize_add ih (h i)
theorem quotOfSize_det [Fintype σ] [DecidableEq σ] {A : Matrix σ σ L} (h : ∀ i j, QuotOfSize2 g w (A i j)) :
    QuotOfSize2 ((card σ).factorial * (card σ * g + 1)) w A.det := by
  rw [Matrix.det_apply, ← Fintype.card_perm]
  refine quotOfSize_sum (fun s => ?_) _
  have := quotOfSize_prod (fun i => h (s i) i) .univ
  rcases Int.units_eq_one_or s.sign with e | e <;> rw [e]
  exacts [by rwa [one_smul], by rw [Units.neg_smul, one_smul]; exact quotOfSize_neg this]
theorem input_bound_double_exp [Fintype σ] (h : BoundedPolyCountBound) : ({H : MvPolynomial σ ℤ | Bounded2 g H} ×ˢ {H : MvPolynomial σ ℤ | Bounded2 g H}).encard ≤
    (T 8 (g + card σ) * T 8 (g + card σ) : ℕ) := by
  rw [Set.encard_prod, Nat.cast_mul]; exact mul_le_mul' (h σ g) (h σ g)
theorem exists_fintype_card_le_of_encard_le {α : Type} {S : Set α} {n : ℕ} (h : S.encard ≤ n) : ∃ _ : Fintype S, card S ≤ n :=
  have := (Set.finite_of_encard_le_coe h).fintype
  ⟨this, by rwa [Set.encard_eq_coe_toFinset_card, Set.toFinset_card, Nat.cast_le] at h⟩
def SubFamily (z : RationalPoint2 L F) (x : L) (c : F) : Prop := ∃ a : z.A, a.1 = x ∧ z.φ a = c
theorem toFamily2 (h : x ∈ z.A) : SubFamily z x (z.val x) := ⟨⟨x, h⟩, rfl, (SupplementaryConditions.LinearVojtaBound.val_coe z ⟨x, h⟩).symm⟩
namespace SubFamily
theorem val : SubFamily z x c → z.val x = c := by rintro ⟨a, rfl, rfl⟩; exact SupplementaryConditions.LinearVojtaBound.val_coe z a
theorem topPath : SubFamily z 0 c → c = 0 := fun ⟨_, e, f⟩ => f.symm.trans ((congrArg z.φ (Subtype.ext e)).trans (map_zero _))
theorem mul : SubFamily z x c → SubFamily z y d → SubFamily z (x * y) (c * d) := by rintro ⟨a, rfl, rfl⟩ ⟨b, rfl, rfl⟩; exact ⟨a * b, rfl, map_mul _ _ _⟩
theorem sub2 : SubFamily z x c → SubFamily z y d → SubFamily z (x - y) (c - d) := by rintro ⟨a, rfl, rfl⟩ ⟨b, rfl, rfl⟩; exact ⟨a - b, rfl, map_sub _ _ _⟩
theorem pow (n : ℕ) : SubFamily z x c → SubFamily z (x ^ n) (c ^ n) := by rintro ⟨a, rfl, rfl⟩; exact ⟨a ^ n, rfl, map_pow _ _ _⟩
theorem inv2 (h : SubFamily z x c) (n : x ≠ 0) (m : x⁻¹ ∈ z.A) : c ≠ 0 ∧ SubFamily z x⁻¹ c⁻¹ := by
  obtain ⟨a, rfl, rfl⟩ := h
  have := SupplementaryConditions.LinearVojtaBound.scaleParameter z a n m
  exact ⟨left_ne_zero_of_mul_eq_one this, ⟨_, m⟩, rfl, eq_inv_of_mul_eq_one_right this⟩
theorem ev {ξ : σ → L} {t : σ → F} (h : ∀ l, SubFamily z (ξ l) (t l)) (P : MvPolynomial σ ℤ) : SubFamily z (aeval ξ P) (aeval t P) := by
  choose a e f using h
  exact ⟨aeval a P, _root_.funext e ▸ SupplementaryConditions.LinearVojtaBound.map_aeval_int26 z.A.subtype a P, _root_.funext f ▸ SupplementaryConditions.LinearVojtaBound.map_aeval_int26 z.φ a P⟩
theorem det [Fintype σ] [DecidableEq σ] {A : Matrix σ σ L} {B : Matrix σ σ F} (h : ∀ i j, SubFamily z (A i j) (B i j)) : SubFamily z A.det B.det := by
  choose a e f using h
  exact ⟨(Matrix.of a).det, (z.A.subtype.map_det _).trans (congrArg _ (Matrix.ext e)), (z.φ.map_det _).trans (congrArg _ (Matrix.ext f))⟩
end SubFamily
section
variable (f : AbsoluteValue F ℝ) {t : σ → F} {δ : ℝ}
theorem abv_int_eq_natAbs (c : ℤ) : f c = f c.natAbs := by
  rcases Int.natAbs_eq c with e | e <;> conv_lhs => rw [e]
  exacts [by rw [Int.cast_natCast], by rw [Int.cast_neg, f.map_neg, Int.cast_natCast]]
theorem degree_le_of_bounded_shear (h : ∀ l, f (t l) < δ) (d : δ ≤ 1) {α : σ →₀ ℕ} (n : α ≠ 0) : f (∏ l ∈ α.support, t l ^ α l) < δ := by
  classical
  obtain ⟨l, m⟩ := Finsupp.support_nonempty_iff.2 n
  rw [← Finset.mul_prod_erase _ _ m, map_mul, map_pow]
  refine ((mul_le_of_le_one_right (by positivity) (Finset.prod_induction _ (fun x => f x ≤ 1) (fun a b p q => (f.map_mul a b).trans_le
    (mul_le_one₀ p (f.nonneg _) q)) (map_one f).le fun i _ => ?_)).trans
    (pow_le_of_le_one (f.nonneg _) ((h l).le.trans d) (Finsupp.mem_support_iff.1 m))).trans_lt (h l)
  rw [map_pow]; exact pow_le_one₀ (f.nonneg _) ((h i).le.trans d)
theorem constantLift [DecidableEq σ] (e : aeval t P = 0) (n : P.coeff 0 ≠ 0) :
    f (P.coeff 0).natAbs = f (∑ α ∈ P.support.erase 0, P.coeff α * ∏ l ∈ α.support, t l ^ α l) := by
  rw [aeval_def, eval₂_eq, ← Finset.add_sum_erase _ _ (mem_support_iff.2 n)] at e
  rw [← abv_int_eq_natAbs, ← f.map_neg]
  exact congrArg f (neg_eq_of_add_eq_zero_right (by simpa using e))
end
variable [NumberField F] {t : σ → F} (b : Bounded2 g P) (e : aeval t P = 0) (n : P.coeff 0 ≠ 0)
theorem infinitePlace_natCast2 (v : InfinitePlace F) (n : ℕ) : v n = n := by rw [← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]
theorem sum_bad_places_le_log {N : ℕ} (h : (N : F) ≠ 0) : ∑ w ∈ (finite_place_ne_one h).toFinset, shearedGrading w ≤ finrank ℚ F * Real.log N := by
  have e := log_product_formula7 h
  rw [finsum_eq_sum_of_support_subset (s := (finite_place_ne_one h).toFinset) _ fun w k => (Set.Finite.mem_toFinset _).2 fun e => k (by
    simp only [e, Real.log_one])] at e
  simp only [infinitePlace_natCast2] at e
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq] at e
  rw [eq_neg_of_add_eq_zero_left e, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun w k => neg_le_neg (Real.log_le_log (FinitePlace.pos_iff.2 h) ?_)
  obtain ⟨m, rfl⟩ := ((residuePrime_prime_and_dvd_iff w).2 N).1 ((finitePlace_natCast_le_one6 w N).lt_of_ne ((Set.Finite.mem_toFinset _).1 k))
  rw [Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right (apply_nonneg w _) (finitePlace_natCast_le_one6 w m)
include b e n
theorem exists_inv_factorial_le_infinitePlace (v : InfinitePlace F) : ∃ l, ((2 ^ g).factorial : ℝ)⁻¹ ≤ v.1 (t l) := by
  classical
  by_contra! h
  have hPos13 : (0 : ℝ) < (2 ^ g).factorial := Nat.cast_pos.2 (Nat.factorial_pos _)
  have h1 := (constantLift v.1 e n).trans_le ((v.1.sum_le _ _).trans (Finset.sum_le_sum fun α m => (v.1.map_mul _ _).trans_le (mul_le_mul
    ((abv_int_eq_natAbs v.1 _).trans (infinitePlace_natCast2 v _)).le (degree_le_of_bounded_shear v.1 h (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 (Nat.factorial_pos _)))
    (Finset.ne_of_mem_erase m)).le (v.1.nonneg _) (Nat.cast_nonneg _))))
  have h2 := b.2.trans (Nat.self_le_factorial _)
  rw [← Finset.add_sum_erase _ _ (mem_support_iff.2 n)] at h2
  rw [show v.1 _ = _ from infinitePlace_natCast2 v _, ← Finset.sum_mul, ← Nat.cast_sum, le_mul_inv_iff₀ hPos13, ← Nat.cast_mul, Nat.cast_le] at h1
  have := Int.natAbs_pos.2 n
  nlinarith
theorem exists_factorial_le_finitePlace (v : FinitePlace F) : ∃ l, v ((2 ^ g).factorial : ℕ) ≤ v.1 (t l) := by
  classical
  by_contra! h
  obtain ⟨m, k⟩ := Nat.dvd_factorial (Int.natAbs_pos.2 n)
    ((Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) (mem_support_iff.2 n)).trans b.2)
  refine ((constantLift v.1 e n).trans_lt (Finset.sum_induction _ (fun x => v x < v ((2 ^ g).factorial : ℕ))
    (fun x y p q => (v.add_le x y).trans_lt (max_lt p q)) ((map_zero v).trans_lt (FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))))
    fun α u => (map_mul v _ _).trans_lt ((mul_le_of_le_one_left (apply_nonneg v _) ((abv_int_eq_natAbs v.1 _).trans_le (finitePlace_natCast_le_one6 v _))).trans_lt
      (degree_le_of_bounded_shear v.1 h (finitePlace_natCast_le_one6 v _) (Finset.ne_of_mem_erase u))))).not_ge ?_
  rw [k, Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right (apply_nonneg v _) (finitePlace_natCast_le_one6 v m)

omit b e n in
theorem specialized_log_height_comparison_holds (al : AlgebraicDependenceBound4) (cd : BoundedPolyCountBound) (hBasisBound6 : NullstellensatzBound) : SpecializedLogHeightComparison := by
  intro L F τ κ ι ι' B κ' _ _ _ _ _ _ _ _ _ _ g r y w z a b g₀ j u C hColumnBlocks hMulEqZero hLogDetDefect a0 hRegular hComplexifyAdd hEvalMatrix loc fs
  have s0 : r * g + g + (g + g) + g ≤ T 1 g := le_trans (by nlinarith) (add_sq_le_tower_one g)
  generalize hs : r * g + g + (g + g) = s at s0
  have hgLeS : g ≤ s := by omega
  have mem : ∀ {x}, QuotOfSize2 s w x → x ∈ z.A := fun h => hLogDetDefect _ (quotOfSize_mono8 h (le_T_of_le_T ((Nat.le_add_right _ _).trans s0)))
  have inv := fun {x} (h : QuotOfSize2 g w x) n => (toFamily2 (mem (quotOfSize_mono8 h hgLeS))).inv2 n (mem (quotOfSize_inv (quotOfSize_mono8 h hgLeS)))
  have q0 := hComplexifyAdd g₀ (.inl rfl)
  have quotOfSize_one := fun i => hComplexifyAdd _ (.inr (.inl ⟨i, rfl⟩))
  have hInrMem := fun i => hComplexifyAdd _ (.inr (.inr ⟨i, rfl⟩))
  have key : ∀ (f : AbsoluteValue F ℝ) (δ : ℝ), 0 < δ → (∀ (σ : Type) (P : MvPolynomial σ ℤ) (t : σ → F), Bounded2 (T 33 g) P →
      aeval t P = 0 → P.coeff 0 ≠ 0 → ∃ l, δ ≤ f (t l)) → ∃ β, (∀ i, δ ≤ f (z.val (u β i)) ∧ δ ≤ (f (z.val (u β i)))⁻¹) ∧
      δ * ⨆ i, f (z.val g₀ * z.val (a i)) ≤ f (z.val (j β) ^ r) * ⨆ i, f (z.val (b i)) := fun f δ d0 h => by
    obtain ⟨_, c⟩ := exists_fintype_card_le_of_encard_le (S := {x | QuotOfSize2 s w x ∧ f (z.val x) < δ}) (le_trans (Set.encard_le_encard (by
      rintro x ⟨⟨p, q, a, b, n, e⟩, -⟩
      exact ⟨(p, q), ⟨a, b⟩, (eq_div_of_mul_eq n ((mul_comm _ _).trans e)).symm⟩))
      ((Set.encard_image_le (fun p : _ × _ => aeval w p.1 / aeval w p.2) _).trans (input_bound_double_exp (g := s) cd)))
    have hTLe : T 8 (s + card κ) ≤ T 10 g := encoding_of_combined_input (le_trans (by have := hColumnBlocks.2.1; omega) s0)
    obtain ⟨O, o, k⟩ : ∃ O : ValuationSubring L, (∀ q : ℚ, (q : L) ∈ O) ∧ ∀ x, QuotOfSize2 s w x → 1 ≤ O.valuation x → δ ≤ f (z.val x) := by
      by_contra! n
      obtain ⟨R, r1, r2, hRSpec⟩ := hBasisBound6 L τ {x | QuotOfSize2 s w x ∧ f (z.val x) < δ} (T 12 g) y (↑) ⟨hColumnBlocks.1, boostedConfig 2 10
        ((Le.pairSub (le_tower3 10 (by have := hColumnBlocks.2.1; omega))).add (((Le.pairSub hTLe).mul (Le.pairSub hTLe)).of_le2 c)), fun l =>
        (al L τ κ s y w l ⟨hColumnBlocks.1, hColumnBlocks.2.1.trans hgLeS, fun l => (hColumnBlocks.2.2 l).imp fun _ h => ⟨h.1, bounded_mono183 h.2.1 hgLeS, h.2.2⟩⟩ l.2.1).imp fun _ h =>
          ⟨h.1, bounded_mono183 h.2.1 (le_T_of_le_T ((T_mono le_rfl (Nat.le_add_right _ _)).trans hTLe)), h.2.2⟩⟩
        fun O o => let ⟨x, p, q, t⟩ := n O o; ⟨⟨x, p, t⟩, q⟩
      obtain ⟨l, m⟩ := h _ R (fun l => z.val l.1) (bounded_mono183 r1 (encoding_of_combined_input le_rfl)) (SubFamily.topPath (z := z) (by
        rw [← r2]; exact SubFamily.ev (fun l => toFamily2 (mem l.2.1)) R)) hRSpec
      exact m.not_gt l.2.2
    obtain ⟨β, u1, hLoc⟩ := loc O o
    obtain ⟨-, hAeval, hSum⟩ := hEvalMatrix β
    have p : 0 ≤ f (z.val (j β) ^ r) * ⨆ i, f (z.val (b i)) := mul_nonneg (f.nonneg _) (Real.iSup_nonneg fun _ => f.nonneg _)
    refine ⟨β, fun i => ⟨k _ (quotOfSize_mono8 (hSum i).2 hgLeS) (u1 i).ge, ?_⟩, (le_div_iff₀' d0).1 (Real.iSup_le (fun i => (le_div_iff₀' d0).2 ?_) (by positivity))⟩
    · rw [← map_inv₀, ← (inv (hSum i).2 (hSum i).1).2.val]
      exact k _ (quotOfSize_inv (quotOfSize_mono8 (hSum i).2 hgLeS)) (by rw [map_inv₀, u1, inv_one])
    obtain e | e := eq_or_ne (a i) 0
    · rwa [e, (toFamily2 z.A.zero_mem).topPath, mul_zero, map_zero, mul_zero]
    have v0 : 0 < O.valuation (g₀ * a i) := (Valuation.pos_iff _).2 (mul_ne_zero hRegular e)
    have hValLe := ((map_mul _ _ _).trans_le (mul_le_mul' le_rfl (Finset.le_sup (f := fun i => O.valuation (a i)) (Finset.mem_univ i)))).trans hLoc
    obtain ⟨l, -, m⟩ := Finset.exists_mem_eq_sup (.univ : Finset ι') (Finset.nonempty_iff_ne_empty.2 fun c => v0.not_ge (by
      rwa [maxValuation2, c, Finset.sup_empty, bot_eq_zero, mul_zero] at hValLe)) fun i => O.valuation (b i)
    have := k _ (hs ▸ quotOfSize_mul (quotOfSize_mul (quotOfSize_pow hAeval r) (hInrMem l)) (quotOfSize_mul (quotOfSize_inv q0) (quotOfSize_inv (quotOfSize_one i)))) (by
      rw [← mul_inv, map_mul, map_inv₀, le_mul_inv_iff₀ v0, one_mul, map_mul _ (_ ^ r), map_pow, ← m]; exact hValLe)
    rw [((((toFamily2 (mem (quotOfSize_mono8 hAeval hgLeS))).pow r).mul (toFamily2 (mem (quotOfSize_mono8 (hInrMem l) hgLeS)))).mul ((inv q0 hRegular).2.mul (inv (quotOfSize_one i) e).2)).val, ← mul_inv,
      map_mul, map_inv₀, le_mul_inv_iff₀ (f.pos (mul_ne_zero (inv q0 hRegular).1 (inv (quotOfSize_one i) e).1)), map_mul f (_ ^ r)] at this
    exact this.trans (mul_le_mul_of_nonneg_left (le_ciSup (f := fun i => f (z.val (b i))) (Finite.bddAbove_range _) l) (f.nonneg _))
  obtain ⟨N, hN⟩ : ∃ N, N = (2 ^ T 33 g).factorial := ⟨_, rfl⟩
  have hPos13 : 0 < N := hN ▸ Nat.factorial_pos _
  have hNPos : (0 : ℝ) < N := Nat.cast_pos.2 hPos13
  have N2 : (N : F) ≠ 0 := Nat.cast_ne_zero.2 hPos13.ne'
  have hi := fun v : InfinitePlace F => key v.1 _ (inv_pos.2 hNPos) fun _ _ _ p q s => hN ▸ exists_inv_factorial_le_infinitePlace p q s v
  have hf := fun v : FinitePlace F => key v.1 _ (FinitePlace.pos_iff.2 N2) fun _ _ _ p q s => hN ▸ exists_factorial_le_finitePlace p q s v
  have h0 := fun β => And.intro (inv (hEvalMatrix β).2.1 (hEvalMatrix β).1).1 fun i => (inv ((hEvalMatrix β).2.2 i).2 ((hEvalMatrix β).2.2 i).1).1
  have a1 : (fun i => z.val g₀ * z.val (a i)) ≠ 0 := let ⟨i, e⟩ := Function.ne_iff.1 a0
    Function.ne_iff.2 ⟨i, mul_ne_zero (inv q0 hRegular).1 (inv (quotOfSize_one i) e).1⟩
  have m := logHeight_le_of_local_bounds5 a1 (b := fun i => z.val (b i)) (fun e => by
      obtain ⟨v⟩ : Nonempty (InfinitePlace F) := inferInstance
      obtain ⟨β, -, h⟩ := hi v
      simp only [show ∀ i, z.val (b i) = 0 from congrFun e, map_zero, Real.iSup_const_zero, mul_zero] at h
      exact (mul_pos (inv_pos.2 hNPos) (sup_pos_of_ne_zero v.1 (fun _ => v.1.pos) a1)).not_ge h) _ _ h0 C
    (fun α β => by simpa using adjustedPlaceLogSum_le_base_change (F' := F) _ _ h0 C fs α β) r 0 N hPos13 (fun v => (hi v).imp fun _ h => (inv_mul_le_iff₀ hNPos).1 h.2)
    (fun v => (hf v).imp fun _ h => h.2) ∅ (finite_place_ne_one N2).toFinset (fun _ h => absurd h (Finset.notMem_empty _)) fun v h => by
      obtain ⟨β, p, q⟩ := hf v
      rw [show v N = 1 from by_contra fun z => h ((Set.Finite.mem_toFinset _).2 z)] at p q
      exact ⟨β, fun i => le_antisymm ((one_le_inv₀ (one_pos.trans_le (p i).1)).1 (p i).2) (p i).1, (one_mul _).ge.trans q⟩
  rw [show logHeight (fun i => z.val g₀ * z.val (a i)) = _ from logHeight_smul_eq_logHeight (fun i => z.val (a i)) (inv q0 hRegular).1] at m
  have l1 : (((2 + r) * N : ℕ) : ℝ) ≤ (T 50 g : ℕ) := Nat.cast_le.2 (hN ▸ boostedConfig 5 33
    (((Le.discriminant_estimates_le_bound (j := 3)).add (Le.pairSub (le_tower3 33 hMulEqZero))).mul (((Le.discriminant_estimates_le_bound (j := 0)).pow (Le.pairSub le_rfl)).factorial3)))
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at l1
  have hMulLe := mul_le_mul_of_nonneg_left (sum_bad_places_le_log N2) (Nat.cast_nonneg r)
  have hLogMulLe := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (Real.log_le_self hNPos.le) (add_nonneg zero_le_two (Nat.cast_nonneg r))).trans
    l1) (Nat.cast_nonneg (finrank ℚ F))
  simp only [Nat.cast_zero, zero_mul, add_zero] at m
  linarith

end
end SupplementaryConsequences.B.FrameRouting
