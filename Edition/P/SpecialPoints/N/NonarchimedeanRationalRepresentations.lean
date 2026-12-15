/- Reading edition
Proves near-ultrametric sum estimates giving the trace descent condition, and defines
rational representations by size-bounded integer polynomials, closed under arithmetic,
sums, products, determinants and derivations.
-/

import P.SpecialPoints.Z.ZilberPinkIntermediateStatements
import P.SpecialPoints.B.BoundedAlgebraicInterface
import P.Siegel.A.AlgebraicHeightBoundHypotheses

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.Z.Estimates32
open MvPolynomial Finset AlgebraicHeight
open Siegel2.FrobeniusProjectiveFiltration (HasPermutationExpansion hMulBound6 hErrorNonneg2)
open PureShimura2.Z.IsNoetherNormal (BoxOutputIndex coeffwiseDerivative3)
section
variable {k : Type} [Field k] {v : AbsoluteValue k ℝ} {E B : ℝ} (e : 1 ≤ E) (u : ∀ p q, v (p + q) ≤ E * max (v p) (v q))
include e u
theorem valuation_sum_le_pow_card_mul2 {ι : Type} (t : Finset ι) {f : ι → k} (b : 0 ≤ B) (h : ∀ i ∈ t, v (f i) ≤ B) : v (∑ i ∈ t, f i) ≤ E ^ t.card * B := by
  induction t using Finset.cons_induction with
  | empty => simpa using b
  | cons a t m ih =>
    rw [sum_cons, card_cons, pow_succ', mul_assoc]
    exact (u _ _).trans (mul_le_mul_of_nonneg_left (max_le ((h a (mem_cons_self _ _)).trans (le_mul_of_one_le_left b (one_le_pow₀ e)))
      (ih fun i m => h i (mem_cons_of_mem m))) (one_pos.le.trans e))
theorem valuation_int_le_pow {m : ℤ} {R : ℕ} (h : m.natAbs ≤ R) : v m ≤ E ^ R := by
  have : ∀ n : ℕ, v n ≤ E ^ n := fun n => by simpa using valuation_sum_le_pow_card_mul2 e u (range n) (f := fun _ => 1) one_pos.le fun _ _ => by simp
  refine le_trans ?_ (pow_le_pow_right₀ e h)
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg <;> simpa using this n
theorem exists_root_of_pow_eq {a : ℕ → k} {d R : ℕ} {x : k} (l : d ≤ R) (h : ∑ i ∈ range (d + 1), a i * x ^ i = 0) (b : ∀ i, v (a i) ≤ B) :
    v (a d * x) ≤ E ^ R * B := by
  have hBoundNonneg := (v.nonneg _).trans (b 0)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ e l) hBoundNonneg)
  obtain z | z := le_total (v x) 1
  · exact (map_mul v _ _).trans_le ((mul_le_of_le_one_right (v.nonneg _) z).trans ((b d).trans (le_mul_of_one_le_left hBoundNonneg (one_le_pow₀ e))))
  obtain _ | d := d
  · rw [show a 0 = 0 by simpa using h]
    simpa using hBoundNonneg
  have p := pow_pos (one_pos.trans_le z) d
  have := valuation_sum_le_pow_card_mul2 e u (range (d + 1)) (f := fun i => a i * x ^ i) (mul_nonneg hBoundNonneg p.le) fun i m => by
    rw [map_mul, map_pow]
    exact mul_le_mul (b i) (pow_le_pow_right₀ z (Nat.lt_succ_iff.1 (mem_range.1 m))) (by positivity) hBoundNonneg
  rw [sum_range_succ, add_eq_zero_iff_eq_neg] at h
  rw [h, v.map_neg, pow_succ' x, ← mul_assoc, map_mul, map_pow, card_range, ← mul_assoc] at this
  exact le_of_mul_le_mul_right this p
end
theorem abs2 : uniformTraceDescentCondition := fun k σ _ R Q v s y ω hundred_le_lam n al hPolynomialCondition dq hOrderAux s0 u hy eq => by
  have e := Real.one_le_exp s0
  have hFactorialValBound : ∀ c : k, flagWeightsSatisfy R (c : ℂ) → v (R.factorial * c) ≤ Real.exp s ^ (R.factorial + R + R) := fun c ⟨P, p0, d, b, z⟩ => by
    have b' : ∀ i, (P.coeff i).natAbs ≤ R := fun i => by
      have := b i
      rw [← Int.natCast_natAbs] at this
      exact_mod_cast this
    obtain ⟨m, hm⟩ : P.coeff P.natDegree ∣ (R.factorial : ℤ) :=
      Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 (mt Polynomial.leadingCoeff_eq_zero.1 p0)) (b' _)))
    have := exists_root_of_pow_eq e u (a := fun i => (P.coeff i : k)) (x := c) d (Subtype.ext (by
      simpa [Polynomial.aeval_eq_sum_range] using z)) fun i => valuation_int_le_pow e u (b' i)
    rw [← Int.cast_natCast, hm, Int.cast_mul, mul_right_comm, mul_comm, map_mul, add_assoc, pow_add, pow_add]
    exact mul_le_mul (valuation_int_le_pow e u (Nat.le_of_dvd R.factorial_pos (Int.natAbs_dvd_natAbs.2 (Dvd.intro_left _ hm.symm)))) this (v.nonneg _)
      (by positivity)
  let q : ℕ → k := fun i => ∑ m ∈ (Q.coeff i).support, ⟨_, al _ ((hOrderAux i).2 m)⟩ * ∏ j, y j ^ m j
  have hq : ∀ i, (q i : ℂ) = eval (fun j => (y j : ℂ)) (Q.coeff i) := fun i => by simp [q, eval_eq']
  have := exists_root_of_pow_eq e u (a := fun i => R.factorial * q i) (x := ω) (B := Real.exp s ^ scale2 R * Real.exp s ^ (R.factorial + R + R)) dq (by
    simp only [mul_assoc, ← mul_sum]
    refine mul_eq_zero_of_right _ (Subtype.ext ?_)
    simpa [hq, Polynomial.eval₂_eq_sum_range] using eq) fun i => by
      simp only [q, mul_sum, ← mul_assoc]
      refine (valuation_sum_le_pow_card_mul2 e u _ (by positivity) fun m _ => ?_).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ e (support_card_and_exponent_bounds n (hOrderAux i).1))
        (by positivity))
      rw [map_mul, map_prod]
      exact (mul_le_of_le_one_right (v.nonneg _) (prod_le_one₀ (fun _ _ => v.nonneg _) fun j _ => by
        rw [map_pow]; exact pow_le_one₀ (v.nonneg _) (hy j))).trans (hFactorialValBound _ ((hOrderAux i).2 m))
  rw [show q Q.natDegree = 1 from Subtype.ext ((hq _).trans (by rw [hPolynomialCondition.coeff_natDegree, map_one]; rfl)), mul_one, ← pow_add,
    ← pow_add] at this
  rw [Real.exp_nat_mul]
  refine this.trans (pow_le_pow_right₀ e (le_trans ?_ (iterate_le_A_one_of_large (k := 2) hundred_le_lam)))
  have := factorial_le_tensorPow R
  have : 3 * R + 3 ≤ scale2 R := by nlinarith [square_le_bound R]
  exact le_trans (by omega) (val_prod_le_add (a := 3) (x := scale2 R) (by omega) le_rfl)

variable {σ τ K : Type} [Field K] {f g : MvPolynomial σ ℤ} {N M : ℕ} {e : σ → K} {p q : K}
def SizeAtMost2 (N : ℕ) (f : MvPolynomial σ ℤ) : Prop := HasPermutationExpansion f N (2 ^ N)
theorem SizeAtMost2.up (h : HasPermutationExpansion f N (2 ^ M)) {L : ℕ} (l : N ≤ L) (l' : M ≤ L) : SizeAtMost2 L f := fun t ρ a b => (h t ρ a b).trans
  (mul_le_mul (pow_le_pow_right₀ one_le_two l') (pow_le_pow_right₀ a l) (by positivity) (by positivity))
theorem SizeAtMost2.mul (h : SizeAtMost2 N f) (h' : SizeAtMost2 M g) : SizeAtMost2 (N + M) (f * g) := fun t ρ a b => by
  rw [map_mul, norm_mul, pow_add, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h t ρ a b) (h' t ρ a b) (norm_nonneg _) (by positivity)
theorem SizeAtMost2.add (h : SizeAtMost2 N f) (h' : SizeAtMost2 N g) : SizeAtMost2 (N + 1) (f + g) := SizeAtMost2.up (N := N) (M := N + 1) (fun t ρ a b => by
  rw [map_add, pow_succ]
  linarith [norm_add_le (aeval t f) (aeval t g), h t ρ a b, h' t ρ a b]) (Nat.le_succ N) le_rfl
theorem SizeAtMost2.neg2 (h : SizeAtMost2 N f) : SizeAtMost2 N (-f) := fun t ρ a b => by rw [map_neg, norm_neg]; exact h t ρ a b
theorem SizeAtMost2.rename4 (h : SizeAtMost2 N f) (r : σ → τ) : SizeAtMost2 N (rename r f) := fun t ρ a b => by rw [aeval_rename]; exact h _ ρ a fun i => b _
theorem SizeAtMost2.shiftDerivation (hStep16 : hErrorNonneg2) (h : SizeAtMost2 N f) (i : σ) : SizeAtMost2 (N + N) (pderiv i f) :=
  SizeAtMost2.up (N := N) (M := N + N) (by rw [pow_add]; exact (hStep16 σ f N _ i).1 h) (Nat.le_add_right _ _) le_rfl
theorem size_at_most_one : SizeAtMost2 N (1 : MvPolynomial σ ℤ) := SizeAtMost2.up (N := 0) (M := 0) (fun _ _ _ _ => by simp) N.zero_le N.zero_le
theorem assemble_integral_size_input : SizeAtMost2 N (0 : MvPolynomial σ ℤ) := SizeAtMost2.up (N := 0) (M := 0) (fun _ _ _ _ => by simp) N.zero_le N.zero_le
def Frame2 (e : σ → K) (N : ℕ) (q : K) : Prop := ∃ a b, SizeAtMost2 N a ∧ SizeAtMost2 N b ∧ aeval e b ≠ 0 ∧ q * aeval e b = aeval e a
theorem SizeAtMost2.survives (h : SizeAtMost2 N f) : Frame2 e N (aeval e f) := ⟨f, 1, h, size_at_most_one, by simp, by simp⟩
theorem frame_matrix_zero : Frame2 e N 0 := by simpa using (assemble_integral_size_input (N := N)).survives (e := e)
theorem frame_one : Frame2 e N 1 := by simpa using (size_at_most_one (N := N)).survives (e := e)
theorem Frame2.up (h : Frame2 e N q) (l : N ≤ M) : Frame2 e M q := let ⟨a, b, x, y, z⟩ := h; ⟨a, b, SizeAtMost2.up x l l, SizeAtMost2.up y l l, z⟩
theorem Frame2.mul (h : Frame2 e N p) (h' : Frame2 e M q) : Frame2 e (N + M) (p * q) :=
  let ⟨a, b, x, y, z, w⟩ := h
  let ⟨a', b', x', y', z', w'⟩ := h'
  ⟨a * a', b * b', x.mul x', y.mul y', by rw [map_mul]; exact mul_ne_zero z z', by rw [map_mul, map_mul, ← w, ← w']; ring⟩
theorem Frame2.add (h : Frame2 e N p) (h' : Frame2 e M q) : Frame2 e (N + M + 1) (p + q) :=
  let ⟨a, b, x, y, z, w⟩ := h
  let ⟨a', b', x', y', z', w'⟩ := h'
  ⟨a * b' + b * a', b * b', (x.mul y').add (y.mul x'), SizeAtMost2.up (y.mul y') (Nat.le_succ _) (Nat.le_succ _),
    by rw [map_mul]; exact mul_ne_zero z z', by rw [map_add, map_mul, map_mul, map_mul, ← w, ← w']; ring⟩
theorem Frame2.neg2 (h : Frame2 e N q) : Frame2 e N (-q) := let ⟨a, b, x, y, z, w⟩ := h; ⟨-a, b, x.neg2, y, z, by rw [map_neg, neg_mul, w]⟩
theorem Frame2.inv2 (h : Frame2 e N q) : Frame2 e N q⁻¹ := by
  obtain rfl | t := eq_or_ne q 0
  · rwa [inv_zero]
  obtain ⟨a, b, x, y, z, w⟩ := h
  exact ⟨b, a, y, x, w ▸ mul_ne_zero t z, by rw [← w, inv_mul_cancel_left₀ t]⟩
theorem frame_matrix_sum (t : Finset τ) {x : τ → K} (h : ∀ i, Frame2 e N (x i)) : Frame2 e (t.card * (N + 1)) (∑ i ∈ t, x i) := by
  induction t using Finset.cons_induction with
  | empty => exact frame_matrix_zero
  | cons a t m ih => rw [sum_cons, card_cons]; exact ((h a).add ih).up (le_of_eq (by ring))
theorem rational_rep_prod (t : Finset τ) {x : τ → K} (h : ∀ i, Frame2 e N (x i)) : Frame2 e (t.card * N) (∏ i ∈ t, x i) := by
  induction t using Finset.cons_induction with
  | empty => exact frame_one
  | cons a t m ih => rw [prod_cons, card_cons]; exact ((h a).mul ih).up (le_of_eq (by ring))
theorem rational_rep_det {s : ℕ} {A : Matrix (Fin s) (Fin s) K} (h : ∀ i j, Frame2 e N (A i j)) : Frame2 e (s.factorial * (s * N + 1)) A.det := by
  rw [Matrix.det_apply']
  refine (frame_matrix_sum (N := s * N) univ fun π => ?_).up (by simp [Fintype.card_perm])
  have := rational_rep_prod univ fun i => h (π i) i
  rw [card_univ, Fintype.card_fin] at this
  obtain z | z := Int.units_eq_one_or π.sign <;> rw [z]
  · simpa using this
  · simpa using this.neg2
variable [CharZero K] [Fintype σ] (d : Derivation ℚ K K)
theorem chain_of_normal (x : σ → K) (P : MvPolynomial σ ℤ) : d (aeval x P) = ∑ j, aeval x (pderiv j P) * d (x j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, pderiv_C, map_zero, zero_mul, sum_const_zero]; rw [eq_intCast, d.map_intCast]
  | add p q a b => simp only [map_add, a, b, add_mul, sum_add_distrib]
  | mul_X p i a =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, a, map_add, add_mul, sum_add_distrib, pderiv_X, Pi.single_apply, mul_sum,
      mul_assoc, apply_ite (aeval x), map_one, map_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
theorem Frame2.shiftDerivation (hStep16 : hErrorNonneg2) (n : Fintype.card σ ≤ N) (l : 1 ≤ N) (b : ∀ j, Frame2 e (N + N) (d (e j))) (h : Frame2 e N q) : Frame2 e (13 * N ^ 2) (d q) := by
  have k : ∀ a, SizeAtMost2 N a → Frame2 e (N * (4 * N + 1)) (d (aeval e a)) := fun a x => by
    rw [chain_of_normal]
    exact (frame_matrix_sum univ fun j => (x.shiftDerivation hStep16 j).survives.mul (b j)).up (Nat.mul_le_mul n (by omega))
  obtain ⟨a, c, x, y, z, w⟩ := id h
  have t := congrArg d w
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at t
  rw [show d q = (d (aeval e a) + -(q * d (aeval e c))) * (aeval e c)⁻¹ by rw [← t]; field_simp; ring]
  exact (((k a x).add (h.mul (k c y)).neg2).mul y.survives.inv2).up (by nlinarith)
theorem finite_generic_specializations (p1 : hMulBound6) (hStep16 : hErrorNonneg2) : DerivationClosureBounds := fun K κ _ _ _ s R δ e I hundred_le_lam n st eq m l => by
  classical
  have hRLowerBound : 65536 ≤ R := hundred_le_lam
  have du : ∀ a b, δ a (e (I b)) = if a = b then 1 else 0 := fun a b => (congrFun₂ st.dual a b).trans Matrix.one_apply
  have hSLeR : s ≤ R := (Fintype.card_fin s).ge.trans ((Fintype.card_le_of_injective I fun a b h => by
    simpa using ((du a a).symm.trans (h ▸ rfl)).trans (du a b)).trans n)
  have de : ∀ a j, Frame2 e (R + R) (δ a (e j)) := fun a j => by
    obtain ⟨Q, hQCondition, hQBound, hQRelation⟩ := eq j
    have r : e ∘ (fun o : Option (Fin s) => o.elim j I) = fun o => o.elim (e j) (e ∘ I) := funext fun o => by cases o <;> rfl
    have t := chain_of_normal (δ a) (fun o : Option (Fin s) => o.elim (e j) (e ∘ I)) Q
    rw [hQBound, map_zero, Fintype.sum_option] at t
    simp only [Option.elim_none, Option.elim_some, Function.comp_apply, du, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true] at t
    refine ⟨_, _, ((SizeAtMost2.shiftDerivation hStep16 hQCondition (some a)).rename4 fun o => o.elim j I).neg2, (SizeAtMost2.shiftDerivation hStep16 hQCondition none).rename4 fun o => o.elim j I, ?_, ?_⟩
    · rwa [aeval_rename, r]
    · rw [map_neg, aeval_rename, aeval_rename, r]
      linear_combination -t
  have key : ∀ m, ∃ T : Finset K, BoxOutputIndex δ (Set.range e ∪ Set.range e⁻¹) m = T ∧ T.card ≤ scale2^[3 * m + 1] R ∧ ∀ q ∈ T, Frame2 e (scale2^[3 * m + 1] R) q := fun m => by
    induction m with
    | zero =>
      have f : ∀ j, Frame2 e (scale2 R) (e j) := fun j => by
        simpa using (SizeAtMost2.up (f := X j) (N := 1) (M := 0) (L := scale2 R) (fun t ρ _ b => by simpa using b j) (le_trans (by omega) (scale_le_level_bound R))
          (Nat.zero_le _)).survives (e := e)
      refine ⟨univ.image e ∪ univ.image e⁻¹, by rw [BoxOutputIndex, coe_union, coe_image, coe_image, coe_univ, Set.image_univ, Set.image_univ], (card_union_le _ _).trans ((Nat.add_le_add (card_image_le.trans n)
        (card_image_le.trans n)).trans (show R + R ≤ scale2 R by nlinarith [square_le_bound R])), fun q h => ?_⟩
      obtain h | h := mem_union.1 h <;> obtain ⟨j, -, rfl⟩ := mem_image.1 h
      exacts [f j, (f j).inv2]
    | succ m ih =>
      obtain ⟨T, t1, t2, hEstimate13⟩ := ih
      have l := ground_le_iterated_scale (3 * m + 1) R
      rw [show 3 * (m + 1) + 1 = 3 + (3 * m + 1) by ring, Function.iterate_add_apply]
      generalize scale2^[3 * m + 1] R = N at t2 hEstimate13 l
      have c : (Fintype.piFinset fun _ : Fin s => T).card ≤ scale2 N := (Fintype.card_piFinset_const T s).trans_le (twice_pow_le (by omega) (by omega))
      have hGridPointBound : ∀ x ∈ Fintype.piFinset fun _ : Fin s => T, Frame2 e (N.factorial * (N * (13 * N ^ 2) + 1)) (coeffwiseDerivative3 δ x) := fun x h =>
        (rational_rep_det fun a b => (hEstimate13 _ (Fintype.mem_piFinset.1 h b)).shiftDerivation (δ a) hStep16 (n.trans l) (by omega) fun j => (de a j).up (by omega)).up
          (Nat.mul_le_mul (Nat.factorial_le (hSLeR.trans l)) (Nat.succ_le_succ (Nat.mul_le_mul_right _ (hSLeR.trans l))))
      have two : ∀ a b, a ≤ scale2 (scale2 N) → b ≤ scale2 (scale2 N) → a + b ≤ scale2^[3] N := fun a b x y =>
        show a + b ≤ scale2 (scale2 (scale2 N)) by nlinarith [square_le_bound (scale2 (scale2 N))]
      have hFactorialMulLeIterate : N.factorial * (N * (13 * N ^ 2) + 1) ≤ scale2 (scale2 N) := val_prod_le_add (factorial_le_tensorPow N) (le_trans (by
        have : 13 * N ^ 3 ≤ N * N ^ 3 := Nat.mul_le_mul_right _ (by omega)
        nlinarith [Nat.zero_le (N ^ 3), Nat.zero_le (N ^ 2)]) (twice_pow_le (a := N + 2) (b := 4) le_rfl (by omega)))
      refine ⟨T ∪ image₂ (fun x x' => coeffwiseDerivative3 δ x / coeffwiseDerivative3 δ x') (Fintype.piFinset fun _ => T) (Fintype.piFinset fun _ => T), ?_,
        (card_union_le _ _).trans (two _ _ (t2.trans (ground_le_iterated_scale 2 N)) ((card_image₂_le _ _ _).trans (val_prod_le_add c c))), fun q h => ?_⟩
      · rw [BoxOutputIndex, t1, coe_union, coe_image₂, show (↑(Fintype.piFinset fun _ : Fin s => T) : Set (Fin s → K)) = {x | ∀ a, x a ∈ (T : Set K)} from
          Set.ext fun x => Fintype.mem_piFinset]
      obtain h | h := mem_union.1 h
      · exact (hEstimate13 q h).up (ground_le_iterated_scale 3 N)
      · obtain ⟨x, a, x', b, rfl⟩ := mem_image₂.1 h
        rw [div_eq_mul_inv]
        exact ((hGridPointBound x a).mul (hGridPointBound x' b).inv2).up (two _ _ hFactorialMulLeIterate hFactorialMulLeIterate)
  obtain ⟨T, t1, t2, hEstimate13⟩ := key m
  have top : scale2 (scale2^[3 * m + 1] R) ≤ A 1 R := by
    rw [← Function.iterate_succ_apply' scale2]
    refine (iterate_tensorPow_le_ack_four _ R).trans (le_trans ?_ (ack_succ_right_le_ack_succ_left 5 R))
    rw [ack_succ_succ]
    refine ack_le_ack le_rfl (le_trans ?_ ((ground_iterate_mono_count (k := 1) (by omega)).trans (ack_le_ack (by omega) le_rfl)))
    exact le_trans (by nlinarith) (square_le_bound R)
  generalize scale2^[3 * m + 1] R = N at t2 hEstimate13 top
  have hOrderAux : ∀ a : MvPolynomial κ ℤ, SizeAtMost2 N a → productCoeff (A 1 R) a := fun a h =>
    permutation_expansion_mono ⟨(p1 κ a N _ h).1.trans (scale_le_level_bound N), fun μ => by
      have : |a.coeff μ| ≤ ((2 ^ N : ℕ) : ℤ) := by exact_mod_cast (p1 κ a N _ h).2 μ
      exact alg_bound_mono (of_int_cast_abs_le (K := ℤ) this Nat.one_le_two_pow) (twice_pow_le (by omega) (by omega))⟩ top
  intro L
  rw [show L = T from t1, Set.ncard_coe_finset]
  exact ⟨t2.trans ((scale_le_level_bound N).trans top), fun q h => let ⟨a, b, x, y, z⟩ := hEstimate13 q h; ⟨a, b, hOrderAux a x, hOrderAux b y, z⟩⟩
end PureShimuraBounds2.Z.Estimates32
