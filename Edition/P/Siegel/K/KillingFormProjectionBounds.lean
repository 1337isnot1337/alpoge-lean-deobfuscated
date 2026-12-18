/- Reading edition
Using a positive involution on matrices, bounds traces of adjoint products against a
projection and proves a nondegeneracy statement, giving integral denominator bounds for
projecting onto a Lie subalgebra.
-/

import P.Siegel.M.MatrixPairOperatorsAndInvolutions

set_option autoImplicit false
noncomputable section
namespace Siegel2.LatticeIndexProof
open Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

structure IsScaledProjection (H : Submodule ℝ (Matrix n n ℝ)) (N : ℝ) (e : Matrix (n × n) (n × n) ℝ) : Prop where
  mem : ∀ x, tensorMatrixAction e x ∈ H
  id : ∀ x ∈ H, tensorMatrixAction e x = N • x
  sym : ∀ x y, (tensorMatrixAction e x * y).trace = (x * tensorMatrixAction e y).trace

theorem le_of_sq_le_mul2 {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : a ^ 2 ≤ c * a) : a ≤ c := by
  rcases ha.lt_or_eq with h0 | h0
  · exact le_of_mul_le_mul_right (by rwa [← sq]) h0
  · rwa [← h0]

variable {st : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ} {b : n × n → Matrix n n ℝ}

theorem IsPositiveInvolution.proj (I : IsPositiveInvolution st b) {H : Submodule ℝ (Matrix n n ℝ)} {N : ℝ} {e : Matrix (n × n) (n × n) ℝ}
    (he : IsScaledProjection H N e) (hst : ∀ x ∈ H, st x ∈ H) (x : Matrix n n ℝ) :
    (tensorMatrixAction e x * st (tensorMatrixAction e x)).trace ≤ N ^ 2 * (x * st x).trace := by
  refine le_of_sq_le_mul2 (I.nn _) (mul_nonneg (sq_nonneg _) (I.nn _)) ?_
  have h1 : (tensorMatrixAction e x * st (tensorMatrixAction e x)).trace = N * (x * st (tensorMatrixAction e x)).trace := by
    rw [he.sym, he.id _ (hst _ (he.mem x)), Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  conv_lhs => rw [h1]
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (I.cs _ _) (sq_nonneg _)

theorem IsPositiveInvolution.monoElt (I : IsPositiveInvolution st b) (a x : Matrix n n ℝ) :
    ((a * x - x * a) * st (a * x - x * a)).trace ≤ 4 * (a * st a).trace * (x * st x).trace := by
  have h1 := I.sub a x
  have h2 := I.sub x a
  have h3 := I.nn (a * x + x * a)
  generalize a * x = u at *
  generalize x * a = w at *
  simp only [map_sub, map_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.trace_sub,
    Matrix.trace_add] at *
  linarith

theorem IsPositiveInvolution.trace_rotation_sum (a c : ℝ) (x y : Matrix n n ℝ) :
    ((a • x - c • y) * st (a • x - c • y)).trace + ((c • x + a • y) * st (c • x + a • y)).trace =
      (a ^ 2 + c ^ 2) * ((x * st x).trace + (y * st y).trace) := by
  simp only [map_sub, map_add, map_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
    Matrix.trace_sub, Matrix.trace_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

theorem IsPositiveInvolution.trace_ad_sq_le (I : IsPositiveInvolution st b) {M : Submodule ℝ (Matrix n n ℝ)} {p : Matrix (n × n) (n × n) ℝ}
    (hp : IsScaledProjection M 1 p) (hst : ∀ x ∈ M, st x ∈ M) (x y : Matrix n n ℝ) :
    (ad x * ad y * p).trace ^ 2 ≤
      (4 * Fintype.card (n × n)) ^ 2 * ((x * st x).trace * (y * st y).trace) := by
  rw [I.tr]
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  have h : ∀ q : n × n, (tensorMatrixAction (ad x * ad y * p) (b q) * st (b q)).trace ^ 2 ≤
      16 * ((x * st x).trace * (y * st y).trace) := by
    intro q
    refine (I.cs _ _).trans ?_
    rw [I.one, mul_one, tensorMatrixAction_mul, tensorMatrixAction_mul, weighted_copies_ad, weighted_copies_ad]
    have h1 := I.proj hp hst (b q)
    rw [I.one] at h1
    have h2 := I.monoElt y (tensorMatrixAction p (b q))
    have h3 := I.nn x
    have h4 := I.nn y
    refine (I.monoElt _ _).trans ?_
    have h5 : ((y * tensorMatrixAction p (b q) - tensorMatrixAction p (b q) * y) * st (y * tensorMatrixAction p (b q) - tensorMatrixAction p (b q) * y)).trace ≤
      4 * (y * st y).trace := h2.trans (by nlinarith)
    nlinarith
  have h' := Finset.sum_le_card_nsmul Finset.univ _ _ fun q _ => h q
  rw [nsmul_eq_mul, Finset.card_univ] at h'
  rw [Finset.card_univ]
  refine (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _)).trans (le_of_eq ?_)
  ring

theorem IsPositiveInvolution.eq_zero_of_killing_trace_zero (I : IsPositiveInvolution st b) {M : Submodule ℝ (Matrix n n ℝ)} {p : Matrix (n × n) (n × n) ℝ}
    (hp : IsScaledProjection M 1 p) (hst : ∀ x ∈ M, st x ∈ M) (hBracketMem : ∀ a ∈ M, ∀ z ∈ M, a * z - z * a ∈ M)
    (hTraceOrth : ∀ y : Matrix n n ℝ, (∀ z ∈ M, ∀ z' ∈ M, (y * (z * z' - z' * z)).trace = 0) →
      ∀ w ∈ M, (y * w).trace = 0)
    (x : Matrix n n ℝ) (hx : x ∈ M) (h : (ad x * ad (st x) * p).trace = 0) : x = 0 := by
  have h1 : ∀ y, (tensorMatrixAction (ad x * ad (st x) * p) y * st y).trace =
      (tensorMatrixAction (ad (st x) * p) y * st (tensorMatrixAction (ad (st x) * p) y)).trace := by
    intro y
    rw [tensorMatrixAction_mul, tensorMatrixAction_mul, tensorMatrixAction_mul, weighted_copies_ad, weighted_copies_ad]
    have hz := hp.mem y
    have hw := hBracketMem x hx _ (hBracketMem _ (hst x hx) _ hz)
    have e1 : ∀ w ∈ M, (w * st y).trace = (w * st (tensorMatrixAction p y)).trace := by
      intro w hw
      rw [I.sym w y, I.sym w (tensorMatrixAction p y), hp.sym, hp.id _ (hst w hw), one_smul]
    rw [e1 _ hw]
    generalize tensorMatrixAction p y = z
    rw [map_sub, I.mul, I.mul, I.inv]
    generalize st x * z - z * st x = u
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm x (u * st z), Matrix.mul_assoc]
  rw [I.tr] at h
  simp only [h1] at h
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => I.nn _] at h
  have h2 : ad (st x) * p = 0 := I.span _ fun q => I.eq_zero_of_trace2 _ (h q (Finset.mem_univ _))
  refine I.eq_zero_of_trace2 x ?_
  rw [Matrix.trace_mul_comm]
  refine hTraceOrth _ (fun z hz z' _ => ?_) x hx
  have h3 : st x * z - z * st x = 0 := by
    have := tensorMatrixAction_zero z
    rwa [← h2, tensorMatrixAction_mul, hp.id z hz, one_smul, weighted_copies_ad] at this
  rw [← trace_commutator_mul3, h3, Matrix.zero_mul, Matrix.trace_zero]

theorem IsPositiveInvolution.killing_operator_range_inj_bound (I : IsPositiveInvolution st b) {H M : Submodule ℝ (Matrix n n ℝ)} {N : ℝ} (hN : N ≠ 0)
    {e p T : Matrix (n × n) (n × n) ℝ} (he : IsScaledProjection H N e) (hp : IsScaledProjection M 1 p)
    (hH : ∀ x ∈ H, st x ∈ H) (hM : ∀ x ∈ M, st x ∈ M) (hle : M ≤ H)
    (hBracketMem : ∀ a ∈ H, ∀ z ∈ M, a * z - z * a ∈ M)
    (hTraceOrth : ∀ y : Matrix n n ℝ, (∀ z ∈ M, ∀ z' ∈ M, (y * (z * z' - z' * z)).trace = 0) →
      ∀ w ∈ M, (y * w).trace = 0)
    (hT : ∀ r q, T r q = (ad (tensorMatrixAction e (single q.1 q.2 1)) * ad (tensorMatrixAction e (single r.2 r.1 1)) * p).trace) :
    (∀ x, tensorMatrixAction T x ∈ M) ∧ (∀ x, tensorMatrixAction T (x - tensorMatrixAction p x) = 0) ∧ (∀ x ∈ M, tensorMatrixAction T x = 0 → x = 0) ∧
      ∀ x, (tensorMatrixAction T x * st (tensorMatrixAction T x)).trace ≤ (4 * Fintype.card (n × n) * N ^ 2) ^ 2 * (x * st x).trace := by
  have hK : ∀ x y, (tensorMatrixAction T x * y).trace = (ad (tensorMatrixAction e x) * ad (tensorMatrixAction e y) * p).trace :=
    trace_weighted_copies_eq_bilinear (LinearMap.mk₂ ℝ (fun x y => (ad (tensorMatrixAction e x) * ad (tensorMatrixAction e y) * p).trace)
      (fun _ _ _ => by simp only [map_add, ad_add, Matrix.add_mul, Matrix.trace_add])
      (fun _ _ _ => by simp only [map_smul, ad_smul, Matrix.smul_mul, Matrix.trace_smul])
      (fun _ _ _ => by simp only [map_add, ad_add, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add])
      (fun _ _ _ => by simp only [map_smul, ad_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul]))
      T hT
  have hc : ∀ x, ∀ z ∈ M, tensorMatrixAction e (x - tensorMatrixAction p x) * z - z * tensorMatrixAction e (x - tensorMatrixAction p x) = 0 := by
    intro x z hz
    refine I.eq_zero_of_trace2 _ ?_
    have h1 := hBracketMem _ (hle hz) _ (hM _ (hBracketMem _ (he.mem (x - tensorMatrixAction p x)) z hz))
    rw [trace_commutator_mul3, he.sym, he.id _ (hle h1), Matrix.mul_smul, Matrix.trace_smul, Matrix.sub_mul x,
      Matrix.trace_sub, hp.sym, hp.id _ h1, one_smul, sub_self, smul_zero]
  have h1 : ∀ x, tensorMatrixAction T x ∈ M := by
    intro x
    have h2 : tensorMatrixAction T x - tensorMatrixAction p (tensorMatrixAction T x) = 0 := by
      refine I.eq_zero_of_trace2 _ ?_
      generalize st (tensorMatrixAction T x - tensorMatrixAction p (tensorMatrixAction T x)) = y
      have h3 : ad (tensorMatrixAction e (y - tensorMatrixAction p y)) * p = 0 := ext_of_weighted_copies fun Y => by
        rw [tensorMatrixAction_mul, weighted_copies_ad, tensorMatrixAction_zero, hc _ _ (hp.mem Y)]
      rw [Matrix.sub_mul, Matrix.trace_sub, hp.sym, ← Matrix.trace_sub, ← Matrix.mul_sub, hK, Matrix.mul_assoc,
        h3, Matrix.mul_zero, Matrix.trace_zero]
    rw [sub_eq_zero.1 h2]
    exact hp.mem _
  refine ⟨h1, fun x => ?_, fun x hx h => ?_, fun x => ?_⟩
  · refine I.eq_zero_of_trace2 _ ?_
    generalize st (tensorMatrixAction T (x - tensorMatrixAction p x)) = y
    have h3 : ad (tensorMatrixAction e (x - tensorMatrixAction p x)) * ad (tensorMatrixAction e y) * p = 0 := ext_of_weighted_copies fun Y => by
      rw [tensorMatrixAction_mul, tensorMatrixAction_mul, weighted_copies_ad, weighted_copies_ad, tensorMatrixAction_zero, hc _ _ (hBracketMem _ (he.mem y) _ (hp.mem Y))]
    rw [hK, h3, Matrix.trace_zero]
  · refine I.eq_zero_of_killing_trace_zero hp hM (fun a ha => hBracketMem a (hle ha)) hTraceOrth x hx ?_
    have h2 := hK x (st x)
    rw [h, Matrix.zero_mul, Matrix.trace_zero, he.id x (hle hx), he.id _ (hle (hM x hx)), ad_smul, ad_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul] at h2
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h2.symm).resolve_left hN)).resolve_left hN
  · refine le_of_sq_le_mul2 (I.nn _) (mul_nonneg (sq_nonneg _) (I.nn _)) ?_
    conv_lhs => rw [hK]
    refine (I.trace_ad_sq_le hp hM _ _).trans ?_
    have h2 := I.proj he hH x
    have h3 := I.proj he hH (st (tensorMatrixAction T x))
    rw [I.inv, Matrix.trace_mul_comm (st (tensorMatrixAction T x))] at h3
    have h4 := mul_le_mul h2 h3 (I.nn _) (mul_nonneg (sq_nonneg _) (I.nn _))
    refine (mul_le_mul_of_nonneg_left h4 (sq_nonneg _)).trans (le_of_eq ?_)
    ring

theorem IsPositiveInvolution.den (I : IsPositiveInvolution st b) {H M : Submodule ℝ (Matrix n n ℝ)} {N N₀ : ℕ} (hN : 0 < N)
    {v v₀ : Matrix (n × n) (n × n) ℤ} (he : IsScaledProjection H N (v.map (Int.castRingHom ℝ)))
    (hp : IsScaledProjection M 1 ((N₀ : ℝ)⁻¹ • v₀.map (Int.castRingHom ℝ)))
    (hH : ∀ x ∈ H, st x ∈ H) (hM : ∀ x ∈ M, st x ∈ M) (hle : M ≤ H)
    (hBracketMem : ∀ a ∈ H, ∀ z ∈ M, a * z - z * a ∈ M)
    (hTraceOrth : ∀ y : Matrix n n ℝ, (∀ z ∈ M, ∀ z' ∈ M, (y * (z * z' - z' * z)).trace = 0) →
      ∀ w ∈ M, (y * w).trace = 0) :
    ∃ D : ℕ, 0 < D ∧ D ≤ (2 * ((4 * Fintype.card (n × n) + 1) * N ^ 2)) ^ Fintype.card (n × n) ∧
      ∀ A : Matrix n n ℤ, ∃ B : Matrix n n ℤ, B.map (Int.castRingHom ℝ) ∈ M ∧ ∀ z ∈ M,
        (((D : ℝ) • A.map (Int.castRingHom ℝ) - B.map (Int.castRingHom ℝ)) * z).trace = 0 := by
  set f := Int.castRingHom ℝ with hf
  set p := (N₀ : ℝ)⁻¹ • v₀.map f with hpd
  set e := v.map f with hed
  have hs : ∀ i j : n, (single i j (1 : ℤ)).map f = single i j (1 : ℝ) := fun i j => by
    rw [Matrix.map_single, map_one]
  have hint : ∀ r q : n × n, ∃ y : ℤ,
      (y : ℝ) = (ad (tensorMatrixAction e (single q.1 q.2 1)) * ad (tensorMatrixAction e (single r.2 r.1 1)) * p).trace := by
    intro r q
    have hS : (ad (tensorMatrixAction v (single q.1 q.2 1)) * ad (tensorMatrixAction v (single r.2 r.1 1))).map f =
        ad (tensorMatrixAction e (single q.1 q.2 1)) * ad (tensorMatrixAction e (single r.2 r.1 1)) := by
      rw [Matrix.map_mul, ad_map5, ad_map5, tensorMatrixAction_map, tensorMatrixAction_map, hs, hs]
    rw [← hS]
    refine trace_isInteger_of_idempotent _ p (((ad (tensorMatrixAction v (single q.1 q.2 1)) * ad (tensorMatrixAction v (single r.2 r.1 1)) * v₀).trace : ℤ) / N₀)
      ?_ ?_
    · change p * (Matrix.map _ f * p) = Matrix.map _ f * p
      rw [hS]
      refine ext_of_weighted_copies fun Y => ?_
      rw [tensorMatrixAction_mul, hp.id, one_smul]
      rw [tensorMatrixAction_mul, tensorMatrixAction_mul, weighted_copies_ad, weighted_copies_ad]
      exact hBracketMem _ (he.mem _) _ (hBracketMem _ (he.mem _) _ (hp.mem Y))
    · change (Matrix.map _ f * p).trace = _
      rw [hpd, Matrix.mul_smul, ← Matrix.map_mul, Matrix.trace_smul, ← AddMonoidHom.map_trace f]
      simp [hf, div_eq_inv_mul]
  choose T hT using hint
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨t1, t2, hTermsDistinct, hThreeTermBound⟩ := I.killing_operator_range_inj_bound (T := (Matrix.of T).map f) (by linarith) he hp hH hM hle hBracketMem hTraceOrth hT
  set T' := (Matrix.of T).map f with hT'
  have hm : (0 : ℝ) ≤ Fintype.card (n × n) := Nat.cast_nonneg _
  have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN'
  obtain ⟨D, k, U, hD, hUSpec, hc, hk⟩ := exists_quasi_inverse_of_bounded_eigenvalues (Matrix.of T) ((4 * Fintype.card (n × n) + 1) * (N : ℝ) ^ 2)
    (by nlinarith) fun z hz => by
      refine le_trans (eigenvalue_norm_le_of_quadratic_bound T' (fun x => (modular_uniform_below_budget x * st (modular_uniform_below_budget x)).trace) (4 * Fintype.card (n × n) * (N : ℝ) ^ 2)
        (by positivity) (fun x => I.nn _) (fun x hx => ?_) (fun a c x y => IsPositiveInvolution.trace_rotation_sum a c (modular_uniform_below_budget x) (modular_uniform_below_budget y))
        (fun x => hThreeTermBound (modular_uniform_below_budget x)) z hz) (by nlinarith)
      ext q
      exact congrFun (congrFun (I.eq_zero_of_trace2 _ hx) q.1) q.2
  refine ⟨D, hD, by exact_mod_cast hUSpec, fun A => ⟨tensorMatrixAction (Matrix.of T * U) A, ?_, fun z hz => ?_⟩⟩
  · rw [tensorMatrixAction_map, Matrix.map_mul, tensorMatrixAction_mul]
    exact t1 _
  · have hinj : ∀ j : ℕ, ∀ x ∈ M, tensorMatrixAction (T' ^ j) x = 0 → x = 0 := by
      intro j
      induction j with
      | zero => intro x _ h; rwa [pow_zero, tensorMatrixAction_one] at h
      | succ j ih => intro x hx h; rw [pow_succ, tensorMatrixAction_mul] at h; exact hTermsDistinct x hx (ih _ (t1 x) h)
    have hc' : T' * U.map f = U.map f * T' := by rw [hT', ← Matrix.map_mul, hc, Matrix.map_mul]
    have hk' : T' ^ k * ((D : ℝ) • (1 : Matrix (n × n) (n × n) ℝ) - T' * U.map f) = 0 := by
      have := congrArg f.mapMatrix hk
      rw [map_mul, map_pow, map_sub, map_mul, map_zsmul, map_one, map_zero, natCast_zsmul,
        ← Nat.cast_smul_eq_nsmul ℝ] at this
      exact this
    rw [tensorMatrixAction_map, Matrix.map_mul]
    generalize A.map f = x
    have h1 : tensorMatrixAction ((D : ℝ) • (1 : Matrix (n × n) (n × n) ℝ) - T' * U.map f) (tensorMatrixAction p x) = 0 := by
      refine hinj k _ ?_ (by rw [← tensorMatrixAction_mul, hk', tensorMatrixAction_zero])
      rw [weighted_copies_sub, tensorMatrixAction_smul, tensorMatrixAction_one, tensorMatrixAction_mul]
      exact M.sub_mem (M.smul_mem _ (hp.mem x)) (t1 _)
    rw [weighted_copies_sub, tensorMatrixAction_smul, tensorMatrixAction_one, sub_eq_zero] at h1
    have h2 : tensorMatrixAction (T' * U.map f) (x - tensorMatrixAction p x) = 0 := by rw [hc', tensorMatrixAction_mul, t2, map_zero]
    rw [map_sub, sub_eq_zero, ← h1] at h2
    rw [h2, ← smul_sub, Matrix.smul_mul, Matrix.trace_smul, Matrix.sub_mul, Matrix.trace_sub, hp.sym,
      hp.id z hz, one_smul, sub_self, smul_zero]

end Siegel2.LatticeIndexProof
