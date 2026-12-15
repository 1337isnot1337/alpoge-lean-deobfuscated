/- Reading edition
Uses polynomial differentiation to find a small evaluated polynomial with a unit partial
derivative, then replaces one frame coordinate to improve the local volume bound.
-/

import P.GeometricBounds.C.ConeHeightDescentRequirements
import P.GeometricBounds.S.SpecializedFrameHeightsAndDiscriminants
import P.Vojta.B.BoundedIntegerPolynomialClosure

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone
open MvPolynomial NumberField Module ArithmeticCore.V.Vojta CombinedExplicitBoundsForm

section Algebra
variable {K : Type} [Field K] [CharZero K] {n : ℕ}

private theorem volume_eq_det_mul_prod_inv (D : Fin n → Derivation ℚ K K) (u : Fin n → K) :
    placeVolumeSum D u = base_scale_input D u * ∏ l, (u l)⁻¹ := by
  have h : (Matrix.of fun a i => D a (u i) / u i) =
      Matrix.transpose (Matrix.of fun i j => D j (u i)) * Matrix.diagonal fun i => (u i)⁻¹ := by
    ext a i
    simp [Matrix.mul_diagonal, div_eq_mul_inv]
  rw [placeVolumeSum, base_scale_input, h, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]

private theorem derivation_aeval_eq_sum_pderiv36 (D : Derivation ℚ K K) (u : Fin n → K) (p : MvPolynomial (Fin n) ℤ) :
    D (aeval u p) = ∑ j, aeval u (pderiv j p) * D (u j) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, pderiv_X, Finset.mul_sum, Pi.single_apply,
      mul_ite, mul_one, mul_zero, map_add, apply_ite (aeval u), map_zero, add_mul, ite_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [mul_assoc]

private theorem aeval_mem_gen3 (u : Fin n → K) (p : MvPolynomial (Fin n) ℤ) : aeval u p ∈ gen u := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [intCast_mem]
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp =>
    rw [map_mul, aeval_X]
    exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)

private theorem volume_update_aeval (hF : DerivationDetCriterion) (D : Fin n → Derivation ℚ K K) (u : Fin n → K) (i : Fin n)
    (r : MvPolynomial (Fin n) ℤ) (hu : placeVolumeSum D u ≠ 0) (hq : aeval u (pderiv i r) ≠ 0) :
    u i ≠ 0 ∧ aeval u r ≠ 0 ∧
      placeVolumeSum D u = aeval u r / (u i * aeval u (pderiv i r)) * placeVolumeSum D (Function.update u i (aeval u r)) ∧
      placeVolumeSum D (Function.update u i (aeval u r)) ≠ 0 := by
  classical
  set y := aeval u r with hy
  set q := aeval u (pderiv i r) with hqDef2
  have hIndexJ := volume_eq_det_mul_prod_inv D u
  have hProductSqBound : ∏ l, (u l)⁻¹ ≠ 0 := by rw [hIndexJ] at hu; exact right_ne_zero_of_mul hu
  have hJac : base_scale_input D u ≠ 0 := by rw [hIndexJ] at hu; exact left_ne_zero_of_mul hu
  have hui : u i ≠ 0 := fun h => hProductSqBound (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h]))
  obtain ⟨-, D', hD', hmul⟩ := (hF K n D u).2 hJac
  have hD2 : D' i y = q := by
    rw [hy, derivation_aeval_eq_sum_pderiv36, Finset.sum_eq_single i]
    · rw [hD' i i]
      simp [hqDef2]
    · intro j _ hj
      rw [hD' i j]
      simp [Ne.symm hj]
    · simp
  have hy0 : y ≠ 0 := by
    intro h
    apply hq
    rw [← hD2, h, map_zero]
  have hUpdate : base_scale_input D (Function.update u i y) = q * base_scale_input D u := by
    rw [hmul, (hF K n D' u).1 hD' i y, hD2]
  have hProdAux10 : ∏ l, (Function.update u i y l)⁻¹ = (∏ l, (u l)⁻¹) * u i * y⁻¹ := by
    have h1 : (fun l => (Function.update u i y l)⁻¹) = Function.update (fun l => (u l)⁻¹) i y⁻¹ := by
      funext l
      rcases eq_or_ne l i with rfl | h
      · simp
      · simp [Function.update_of_ne h]
    rw [h1, Finset.prod_update_of_mem (Finset.mem_univ i),
      Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i) (fun l => (u l)⁻¹)]
    field_simp
  have hV : placeVolumeSum D (Function.update u i y) = q * base_scale_input D u * ((∏ l, (u l)⁻¹) * u i * y⁻¹) := by
    rw [volume_eq_det_mul_prod_inv, hUpdate, hProdAux10]
  refine ⟨hui, hy0, ?_, ?_⟩
  · rw [hV, hIndexJ]
    field_simp
  · rw [hV]
    exact mul_ne_zero (mul_ne_zero hq hJac) (mul_ne_zero (mul_ne_zero hProductSqBound hui) (inv_ne_zero hy0))

end Algebra

section IndexSet
variable {E : Type} [Field E] [NumberField E] (v : FinitePlace E)

private theorem intCast_le_one3 (m : ℤ) : v (m : E) ≤ 1 := by
  have hEstimate20 : ∀ k : ℕ, v (k : E) ≤ 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      exact (FinitePlace.add_le v _ _).trans (max_le ih (by simp))
  rcases Int.natAbs_eq m with h | h
  · rw [h, Int.cast_natCast]; exact hEstimate20 _
  · rw [h, Int.cast_neg, Int.cast_natCast, map_neg_eq_map]; exact hEstimate20 _

private theorem valuation_aeval_le_one15 {ι : Type} (w : ι → E) (hw : ∀ j, v (w j) ≤ 1) (p : MvPolynomial ι ℤ) :
    v (aeval w p) ≤ 1 := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa [aeval_C] using intCast_le_one3 v a
  | add p q hp hq => rw [map_add]; exact (FinitePlace.add_le v _ _).trans (max_le hp hq)
  | mul_X p j hp => rw [map_mul, aeval_X, map_mul]; exact (mul_le_mul hp (hw j) (apply_nonneg v _) zero_le_one).trans (le_of_eq (one_mul 1))

private theorem int_val_one_of_factorial_unit {N : ℕ} (hN : v (N.factorial : E) = 1) (m : ℤ) (hm : m ≠ 0) (hle : m.natAbs ≤ N) :
    v (m : E) = 1 := by
  have hEstimate20 : ∀ k : ℕ, v (k : E) ≤ 1 := fun k => by exact_mod_cast intCast_le_one3 v k
  obtain ⟨t, ht⟩ := Nat.dvd_factorial (Int.natAbs_pos.mpr hm) hle
  have hProductSqBound : v (m.natAbs : E) * v (t : E) = 1 := by
    rw [← map_mul, ← Nat.cast_mul, ← ht]; exact hN
  have h1 : v (m.natAbs : E) = 1 := by
    have ha := hEstimate20 m.natAbs
    have hb := hEstimate20 t
    have ha0 := apply_nonneg v (m.natAbs : E)
    by_contra hNonzero
    have : v (m.natAbs : E) < 1 := lt_of_le_of_ne ha hNonzero
    nlinarith [mul_le_mul_of_nonneg_left hb ha0]
  rcases Int.natAbs_eq m with h | h
  · rw [h, Int.cast_natCast]; exact h1
  · rw [h, Int.cast_neg, Int.cast_natCast, map_neg_eq_map]; exact h1

private theorem leading_coeff_small_of_large_root {n : ℕ} (W : Polynomial (MvPolynomial (Fin n) ℤ)) (w : Fin n → E)
    (hw : ∀ j, v (w j) ≤ 1) (x : E) (hx : 1 < v x) (h0 : W.eval₂ (aeval w).toRingHom x = 0) :
    v (aeval w W.leadingCoeff) < 1 := by
  have hx0 : 0 < v x := by linarith
  have key : ∀ m, v (∑ k ∈ Finset.range m, aeval w (W.coeff k) * x ^ k) * v x ≤ v x ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hm : v (aeval w (W.coeff m) * x ^ m) ≤ v x ^ m := by
        rw [map_mul, map_pow]
        calc v (aeval w (W.coeff m)) * v x ^ m ≤ 1 * v x ^ m :=
              mul_le_mul_of_nonneg_right (valuation_aeval_le_one15 v w hw _) (pow_nonneg hx0.le _)
          _ = v x ^ m := one_mul _
      have hxm : v x ^ m ≤ v x ^ (m + 1) := pow_le_pow_right₀ hx.le (Nat.le_succ m)
      calc v (∑ k ∈ Finset.range m, aeval w (W.coeff k) * x ^ k + aeval w (W.coeff m) * x ^ m) * v x
          ≤ max (v (∑ k ∈ Finset.range m, aeval w (W.coeff k) * x ^ k)) (v (aeval w (W.coeff m) * x ^ m)) * v x :=
            mul_le_mul_of_nonneg_right (FinitePlace.add_le v _ _) hx0.le
        _ ≤ v x ^ (m + 1) := by
            rcases le_total (v (∑ k ∈ Finset.range m, aeval w (W.coeff k) * x ^ k))
              (v (aeval w (W.coeff m) * x ^ m)) with hle | hle
            · rw [max_eq_right hle, pow_succ]
              exact mul_le_mul_of_nonneg_right hm hx0.le
            · rw [max_eq_left hle]; exact ih.trans hxm
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at h0
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h0
  have hd : aeval w W.leadingCoeff * x ^ W.natDegree =
      -∑ k ∈ Finset.range W.natDegree, aeval w (W.coeff k) * x ^ k := eq_neg_of_add_eq_zero_right h0
  have hWitness : v (aeval w W.leadingCoeff) * v x ^ W.natDegree * v x ≤ v x ^ W.natDegree := by
    have h := key W.natDegree
    have hd' : ∑ k ∈ Finset.range W.natDegree, aeval w (W.coeff k) * x ^ k =
        -(aeval w W.leadingCoeff * x ^ W.natDegree) := by rw [hd, neg_neg]
    rwa [hd', map_neg_eq_map, map_mul, map_pow] at h
  have hpos : 0 < v x ^ W.natDegree := pow_pos hx0 _
  have hc0 := apply_nonneg v (aeval w W.leadingCoeff)
  have h2 : v (aeval w W.leadingCoeff) * v x ≤ 1 := by
    by_contra hc
    have hc' := lt_of_not_ge hc
    have : v x ^ W.natDegree < v (aeval w W.leadingCoeff) * v x ^ W.natDegree * v x := by nlinarith
    linarith
  nlinarith

private theorem exists_pderiv_ne_zero {n : ℕ} {r : MvPolynomial (Fin n) ℤ} (hd : r.totalDegree ≠ 0) :
    ∃ i, pderiv i r ≠ 0 := by
  obtain ⟨m, hm, j, hj⟩ : ∃ m ∈ r.support, ∃ j, m j ≠ 0 := by
    by_contra hc
    exact hd ((totalDegree_eq_zero_iff (p := r)).mpr fun m hm j => by_contra fun hj => hc ⟨m, hm, j, hj⟩)
  refine ⟨j, fun h => ?_⟩
  have hle : Finsupp.single j 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hj)
  have h1 := congrArg (fun p : MvPolynomial (Fin n) ℤ => p.coeff (m - Finsupp.single j 1)) h
  rw [coeff_pderiv, tsub_add_cancel_of_le hle] at h1
  have h0 : (0 : MvPolynomial (Fin n) ℤ).coeff (m - Finsupp.single j 1) = 0 := by simp
  rw [h0] at h1
  have h2 : (((m - Finsupp.single j 1 : Fin n →₀ ℕ) j : ℤ) + 1) ≠ 0 := by positivity
  exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) h2 h1

private theorem totalDegree_pderiv_lt_or_eq_zero {n : ℕ} (r : MvPolynomial (Fin n) ℤ) (i : Fin n) :
    (pderiv i r).totalDegree + 1 ≤ r.totalDegree ∨ pderiv i r = 0 := by
  by_cases h : pderiv i r = 0
  · exact Or.inr h
  left
  have key : ∀ m ∈ (pderiv i r).support, (m.sum fun _ e => e) + 1 ≤ r.totalDegree := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, coeff_pderiv] at hm
    have hm' : m + Finsupp.single i 1 ∈ r.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm)
    have h1 := le_totalDegree hm'
    rwa [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h1
  obtain ⟨m, hm⟩ : (pderiv i r).support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, MvPolynomial.support_eq_empty])
  have h1 := key m hm
  have h2 : (pderiv i r).totalDegree ≤ r.totalDegree - 1 := Finset.sup_le fun m hm => by
    have := key m hm
    omega
  omega

private theorem val_one_of_bounded_degree_zero {n : ℕ} (w : Fin n → E) (M : ℕ)
    (hM : ∀ m : ℤ, m ≠ 0 → m.natAbs ≤ 2 ^ M → v (m : E) = 1) {b : ℕ} {r : MvPolynomial (Fin n) ℤ}
    (hb : Bounded2 b r) (hb3 : b ≤ M) (hr : r ≠ 0) (hd : r.totalDegree = 0) : v (aeval w r) = 1 := by
  rw [totalDegree_eq_zero_iff_eq_C] at hd
  have h0 : r.coeff 0 ≠ 0 := by
    intro h
    apply hr
    rw [hd, h, C_0]
  rw [hd, aeval_C, algebraMap_int_eq, eq_intCast]
  apply hM _ h0
  have h1 : (r.coeff 0).natAbs ≤ 2 ^ b :=
    le_trans (Finset.single_le_sum (f := fun a => (r.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
      (MvPolynomial.mem_support_iff.mpr h0)) hb.2
  exact h1.trans (Nat.pow_le_pow_right (by norm_num) hb3)

private theorem exists_small_aeval_with_unit_pderiv2 {n : ℕ} (w : Fin n → E) (hw : ∀ j, v (w j) ≤ 1) (M : ℕ)
    (hM : ∀ m : ℤ, m ≠ 0 → m.natAbs ≤ 2 ^ M → v (m : E) = 1) :
    ∀ (k b : ℕ) (r : MvPolynomial (Fin n) ℤ), r.totalDegree ≤ k → 2 ^ k * b ≤ M → Bounded2 b r → r ≠ 0 →
      v (aeval w r) < 1 → ∃ (r' : MvPolynomial (Fin n) ℤ) (i : Fin n), Bounded2 (2 ^ k * b) r' ∧
        v (aeval w r') < 1 ∧ v (aeval w (pderiv i r')) = 1 := by
  intro k
  induction k with
  | zero =>
    intro b r hd hKindsBound hb hr0 hlt
    have := val_one_of_bounded_degree_zero v w M hM hb (by simpa using hKindsBound) hr0 (by omega)
    linarith
  | succ k ih =>
    intro b r hd hKindsBound hb hr0 hlt
    have hbAux3 : b ≤ 2 ^ (k + 1) * b := Nat.le_mul_of_pos_left b (by positivity)
    by_cases hdNonneg : r.totalDegree = 0
    · have := val_one_of_bounded_degree_zero v w M hM hb (hbAux3.trans hKindsBound) hr0 hdNonneg
      linarith
    obtain ⟨i, hi⟩ := exists_pderiv_ne_zero hdNonneg
    by_cases h1 : v (aeval w (pderiv i r)) = 1
    · exact ⟨r, i, (polynomial_bound_properties2 (Fin n) (Fin n) b _ r r).1 hbAux3 hb, hlt, h1⟩
    · have hlt' : v (aeval w (pderiv i r)) < 1 := lt_of_le_of_ne (valuation_aeval_le_one15 v w hw _) h1
      have hdeg : (pderiv i r).totalDegree ≤ k := by
        rcases totalDegree_pderiv_lt_or_eq_zero r i with h | h
        · omega
        · exact absurd h hi
      have hKModB : 2 ^ k * (2 * b) ≤ M := by rw [← mul_assoc, ← pow_succ]; exact hKindsBound
      obtain ⟨r', i', hFirst, h2', hTLe⟩ :=
        ih (2 * b) (pderiv i r) hdeg hKModB ((polynomial_bound_properties2 (Fin n) (Fin n) b b r r).2.2.2.2.2.2.2.2.1 hb i) hi hlt'
      exact ⟨r', i', by rwa [pow_succ, mul_assoc], h2', hTLe⟩

end IndexSet

section SelectionBounds

private theorem bounded_mono207 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  (polynomial_bound_properties2 σ σ g g' P P).1 h hP

private theorem bounded_one {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  have h := (polynomial_bound_properties2 σ σ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using h

private theorem bounded_pderiv {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (i : σ) :
    Bounded2 (2 * g) (pderiv i P) :=
  (polynomial_bound_properties2 σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

private theorem bounded_X_mul {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (i : σ) :
    Bounded2 (1 + g) (X i * P) :=
  (polynomial_bound_properties2 σ σ 1 g (X i) P).2.2.2.2.2.2.1 ((polynomial_bound_properties2 σ σ 1 g (X i) P).2.2.1 i) hP

private theorem univariateCoefficientBound_optionEquivLeft3 {σ : Type} {g : ℕ} {P : MvPolynomial (Option σ) ℤ} (hP : Bounded2 g P) :
    UnivariateCoefficientBound g (optionEquivLeft ℤ σ P) :=
  (polynomial_bound_properties2 σ σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 P hP

private theorem algOfSize_mono49 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, bounded_mono207 h hb, he⟩

private theorem generic_sequence_antitone {n : ℕ} {X : DifferentialField n} {E : Type} [Field E] {z : ScaledPoint X.K E} {e e' : ℕ} (h : e' ≤ e)
    (hz : X.ContainsElementsOfSize z e) : X.ContainsElementsOfSize z e' :=
  fun f hf => hz f (algOfSize_mono49 h hf)

private theorem val_zero9 {K E : Type} [Field K] [Field E] (z : ScaledPoint K E) : z.val 0 = 0 := by
  unfold ScaledPoint.val
  split_ifs
  · exact map_zero z.φ
  · rfl

private theorem aeval_optionElim_eq_eval2 {σ R : Type} [CommRing R] (P : MvPolynomial (Option σ) ℤ) (y : R) (w : σ → R) :
    aeval (fun o : Option σ => o.elim y w) P = (optionEquivLeft ℤ σ P).eval₂ (aeval w).toRingHom y := by
  have h : ((Polynomial.eval₂RingHom (aeval w).toRingHom y).comp (optionEquivLeft ℤ σ).toRingEquiv.toRingHom) =
      (aeval (fun o : Option σ => o.elim y w)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro o
      cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact (RingHom.congr_fun h P).symm

end SelectionBounds

theorem frame_improvement_of_cut_estimates : DerivationDetReduction := by
  intro hF G G' hL hS hV s n X E _ _ z v u x homogeneous_eq_span_variable_pow hgen hfac hframe hunit hx hxv
  obtain ⟨-, hResult2, hSize5, -⟩ := hS
  have hG := hL.1
  have hns : n ≤ s := homogeneous_eq_span_variable_pow.2.1
  let B : IndependentParameterField := { K := X.K, τ := Fin n, y := X.τ, indep := X.basis.1 }
  have hind : ¬ AlgebraicIndependent ℚ (fun o : Option (Fin n) => o.elim x u) := by
    intro h
    have h1 := h.cardinalMk_le_trdeg
    rw [← X.basis.cardinalMk_eq_trdeg, Cardinal.mk_option, Cardinal.mk_fin] at h1
    have h2 : n + 1 ≤ n := by exact_mod_cast h1
    omega
  obtain ⟨H, hHNonneg, hErrorBound, hHx⟩ := hSize5 B (s + 1) (Option (Fin n)) (fun o => o.elim x u)
    ⟨by simp [B]; omega, by simp; omega, fun o => by
      cases o with
      | none => exact algOfSize_mono49 (by omega) hx
      | some l => exact algOfSize_mono49 (by omega) (hframe.1 l)⟩ hind
  set W := optionEquivLeft ℤ (Fin n) H with hW
  have hFrame : UnivariateCoefficientBound (G (s + 1)) W := univariateCoefficientBound_optionEquivLeft3 hErrorBound
  have hWNeZero : W ≠ 0 := fun h => hHNonneg ((optionEquivLeft ℤ (Fin n)).injective (h.trans (map_zero _).symm))
  set importedConstantZero := G (s + 1) with hB0
  set hBOne := 2 ^ importedConstantZero * importedConstantZero * 2 with hB1
  set g := s + hBOne + 1 with hg
  have hp2 : ∀ b, 2 ^ (b + 2) ≤ G b := fun b => (Nat.pow_le_pow_left (by omega) _).trans (hG.2 b)
  have hlt : ∀ b, b < G b := fun b => by have := hp2 b; have := Nat.lt_two_pow_self (n := b + 2); omega
  have hPush : Monotone (fun k => G^[k] s) := monotone_nat_of_le_succ fun k => by
    rw [Function.iterate_succ_apply']; exact (hlt _).le
  have hL' : ∀ {x : ℕ}, x ≤ G (G (G (G (G (G s))))) → x ≤ G' s := fun hx =>
    (hx.trans (hPush (show 6 ≤ 99 by norm_num))).trans (hL.2 s)
  have e2 : importedConstantZero ≤ G (G s) := hG.1 (hlt s)
  have e3 : hBOne ≤ G (G (G s)) := by
    refine le_trans ?_ ((hG.2 importedConstantZero).trans (hG.1 e2))
    calc 2 ^ importedConstantZero * importedConstantZero * 2 ≤ (importedConstantZero + 2) ^ importedConstantZero * (importedConstantZero + 2) * (importedConstantZero + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) importedConstantZero) (by omega)) (by omega)
      _ = (importedConstantZero + 2) ^ (importedConstantZero + 2) := by ring
  have hEstimate12 : G hBOne ≤ G (G (G (G s))) := hG.1 e3
  have hsB : s ≤ hBOne := by
    have h1 := hlt (s + 1)
    have h2 : importedConstantZero ≤ hBOne := by rw [hB1]; have := Nat.one_le_two_pow (n := importedConstantZero); nlinarith
    omega
  have eg : g ≤ G hBOne := by
    have h1 := hp2 hBOne
    have h2 := Nat.lt_two_pow_self (n := hBOne)
    have h3 : 2 ^ (hBOne + 2) = 4 * 2 ^ hBOne := by ring
    omega
  have hb1 : 2 ^ hBOne ≤ G' s := hL' (((Nat.pow_le_pow_right (by norm_num) (by omega : hBOne ≤ hBOne + 2)).trans
    (hp2 hBOne)).trans (hEstimate12.trans ((hlt _).le.trans (hlt _).le)))
  have hb2 : G g ≤ G' s := hL' ((hG.1 (eg.trans hEstimate12)).trans (hlt _).le)
  have hBBound : G (G g) ≤ G' s := hL' (hG.1 (hG.1 (eg.trans hEstimate12)))
  have hsg : s ≤ g := by omega
  have hgLe : g ≤ G g := (hlt g).le
  obtain ⟨-, hinv, hVal2⟩ := hV (G g) n X E z (by omega) (generic_sequence_antitone hBBound hgen)
  have hu' : ∀ l, AlgOfSize2 (G g) X.τ (u l) := fun l => algOfSize_mono49 (by omega) (hframe.1 l)
  set w := z.val ∘ u with hw
  have hw1 : ∀ j, v (w j) ≤ 1 := fun j => (hunit j).le
  have hrel : W.eval₂ (aeval w).toRingHom (z.val x) = 0 := by
    have h := ((hVal2 (Option (Fin n)) (fun o => o.elim x u) (fun o => by
      cases o with
      | none => exact algOfSize_mono49 (by omega) hx
      | some l => exact hu' l)).1 H).1
    rw [hHx, val_zero9] at h
    have h' : (z.val ∘ fun o : Option (Fin n) => o.elim x u) = fun o => o.elim (z.val x) w := by
      funext o; cases o <;> rfl
    rw [h', aeval_optionElim_eq_eval2] at h
    exact h.symm
  have hlead := leading_coeff_small_of_large_root v W w hw1 (z.val x) hxv hrel
  have hM : ∀ m : ℤ, m ≠ 0 → m.natAbs ≤ 2 ^ hBOne → v (m : E) = 1 :=
    fun m hm hle => int_val_one_of_factorial_unit v hfac m hm (hle.trans hb1)
  obtain ⟨r, i, computable_bound_principle, hStrictBound6, hdr⟩ := exists_small_aeval_with_unit_pderiv2 v w hw1 hBOne hM importedConstantZero importedConstantZero W.leadingCoeff (hFrame.2 _).1
    (by rw [hB1]; omega) (hFrame.2 _) (Polynomial.leadingCoeff_ne_zero.mpr hWNeZero) hlead
  have hValEval3 : z.val (aeval u (pderiv i r)) = aeval w (pderiv i r) := ((hVal2 (Fin n) u hu').1 _).1
  have hqPos2 : aeval u (pderiv i r) ≠ 0 := by
    intro h
    rw [h, val_zero9] at hValEval3
    rw [← hValEval3, map_zero] at hdr
    exact zero_ne_one hdr
  obtain ⟨hui, hy0, heq, hNonzero⟩ := volume_update_aeval hF X.D u i r hframe.2 hqPos2
  have hLogEq : Bounded2 g r := bounded_mono207 (by omega) computable_bound_principle
  have hbg : Bounded2 g (MvPolynomial.X i * pderiv i r) := bounded_mono207 (by omega) (bounded_X_mul (bounded_pderiv computable_bound_principle i) i)
  have hQ : ∀ (a b : MvPolynomial (Fin n) ℤ) (y : X.K), Bounded2 g a → Bounded2 g b → aeval u b ≠ 0 →
      aeval u b * y = aeval u a → AlgOfSize2 (G g) X.τ y := fun a b y ha hb hNonneg6 hy =>
    (hResult2 B g (Fin n)).1 u y (fun l => algOfSize_mono49 hsg (hframe.1 l)) ⟨a, b, ha, hb, hNonneg6, hy⟩
  have hbu : aeval u (MvPolynomial.X i * pderiv i r) = u i * aeval u (pderiv i r) := by simp
  have hPos12 : u i * aeval u (pderiv i r) ≠ 0 := mul_ne_zero hui hqPos2
  have hy : AlgOfSize2 (G g) X.τ (aeval u r) := hQ r 1 _ hLogEq (bounded_one g) (by simp) (by simp)
  have ht : AlgOfSize2 (G g) X.τ (u i * aeval u (pderiv i r)) :=
    hQ (MvPolynomial.X i * pderiv i r) 1 _ hbg (bounded_one g) (by simp) (by rw [hbu]; simp)
  have hInvPow2 : AlgOfSize2 (G g) X.τ (u i * aeval u (pderiv i r))⁻¹ :=
    hQ 1 (MvPolynomial.X i * pderiv i r) _ (bounded_one g) hbg (by rwa [hbu]) (by rw [hbu, mul_inv_cancel₀ hPos12, map_one])
  have hc : AlgOfSize2 (G g) X.τ (aeval u r / (u i * aeval u (pderiv i r))) :=
    hQ r (MvPolynomial.X i * pderiv i r) _ hLogEq hbg (by rwa [hbu]) (by rw [hbu, mul_div_cancel₀ _ hPos12])
  refine ⟨Function.update u i (aeval u r), aeval u r / (u i * aeval u (pderiv i r)), ⟨fun l => ?_, hNonzero⟩, ?_,
    algOfSize_mono49 hb2 hc, heq, ?_⟩
  · rcases eq_or_ne l i with rfl | h
    · rw [Function.update_self]; exact algOfSize_mono49 hb2 hy
    · rw [Function.update_of_ne h]; exact algOfSize_mono49 (by omega) (hframe.1 l)
  · exact div_mem (aeval_mem_gen3 u r)
      (mul_mem (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩) (aeval_mem_gen3 u _))
  ·
    obtain ⟨-, htv⟩ := hinv _ hPos12 ht
    have scaling_eq_pow_mul_eval : aeval u r / (u i * aeval u (pderiv i r)) =
        aeval (fun o : Option (Fin n) => o.elim (u i * aeval u (pderiv i r))⁻¹ u) (MvPolynomial.X none * rename some r) := by
      rw [map_mul, aeval_X, aeval_rename]
      simp only [Option.elim, div_eq_mul_inv]
      rw [mul_comm]
      rfl
    have hcSpec := ((hVal2 (Option (Fin n)) (fun o => o.elim (u i * aeval u (pderiv i r))⁻¹ u) (fun o => by
      cases o with
      | none => exact hInvPow2
      | some l => exact hu' l)).1 (MvPolynomial.X none * rename some r)).1
    have hValEval2 : z.val (u i * aeval u (pderiv i r)) = w i * aeval w (pderiv i r) := by
      rw [← hbu, ((hVal2 (Fin n) u hu').1 _).1]; simp [hw]
    rw [← scaling_eq_pow_mul_eval, map_mul, aeval_X, aeval_rename] at hcSpec
    simp only [Function.comp_apply, Option.elim] at hcSpec
    rw [hcSpec, htv, hValEval2, map_mul, map_inv₀, map_mul, hdr]
    change (v (w i) * 1)⁻¹ * v (aeval w r) < 1
    rw [show v (w i) = 1 from hunit i]
    simpa using hStrictBound6

end ArithmeticCore.MilnorWood2.Cone
