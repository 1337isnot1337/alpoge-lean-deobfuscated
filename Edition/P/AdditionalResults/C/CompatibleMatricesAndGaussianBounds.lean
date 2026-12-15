/- Reading edition
Reduces compatible matrices at points without complex multiplication to primitive integer
multiples and uses Gaussian sums to bound convolutions and counting functions.
-/

module
public import P.AdditionalResults.L.LargeGaloisImageFramework
public import P.Consequences.M.MatrixTracePairingOrthogonalityPart2
public import P.AdditionalResults.M.ModularActionCompatibility

@[expose] public section

open ArithmeticResults UpperHalfPlane Matrix Real Module
open scoped MatrixGroups Classical

namespace LargeGaloisImages.H
variable {X Y : EntrywiseBound} {τ τ' : ℍ}

theorem affineCompatible_smul_iff {k : ℤ} (hk : k ≠ 0) : IsMobiusTransform (k • X) τ τ' ↔ IsMobiusTransform X τ τ' := by
  have : (k : ℂ) ≠ 0 := Int.cast_ne_zero.2 hk
  refine and_congr (by rw [det_smul, Fintype.card_fin, mul_pos_iff_of_pos_left (by positivity)]) ?_
  rw [← mul_right_inj' this (b := (X 0 0 : ℂ) * τ + X 0 1)]
  simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
  constructor <;> intro h <;> linear_combination h

theorem affineCompatible_adjugate2 (h : IsMobiusTransform X τ τ') : IsMobiusTransform X.adjugate τ' τ :=
  ⟨by simpa [det_adjugate] using h.1, by simp [adjugate_fin_two]; linear_combination -h.2⟩

theorem affineCompatible_mul {τ'' : ℍ} (h : IsMobiusTransform X τ' τ'') (h' : IsMobiusTransform Y τ τ') : IsMobiusTransform (X * Y) τ τ'' :=
  ⟨by rw [det_mul]; exact mul_pos h.1 h'.1, by
    simp only [mul_apply, Fin.sum_univ_two]; push_cast
    linear_combination (X 0 0 - X 1 0 * τ'' : ℂ) * h'.2 + (Y 1 0 * τ + Y 1 1 : ℂ) * h.2⟩

theorem affineCompatible_sl2_smul (g : SL(2, ℤ)) (τ : ℍ) : IsMobiusTransform g.1 τ (g • τ) := ⟨by simp, by
  rw [coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  rw [mul_div_cancel₀ _ (by simpa [denom] using denom_ne_zero g τ)]⟩

theorem affineCompatible_target_unique {τ'' : ℍ} (h : IsMobiusTransform X τ τ') (h' : IsMobiusTransform X τ τ'') : τ' = τ'' := by
  refine UpperHalfPlane.ext (mul_left_cancel₀ (fun z => ?_) (h.2.symm.trans h'.2))
  have a : X 1 0 = 0 := by simpa [τ.im_ne_zero] using congrArg Complex.im z
  have b : X 1 1 = 0 := by simpa [a] using z
  simpa [det_fin_two, a, b] using h.1

theorem exists_primitive_smul (h : X.det ≠ 0) : ∃ (k : ℤ) (Y : EntrywiseBound), k ≠ 0 ∧ IsPrimitiveMatrix Y ∧ X = k • Y := by
  induction' e : X.det.natAbs using Nat.strong_induction_on with n ih generalizing X
  by_cases c : IsPrimitiveMatrix X
  · exact ⟨1, X, one_ne_zero, c, (one_smul _ _).symm⟩
  simp only [IsPrimitiveMatrix, not_forall] at c
  obtain ⟨k, Y, rfl, u⟩ := c
  rw [det_smul, Fintype.card_fin] at h e
  have hK6 : k ≠ 0 := fun z => h (by simp [z])
  obtain ⟨l, Z, a, b, rfl⟩ := ih _ (by
    rw [← e, Int.natAbs_mul, Int.natAbs_pow]
    exact lt_mul_of_one_lt_left (Int.natAbs_pos.2 (right_ne_zero_of_mul h))
      (Nat.one_lt_pow two_ne_zero (by rw [Int.isUnit_iff] at u; omega))) (right_ne_zero_of_mul h) rfl
  exact ⟨k * l, Z, mul_ne_zero hK6 a, b, smul_smul _ _ _⟩

theorem exists_smul_of_compatible_primitive (c : WithoutComplexMultiplication2 τ) (pr : IsPrimitiveMatrix X) (h : IsMobiusTransform X τ τ') (h' : IsMobiusTransform Y τ τ') : ∃ k : ℤ, k ≠ 0 ∧ Y = k • X := by
  obtain ⟨k, e⟩ := c _ (affineCompatible_mul (affineCompatible_adjugate2 h) h')
  have e2 : X.det • Y = k • X := by rw [← smul_one_mul, ← mul_adjugate, Matrix.mul_assoc, e, mul_smul_one]
  obtain ⟨g, a, b, hStepAux5, co, hFactorEq2, hIdentity5⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left k h.1.ne')
  rw [hFactorEq2, hIdentity5, mul_comm a, mul_comm b, mul_smul, mul_smul, smul_right_inj (by positivity)] at e2
  obtain ⟨s, t, st⟩ := Int.isCoprime_iff_gcd_eq_one.2 co
  obtain ⟨u, rfl⟩ := pr a (s • X + t • Y) (by
    rw [smul_add, smul_comm a t, e2, smul_smul, smul_smul, ← add_smul, mul_comm a, st, one_smul])
  have : Y = (u⁻¹.1 * b) • X := by rw [mul_smul, ← e2, smul_smul]; simp
  exact ⟨_, fun z => h'.1.ne' (by rw [this, z, zero_smul]; simp), this⟩

theorem reduceMod_mul2 (N : ℕ) (X Y : EntrywiseBound) : reduceMod N (X * Y) = reduceMod N X * reduceMod N Y := Matrix.map_mul (f := Int.castRingHom _)
theorem reduce_smul3 (N : ℕ) (k : ℤ) (X : EntrywiseBound) : reduceMod N (k • X) = (k : ZMod N) • reduceMod N X := by ext; simp [-zsmul_eq_mul]
theorem det_reduce (N : ℕ) (X : EntrywiseBound) : (reduceMod N X).det = X.det := ((Int.castRingHom (ZMod N)).map_det X).symm
theorem reduce_adjugate (N : ℕ) (X : EntrywiseBound) : reduceMod N X.adjugate = (reduceMod N X).adjugate := (Int.castRingHom (ZMod N)).map_adjugate X

theorem sum_exp_neg_sq_le {t : ℝ} (ht : 0 < t) (s : Finset ℤ) (h : 0 ∉ s) : ∑ k ∈ s, exp (-2 * π * (k ^ 2 * t)) ≤ 6 / √t := by
  have r := sqrt_pos.2 ht
  rw [← mul_self_sqrt ht.le, sqrt_mul_self r.le]
  generalize √t = r' at r
  have q : exp (-r') < 1 := exp_lt_one_iff.2 (by linarith)
  have q0 := exp_pos (-r')
  have g : ∀ (s : Finset ℤ) (f : ℤ → ℕ), (∀ k ∈ s, |k| = f k + 1) → Set.InjOn f s →
      ∑ k ∈ s, exp (-2 * π * (k ^ 2 * (r' * r'))) ≤ 3 / r' := fun s f a b => by
    refine (Finset.sum_le_sum (g := fun k => 3 * exp (-r') * exp (-r') ^ f k) fun k hk => ?_).trans ?_
    · have : (k : ℝ) ^ 2 = (f k + 1) ^ 2 := by rw [← sq_abs]; exact_mod_cast congrArg (· ^ (2 : ℕ)) (a k hk)
      rw [this, mul_assoc 3, ← pow_succ', ← exp_nat_mul]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right exp_one_lt_three.le (exp_pos _).le)
      rw [← exp_add]
      push_cast
      refine exp_le_exp.2 ?_
      nlinarith [pi_gt_three, sq_nonneg ((f k + 1) * r'), sq_nonneg ((f k + 1) * r' - 1)]
    · rw [← Finset.mul_sum, ← Finset.sum_image (f := fun n => exp (-r') ^ n) b]
      refine (mul_le_mul_of_nonneg_left (sum_le_hasSum _ (fun _ _ => by positivity)
        (hasSum_geometric_of_lt_one q0.le q)) (by positivity)).trans ?_
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) r]
      have := mul_le_mul_of_nonneg_left (add_one_le_exp r') q0.le
      rw [← exp_add, neg_add_cancel, exp_zero] at this
      linarith
  have n : ∀ k ∈ s, k ≠ 0 := fun k a z => h (z ▸ a)
  rw [← Finset.sum_filter_add_sum_filter_not s (0 < ·), show 6 / r' = 3 / r' + 3 / r' by ring]
  refine add_le_add (g _ (fun k => k.natAbs - 1) ?_ ?_) (g _ (fun k => k.natAbs - 1) ?_ ?_) <;>
    simp only [Set.InjOn, Finset.coe_filter, Finset.mem_filter, Set.mem_ofPred_eq, Int.abs_eq_natAbs] <;> grind

variable {p : ℕ} [Fact p.Prime] {i y : ℕ} {U : Sub p}

theorem filtered_gaussian_sum_le {t : ℝ} (ht : 1 ≤ (p : ℝ) ^ 2 * t) (s : Finset ℤ) (h : 0 ∉ s) (c : Prop) (f : ℤ → Prop)
    (hf : ∀ k, f k → (k : ZMod p) ≠ 0 → c) :
    ∑ k ∈ s, (if f k then exp (-2 * π * (k ^ 2 * t)) else 0) ≤ 6 + if c then 6 / √t else 0 := by
  have t0 : 0 < t := pos_of_mul_pos_right (one_pos.trans_le ht) (by positivity)
  rw [← Finset.sum_filter]
  split_ifs with k
  · exact (sum_exp_neg_sq_le t0 _ (by simp [h])).trans (by simp)
  have d : ∀ a ∈ s.filter f, a / p * p = a := fun a ha => Int.ediv_mul_cancel
    ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).1 (by_contra fun n => k (hf a (Finset.mem_filter.1 ha).2 n)))
  have := sum_exp_neg_sq_le (one_pos.trans_le ht) ((s.filter f).image (· / (p : ℤ))) (by
    simp only [Finset.mem_image, not_exists, not_and]
    exact fun a ha z => h (by have := d a ha; rw [z, zero_mul] at this; exact this ▸ (Finset.mem_filter.1 ha).1))
  rw [Finset.sum_image fun a ha b hb e => by rw [← d a ha, ← d b hb]; exact congrArg (· * _) e] at this
  refine (Finset.sum_congr rfl fun a ha => ?_).trans_le (this.trans ((div_le_self (by norm_num)
    (one_le_sqrt.2 ht)).trans_eq (add_zero _).symm))
  conv_lhs => rw [← d a ha]
  push_cast; ring_nf

theorem isOrthoToGenerators_of_smul {k : ZMod p} (h : k ≠ 0) {A : ModMatrix p} (a : OrthogonalToSubspace U (k • A)) : OrthogonalToSubspace U A := fun B b => by
  have := a B b
  rwa [trace_pairing_symm, trace_pairing_smul_right, mul_eq_zero_iff_left h, trace_pairing_symm] at this

theorem convolveMatrix_eq_zero_of_no_compat (h : ∀ X, ¬IsMobiusTransform X τ τ') : weightedIsogenySum i y U τ τ' = 0 := by
  have : IsEmpty {X // IsMobiusTransform X τ τ'} := ⟨fun X => h _ X.2⟩
  exact tsum_empty

theorem convolveMatrix_le_of_affineCompatible (c : WithoutComplexMultiplication2 τ) (pr : IsPrimitiveMatrix X) (h : IsMobiusTransform X τ τ') (one_le_y : 1 ≤ y) (y2 : y ≤ p ^ (4 - i)) :
    weightedIsogenySum i y U τ τ' ≤ 12 + (if reduceMod p X ∈ U then 6 / √(X.det / √y) else 0) +
      y / p ^ (4 - i) * if OrthogonalToSubspace U (reduceMod p X) then 6 / √(X.det * √y / p ^ 2) else 0 := by
  have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have D : (1 : ℝ) ≤ X.det := by exact_mod_cast h.1
  have s1 : 1 ≤ √(y : ℝ) := one_le_sqrt.2 (Nat.one_le_cast.2 one_le_y)
  have hCubeAux : (y : ℝ) ≤ p ^ (4 - i) := by exact_mod_cast y2
  have s2 : √(y : ℝ) ≤ p ^ 2 := sqrt_le_iff.2 ⟨by positivity, hCubeAux.trans (by
    rw [← pow_mul]; exact pow_le_pow_right₀ p1 (by omega))⟩
  refine Real.tsum_le_of_sum_le (fun _ => by unfold wt; positivity) fun s => ?_
  choose k hK6 hk using fun Y : {Y // IsMobiusTransform Y τ τ'} => exists_smul_of_compatible_primitive c pr h Y.2
  have n : 0 ∉ s.image k := by simp [hK6]
  have a := filtered_gaussian_sum_le (p := p) (t := X.det / √y) (by rw [mul_div_assoc', le_div_iff₀ (by linarith)]; nlinarith) _ n
    (reduceMod p X ∈ U) (fun k => (k : ZMod p) • reduceMod p X ∈ U) fun k a b => (U.smul_mem_iff b).1 a
  have b := mul_le_mul_of_nonneg_left (filtered_gaussian_sum_le (p := p) (t := X.det * √y / p ^ 2)
    (by rw [mul_div_cancel₀ _ (by positivity)]; nlinarith) _ n
    (OrthogonalToSubspace U (reduceMod p X)) (fun k => OrthogonalToSubspace U ((k : ZMod p) • reduceMod p X)) fun k a b => isOrthoToGenerators_of_smul b a)
    (by positivity : 0 ≤ (y : ℝ) / p ^ (4 - i))
  have := (div_le_one (by positivity)).2 hCubeAux
  refine le_trans (le_of_eq ?_) ((add_le_add a b).trans (by linarith))
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_image fun a _ b _ e => Subtype.ext (by rw [hk a, hk b, e])]
  refine Finset.sum_congr rfl fun Y _ => ?_
  conv_lhs => rw [hk Y]
  simp only [wt, reduce_smul3, det_smul, Fintype.card_fin, mul_ite, mul_zero]
  push_cast; ring_nf

theorem le_lo_of_small_multiples (c : WithoutComplexMultiplication2 τ) (h : IsMobiusTransform X τ τ') (a : reduceMod p X ≠ 0) (b : reduceMod p X ∈ U) {n : ℕ} (n1 : n < p)
    (hFirstBound4 : (n ^ 2 * X.det) ^ 2 ≤ y) : n ≤ lo y U τ τ' := by
  obtain ⟨l, Z, relativeMass, pr, e⟩ := exists_primitive_smul h.1.ne'
  have hz := (affineCompatible_smul_iff relativeMass).1 (e ▸ h)
  have f : {X | IsMobiusTransform X τ τ' ∧ IsSmallMatrix y U X}.Finite := ((Set.finite_Icc (-y : ℤ) y).image (· • Z)).subset
    fun Y hY => by
      obtain ⟨k, -, rfl⟩ := exists_smul_of_compatible_primitive c pr hz hY.1
      have := (Int.le_self_sq _).trans hY.2.2.2
      rw [det_smul, Fintype.card_fin] at this
      have := (le_mul_of_one_le_right (sq_nonneg k) hz.1).trans this
      exact ⟨k, abs_le.1 ((Int.le_self_sq _).trans (by rwa [sq_abs])), rfl⟩
  have x0 : X ≠ 0 := fun z => h.1.ne' (by simp [z])
  refine le_of_eq_of_le (by simp) (Set.ncard_le_ncard_of_injOn (s := Finset.Icc 1 n) (fun k : ℕ => (k : ℤ) • X)
    (fun k hk => ?_) (fun a _ b _ e => Nat.cast_injective (smul_left_injective ℤ x0 e)) f)
  obtain ⟨k1_2, k2⟩ := Finset.mem_Icc.1 hk
  refine ⟨(affineCompatible_smul_iff (by omega)).2 h, ?_, reduce_smul3 p k X ▸ U.smul_mem _ b, le_trans ?_ hFirstBound4⟩
  · rw [reduce_smul3, Int.cast_natCast]
    exact smul_ne_zero (mt (ZMod.natCast_eq_zero_iff _ _).1 (Nat.not_dvd_of_pos_of_lt k1_2 (by omega))) a
  · have := h.1
    rw [det_smul, Fintype.card_fin]; gcongr

variable {g h A φ : ModMatrix p}

theorem mul_mul_mem_modularAction_iff (hg : g.det ≠ 0) (hh : h.det ≠ 0) : g * A * h ∈ conjugateSubspace g h U ↔ A ∈ U :=
  ⟨fun ⟨B, b, e⟩ => by
    rwa [← ((isUnit_iff_isUnit_det g).2 hg.isUnit).mul_left_cancel
      (((isUnit_iff_isUnit_det h).2 hh.isUnit).mul_right_cancel (show g * B * h = g * A * h from e))],
    fun a => ⟨A, a, rfl⟩⟩

theorem isOrthoToGenerators_action_iff (hg : g.det ≠ 0) (hh : h.det ≠ 0) : OrthogonalToSubspace (conjugateSubspace g h U) (g * A * h) ↔ OrthogonalToSubspace U A := by
  have k : ∀ B, traceAdjugatePairing (g * A * h) (g * B * h) = g.det * h.det * traceAdjugatePairing A B := fun B => by
    simp only [trace_pairing_eq_entries, mul_apply, Fin.sum_univ_two, det_fin_two]; ring
  exact ⟨fun a B b => by simpa [k, hg, hh] using a _ ((mul_mul_mem_modularAction_iff hg hh).2 b),
    by rintro a _ ⟨B, b, rfl⟩; exact (k B).trans (by rw [a B b, mul_zero])⟩

theorem mul_inv_mul_inv_cancel (hg : g.det ≠ 0) (hh : h.det ≠ 0) (A : ModMatrix p) : g * (g⁻¹ * A * h⁻¹) * h = A := by
  rw [Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ hh.isUnit, mul_nonsing_inv_cancel_left _ _ hg.isUnit]

theorem schemeClass_modularAction (hg : g.det ≠ 0) (hh : h.det ≠ 0) (c : IsAdmissibleSubspace i U) : IsAdmissibleSubspace i (conjugateSubspace g h U) :=
  ⟨(Submodule.equivMapOfInjective _ (LinearMap.injective_iff_surjective.2 fun A => ⟨_, mul_inv_mul_inv_cancel hg hh A⟩)
    U).finrank_eq.symm.trans c.1, c.2.imp (And.imp_right fun a A b => by
      rw [← mul_inv_mul_inv_cancel hg hh A] at b ⊢
      rw [det_mul, det_mul, a _ ((isOrthoToGenerators_action_iff hg hh).1 b), mul_zero, zero_mul])
    (And.imp_right fun ⟨A, a, b⟩ => ⟨_, (mul_mul_mem_modularAction_iff hg hh).2 a, by simp [*]⟩)⟩

end LargeGaloisImages.H
