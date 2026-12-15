/- Reading edition
Establishes closure properties of plane normalizers, bounds a counting expression using a
complementary degree and proves uniqueness of associated j-values under the stated
hypotheses.
-/

module
public import P.AdditionalResults.T.TraceZeroMatrixNormalizerCovers
public import P.AdditionalResults.P.PrimitiveMatrixTransportAndReduction

@[expose] public section

open ArithmeticResults UpperHalfPlane Matrix Finset Real Module
open scoped MatrixGroups Classical

namespace LargeGaloisImages.I
open H
noncomputable section
variable {p : ℕ} [Fact p.Prime] {φ A B : ModMatrix p}

theorem mul38 (a : CommutesUpToScalar φ A) (b : CommutesUpToScalar φ B) : CommutesUpToScalar φ (A * B) := by
  obtain ⟨c, a⟩ := a
  obtain ⟨d, b⟩ := b
  exact ⟨d * c, by rw [Matrix.mul_assoc, b, Matrix.mul_smul, ← Matrix.mul_assoc, a, Matrix.smul_mul, smul_smul,
    Matrix.mul_assoc]⟩
theorem is_plane_norm_inv (n : φ ≠ 0) (d : IsUnit A.det) (a : CommutesUpToScalar φ A) : CommutesUpToScalar φ A⁻¹ := by
  obtain ⟨c, a⟩ := a
  have e : φ * A⁻¹ = c • (A⁻¹ * φ) := by
    rw [← nonsing_inv_mul_cancel_left A φ d, a, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
      mul_nonsing_inv_cancel_right _ _ d, ← Matrix.mul_smul _ c (φ * A), ← a, nonsing_inv_mul_cancel_left _ _ d]
  have c0 : c ≠ 0 := fun z => n (by rw [← nonsing_inv_mul_cancel_left A φ d, a, z]; simp)
  exact ⟨c⁻¹, by rw [e, inv_smul_smul₀ c0]⟩
theorem coeffNorm_neg3 (a : CommutesUpToScalar φ A) : CommutesUpToScalar φ (-A) := a.imp fun c h => by simp [h]
theorem commutesUpToScalar_of_mul_eq_smul (t : φ.trace = 0) (d : A.det ≠ 0) {k : ZMod p} (h : A * φ = k • φ) : CommutesUpToScalar φ A := by
  have e : φ.adjugate = -φ := by
    rw [trace_fin_two] at t
    simp [adjugate_fin_two, matrix_ext_iff_entries, eq_neg_of_add_eq_zero_left t]
  have := congrArg (fun X => adjugate X * A) h
  simp only [adjugate_mul_distrib, adjugate_smul, e, Matrix.mul_assoc, adjugate_mul, Fintype.card_fin, Matrix.neg_mul,
    smul_neg, neg_inj, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Nat.add_one_sub_one, pow_one] at this
  exact ⟨k / A.det * k, by rw [h, mul_smul, ← this, smul_smul, div_mul_cancel₀ _ d]⟩

theorem sum_inv_sqrt_le_card_bound (s : Finset ℕ) : ∑ m ∈ s, 1 / √m ≤ 1 + 2 * √s.card := by
  suffices h : ∀ s : Finset ℕ, 0 ∉ s → ∑ m ∈ s, 1 / √m ≤ 2 * √s.card by
    rw [← sum_erase s (a := 0) (by simp)]
    refine (h _ (by simp)).trans (le_add_of_nonneg_of_le zero_le_one ?_)
    gcongr; exact erase_subset _ _
  intro s
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s h ih =>
    intro z
    have n : a ∉ s := fun c => (h a c).false
    have c : (insert a s).card ≤ a := (card_le_card fun x hx => mem_Icc.2 ⟨Nat.pos_of_ne_zero fun e => z (e ▸ hx),
      (mem_insert.1 hx).elim le_of_eq fun e => (h x e).le⟩).trans (by simp)
    have := ih fun e => z (mem_insert_of_mem e)
    rw [card_insert_of_notMem n] at c ⊢
    rw [sum_insert n]
    have r : 0 < √(s.card + 1 : ℕ) := by positivity
    have k : 1 / √a ≤ 1 / √(s.card + 1 : ℕ) := by gcongr
    refine (add_le_add (k.trans ((div_le_iff₀ r).2 ?_)) this).trans_eq (sub_add_cancel _ _)
    have e1 : √(s.card + 1 : ℕ) ^ 2 = s.card + 1 := by rw [sq_sqrt (by positivity)]; simp
    nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) s.card), sq_nonneg (√(s.card + 1 : ℕ) - √s.card)]

def SubFamily (φ M : ModMatrix p) (b : Bool) (X : EntrywiseBound) (m : ℕ) : Prop := ¬p ∣ m ∧
  if b then X.det = m ∧ CommutesUpToScalar φ (M⁻¹ * reduceMod p X) else X.det = p * m ∧ φ.det = 0 ∧ ∃ c : ZMod p, M⁻¹ * reduceMod p X = c • φ

theorem plane_scale_power_identities (φ : ModMatrix p) : 1 ≤ primeWeight2 φ ∧ √(p ^ (4 - if φ.det = 0 then 3 else 2) : ℕ) = primeWeight2 φ ^ 2 ∧
    (p : ℝ) = primeWeight2 φ ^ (if φ.det = 0 then 4 else 2) := by
  have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have e : (p : ℝ) = primeWeight2 φ ^ (if φ.det = 0 then 4 else 2) := by
    rw [primeWeight2, ← rpow_natCast, ← rpow_mul (by positivity)]
    split_ifs <;> norm_num
  refine ⟨one_le_rpow p1 (by split_ifs <;> norm_num), ?_, e⟩
  rw [sqrt_eq_iff_eq_sq (by positivity) (by positivity), Nat.cast_pow, e]
  split_ifs <;> ring

theorem exists_subfamily_degree_bound {M : ModMatrix p} (hM : IsUnit M.det) {U : Sub p} (h1 : ∀ A, A.det ≠ 0 → A ∈ U ∨ OrthogonalToSubspace U A → CommutesUpToScalar φ A)
    (h2 : φ.det = 0 → ∀ A, OrthogonalToSubspace U A → ∃ c : ZMod p, A = c • φ) {τ τ' : ℍ} (c : WithoutComplexMultiplication2 τ) : ∃ (b : Bool) (m : ℕ),
    weightedIsogenySum (if φ.det = 0 then 3 else 2) (p ^ (4 - if φ.det = 0 then 3 else 2)) (conjugateSubspace M 1 U) τ τ' ≤ 24 + 12 * primeWeight2 φ * (1 / √m) ∧
      (m ≠ 0 → ∃ X, IsPrimitiveMatrix X ∧ IsMobiusTransform X τ τ' ∧ SubFamily φ M b X m) := by
  by_cases ex : ∃ X, IsMobiusTransform X τ τ'
  swap
  · exact ⟨true, 0, (convolveMatrix_eq_zero_of_no_compat (not_exists.1 ex)).trans_le (by simp), fun z => absurd rfl z⟩
  obtain ⟨X, pr, h⟩ := D.exists_primitive_compatible2 ex.choose_spec
  have p0 := (Fact.out : p.Prime).pos
  have k := convolveMatrix_le_of_affineCompatible (i := if φ.det = 0 then 3 else 2) (U := conjugateSubspace M 1 U) c pr h (Nat.one_le_pow _ _ p0) le_rfl
  obtain ⟨hScaleEq, hPowerEq, hScaleIdent⟩ := plane_scale_power_identities φ
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h.1.le
  have n0 : 0 < n := by have := h.1; omega
  have r : 0 < √n := by positivity
  have e : reduceMod p X = M * (M⁻¹ * reduceMod p X) * 1 := by rw [Matrix.mul_one, mul_nonsing_inv_cancel_left _ _ hM]
  have dt : (M⁻¹ * reduceMod p X).det = 0 ↔ p ∣ n := by
    rw [det_mul, mul_eq_zero_iff_left (isUnit_nonsing_inv_det M hM).ne_zero, det_reduce, hn, Int.cast_natCast,
      ZMod.natCast_eq_zero_iff]
  rw [hPowerEq, Nat.cast_pow, div_self (by positivity), one_mul, e, hn, Int.cast_natCast, sqrt_div' _ (by positivity),
    sqrt_div' _ (by positivity), sqrt_mul (by positivity), sqrt_sq (by positivity), sqrt_sq (by positivity)] at k
  simp only [mul_mul_mem_modularAction_iff (U := U) hM.ne_zero (show (1 : ModMatrix p).det ≠ 0 by simp),
    isOrthoToGenerators_action_iff (U := U) hM.ne_zero (show (1 : ModMatrix p).det ≠ 0 by simp)] at k
  generalize weightedIsogenySum _ _ (conjugateSubspace M 1 U) τ τ' = μ at k ⊢
  have q0 : 0 < primeWeight2 φ := by linarith
  have a1 : 6 / (√n / primeWeight2 φ) = 6 * primeWeight2 φ * (1 / √n) := by field_simp
  have a2 : φ.det ≠ 0 → 6 / (√n * primeWeight2 φ / p) = 6 * primeWeight2 φ * (1 / √n) := fun z => by rw [hScaleIdent, ite_eq_right z]; field_simp
  have a0 : 0 ≤ 6 * primeWeight2 φ * (1 / √n) := by positivity
  rw [a1] at k
  by_cases d : p ∣ n
  · have a3 : 6 * primeWeight2 φ * (1 / √n) ≤ 6 := by
      rw [mul_one_div, div_le_iff₀ r]
      gcongr
      refine le_sqrt_of_sq_le (le_trans ?_ (Nat.cast_le.2 (Nat.le_of_dvd n0 d)))
      rw [hScaleIdent]; exact pow_le_pow_right₀ hScaleEq (by split_ifs <;> simp)
    by_cases z : φ.det = 0 ∧ OrthogonalToSubspace U (M⁻¹ * reduceMod p X)
    · obtain ⟨m, rfl⟩ := d
      rw [ite_eq_left z.1] at hScaleIdent
      have hSixDivEq : 6 / (√(p * m : ℕ) * primeWeight2 φ / p) = 6 * primeWeight2 φ * (1 / √m) := by
        rw [Nat.cast_mul, sqrt_mul (by positivity), hScaleIdent, show primeWeight2 φ ^ 4 = (primeWeight2 φ ^ 2) ^ 2 by ring, sqrt_sq (by positivity)]
        field_simp
      have hBoundNonneg : 0 ≤ 6 * primeWeight2 φ * (1 / √m) := by positivity
      rw [ite_eq_left z.2, hSixDivEq] at k
      by_cases d : p ∣ m
      · have m0 := Nat.pos_of_mul_pos_left n0
        have : 6 * primeWeight2 φ * (1 / √m) ≤ 6 := by
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          gcongr
          refine le_sqrt_of_sq_le (le_trans ?_ (Nat.cast_le.2 (Nat.le_of_dvd m0 d)))
          rw [hScaleIdent]; exact pow_le_pow_right₀ hScaleEq (by simp)
        exact ⟨true, 0, by split_ifs at k <;> simp <;> linarith, fun z => absurd rfl z⟩
      · exact ⟨false, m, by split_ifs at k <;> linarith, fun _ => ⟨X, pr, h, d, by simpa using hn, z.1, h2 z.1 _ z.2⟩⟩
    · refine ⟨true, 0, ?_, fun z => absurd rfl z⟩
      split_ifs at k with x y y <;> simp <;> first | linarith | (rw [a2 fun w => z ⟨w, y⟩] at k; linarith)
  · by_cases z : CommutesUpToScalar φ (M⁻¹ * reduceMod p X)
    · refine ⟨true, n, ?_, fun _ => ⟨X, pr, h, d, hn, z⟩⟩
      have hDetNeZero : OrthogonalToSubspace U (M⁻¹ * reduceMod p X) → φ.det ≠ 0 := fun y w => d (dt.1 (by
        obtain ⟨c, e⟩ := h2 w _ y
        rw [e, det_smul, w, mul_zero]))
      split_ifs at k with x y y <;> first | linarith | (rw [a2 (hDetNeZero y)] at k; linarith)
    · have := not_or.1 (mt (h1 _ (mt dt.1 d)) z)
      rw [ite_eq_right this.1, ite_eq_right this.2] at k
      exact ⟨true, 0, by simp; linarith, fun z => absurd rfl z⟩

theorem primeToPart_eq_of_det_eq {X : EntrywiseBound} {e m : ℕ} (h : X.det = p ^ e * m) (d : ¬p ∣ m) : detCoprimePart p X = m := by
  rw [detCoprimePart, h, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast,
    Nat.ordCompl_self_pow_mul _ _ Fact.out, Nat.factorization_eq_zero_of_not_dvd d, pow_zero, Nat.div_one]

theorem subfamily_j_eq_and_plane_norm (n : φ ≠ 0) (t : φ.trace = 0) {τ s s' : ℍ} (c : WithoutComplexMultiplication2 τ) (ce : IsogenyDegreeCompatible p τ) {σ σ' : ℂ ≃+* ℂ}
    (e : σ (modularJ τ) = modularJ s) (e' : σ' (modularJ τ) = modularJ s') {M M' : ModMatrix p} (hM : IsUnit M.det) (hM' : IsUnit M'.det)
    {X X' : EntrywiseBound} {b m} (pr : IsPrimitiveMatrix X) (hPrime30 : IsPrimitiveMatrix X') (h : IsMobiusTransform X τ s) (h' : IsMobiusTransform X' τ s') (a : SubFamily φ M b X m)
    (a' : SubFamily φ M' b X' m) : modularJ s = modularJ s' ∧ (s = s' → CommutesUpToScalar φ (M⁻¹ * M')) := by
  have cm := affineCompatible_mul h' (affineCompatible_adjugate2 h)
  have p0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨W, k, hW, hWDet, d, d'⟩ : ∃ (W : EntrywiseBound) (k : ℕ), IsMobiusTransform W s s' ∧ W.det = m ^ 2 ∧ X.det = p ^ k * m ∧
      X'.det = p ^ k * m := by
    cases b
    · have z : ∀ {M : ModMatrix p} {X}, IsUnit M.det → SubFamily φ M false X m → reduceMod p X * φ = 0 := fun {M X} hM ⟨_, _, d, c, e⟩ => by
        have : φ * φ = 0 := by
          rw [trace_fin_two] at t
          rw [det_fin_two] at d
          simp only [matrix_ext_iff_entries, mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
          grind
        rw [← mul_nonsing_inv_cancel_left M (reduceMod p X) hM, e, Matrix.mul_assoc, Matrix.smul_mul, this]; simp
      obtain ⟨W, hWProp, -, hWSpec⟩ := D.exists_compatible_div_of_reduction_zero (l := p) cm (by rw [reduceMod_mul2, reduce_adjugate]; exact D.target_matches n (z hM' a') (z hM a))
      refine ⟨W, 1, hWProp, mul_left_cancel₀ (pow_ne_zero 2 p0) ?_, by simpa using a.2.1, by simpa using a'.2.1⟩
      rw [← hWSpec, det_mul, D.det_adjugate_two, a.2.1, a'.2.1]; ring
    · exact ⟨_, 0, cm, by rw [det_mul, D.det_adjugate_two, a.2.1, a'.2.1, sq], by simpa using a.2.1, by simpa using a'.2.1⟩
  constructor
  · obtain ⟨Z, hZMem, hZPos⟩ := D.exists_primitive_compatible2 hW
    obtain ⟨z, hz⟩ := Int.eq_ofNat_of_zero_le hZPos.1.le
    have hRel := D.primitive_det_dvd (D.non_cm_of_affine_compatible c h) hZMem hZPos hW
    rw [hz, hWDet] at hRel
    have := (ce ![s, τ, s'] _ _ _ (fun i => by fin_cases i; exacts [⟨σ, e⟩, ⟨.refl _, rfl⟩, ⟨σ', e'⟩]) (D.primitive_adjugate pr) hPrime30 hZMem
      (affineCompatible_adjugate2 h) h' hZPos).2
    rw [primeToPart_eq_of_det_eq (D.det_adjugate_two.trans d) a.1, primeToPart_eq_of_det_eq d' a.1, primeToPart_eq_of_det_eq (e := 0) (m := z) (by simpa using hz) fun x =>
      a.1 ((Fact.out : p.Prime).dvd_of_dvd_pow (x.trans (by exact_mod_cast hRel))), Nat.gcd_self, ← sq,
      mul_eq_right₀ (pow_ne_zero _ fun x => a.1 (by simp [x]))] at this
    exact D.modularJ_eq hZPos (by rw [hz, this]; rfl)
  · rintro rfl
    have sg : reduceMod p X' = reduceMod p X ∨ reduceMod p X' = -reduceMod p X := (D.eq_or_eq_neg_of_primitive_det_eq c pr h h' (d'.trans d.symm)).imp (congrArg _)
      fun x => by rw [x]; ext; simp
    cases b
    · obtain ⟨-, -, -, x, ex⟩ := a
      obtain ⟨-, -, -, y, hScaled15⟩ := a'
      have hScaled15 : reduceMod p X' = y • (M' * φ) := by rw [← Matrix.mul_smul, ← hScaled15, mul_nonsing_inv_cancel_left _ _ hM']
      have hYNeZero : y ≠ 0 := fun z => D.periods_ne_zero hPrime30 (by rw [hScaled15, z, zero_smul])
      have hDetProdNe : (M⁻¹ * M').det ≠ 0 := by rw [det_mul]; exact ((isUnit_nonsing_inv_det M hM).mul hM').ne_zero
      have : M⁻¹ * M' * φ = y⁻¹ • (M⁻¹ * reduceMod p X') := by rw [hScaled15, Matrix.mul_smul, inv_smul_smul₀ hYNeZero, Matrix.mul_assoc]
      rcases sg with z | z
      · exact commutesUpToScalar_of_mul_eq_smul t hDetProdNe (by rw [this, z, ex, smul_smul])
      · exact commutesUpToScalar_of_mul_eq_smul t hDetProdNe (by rw [this, z, Matrix.mul_neg, ex, ← _root_.neg_smul, smul_smul])
    · have u : IsUnit (reduceMod p X').det := by
        rw [det_reduce, a'.2.1, Int.cast_natCast]; exact Ne.isUnit (mt (ZMod.natCast_eq_zero_iff _ _).1 a.1)
      have := mul38 (show CommutesUpToScalar φ (M⁻¹ * reduceMod p X') from sg.elim (fun z => z ▸ a.2.2) fun z => by
        rw [z, Matrix.mul_neg]; exact coeffNorm_neg3 a.2.2)
        (is_plane_norm_inv n (by rw [det_mul]; exact (isUnit_nonsing_inv_det _ hM').mul u) a'.2.2)
      rwa [Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hM', Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ u] at this

theorem eq_or_eq_neg_of_translationBound (hC : GaloisConjugateTorsion) (hI : GaloisTransportOfMatrices) {σ : ℂ ≃+* ℂ} {P P' Q Q' : SixthRootPoint} {M M' : ModMatrix p} (c : WithoutComplexMultiplication2 P.τ)
    (a : GaloisTorsionMatrix σ P P' p M) (b : GaloisTorsionMatrix σ Q Q' p M') (e : Q.τ = P.τ) (e' : Q'.τ = P'.τ) : M' = M ∨ M' = -M := by
  obtain ⟨X, x1, hXSpec, -, x⟩ := hI σ P Q P' Q' 1 c (e ▸ D.affine_compatible_one3 _) (D.conjugate_j_of_translation a) (D.conjugate_j_of_translation b)
  have x := x p M M' (Fact.out : p.Prime).one_lt a b
  rcases D.eq_or_eq_neg_of_primitive_det_eq (D.non_cm_of_conjugate_j hC c (D.conjugate_j_of_translation a)) (D.primitive_of_squarefree_det (by simp)) (D.affine_compatible_one3 _) (e' ▸ x1) hXSpec with rfl | rfl
  · exact (show M = M' ∨ M = -M' by simpa [reduceMod] using x).imp Eq.symm fun z => by rw [z, neg_neg]
  · rw [show reduceMod p (-1) = -1 by ext; simp [one_apply]] at x
    simpa [reduceMod, eq_comm, or_comm] using x

end
end LargeGaloisImages.I
