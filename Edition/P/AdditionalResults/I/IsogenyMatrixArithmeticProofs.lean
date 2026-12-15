/- Reading edition
Proves Smith normal form for primitive integer matrices, Möbius relations under products,
symmetry and transitivity of modular relations, CM preservation, and CM characterizations
via quadratic points and lattice endomorphisms.
-/

import Mathlib
import P.AdditionalResults.J.JFunctionModularRelationSpecs
import P.AdditionalResults.J.JInvariantAnalyticProperties
import P.AdditionalResults.L.LatticeJInvariantProperties

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.J.IsogenyArithmetic

open UpperHalfPlane
open scoped MatrixGroups

abbrev ConjugationEstimates : Type := Matrix (Fin 2) (Fin 2) ℤ

theorem matrix_of_entries_eq {a b c d a' b' c' d' : ℤ} (h1 : a = a') (h2 : b = b') (h3 : c = c') (h4 : d = d') :
    (!![a, b; c, d] : ConjugationEstimates) = !![a', b'; c', d'] := by rw [h1, h2, h3, h4]

theorem dvd_entries_mul_left {A : ConjugationEstimates} (B : ConjugationEstimates) {k : ℤ} (h : ∀ i j, k ∣ A i j) : ∀ i j, k ∣ (B * A) i j :=
  fun i j => by rw [Matrix.mul_apply]; exact Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (h l j) _

theorem dvd_entries_mul_right {A : ConjugationEstimates} (B : ConjugationEstimates) {k : ℤ} (h : ∀ i j, k ∣ A i j) : ∀ i j, k ∣ (A * B) i j :=
  fun i j => by rw [Matrix.mul_apply]; exact Finset.dvd_sum fun l _ => dvd_mul_of_dvd_left (h i l) _

theorem isPrimitive_SL_mul (γ : SL(2, ℤ)) {A : ConjugationEstimates} (h : IsPrimitiveMatrix A) : IsPrimitiveMatrix ((γ : ConjugationEstimates) * A) := by
  intro k hk
  refine h k ?_
  have e : ((γ⁻¹ : SL(2, ℤ)) : ConjugationEstimates) * ((γ : ConjugationEstimates) * A) = A := by
    rw [← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
  rw [← e]; exact dvd_entries_mul_left _ hk

theorem isPrimitive_mul_SL (γ : SL(2, ℤ)) {A : ConjugationEstimates} (h : IsPrimitiveMatrix A) : IsPrimitiveMatrix (A * (γ : ConjugationEstimates)) := by
  intro k hk
  refine h k ?_
  have e : (A * (γ : ConjugationEstimates)) * ((γ⁻¹ : SL(2, ℤ)) : ConjugationEstimates) = A := by
    rw [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
  rw [← e]; exact dvd_entries_mul_right _ hk

theorem isPrimitive_diagMatrix (N : ℤ) : IsPrimitiveMatrix (degree4 N) := fun k h => isUnit_of_dvd_one (by simpa [degree4] using h 1 1)

theorem exists_coprime_shift (e b d : ℤ) (hd : 0 < d) (he : 0 < e)
    (h : ∀ k : ℤ, k ∣ e → k ∣ b → k ∣ d → IsUnit k) : ∃ x : ℤ, IsCoprime (e * x + b) d := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m := ⟨d.toNat, (Int.toNat_of_nonneg hd.le).symm⟩
  have hm : 0 < m := by exact_mod_cast hd
  have : NeZero m := ⟨hm.ne'⟩
  have hGcdPos : 0 < Int.gcd e m := Int.gcd_pos_of_ne_zero_left _ he.ne'
  have : NeZero (Int.gcd e m) := ⟨hGcdPos.ne'⟩
  have hnm : Int.gcd e m ∣ m := by
    have : ((Int.gcd e m : ℕ) : ℤ) ∣ (m : ℤ) := Int.gcd_dvd_right _ _
    exact_mod_cast this
  have hBCoprimeGcd : IsCoprime b (Int.gcd e m : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hk := h (Int.gcd b (Int.gcd e m)) (dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _))
      (Int.gcd_dvd_left _ _) (dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_right _ _))
    rw [Int.isUnit_iff] at hk
    omega
  have hx0 : (((b % (Int.gcd e m : ℤ)).toNat : ℕ) : ℤ) = b % (Int.gcd e m : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hGcdPos.ne'))
  have hCoprime7 : Nat.Coprime (b % (Int.gcd e m : ℤ)).toNat (Int.gcd e m) := by
    rw [← Nat.isCoprime_iff_coprime, hx0, Int.emod_def]
    rw [sub_eq_add_neg, ← mul_neg]
    exact hBCoprimeGcd.add_mul_left_left _
  obtain ⟨v, hUnitMapEq⟩ := ZMod.unitsMap_surjective hnm (ZMod.unitOfCoprime _ hCoprime7)
  have hy : Nat.Coprime (v : ZMod m).val m := ZMod.val_coe_unit_coprime v
  have hyx : (((v : ZMod m).val : ℕ) : ZMod (Int.gcd e m)) = (((b % (Int.gcd e m : ℤ)).toNat : ℕ) : ZMod (Int.gcd e m)) := by
    have := congrArg Units.val hUnitMapEq
    rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime] at this
    rw [ZMod.natCast_val]; exact this
  have hGcdDvdSub : (Int.gcd e m : ℤ) ∣ ((v : ZMod m).val : ℤ) - b := by
    have h1 : (Int.gcd e m : ℤ) ∣ ((v : ZMod m).val : ℤ) - (((b % (Int.gcd e m : ℤ)).toNat : ℕ) : ℤ) := by
      refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp ?_
      push_cast; exact hyx.symm
    have h2 : (Int.gcd e m : ℤ) ∣ (((b % (Int.gcd e m : ℤ)).toNat : ℕ) : ℤ) - b :=
      ⟨-(b / (Int.gcd e m : ℤ)), by rw [hx0, Int.emod_def]; ring⟩
    have := dvd_add h1 h2; rwa [sub_add_sub_cancel] at this
  obtain ⟨k, hk⟩ := hGcdDvdSub
  refine ⟨Int.gcdA e m * k, ?_⟩
  have hbz := Int.gcd_eq_gcd_ab e m
  have h3 : e * (Int.gcdA e m * k) + b = ((v : ZMod m).val : ℤ) + (m : ℤ) * (-(Int.gcdB e m * k)) := by
    linear_combination (-1 : ℤ) * hk + (-k) * hbz
  rw [h3, IsCoprime.add_mul_left_left_iff]
  exact Nat.isCoprime_iff_coprime.mpr hy

end ModularUnlikelyIntersections.J.IsogenyArithmetic

namespace ModularUnlikelyIntersections.J.IsogenyArithmetic

open UpperHalfPlane
open scoped MatrixGroups

theorem exists_SL_of_det_one (A : ConjugationEstimates) (h : A.det = 1) : ∃ γ : SL(2, ℤ), (γ : ConjugationEstimates) = A := ⟨⟨A, h⟩, rfl⟩

theorem smith_form_of_primitive (g : ConjugationEstimates) (hg : IsPrimitiveMatrix g) (hN : 0 < g.det) :
    ∃ γ γ' : SL(2, ℤ), g = (γ' : ConjugationEstimates) * degree4 g.det * (γ : ConjugationEstimates) := by
  set N := g.det with hDetEq8
  have hpr : ¬ (g 0 0 = 0 ∧ g 1 0 = 0) := by
    rintro ⟨h1, h2⟩
    rw [hDetEq8, Matrix.det_fin_two, h1, h2] at hN; simp at hN
  have hg0 : 0 < Int.gcd (g 0 0) (g 1 0) := by
    rcases Nat.eq_zero_or_pos (Int.gcd (g 0 0) (g 1 0)) with h | h
    · exact absurd (Int.gcd_eq_zero_iff.mp h) hpr
    · exact h
  set e : ℤ := (Int.gcd (g 0 0) (g 1 0) : ℤ) with he
  have he0 : 0 < e := by rw [he]; exact_mod_cast hg0
  obtain ⟨p', hp⟩ := Int.gcd_dvd_left (g 0 0) (g 1 0)
  obtain ⟨r', hr⟩ := Int.gcd_dvd_right (g 0 0) (g 1 0)
  rw [← he] at hp hr
  have hbz := Int.gcd_eq_gcd_ab (g 0 0) (g 1 0)
  rw [← he] at hbz
  set s := Int.gcdA (g 0 0) (g 1 0)
  set t := Int.gcdB (g 0 0) (g 1 0)
  have hB : s * p' + t * r' = 1 := by
    refine mul_left_cancel₀ he0.ne' ?_
    linear_combination (-s) * hp + (-t) * hr - hbz
  obtain ⟨bezoutMatrix, hBezoutMatrixEq⟩ := exists_SL_of_det_one !![s, t; -r', p'] (by rw [Matrix.det_fin_two_of]; linear_combination hB)
  obtain ⟨gammaA, hDetSpecA⟩ := exists_SL_of_det_one !![p', -t; r', s] (by rw [Matrix.det_fin_two_of]; linear_combination hB)
  set b := s * g 0 1 + t * g 1 1
  set d := -r' * g 0 1 + p' * g 1 1
  have hA : (bezoutMatrix : ConjugationEstimates) * g = !![e, b; 0, d] := by
    conv_lhs => rw [Matrix.eta_fin_two g]
    rw [hBezoutMatrixEq, Matrix.mul_fin_two]
    exact matrix_of_entries_eq (by linear_combination s * hp + t * hr + e * hB) rfl
      (by linear_combination (-r') * hp + p' * hr) rfl
  have hNEqMul : N = e * d := by
    have h := congrArg Matrix.det hA
    rw [Matrix.det_mul, bezoutMatrix.prop, one_mul, Matrix.det_fin_two_of] at h
    rw [hDetEq8, h]; ring
  have hDPos : 0 < d := by
    rw [hNEqMul] at hN; exact pos_of_mul_pos_right hN he0.le
  have hTriangular : IsPrimitiveMatrix (!![e, b; 0, d] : ConjugationEstimates) := hA ▸ isPrimitive_SL_mul bezoutMatrix hg
  obtain ⟨x, hx⟩ := exists_coprime_shift e b d hDPos he0 (fun k h1 h2 h3 => hTriangular k (by
    intro i j; fin_cases i <;> fin_cases j <;> simp [h1, h2, h3]))
  obtain ⟨u, s', hus⟩ := hx
  obtain ⟨gammaMatrix, hShiftMatrixEq⟩ := exists_SL_of_det_one !![x, -1; 1, 0] (by rw [Matrix.det_fin_two_of]; ring)
  obtain ⟨gammaB, hDetSpecB⟩ := exists_SL_of_det_one !![0, 1; -1, x] (by rw [Matrix.det_fin_two_of]; ring)
  obtain ⟨embed12, hCompletionMatrixEq⟩ := exists_SL_of_det_one !![e * x + b, -s'; d, u] (by rw [Matrix.det_fin_two_of]; linear_combination hus)
  obtain ⟨inversionMatrix, hInversionMatrixEq⟩ := exists_SL_of_det_one !![0, -1; 1, 0] (by rw [Matrix.det_fin_two_of]; ring)
  obtain ⟨negInversionMatrix, hNegInversionMatrixEq⟩ := exists_SL_of_det_one !![0, 1; -1, 0] (by rw [Matrix.det_fin_two_of]; ring)
  obtain ⟨T', hT'⟩ := exists_SL_of_det_one !![1, -(u * e); 0, 1] (by rw [Matrix.det_fin_two_of]; ring)
  have h1 : (gammaA : ConjugationEstimates) * (bezoutMatrix : ConjugationEstimates) = 1 := by
    rw [hDetSpecA, hBezoutMatrixEq, Matrix.mul_fin_two, Matrix.one_fin_two]
    exact matrix_of_entries_eq (by linear_combination hB) (by ring) (by ring) (by linear_combination hB)
  have h2 : (gammaMatrix : ConjugationEstimates) * (gammaB : ConjugationEstimates) = 1 := by
    rw [hShiftMatrixEq, hDetSpecB, Matrix.mul_fin_two, Matrix.one_fin_two]
    exact matrix_of_entries_eq (by ring) (by ring) (by ring) (by ring)
  have h3 : (!![e, b; 0, d] : ConjugationEstimates) * (gammaMatrix : ConjugationEstimates) =
      (embed12 : ConjugationEstimates) * ((inversionMatrix : ConjugationEstimates) * degree4 N * (negInversionMatrix : ConjugationEstimates) * (T' : ConjugationEstimates)) := by
    rw [hShiftMatrixEq, hCompletionMatrixEq, hInversionMatrixEq, hNegInversionMatrixEq, hT', degree4]
    simp only [Matrix.mul_fin_two]
    exact matrix_of_entries_eq (by ring) (by linear_combination e * hus + s' * hNEqMul) (by ring)
      (by linear_combination (-u) * hNEqMul)
  refine ⟨negInversionMatrix * T' * gammaB, gammaA * embed12 * inversionMatrix, ?_⟩
  calc g = ((gammaA : ConjugationEstimates) * (bezoutMatrix : ConjugationEstimates)) * g * ((gammaMatrix : ConjugationEstimates) * (gammaB : ConjugationEstimates)) := by
        rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
    _ = (gammaA : ConjugationEstimates) * (((bezoutMatrix : ConjugationEstimates) * g) * (gammaMatrix : ConjugationEstimates)) * (gammaB : ConjugationEstimates) := by
        simp only [Matrix.mul_assoc]
    _ = (gammaA : ConjugationEstimates) * ((embed12 : ConjugationEstimates) * ((inversionMatrix : ConjugationEstimates) * degree4 N * (negInversionMatrix : ConjugationEstimates) * (T' : ConjugationEstimates))) * (gammaB : ConjugationEstimates) := by
        rw [hA, h3]
    _ = _ := by simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]

end ModularUnlikelyIntersections.J.IsogenyArithmetic

namespace ModularUnlikelyIntersections.J.IsogenyArithmetic

theorem discriminant_neg_of_upper_root {τ : ℂ} (hτ : 0 < τ.im) {a b c : ℤ} (ha : a ≠ 0)
    (hq : (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0) : b ^ 2 - 4 * a * c < 0 := by
  have h1 : ((2 * a : ℂ) * τ + b) ^ 2 = ((b ^ 2 - 4 * a * c : ℤ) : ℂ) := by
    push_cast; linear_combination (4 * (a : ℂ)) * hq
  have hImLinear : ((2 * a : ℂ) * τ + b).im = 2 * a * τ.im := by simp [Complex.mul_im]
  have e1 : (((2 * a : ℂ) * τ + b) ^ 2).im = 0 := by rw [h1, Complex.intCast_im]
  have e2 : (((2 * a : ℂ) * τ + b) ^ 2).re = ((b ^ 2 - 4 * a * c : ℤ) : ℝ) := by
    rw [h1, Complex.intCast_re]
  rw [sq, Complex.mul_im] at e1
  rw [sq, Complex.mul_re] at e2
  have hwi : ((2 * a : ℂ) * τ + b).im ≠ 0 := by
    rw [hImLinear]; have : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    exact mul_ne_zero (mul_ne_zero two_ne_zero this) hτ.ne'
  have hwr : ((2 * a : ℂ) * τ + b).re = 0 := by
    have : 2 * ((2 * a : ℂ) * τ + b).re * ((2 * a : ℂ) * τ + b).im = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hwi
  have : ((b ^ 2 - 4 * a * c : ℤ) : ℝ) < 0 := by
    rw [← e2, hwr]; nlinarith [mul_self_pos.mpr hwi]
  exact_mod_cast this

theorem cm_self_isogeny_bound_proof : ModularUnlikelyIntersections.J.CMSelfIsogenyBound := by
  intro τ a b c κ hτ ha hq hprim hk
  have hD := discriminant_neg_of_upper_root hτ ha hq
  have hDetNe21 := cmMatrix_det a b c κ
  obtain ⟨P, hP⟩ : ∃ P, P = a * c := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = κ * κ := ⟨_, rfl⟩
  have hi : 2 ≤ (cmMatrix a b c κ).det ∧ |b ^ 2 - 4 * a * c| ≤ 4 * (cmMatrix a b c κ).det ∧
      (cmMatrix a b c κ).det ≤ |b ^ 2 - 4 * a * c| := by
    rw [abs_of_neg hD, hDetNe21]
    rcases hk with hk | hk
    · have hb : b = 2 - 2 * κ := by omega
      have e1 : b ^ 2 - 4 * a * c = 4 - 8 * κ + 4 * Q - 4 * P := by rw [hb, hP, hQ]; ring
      have e2 : κ * (κ + b) + a * c = 2 * κ - Q + P := by rw [hb, hP, hQ]; ring
      rw [e1] at hD ⊢; rw [e2]; omega
    · have hb : b = 3 - 2 * κ := by omega
      have e1 : b ^ 2 - 4 * a * c = 9 - 12 * κ + 4 * Q - 4 * P := by rw [hb, hP, hQ]; ring
      have e2 : κ * (κ + b) + a * c = 3 * κ - Q + P := by rw [hb, hP, hQ]; ring
      rw [e1] at hD ⊢; rw [e2]; omega
  refine ⟨⟨by omega, ?_⟩, ?_, ?_, hi.2.2⟩
  · simp only [cmMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast; linear_combination (-1 : ℂ) * hq
  · intro d hd
    have hTopLeft := hd 0 0; have hTopRight := hd 0 1; have hBottomLeft := hd 1 0; have hBottomRight := hd 1 1
    simp only [cmMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one] at hTopLeft hTopRight hBottomLeft hBottomRight
    refine hprim d hBottomLeft ?_ (dvd_neg.mp hTopRight)
    have := dvd_sub hBottomRight hTopLeft; rwa [add_sub_cancel_left] at this
  · rw [max_le_iff]
    constructor
    · exact_mod_cast hi.1
    · rw [div_le_iff₀ (by norm_num)]
      exact_mod_cast (by linarith [hi.2.1] : |b ^ 2 - 4 * a * c| ≤ (cmMatrix a b c κ).det * 4)

end ModularUnlikelyIntersections.J.IsogenyArithmetic

namespace ModularUnlikelyIntersections.J.IsogenyArithmetic

open UpperHalfPlane
open scoped MatrixGroups

theorem mobiusRelated_mul {g h : ConjugationEstimates} {z w u : ℂ} (h1 : IsPosDetMobiusImage g z w) (h2 : IsPosDetMobiusImage h w u) : IsPosDetMobiusImage (h * g) z u := by
  refine ⟨by rw [Matrix.det_mul]; exact mul_pos h2.1 h1.1, ?_⟩
  have e1 := h1.2; have e2 := h2.2
  simp only [Matrix.mul_apply, Fin.sum_univ_two]; push_cast
  linear_combination ((h 0 0 : ℂ) - u * (h 1 0 : ℂ)) * e1 +
    ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) * e2

theorem denom_ne_zero_of_det_ne_zero {g : ConjugationEstimates} {z : ℂ} (hz : 0 < z.im) (hDetNe21 : g.det ≠ 0) :
    (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := by
  intro h0
  have i0 := congrArg Complex.im h0
  simp at i0
  have hc : g 1 0 = 0 := by
    rcases i0 with i0 | i0
    · exact_mod_cast i0
    · linarith
  have hd : (g 1 1 : ℂ) = 0 := by rw [hc] at h0; simpa using h0
  have hd' : g 1 1 = 0 := by exact_mod_cast hd
  rw [Matrix.det_fin_two, hc, hd'] at hDetNe21; simp at hDetNe21

theorem denom_ne_zero4 {g : ConjugationEstimates} {z w : ℂ} (hz : 0 < z.im) (h : IsPosDetMobiusImage g z w) :
    (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := denom_ne_zero_of_det_ne_zero hz h.1.ne'

theorem mobiusImage_unique {g : ConjugationEstimates} {z w w' : ℂ} (hz : 0 < z.im) (h : IsPosDetMobiusImage g z w) (h' : IsPosDetMobiusImage g z w') :
    w = w' := by
  have hd := denom_ne_zero4 hz h
  have e : w * ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) = w' * ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) := by
    rw [← h.2, ← h'.2]
  exact mul_right_cancel₀ hd e

theorem mobiusRelated_SL_smul (γ : SL(2, ℤ)) (τ : ℍ) : IsPosDetMobiusImage (γ : ConjugationEstimates) τ ((γ • τ : ℍ) : ℂ) := by
  refine ⟨by rw [γ.prop]; norm_num, ?_⟩
  have hd : ((γ : ConjugationEstimates) 1 0 : ℂ) * τ + ((γ : ConjugationEstimates) 1 1 : ℂ) ≠ 0 :=
    denom_ne_zero_of_det_ne_zero τ.im_pos (by rw [γ.prop]; norm_num)
  rw [coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  rw [div_mul_cancel₀ _ hd]

theorem mobiusRelated_diag_mul (N : ℕ) (hN : 0 < N) (τ : ℂ) : IsPosDetMobiusImage (degree4 N) τ ((N : ℂ) * τ) := by
  refine ⟨by rw [det_degree_matrix]; exact_mod_cast hN, ?_⟩
  simp [degree4]

theorem jComplex_eq_j_of_upper {z : ℂ} (hz : z ∈ upperHalf) : jComplex z = jScaled ⟨z, hz⟩ := by
  unfold jComplex; rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz]

theorem j_SL_invariant (γ : SL(2, ℤ)) (τ : ℍ) : jScaled (γ • τ) = jScaled τ := (JAnalyticFacts.j_invariant_and_discriminant_transform γ τ).1

theorem entryGcd_eq_one_of_primitive {g : ConjugationEstimates} (h : IsPrimitiveMatrix g) : continuous_level_four_map g = 1 := by
  have hd : ∀ i j, (continuous_level_four_map g : ℤ) ∣ g i j := by
    intro i j; fin_cases i <;> fin_cases j
    · exact dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_left _ _)
    · exact dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)
    · exact dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _)
    · exact dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_right _ _)
  have := Int.isUnit_iff.mp (h _ hd)
  omega

theorem isogeny_of_mobius_proof : ModularUnlikelyIntersections.J.IsogenyRelatedOfMobius := by
  intro g z w hz hM
  set c0 := continuous_level_four_map g with hc0
  have hd : ∀ i j, (c0 : ℤ) ∣ g i j := by
    intro i j; fin_cases i <;> fin_cases j
    · exact dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_left _ _)
    · exact dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)
    · exact dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _)
    · exact dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_right _ _)
  have hCPos : 0 < c0 := by
    rcases Nat.eq_zero_or_pos c0 with h | h
    · exfalso
      have h0 : ∀ i j, g i j = 0 := fun i j => by
        have := hd i j; rw [h, Nat.cast_zero, zero_dvd_iff] at this; exact this
      have := hM.1; rw [Matrix.det_fin_two, h0 0 0, h0 0 1] at this; simp at this
    · exact h
  set scaledMatrix : ConjugationEstimates := Matrix.of fun i j => g i j / c0 with hg0
  have hgg : ∀ i j, g i j = c0 * scaledMatrix i j := fun i j => by
    rw [hg0, Matrix.of_apply, Int.mul_ediv_cancel' (hd i j)]
  have hDetNe21 : g.det = (c0 : ℤ) ^ 2 * scaledMatrix.det := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two, hgg 0 0, hgg 0 1, hgg 1 0, hgg 1 1]; ring
  have hCZeroNe : (c0 : ℤ) ≠ 0 := by exact_mod_cast hCPos.ne'
  have hN : g.det / (c0 : ℤ) ^ 2 = scaledMatrix.det := by
    rw [hDetNe21, Int.mul_ediv_cancel_left _ (pow_ne_zero 2 hCZeroNe)]
  have hpos : 0 < scaledMatrix.det := by
    have := hM.1; rw [hDetNe21] at this; exact pos_of_mul_pos_right this (by positivity)
  have hP0 : IsPrimitiveMatrix scaledMatrix := by
    intro k hk
    have h1 : ∀ i j, (k.natAbs * c0 : ℕ) ∣ (g i j).natAbs := fun i j => by
      rw [hgg i j, Int.natAbs_mul, mul_comm]; exact Nat.mul_dvd_mul_left _ (Int.natAbs_dvd_natAbs.mpr (hk i j))
    have h2 : k.natAbs * c0 ∣ c0 := by
      rw [hc0]; unfold continuous_level_four_map
      refine Nat.dvd_gcd ?_ ?_ <;> (rw [Int.natAbs_natCast]) <;> refine Nat.dvd_gcd ?_ ?_
      · exact h1 0 0
      · exact h1 0 1
      · exact h1 1 0
      · exact h1 1 1
    have h3 : k.natAbs ∣ 1 := by
      have := Nat.le_of_dvd hCPos h2
      have hkReal : k.natAbs ≠ 0 := by
        intro h0; rw [h0, zero_mul, zero_dvd_iff] at h2; omega
      have : k.natAbs = 1 := by nlinarith [Nat.pos_of_ne_zero hkReal]
      rw [this]
    exact Int.isUnit_iff_natAbs_eq.mpr (Nat.dvd_one.mp h3)
  have hZWRelation : IsPosDetMobiusImage scaledMatrix z w := by
    refine ⟨hpos, ?_⟩
    have e := hM.2
    rw [hgg 0 0, hgg 0 1, hgg 1 0, hgg 1 1] at e
    push_cast at e
    have hc : (c0 : ℂ) ≠ 0 := by exact_mod_cast hCPos.ne'
    refine mul_left_cancel₀ hc ?_
    linear_combination e
  obtain ⟨γ, γ', hγ⟩ := ModularUnlikelyIntersections.J.IsogenyArithmetic.smith_form_of_primitive scaledMatrix hP0 hpos
  rw [hN]
  set τ : ℍ := γ • (⟨z, hz⟩ : ℍ)
  have hn : 0 < scaledMatrix.det.toNat := by omega
  set τ' : ℍ := ⟨(scaledMatrix.det.toNat : ℂ) * τ, by
    rw [Complex.mul_im]; simp; exact mul_pos (by exact_mod_cast hn) τ.im_pos⟩
  have h1 : IsPosDetMobiusImage (γ : ConjugationEstimates) z τ := mobiusRelated_SL_smul γ ⟨z, hz⟩
  have h2 : IsPosDetMobiusImage (degree4 scaledMatrix.det) (τ : ℂ) τ' := by
    have := mobiusRelated_diag_mul _ hn τ; rw [Int.toNat_of_nonneg hpos.le] at this; exact this
  have h3 := mobiusRelated_mul (mobiusRelated_mul h1 h2) (mobiusRelated_SL_smul γ' τ')
  rw [← Matrix.mul_assoc, ← hγ] at h3
  have hw := mobiusImage_unique hz hZWRelation h3
  refine ⟨τ, τ', rfl, ?_, ?_⟩
  · rw [jComplex_eq_j_of_upper hz, j_SL_invariant]
  · rw [hw, jComplex_coe, j_SL_invariant]

end ModularUnlikelyIntersections.J.IsogenyArithmetic

namespace ModularUnlikelyIntersections.J.IsogenyArithmetic

open UpperHalfPlane
open scoped MatrixGroups

theorem pos_level_of_isogeny_related {N : ℕ} {x y : ℂ} (h : IsModularRelated N x y) : 0 < N := by
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · exact absurd (h0 ▸ h) (ModularUnlikelyIntersections.not_isModularRelated_zero x y)
  · exact h0

theorem mobiusRelated_inv_smul (γ : SL(2, ℤ)) (τ : ℍ) : IsPosDetMobiusImage ((γ⁻¹ : SL(2, ℤ)) : ConjugationEstimates) ((γ • τ : ℍ) : ℂ) τ := by
  have := mobiusRelated_SL_smul γ⁻¹ (γ • τ); rwa [inv_smul_smul] at this

theorem mobius_of_isogeny_proof (hModularP : ModularUnlikelyIntersections.P.JFiberIsOrbit) : ModularUnlikelyIntersections.J.MobiusOfIsogenyRelated := by
  intro N z w hz hw ⟨τ, τ', hτ', hx, hy⟩
  have hN := pos_level_of_isogeny_related ⟨τ, τ', hτ', hx, hy⟩
  obtain ⟨gammaMatrix, h1⟩ := hModularP τ ⟨z, hz⟩ (by rw [← hx, jComplex_eq_j_of_upper hz])
  obtain ⟨embed12, h2⟩ := hModularP τ' ⟨w, hw⟩ (by rw [← hy, jComplex_eq_j_of_upper hw])
  refine ⟨(embed12 : ConjugationEstimates) * (degree4 N * ((gammaMatrix⁻¹ : SL(2, ℤ)) : ConjugationEstimates)), ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc]; exact isPrimitive_mul_SL _ (isPrimitive_SL_mul _ (isPrimitive_diagMatrix _))
  · rw [Matrix.det_mul, Matrix.det_mul, embed12.prop, (gammaMatrix⁻¹).prop, det_degree_matrix]; ring
  · have a1 := mobiusRelated_inv_smul gammaMatrix τ
    rw [← h1] at a1
    have a2 := mobiusRelated_diag_mul N hN τ; rw [← hτ'] at a2
    have a3 := mobiusRelated_SL_smul embed12 τ'; rw [← h2] at a3
    exact mobiusRelated_mul (mobiusRelated_mul a1 a2) a3

theorem isogeny_symm_proof : ModularUnlikelyIntersections.J.IsogenyRelationSymmetric := by
  intro N x y ⟨τ, τ', hτ', hx, hy⟩
  have hN := pos_level_of_isogeny_related ⟨τ, τ', hτ', hx, hy⟩
  refine ⟨ModularGroup.S • τ', ModularGroup.S • τ, ?_, ?_, ?_⟩
  · rw [modular_S_smul, modular_S_smul]
    show (-(τ : ℂ))⁻¹ = (N : ℂ) * (-(τ' : ℂ))⁻¹
    rw [hτ']
    have : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have := τ.ne_zero
    field_simp
  · rw [hy, j_SL_invariant]
  · rw [hx, j_SL_invariant]

theorem isogeny_trans_proof (hModularP : ModularUnlikelyIntersections.P.JFiberIsOrbit) : ModularUnlikelyIntersections.J.IsogenyRelationTransitive := by
  intro N M x y w ⟨τ, hTauSpec, h1, hx, hy⟩ ⟨σ, σ1, h2, hy', hw⟩
  have hN := pos_level_of_isogeny_related ⟨τ, hTauSpec, h1, hx, hy⟩
  have hM := pos_level_of_isogeny_related ⟨σ, σ1, h2, hy', hw⟩
  obtain ⟨γ, hγ⟩ := hModularP hTauSpec σ (by rw [← hy, ← hy'])
  have a1 := mobiusRelated_diag_mul N hN τ; rw [← h1] at a1
  have a2 := mobiusRelated_SL_smul γ hTauSpec; rw [← hγ] at a2
  have a3 := mobiusRelated_diag_mul M hM σ; rw [← h2] at a3
  have := isogeny_of_mobius_proof _ _ _ τ.im_pos (mobiusRelated_mul (mobiusRelated_mul a1 a2) a3)
  rw [jComplex_coe, jComplex_coe, ← hx, ← hw] at this
  exact ⟨_, this⟩

def SatisfiesIntegerQuadratic (τ : ℂ) : Prop :=
  ∃ a b c : ℤ, a ≠ 0 ∧ (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0

theorem isQuadratic_of_mobiusRelated {g : ConjugationEstimates} {σ τ : ℂ} (hτ : 0 < τ.im) (h : IsPosDetMobiusImage g σ τ) (hq : SatisfiesIntegerQuadratic σ) : SatisfiesIntegerQuadratic τ := by
  obtain ⟨a, b, c, ha, hq⟩ := hq
  set p := g 0 0; set q := g 0 1; set r := g 1 0; set s := g 1 1
  have hσ : (p : ℂ) * σ + q = τ * (r * σ + s) := h.2
  set A := a * s ^ 2 - b * s * r + c * r ^ 2
  set B := -2 * a * s * q + b * (s * p + q * r) - 2 * c * p * r
  set C := a * q ^ 2 - b * q * p + c * p ^ 2
  have hE : (A : ℂ) * τ ^ 2 + (B : ℂ) * τ + (C : ℂ) = 0 := by
    simp only [A, B, C]; push_cast
    linear_combination (((p : ℂ) - r * τ) ^ 2) * hq +
      (-((a : ℂ) * ((s : ℂ) * τ - q + ((p : ℂ) - r * τ) * σ) + (b : ℂ) * ((p : ℂ) - r * τ))) * hσ
  have hDetNe21 : g.det ^ 2 * a = A * p ^ 2 + B * p * r + C * r ^ 2 := by
    rw [Matrix.det_fin_two]; simp only [A, B, C, p, q, r, s]; ring
  refine ⟨A, B, C, ?_, hE⟩
  intro hA
  rw [hA] at hE; simp at hE
  have one_le_I_two := congrArg Complex.im hE; simp at one_le_I_two
  have hB : B = 0 := by
    rcases one_le_I_two with one_le_I_two | one_le_I_two
    · exact_mod_cast one_le_I_two
    · linarith
  rw [hB] at hE; simp at hE
  have hC : C = 0 := by exact_mod_cast hE
  rw [hA, hB, hC] at hDetNe21
  have h0 : g.det ^ 2 * a = 0 := by simpa using hDetNe21
  rcases mul_eq_zero.mp h0 with h0 | h0
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h0) h.1.ne'
  · exact ha h0

theorem isCM_iff_quadratic_point (x : ℂ) : IsCM2 x ↔ ∃ τ : ℍ, SatisfiesIntegerQuadratic τ ∧ x = jScaled τ :=
  ⟨fun ⟨τ, a, b, c, ha, hq, hx⟩ => ⟨τ, ⟨a, b, c, ha, hq⟩, hx⟩,
    fun ⟨τ, ⟨a, b, c, ha, hq⟩, hx⟩ => ⟨τ, a, b, c, ha, hq, hx⟩⟩

theorem isQuadratic_of_j_eq (hModularP : ModularUnlikelyIntersections.P.JFiberIsOrbit) {σ τ : ℍ} (h : jScaled σ = jScaled τ) (hq : SatisfiesIntegerQuadratic σ) : SatisfiesIntegerQuadratic τ := by
  obtain ⟨γ, hγ⟩ := hModularP σ τ h
  have := mobiusRelated_SL_smul γ σ; rw [← hγ] at this
  exact isQuadratic_of_mobiusRelated τ.im_pos this hq

theorem isogeny_preserves_cm_proof (hModularP : ModularUnlikelyIntersections.P.JFiberIsOrbit) : ModularUnlikelyIntersections.J.IsogenyPreservesCM := by
  intro N x y ⟨τ, τ', hτ', hx, hy⟩
  have hN := pos_level_of_isogeny_related ⟨τ, τ', hτ', hx, hy⟩
  rw [isCM_iff_quadratic_point, isCM_iff_quadratic_point]
  constructor
  · rintro ⟨σ, hq, hσ⟩
    have cartanForm_map_one := isQuadratic_of_j_eq hModularP (hσ.symm.trans hx) hq
    have a1 := mobiusRelated_diag_mul N hN τ; rw [← hτ'] at a1
    exact ⟨τ', isQuadratic_of_mobiusRelated τ'.im_pos a1 cartanForm_map_one, hy⟩
  · rintro ⟨σ, hq, hσ⟩
    have cartanForm_map_one := isQuadratic_of_j_eq hModularP (hσ.symm.trans hy) hq
    have a1 : IsPosDetMobiusImage (!![1, 0; 0, (N : ℤ)] : ConjugationEstimates) τ' τ := by
      refine ⟨by rw [Matrix.det_fin_two_of]; simp; exact hN, ?_⟩
      simp [hτ']; ring
    exact ⟨τ, isQuadratic_of_mobiusRelated τ.im_pos a1 cartanForm_map_one, hx⟩

end ModularUnlikelyIntersections.J.IsogenyArithmetic

namespace ModularUnlikelyIntersections.J.IsogenyArithmetic

open UpperHalfPlane
open scoped MatrixGroups

theorem isUnit_of_natAbs_mul_dvd {k : ℤ} {g : ℕ} (hg : 0 < g) (h : k.natAbs * g ∣ g) : IsUnit k := by
  have h1 := Nat.le_of_dvd hg h
  have hkReal : k.natAbs ≠ 0 := by
    intro h0; rw [h0, zero_mul, zero_dvd_iff] at h; omega
  have : k.natAbs = 1 := by nlinarith [Nat.pos_of_ne_zero hkReal]
  exact Int.isUnit_iff_natAbs_eq.mpr this

theorem exists_primitive_quadratic_factor {a b c : ℤ} (ha : a ≠ 0) : ∃ a' b' c' k : ℤ, k ≠ 0 ∧ a = k * a' ∧ b = k * b' ∧
    c = k * c' ∧ ∀ d : ℤ, d ∣ a' → d ∣ b' → d ∣ c' → IsUnit d := by
  have hg : 0 < Int.gcd a (Int.gcd b c) := Int.gcd_pos_of_ne_zero_left _ ha
  obtain ⟨a', ha'⟩ := Int.gcd_dvd_left a (Int.gcd b c)
  obtain ⟨b', hb'⟩ := dvd_trans (Int.gcd_dvd_right a (Int.gcd b c)) (Int.gcd_dvd_left b c)
  obtain ⟨c', hc'⟩ := dvd_trans (Int.gcd_dvd_right a (Int.gcd b c)) (Int.gcd_dvd_right b c)
  refine ⟨a', b', c', _, by exact_mod_cast hg.ne', ha', hb', hc', ?_⟩
  intro d h1 h2 h3
  have k : ∀ {y y' : ℤ}, y = (Int.gcd a (Int.gcd b c) : ℤ) * y' → d ∣ y' →
      ((d.natAbs * Int.gcd a (Int.gcd b c) : ℕ) : ℤ) ∣ y := by
    intro y y' hy hd
    rw [hy, Nat.cast_mul, mul_comm (d.natAbs : ℤ)]
    exact mul_dvd_mul_left _ (Int.natAbs_dvd.mpr hd)
  exact isUnit_of_natAbs_mul_dvd hg (Int.dvd_gcd (k ha' h1)
    (Int.natCast_dvd_natCast.mpr (Int.dvd_gcd (k hb' h2) (k hc' h3))))

theorem cm_iff_self_isogeny_proof (hModularP : ModularUnlikelyIntersections.P.JFiberIsOrbit) : ModularUnlikelyIntersections.J.CMIffSelfIsogeny := by
  intro x
  constructor
  · rintro ⟨τ, a, b, c, ha, hq, hx⟩
    obtain ⟨a', b', c', k, hk, rfl, rfl, rfl, hp⟩ := exists_primitive_quadratic_factor (b := b) (c := c) ha
    have ha' : a' ≠ 0 := by rintro rfl; simp at ha
    have hq' : (a' : ℂ) * τ ^ 2 + (b' : ℂ) * τ + (c' : ℂ) = 0 := by
      have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      refine mul_left_cancel₀ hk' ?_
      push_cast at hq; linear_combination hq
    obtain ⟨h1, h2, h3, -⟩ := cm_self_isogeny_bound_proof τ a' b' c' ((3 - b') / 2) τ.im_pos ha' hq' hp (by omega)
    have h4 := isogeny_of_mobius_proof _ _ _ τ.im_pos h1
    rw [entryGcd_eq_one_of_primitive h2, Nat.cast_one, one_pow, Int.ediv_one, jComplex_coe, ← hx] at h4
    refine ⟨_, ?_, h4⟩
    have h5 : (2 : ℝ) ≤ ((cmMatrix a' b' c' ((3 - b') / 2)).det : ℝ) := le_trans (le_max_left _ _) h3
    have hTwoLeDet : (2 : ℤ) ≤ (cmMatrix a' b' c' ((3 - b') / 2)).det := by exact_mod_cast h5
    omega
  · rintro ⟨N, hN2, τ, τ', hτ', hx, hy⟩
    obtain ⟨γ, hγ⟩ := hModularP τ' τ (by rw [← hy, ← hx])
    have hN : 0 < N := by omega
    have a1 := mobiusRelated_diag_mul N hN τ; rw [← hτ'] at a1
    have a2 := mobiusRelated_SL_smul γ τ'; rw [← hγ] at a2
    have a3 := mobiusRelated_mul a1 a2
    have hP : IsPrimitiveMatrix ((γ : ConjugationEstimates) * degree4 N) := isPrimitive_SL_mul _ (isPrimitive_diagMatrix _)
    have hDetNe21 : ((γ : ConjugationEstimates) * degree4 N).det = N := by rw [Matrix.det_mul, γ.prop, det_degree_matrix, one_mul]
    set hm := (γ : ConjugationEstimates) * degree4 N
    have e := a3.2
    rw [isCM_iff_quadratic_point]
    refine ⟨τ, ?_, hx⟩
    by_cases hc : hm 1 0 = 0
    · exfalso
      have e' : ((hm 1 1 - hm 0 0 : ℤ) : ℂ) * τ = (hm 0 1 : ℂ) := by
        rw [hc] at e; push_cast at e ⊢; linear_combination -e
      have one_le_I_two := congrArg Complex.im e'
      rw [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.intCast_im, zero_mul,
        add_zero] at one_le_I_two
      have hd : hm 1 1 = hm 0 0 := by
        rcases mul_eq_zero.mp one_le_I_two with h | h
        · have : hm 1 1 - hm 0 0 = 0 := by exact_mod_cast h
          omega
        · exact absurd h τ.im_pos.ne'
      rw [hd, sub_self, Int.cast_zero, zero_mul] at e'
      have hb : hm 0 1 = 0 := by exact_mod_cast e'.symm
      have hu := hP (hm 0 0) (by
        intro i j; fin_cases i <;> fin_cases j <;> simp [hb, hc, hd])
      rw [Matrix.det_fin_two, hb, hc, hd] at hDetNe21
      rcases Int.isUnit_iff.mp hu with h | h <;> rw [h] at hDetNe21 <;> omega
    · exact ⟨hm 1 0, hm 1 1 - hm 0 0, -hm 0 1, hc, by push_cast; linear_combination -e⟩

theorem linearIndependent_one_upper {τ : ℂ} (hτ : 0 < τ.im) : LinearIndependent ℝ ![(1 : ℂ), τ] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have i := congrArg Complex.im hst
  simp at i
  have ht : t = 0 := by
    rcases i with i | i
    · exact i
    · linarith
  subst ht; simp at hst; exact ⟨hst, rfl⟩

theorem latticeJ_eq_of_lattice_eq {L L' : PeriodPair} (h : L.lattice = L'.lattice) : ModularUnlikelyIntersections.P.periodJInvariant L = ModularUnlikelyIntersections.P.periodJInvariant L' := by
  have hG : L.G = L'.G := by funext n; unfold PeriodPair.G; rw [h]
  unfold ModularUnlikelyIntersections.P.periodJInvariant PeriodPair.g₂ PeriodPair.g₃; rw [hG]

theorem exists_swapped_periodPair (L : PeriodPair) :
    ∃ L' : PeriodPair, L'.ω₁ = L.ω₂ ∧ L'.ω₂ = L.ω₁ ∧ L'.lattice = L.lattice := by
  refine ⟨⟨L.ω₂, L.ω₁, ?_⟩, rfl, rfl, ?_⟩
  · rw [LinearIndependent.pair_iff]
    intro s t h
    have := LinearIndependent.pair_iff.mp L.indep t s (by rw [add_comm]; exact h)
    exact ⟨this.2, this.1⟩
  · show Submodule.span ℤ {L.ω₂, L.ω₁} = Submodule.span ℤ {L.ω₁, L.ω₂}
    rw [Set.pair_comm]

theorem omega1_ne_zero3 (L : PeriodPair) : L.ω₁ ≠ 0 := by
  have := L.indep.ne_zero 0; simpa using this

theorem im_period_ratio_ne_zero (L : PeriodPair) : (L.ω₂ / L.ω₁).im ≠ 0 := by
  intro h
  have hz : ((L.ω₂ / L.ω₁).re : ℂ) = L.ω₂ / L.ω₁ := Complex.ext (by simp) (by simp [h])
  have := LinearIndependent.pair_iff.mp L.indep (L.ω₂ / L.ω₁).re (-1) (by
    rw [Complex.real_smul, hz, div_mul_cancel₀ _ (omega1_ne_zero3 L)]; simp)
  norm_num at this

theorem cm_iff_extra_endomorphism_proof (hBase43 : ModularUnlikelyIntersections.P.LatticeJProperties) : ModularUnlikelyIntersections.J.CMIffExtraLatticeEndomorphism := by
  intro x
  constructor
  · rintro ⟨τ, a, b, c, ha, hq, hx⟩
    obtain ⟨L, h1, h2⟩ : ∃ L : PeriodPair, L.ω₁ = 1 ∧ L.ω₂ = τ :=
      ⟨⟨1, τ, linearIndependent_one_upper τ.im_pos⟩, rfl, rfl⟩
    refine ⟨L, ?_, (a : ℂ) * τ, ?_, ?_⟩
    · rw [hBase43.1 L (by rw [h1, h2, div_one]; exact τ.im_pos), h1, h2, div_one, jComplex_coe, hx]
    · rintro ⟨n, hn⟩
      have one_le_I_two := congrArg Complex.im hn
      rw [Complex.intCast_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
        add_zero] at one_le_I_two
      rcases mul_eq_zero.mp one_le_I_two.symm with h | h
      · exact ha (by exact_mod_cast h)
      · exact τ.im_pos.ne' h
    · intro ω hω
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
      refine PeriodPair.mem_lattice.mpr ⟨-n * c, a * m - n * b, ?_⟩
      rw [h1, h2]; push_cast; linear_combination (-(n : ℂ)) * hq
  · rintro ⟨L, hL, β, hβ, hmul⟩
    obtain ⟨L', hLatticeEq, hj, hpos⟩ : ∃ L' : PeriodPair, L'.lattice = L.lattice ∧
        ModularUnlikelyIntersections.P.periodJInvariant L' = ModularUnlikelyIntersections.P.periodJInvariant L ∧ 0 < (L'.ω₂ / L'.ω₁).im := by
      rcases lt_trichotomy (L.ω₂ / L.ω₁).im 0 with h | h | h
      · obtain ⟨L', e1, e2, hPeriodPos⟩ := exists_swapped_periodPair L
        refine ⟨L', hPeriodPos, latticeJ_eq_of_lattice_eq hPeriodPos, ?_⟩
        rw [e1, e2, ← inv_div, Complex.inv_im]
        have : L.ω₂ / L.ω₁ ≠ 0 := fun h0 => im_period_ratio_ne_zero L (by rw [h0]; simp)
        exact div_pos (neg_pos.mpr h) (Complex.normSq_pos.mpr this)
      · exact absurd h (im_period_ratio_ne_zero L)
      · exact ⟨L, rfl, rfl, h⟩
    have hω := omega1_ne_zero3 L'
    have hOmegaRatioMul : L'.ω₂ = L'.ω₂ / L'.ω₁ * L'.ω₁ := by rw [div_mul_cancel₀ _ hω]
    have m1 := hmul _ (hLatticeEq ▸ L'.ω₁_mem_lattice); rw [← hLatticeEq] at m1
    have hMulOmegaMem := hmul _ (hLatticeEq ▸ L'.ω₂_mem_lattice); rw [← hLatticeEq] at hMulOmegaMem
    obtain ⟨m, n, e1⟩ := PeriodPair.mem_lattice.mp m1
    obtain ⟨p, q, e2⟩ := PeriodPair.mem_lattice.mp hMulOmegaMem
    set τ := L'.ω₂ / L'.ω₁
    rw [hOmegaRatioMul] at e1 e2
    have hb1 : β = m + n * τ := mul_right_cancel₀ hω (by linear_combination (-1 : ℂ) * e1)
    have hb2 : β * τ = p + q * τ := mul_right_cancel₀ hω (by linear_combination (-1 : ℂ) * e2)
    have hn : n ≠ 0 := by
      rintro rfl; exact hβ ⟨m, by rw [hb1]; simp⟩
    have hτ : ((UpperHalfPlane.ofComplex τ : ℍ) : ℂ) = τ := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos hpos]
    refine ⟨UpperHalfPlane.ofComplex τ, n, m - q, -p, hn, ?_, ?_⟩
    · rw [hτ]; push_cast; linear_combination (-τ) * hb1 + hb2
    · rw [← hL, ← hj, hBase43.1 L' hpos]; rfl

end ModularUnlikelyIntersections.J.IsogenyArithmetic

namespace ModularUnlikelyIntersections.J

theorem smith_form_primitive_spec : SmithFormOfPrimitive := IsogenyArithmetic.smith_form_of_primitive
theorem isogeny_of_mobius_spec : IsogenyRelatedOfMobius := IsogenyArithmetic.isogeny_of_mobius_proof
theorem mobius_of_isogeny_spec : MobiusOfIsogenyRelated := IsogenyArithmetic.mobius_of_isogeny_proof j_fiber_eq_orbit_holds
theorem isogeny_mobius_correspondence_spec : IsogenyMobiusCorrespondence := ⟨isogeny_of_mobius_spec, mobius_of_isogeny_spec⟩
theorem isogeny_symm_spec : IsogenyRelationSymmetric := IsogenyArithmetic.isogeny_symm_proof
theorem isogeny_trans_spec : IsogenyRelationTransitive := IsogenyArithmetic.isogeny_trans_proof j_fiber_eq_orbit_holds
theorem isogeny_preserves_cm_spec : IsogenyPreservesCM := IsogenyArithmetic.isogeny_preserves_cm_proof j_fiber_eq_orbit_holds
theorem isogeny_relation_properties_spec : IsogenyRelationProperties := ⟨isogeny_symm_spec, isogeny_trans_spec, isogeny_preserves_cm_spec⟩
theorem cm_self_isogeny_bound_spec : CMSelfIsogenyBound := IsogenyArithmetic.cm_self_isogeny_bound_proof
theorem cm_iff_self_isogeny_spec : CMIffSelfIsogeny := IsogenyArithmetic.cm_iff_self_isogeny_proof j_fiber_eq_orbit_holds
theorem cm_iff_extra_endomorphism_spec : CMIffExtraLatticeEndomorphism := IsogenyArithmetic.cm_iff_extra_endomorphism_proof latticeJ_properties_holds
theorem cm_characterizations_spec : CMCharacterizations := ⟨cm_self_isogeny_bound_spec, cm_iff_self_isogeny_spec, cm_iff_extra_endomorphism_spec⟩
theorem isogeny_arithmetic_facts_spec : hProj4 := ⟨smith_form_primitive_spec, isogeny_mobius_correspondence_spec, isogeny_relation_properties_spec, cm_characterizations_spec⟩

end ModularUnlikelyIntersections.J
