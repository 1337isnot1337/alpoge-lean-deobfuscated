/- Reading edition
Derives index-type inequalities from the bilinear form axioms, including nonnegativity and
subadditivity of the discriminant quadratic, via expansion and a Cauchy–Schwarz argument
over rationals.
-/

import P.SurfaceInequalities.I.InequalityParameterPropositions

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.AuxiliaryCoordinates2

open Module

namespace index

variable {N : Type} [AddCommGroup N] [Module ℚ N]

lemma bilin_smul_left (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (r : ℚ) (x y : N) :
    B (r • x) y = (r : ℝ) * B x y := by
  rw [map_smul, LinearMap.smul_apply, Rat.smul_def]

lemma smul_right2 (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (r : ℚ) (x y : N) :
    B x (r • y) = (r : ℝ) * B x y := by
  rw [map_smul, Rat.smul_def]

lemma bilin_add_smul_right (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (r : ℚ) (z x y : N) :
    B z (x + r • y) = B z x + (r : ℝ) * B z y := by
  rw [map_add, smul_right2]

lemma quadratic_add_smul_expand (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (hs : ∀ D D', B D D' = B D' D) (r : ℚ) (x y : N) :
    B (x + r • y) (x + r • y) = B x x + 2 * (r : ℝ) * B x y + (r : ℝ) ^ 2 * B y y := by
  simp only [map_add, LinearMap.add_apply, bilin_smul_left, smul_right2]
  rw [hs y x]
  ring

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] (Z : IntersectionData K W N)

lemma pairing_f_H_pos (hDataZ : Z.BoxEstimates) : 0 < Z.B Z.f Z.H := by
  rcases hDataZ.coordinateForm.2.lt_or_eq with h | h
  · exact h
  · have := hDataZ.neg_def_on_orth Z.H h.symm
    linarith [hDataZ.coordinateForm.1]

lemma index_inequality_shifted (hDataZ : Z.BoxEstimates) (s : ℝ) (hs : 0 ≤ s) (D : N) :
    (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * Z.B D D ≤ (Z.B Z.H D + s * Z.B Z.f D) ^ 2 := by
  have he := pairing_f_H_pos Z hDataZ
  obtain ⟨t, ht⟩ := hDataZ.rat D
  obtain ⟨p, hp⟩ := hDataZ.rat Z.H
  have hp0 : (p : ℝ) ≠ 0 := by rw [← hp]; exact he.ne'
  set r : ℚ := t / p with hr
  have hCastTEq : (t : ℝ) = (r : ℝ) * p := by
    rw [hr, Rat.cast_div]; field_simp
  have hf : Z.B Z.f (D + (-r) • Z.H) = 0 := by
    rw [bilin_add_smul_right, ht, hp, hCastTEq]; push_cast; ring
  have ha := hDataZ.neg_def_on_orth _ hf
  rw [quadratic_add_smul_expand Z.B hDataZ.symm] at ha
  have hb := bilin_add_smul_right Z.B (-r) Z.H D Z.H
  rw [hDataZ.symm D Z.H] at ha
  rw [ht, hCastTEq, ← hp]
  push_cast at ha
  have hh : 0 ≤ Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H := by nlinarith [hDataZ.coordinateForm.1]
  nlinarith [sq_nonneg (Z.B Z.H D - r * Z.B Z.H Z.H - r * s * Z.B Z.f Z.H),
    mul_nonneg hh (by linarith : 0 ≤ -(Z.B D D + 2 * (-(r : ℝ)) * Z.B Z.H D
      + (-(r : ℝ)) ^ 2 * Z.B Z.H Z.H))]

lemma pos_pairing_of_positive_cone (hDataZ : Z.BoxEstimates) (P D : N) (hP : 0 < Z.B P P) (hfP : 0 < Z.B Z.f P)
    (hD : 0 < Z.B D D) (hPairNonneg2 : 0 ≤ Z.B P D) : 0 < Z.B Z.f D := by
  obtain ⟨t, ht⟩ := hDataZ.rat D
  obtain ⟨p, hp⟩ := hDataZ.rat P
  rcases lt_trichotomy (Z.B Z.f D) 0 with h | h | h
  · have hp0 : (p : ℝ) ≠ 0 := by rw [← hp]; exact hfP.ne'
    set r : ℚ := -t / p with hr
    have hrp : (r : ℝ) * p = -t := by rw [hr, Rat.cast_div]; field_simp; push_cast; ring
    have hr0 : 0 < (r : ℝ) := by
      rw [hr, Rat.cast_div]; push_cast
      exact div_pos (by rw [← ht]; linarith) (by rw [← hp]; exact hfP)
    have hf : Z.B Z.f (D + r • P) = 0 := by
      rw [bilin_add_smul_right, ht, hp]; linarith
    have hE := hDataZ.neg_def_on_orth _ hf
    rw [quadratic_add_smul_expand Z.B hDataZ.symm, hDataZ.symm D P] at hE
    nlinarith [mul_pos hr0 hr0, mul_nonneg hr0.le hPairNonneg2]
  · have := hDataZ.neg_def_on_orth D h
    linarith
  · exact h

lemma discriminant_nonneg (hDataZ : Z.BoxEstimates) (D : N) : 0 ≤ q Z D := by
  have := index_inequality_shifted Z hDataZ 0 le_rfl D
  unfold q
  simp only [mul_zero, zero_mul, add_zero] at this
  linarith

def coordinateForm (x y : N) : ℝ := Z.B Z.H x * Z.B Z.H y - Z.B Z.H Z.H * Z.B x y

lemma quadratic_add_smul_expand2 (hDataZ : Z.BoxEstimates) (r : ℚ) (x y : N) :
    q Z (x + r • y) = q Z y * ((r : ℝ) * r) + 2 * coordinateForm Z x y * r + q Z x := by
  unfold q coordinateForm
  rw [quadratic_add_smul_expand Z.B hDataZ.symm, bilin_add_smul_right]
  ring

lemma cauchy_schwarz_index (hDataZ : Z.BoxEstimates) (x y : N) : coordinateForm Z x y ^ 2 ≤ q Z x * q Z y := by
  have key : ∀ r : ℝ, 0 ≤ q Z y * (r * r) + 2 * coordinateForm Z x y * r + q Z x := by
    intro r
    refine Rat.denseRange_cast.induction_on r ?_ ?_
    · exact isClosed_le continuous_const (by fun_prop)
    · intro a
      rw [← quadratic_add_smul_expand2 Z hDataZ]
      exact discriminant_nonneg Z hDataZ _
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith

lemma discriminant_add_le (hDataZ : Z.BoxEstimates) (x y : N) (u v : ℝ) (hu : 0 ≤ u) (hWitness : 0 ≤ v)
    (hx : q Z x ≤ u ^ 2) (hy : q Z y ≤ v ^ 2) : q Z (x + y) ≤ (u + v) ^ 2 := by
  have e := quadratic_add_smul_expand2 Z hDataZ 1 x y
  simp only [one_smul, Rat.cast_one, mul_one] at e
  have hc := cauchy_schwarz_index Z hDataZ x y
  have hxy : q Z x * q Z y ≤ u ^ 2 * v ^ 2 :=
    mul_le_mul hx hy (discriminant_nonneg Z hDataZ y) (sq_nonneg u)
  have huv : 0 ≤ u * v := mul_nonneg hu hWitness
  have hb : coordinateForm Z x y ≤ u * v := by
    rcases le_or_gt (coordinateForm Z x y) (u * v) with h | h
    · exact h
    · nlinarith
  rw [e]
  nlinarith

lemma quadratic_sum_le_sq_sum (hDataZ : Z.BoxEstimates) : ∀ (m : ℕ) (D : Fin m → N) (b : Fin m → ℝ),
    (∀ i, 0 ≤ b i ∧ q Z (D i) ≤ b i ^ 2) → q Z (∑ i, D i) ≤ (∑ i, b i) ^ 2 := by
  intro m
  induction m with
  | zero => intro D b _; simp [q]
  | succ m ih =>
    intro D b hb
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    exact discriminant_add_le Z hDataZ _ _ _ _ (hb 0).1
      (Finset.sum_nonneg fun i _ => (hb i.succ).1) (hb 0).2
      (ih (fun i => D i.succ) (fun i => b i.succ) fun i => hb i.succ)

end index

theorem index : IndexTheoremStatement := by
  intro K W N _ _ _ _ _ Z hDataZ
  exact ⟨index.pairing_f_H_pos Z hDataZ, index.index_inequality_shifted Z hDataZ, index.pos_pairing_of_positive_cone Z hDataZ, index.quadratic_sum_le_sq_sum Z hDataZ⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.AuxiliaryCoordinates2
