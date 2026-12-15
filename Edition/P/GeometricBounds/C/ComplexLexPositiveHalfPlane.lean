/- Reading edition
Defines lexicographic positivity on complex numbers and angles, establishes its negation
and periodic characterizations, and proves single-crossing and left-side local constancy
under rotation.
-/

import Mathlib

open Complex Filter Topology Set

namespace ArithmeticCore.MilnorWood2.RootMonodromy.LexPositiveHalfPlane

def isLexPos (u : ℂ) : Prop := 0 < u.re ∨ (u.re = 0 ∧ 0 < u.im)

private def isAngleLexPos (ψ : ℝ) : Prop := 0 < Real.cos ψ ∨ (Real.cos ψ = 0 ∧ 0 < Real.sin ψ)

theorem isLexPos_neg_iff {u : ℂ} (hu : u ≠ 0) : isLexPos (-u) ↔ ¬isLexPos u := by
  unfold isLexPos
  simp only [neg_re, neg_im, neg_pos, neg_eq_zero]
  constructor
  · rintro (h | ⟨h0, h⟩) (h' | ⟨hAtZero, h'⟩) <;> linarith
  · intro h
    rcases lt_trichotomy u.re 0 with hr | hr | hr
    · exact Or.inl hr
    · refine Or.inr ⟨hr, ?_⟩
      rcases lt_trichotomy u.im 0 with hi | hi | hi
      · exact hi
      · exact absurd (Complex.ext hr hi) hu
      · exact absurd (Or.inr ⟨hr, hi⟩) h
    · exact absurd (Or.inl hr) h

private theorem isLexPos_exp_mul_iff {v : ℂ} (hWitness : v ≠ 0) (t : ℝ) :
    isLexPos (exp (t * I) * v) ↔ isAngleLexPos (t + arg v) := by
  have hr : 0 < ‖v‖ := norm_pos_iff.2 hWitness
  have he : exp (t * I) * v = (‖v‖ : ℂ) * exp (((t + arg v : ℝ) : ℂ) * I) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I v]
    push_cast
    rw [add_mul, Complex.exp_add]
    ring
  rw [he]
  unfold isLexPos isAngleLexPos
  simp only [re_ofReal_mul, im_ofReal_mul, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im,
    mul_pos_iff_of_pos_left hr, mul_eq_zero, hr.ne', false_or]

private theorem isAngleLexPos_sub_int_mul_two_pi (ψ : ℝ) (n : ℤ) :
    isAngleLexPos (ψ - n * (2 * Real.pi)) ↔ isAngleLexPos ψ := by
  simp only [isAngleLexPos, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]

private theorem isAngleLexPos_iff_le_pi_div_two {ψ : ℝ} (h1 : -(Real.pi / 2) < ψ) (h2 : ψ ≤ Real.pi + Real.pi / 2) :
    isAngleLexPos ψ ↔ ψ ≤ Real.pi / 2 := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    rcases h2.lt_or_eq with h2 | h2
    · have := Real.cos_neg_of_pi_div_two_lt_of_lt hlt h2
      rcases h with h | ⟨h, _⟩ <;> linarith
    · subst h2
      have hc : Real.cos (Real.pi + Real.pi / 2) = 0 := by
        rw [Real.cos_add_pi_div_two]; simp
      have hs : Real.sin (Real.pi + Real.pi / 2) = -1 := by
        rw [Real.sin_add_pi_div_two]; simp
      rcases h with h | ⟨_, h⟩ <;> linarith
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl (Real.cos_pos_of_mem_Ioo ⟨h1, h⟩)
    · subst h
      exact Or.inr ⟨Real.cos_pi_div_two, by rw [Real.sin_pi_div_two]; exact one_pos⟩

private theorem exists_shift_mem_Ioc_half_pi (ψ : ℝ) :
    ∃ n : ℤ, -(Real.pi / 2) < ψ - n * (2 * Real.pi) ∧ ψ - n * (2 * Real.pi) ≤ Real.pi + Real.pi / 2 := by
  have h := toIocMod_mem_Ioc Real.two_pi_pos (-(Real.pi / 2)) ψ
  rw [← self_sub_toIocDiv_mul] at h
  exact ⟨_, h.1, by linarith [h.2]⟩

theorem not_isLexPos_of_crossing_arc {v : ℂ} (hWitness : v ≠ 0) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hca : c ≤ a + Real.pi) (ha : isLexPos (exp (a * I) * v)) (hb : ¬isLexPos (exp (b * I) * v)) :
    ¬isLexPos (exp (c * I) * v) := by
  rw [isLexPos_exp_mul_iff hWitness] at ha hb ⊢
  obtain ⟨n, h1, h2⟩ := exists_shift_mem_Ioc_half_pi (a + arg v)
  have ha' := (isAngleLexPos_sub_int_mul_two_pi (a + arg v) n).2 ha
  rw [isAngleLexPos_iff_le_pi_div_two h1 h2] at ha'
  have hb' : ¬isAngleLexPos (b + arg v - n * (2 * Real.pi)) := fun h =>
    hb ((isAngleLexPos_sub_int_mul_two_pi (b + arg v) n).1 h)
  rw [isAngleLexPos_iff_le_pi_div_two (ψ := b + arg v - n * (2 * Real.pi)) (by linarith) (by linarith)] at hb'
  intro hc
  have hc' := (isAngleLexPos_sub_int_mul_two_pi (c + arg v) n).2 hc
  rw [isAngleLexPos_iff_le_pi_div_two (ψ := c + arg v - n * (2 * Real.pi)) (by linarith) (by linarith)] at hc'
  exact hb' (by linarith)

theorem eventually_Iic_isLexPos_iff (v : ℂ) (a : ℝ) :
    ∀ᶠ b : ℝ in 𝓝[≤] a, (isLexPos (exp (b * I) * v) ↔ isLexPos (exp (a * I) * v)) := by
  rcases eq_or_ne v 0 with rfl | hWitness
  · exact Eventually.of_forall fun _ => by simp only [mul_zero]
  obtain ⟨n, h1, h2⟩ := exists_shift_mem_Ioc_half_pi (a + arg v)
  have hMainBound : ∀ ε : ℝ, 0 < ε → ε ≤ a + arg v - n * (2 * Real.pi) + Real.pi / 2 →
      (Real.pi / 2 < a + arg v - n * (2 * Real.pi) → ε ≤ a + arg v - n * (2 * Real.pi) - Real.pi / 2) →
      ∀ᶠ b : ℝ in 𝓝[≤] a, (isLexPos (exp (b * I) * v) ↔ isLexPos (exp (a * I) * v)) := by
    intro ε hε hLeOne hε2
    filter_upwards [Ioc_mem_nhdsLE (show a - ε < a by linarith)] with b hb
    rw [isLexPos_exp_mul_iff hWitness, isLexPos_exp_mul_iff hWitness, ← isAngleLexPos_sub_int_mul_two_pi (b + arg v) n,
      ← isAngleLexPos_sub_int_mul_two_pi (a + arg v) n, isAngleLexPos_iff_le_pi_div_two h1 h2,
      isAngleLexPos_iff_le_pi_div_two (ψ := b + arg v - n * (2 * Real.pi)) (by linarith [hb.1]) (by linarith [hb.2])]
    constructor
    · intro h
      by_contra h'
      push Not at h'
      linarith [hε2 h', hb.1]
    · intro h
      linarith [hb.2]
  by_cases hψ : a + arg v - n * (2 * Real.pi) ≤ Real.pi / 2
  · exact hMainBound _ (by linarith) le_rfl (fun h => absurd hψ (not_le.2 h))
  · push Not at hψ
    exact hMainBound _ (by linarith) (by linarith [Real.pi_pos]) (fun _ => le_rfl)

end ArithmeticCore.MilnorWood2.RootMonodromy.LexPositiveHalfPlane
