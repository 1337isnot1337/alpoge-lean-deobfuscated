/- Reading edition
Shows that dilation by a positive integer multiplies the q-expansion pole bound by that
integer and inserts zero coefficients at indices it does not divide.
-/

module
public import P.Consequences.F.FrickeSeriesAndCoefficientSubgroups

@[expose] public section
namespace ArithmeticResults

open UpperHalfPlane
open scoped Manifold

private lemma coe_hecke_action_none {l : ℕ} (hl : 0 < l) (τ : ℍ) :
    (heckeAction l none τ : ℂ) = (l : ℂ) * τ := by
  have hMapAux4 : 0 < ((l : ℂ) * τ).im := by
    rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos (by exact_mod_cast hl) τ.im_pos
  simp only [heckeAction]
  rw [ofComplex_apply_of_im_pos hMapAux4]

private lemma mdiff_hecke_action_none {l : ℕ} (hl : 0 < l) :
    MDiff (heckeAction l none) := by
  intro τ
  have hMapAux4 : 0 < ((l : ℂ) * τ).im := by
    rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos (by exact_mod_cast hl) τ.im_pos
  have hmul : MDiff fun σ : ℍ => (l : ℂ) * σ := by
    rw [mdifferentiable_iff]
    exact (differentiable_id.const_mul (l : ℂ)).differentiableOn.congr fun z hz => by
      simp [ofComplex_apply_of_im_pos hz]
  exact (mdifferentiableAt_ofComplex hMapAux4).comp τ (hmul τ)

private lemma q_param_nat_mul (N l : ℕ) (z : ℂ) :
    Function.Periodic.qParam N ((l : ℂ) * z) = Function.Periodic.qParam N z ^ l := by
  simp only [Function.Periodic.qParam]
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem HasShiftedQExpansion2.hecke_action_none {N A l : ℕ} (hl : 0 < l) {f : ℍ → ℂ} {β : ℕ → ℂ}
    (h : HasShiftedQExpansion2 N A f β) :
    HasShiftedQExpansion2 N (l * A) (fun τ => f (heckeAction l none τ)) fun n =>
      if l ∣ n then β (n / l) else 0 := by
  refine ⟨fun τ => (h.1 _).comp τ (mdiff_hecke_action_none hl τ), fun τ => ?_⟩
  have hs := h.2 (heckeAction l none τ)
  rw [coe_hecke_action_none hl, q_param_nat_mul] at hs
  have hinj : Function.Injective fun m : ℕ => l * m := fun a b hab =>
    Nat.eq_of_mul_eq_mul_left hl hab
  rw [← hinj.hasSum_iff]
  · rw [pow_mul]
    convert hs using 1
    funext m
    simp [Function.comp, Nat.mul_div_cancel_left m hl, pow_mul]
  · intro n hn
    have : ¬ l ∣ n := fun ⟨m, hm⟩ => hn ⟨m, hm.symm⟩
    simp [this]

theorem HasQExpansionIn.hecke_action_none {N l : ℕ} (hl : 0 < l) {I : AddSubgroup ℂ} {f : ℍ → ℂ}
    (h : HasQExpansionIn N I f) : HasQExpansionIn N I fun τ => f (heckeAction l none τ) := by
  obtain ⟨A, β, hβ, hA⟩ := h
  refine ⟨l * A, _, fun n => ?_, hA.hecke_action_none hl⟩
  split_ifs
  · exact hβ _
  · exact I.zero_mem

end ArithmeticResults
