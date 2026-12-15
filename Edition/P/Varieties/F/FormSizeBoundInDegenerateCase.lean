/- Reading edition
Combines local integrality, form size bounds over extensions and small transforms to prove
the form size bound in the case where the parameter b vanishes.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
set_option autoImplicit false

noncomputable section
open MvPolynomial NumberField Module SmoothHypersurfaces2 SmoothHypersurfaces2.Vojta
namespace ProjectiveVarieties2.E
theorem form_size_bound_of_b_zero : DirectionsIncluded → ArithmeticToolkit → GoodModelImpliesReduction → FormSizeBoundOverExtension → ReducedFormExists → FormSizeBoundOverBase fun b _ _ => b = 0 := by
  rintro - e ⟨c₁, k₁, h₁⟩ ⟨c₂, k₂, h₂⟩ ⟨c₃, k₃, h₃⟩
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((e.addClosure _ _).2 a b).1
  have mu : ∀ {f : ℕ → ℕ}, Computable f → Computable fun σ => f σ * (1 + 1) := fun a => ((e.addClosure _ _).2 a (.const _)).2.1
  have ke := ad (ad (mu k₂) (ad (ad k₁ k₁) (.const 1))) (.const 1)
  refine ⟨_, ad (ad (mu (k₃.comp (ad .id k₂))) (ad (ad ke ke) (.const 1))) (.const 1), fun σ s N n d a b K _ _ F l a0 g hGBound M M0 o => ?_⟩
  obtain ⟨p, f⟩ := h₁ σ s N n d a b K F l a0 g
  have r : 1 ≤ finrank ℚ K := finrank_pos
  have D : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have X : (1 : ℝ) ≤ M * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le (by exact_mod_cast M0) D
  have X' : (1 : ℝ) ≤ (M * c₁ σ : ℕ) * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.mul_pos M0 p) D
  have st : ∀ (c c' : ℕ) (H : ℝ), 1 ≤ H → H ≤ rowSchedule c' (finrank ℚ K) (M * |(discr K : ℝ)|) →
      rowSchedule c (finrank ℚ K) (M * |(discr K : ℝ)| * H) ≤ rowSchedule (c * (1 + 1) + (c' + c' + 1) + 1) (finrank ℚ K) (M * |(discr K : ℝ)|) := fun c c' H H1 h => by
    have t := (e.heightBound19 c' c' _ 0 0 _ 0 r X).1
    exact ((e.heightBound19 c c _ _ 0 _ _ r (one_le_mul_of_one_le_of_one_le X H1)).2.2.1 le_rfl le_rfl ((mul_le_mul t h (by linarith) (by linarith)).trans
      (e.heightBound19 c' c' _ 0 0 _ 0 r X).2.2.2.1)).trans ((e.heightBound19 c _ _ _ 1 _ 0 r X).2.2.2.2.2.2.1 (one_mul _).ge).1
  obtain ⟨L, i₁, i₂, i₃, u, hL, hu⟩ := h₂ σ s N n d a b K F l a0 g hGBound (M * c₁ σ) (Nat.mul_pos M0 p) fun O v => by
    rw [Nat.cast_mul, map_mul] at v
    have m := (O.valuation_le_one_iff _).2 (natCast_mem O M)
    have m' := (O.valuation_le_one_iff _).2 (natCast_mem O (c₁ σ))
    exact f O (m'.antisymm (v.ge.trans (mul_le_of_le_one_left' m))) (o O (m.antisymm (v.ge.trans (mul_le_of_le_one_right' m'))))
  have H1 := X'.trans (e.heightBound19 (c₂ σ) 0 _ 0 0 _ 0 r X').1
  obtain ⟨w, hw⟩ := h₃ (σ + c₂ σ) s N n d a b K F (l.trans (Nat.le_add_right _ _)) a0 g M _ M0 H1 o
    ⟨L, i₁, i₂, i₃, u, hL.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)), hu⟩
  refine ⟨w, fun α => ⟨(hw α).1, fun ι => ((hw α).2 ι).trans (st _ _ _ H1 ?_)⟩⟩
  rw [Nat.cast_mul, mul_right_comm]
  exact st _ _ _ (by exact_mod_cast p) (e.heightBound19 0 0 _ 0 _ _ 0 r X).2.1
end ProjectiveVarieties2.E
