/- Reading edition
Transfers computability of a growth function on naturals to auxiliary tuple functions and
derives the stated growth bound for computable functions satisfying the given condition.
-/

import P.SurfaceInequalities.B.BmyEffectiveInputStatements

noncomputable section

namespace ArithmeticCore.Vojta

open BogomolovMiyaokaYauTheory BogomolovMiyaokaYauTheory.Inputs NumberField MvPolynomial Module ArithmeticCore.V.Vojta

theorem computable_growth_bound_holds : ComputableTangentReduction := by
  classical
  intro G hG h
  have hShiftG : ShiftChainCondition G := .of_computable hG
  have tg : ShiftChainCondition fun p : ℕ × ℕ × ℕ × RealWithInverse => G (sz p) := hShiftG.comp ShiftChainCondition.id'.size
  refine ⟨fun p => G (sz p) + 2 ^ G (sz p), tg.add ((ShiftChainCondition.const 2).pow tg), fun ι _ A d ε hε a hA => ?_⟩
  obtain ⟨k, hkEq⟩ : ∃ k : ℕ, k = sz (ofReal2 ε) := ⟨_, rfl⟩
  have hk : 1 / ((k : ℝ) + 1) < ε := by
    have h1 : ε⁻¹ ≤ (sz ε⁻¹ : ℕ) := (le_abs_self _).trans (abs_le_sz _)
    have h2 : ((sz ε⁻¹ : ℕ) : ℝ) ≤ k := by
      rw [hkEq]
      exact_mod_cast Nat.le_add_left _ _
    rw [one_div]
    exact inv_lt_of_inv_lt₀ hε (by linarith)
  obtain ⟨g, hgd⟩ : ∃ g : ℕ, g = sz (Fintype.card ι, d, a, ofReal2 ε) := ⟨_, rfl⟩
  have hg : g = Fintype.card ι + (d + (a + k)) := by rw [hgd, hkEq]; rfl
  refine ⟨fun n => (finite_bounded_polynomials3 (G g) n).toFinset.erase 0, fun n => Finset.notMem_erase _ _, fun n p hp => ?_, ?_⟩
  · have hb : Bounded2 (G g) p := (finite_bounded_polynomials3 (G g) n).mem_toFinset.1 (Finset.mem_erase.1 hp).2
    beta_reduce
    rw [← hgd]
    exact Nat.add_le_add hb.1 hb.2
  intro E _ _ x hd hx
  obtain ⟨s, -, u, h1, h2, h3, h4, h5⟩ := h g ι E x (by omega) (by omega) hx
  refine ⟨s, u, fun a p hp => h1 a p ?_, fun n hn T => (h2 n (by omega) T).imp_left ?_, h3, fun v a l => ?_, h5⟩
  · have := hA p hp
    unfold polynomialSize3 at this
    have h2 : g < 2 ^ g := Nat.lt_two_pow_self
    exact ⟨by omega, by omega⟩
  · rintro ⟨p, h0, hb, hz⟩
    exact ⟨p, Finset.mem_erase.2 ⟨h0, (Set.Finite.mem_toFinset _).2 hb⟩, hz⟩
  · refine (h4 v a l).trans (Real.exp_le_exp.2 ?_)
    have hf : (1 : ℝ) ≤ finrank ℚ E := by exact_mod_cast finrank_pos
    have hn : ∀ l, 0 ≤ Height.logHeight₁ (x l) := fun l => Height.zero_le_logHeight₁ _
    have hs : ∑ l, Height.logHeight₁ (x l) / finrank ℚ E ≤ ∑ l, Height.logHeight₁ (x l) :=
      Finset.sum_le_sum fun l _ => div_le_self (hn l) hf
    have hs0 : 0 ≤ ∑ l, Height.logHeight₁ (x l) := Finset.sum_nonneg fun l _ => hn l
    have hkLeG : (k : ℝ) ≤ g := by exact_mod_cast (by omega : k ≤ g)
    have he : 1 / ((g : ℝ) + 1) ≤ ε := (one_div_le_one_div_of_le (by positivity) (by linarith)).trans hk.le
    calc _ ≤ (∑ l, Height.logHeight₁ (x l)) / (g + 1) := by gcongr
      _ = 1 / ((g : ℝ) + 1) * ∑ l, Height.logHeight₁ (x l) := by ring
      _ ≤ _ := by gcongr

end ArithmeticCore.Vojta
