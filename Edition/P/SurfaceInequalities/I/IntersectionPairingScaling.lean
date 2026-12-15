/- Reading edition
Shows intersection pairings are unchanged by rescaling the second divisor and scale by the
first moment of a scale function, combining valuation class, section and height growth
facts.
-/

import P.SurfaceInequalities.V.ValuationAndCurveModelConsequences
import P.SurfaceInequalities.B.BudgetValuationArithmetic

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem intersection_scaling : IntersectionScalingReduction := by
  intro k hU hS hG L Ω K _ _ _ _ _ t x ht hx B hB D N
  have := hx.closed
  have h := k.hMoment3 ht
  refine ⟨fun N' s hs hV => (budget7.LinearlyEquivalent.right hB ⟨s, hs, fun V hO => ?_⟩ D).symm, fun ψ hψ hc => ?_⟩
  · obtain ⟨u, h1, h2⟩ := hV V hO
    rw [← budget7.generalPosition_iff_valuation_eq.1 h1, ← budget7.generalPosition_iff_valuation_eq.1 h2, map_mul]
  obtain ⟨g1, g2, -⟩ := hG L Ω t ht
  have hf : ∀ b : NormalizedPlace L t, ∃ c : Ω, b.1 c = max 1 (b.1 t) ∧ ∀ V, IsUnitBounded b.1 V →
      V.valuation (algebraMap Ω K c) = budget7.divisorValue (eval2 K t) V := fun b => by
    have e : ∀ V : ValuationSubring K, budget7.divisorValue (eval2 K t) V = max 1 (V.valuation (algebraMap Ω K t)) := fun V => by
      rw [eval2, budget7.budget_closure_eq_sup (Function.ne_iff.2 ⟨0, by simp⟩)]
      simp [Finset.univ_fin2]
    rcases le_total (b.1 t) 1 with h1 | h1
    · exact ⟨1, by simp [h1], fun V hV => by simpa [e] using hV t h1⟩
    · have h0 : t ≠ 0 := fun h0 => by simp [h0] at h1
      refine ⟨t, by simp [h1], fun V hV => ?_⟩
      have := (V.valuation_le_one_iff _).2 (hV t⁻¹ (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h1))
      rw [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using h0))] at this
      rw [e, max_eq_right this]
  have hPowEq : ∀ (p : ℤ) (E : RationalDivisor K) V, budget7.divisorValue ((p : ℚ) • E) V = budget7.divisorValue E V ^ p := fun p E V => by
    obtain ⟨n, rfl | rfl⟩ := p.eq_nat_or_neg <;> simp [budget7.budget_neg, budget7.budget_nsmul]
  have hPositive : ∀ p q : ℤ, 0 < p * mean2 ψ + q → Vojta L Ω ((p : ℚ) • N + (q : ℚ) • eval2 K t) := fun p q hpq => by
    have s1 := h.map₂ (fun a _ => p * a) _ _ (by simp) hψ hψ
    have s2 := h.map₂ (fun a _ => -q * a) _ _ (by simp) g1 g1
    obtain ⟨a, ha, h1⟩ := hS L Ω t ht _ (h.map₂ (· + ·) _ _ (by simp) s1 s2) (by
      have e := h.linear2.add _ _ s1 s2
      have e1 := h.linear2.smul p _ hψ
      have e2 := h.linear2.smul (-q) _ g1
      rw [g2] at e2
      exact hpq.trans_eq (e.trans (congrArg₂ _ e1 (e2.trans (by ring)))).symm)
    refine budget7.effective_iff_exists_valuation_le.2 ⟨algebraMap Ω K a, by simpa using ha, fun V hO => ?_⟩
    obtain ⟨b, hb⟩ := (hU L Ω t ht K V).1.1 hO
    obtain ⟨c, c1, c2⟩ := hc b
    obtain ⟨d, d1, d2⟩ := hf b
    have c0 : c ≠ 0 := by simpa using budget7.ne_zero_of_realizes (c2 V hb)
    have d0 : d ≠ 0 := (map_ne_zero b.1).1 (d1 ▸ (zero_lt_one.trans_le (le_max_left _ _)).ne')
    have e0 := mul_ne_zero (zpow_ne_zero p c0) (zpow_ne_zero q d0)
    have := (V.valuation_le_one_iff _).2 (hb (a / (c ^ p * d ^ q)) (by
      rw [map_div₀, div_le_one (pos_iff_ne_zero.2 ((map_ne_zero _).2 e0)),
        ← negLog_le_iff ((map_ne_zero _).2 e0) ((map_ne_zero _).2 ha), map_mul, map_zpow₀, map_zpow₀,
        neg_log_mul (zpow_ne_zero _ ((map_ne_zero _).2 c0)) (zpow_ne_zero _ ((map_ne_zero _).2 d0)), neg_log_zpow, neg_log_zpow,
        c1, d1]
      linarith [h1 b]))
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero _).2 e0)))] at this
    simpa [budget7.divisorValue_add, hPowEq, ← d2 V hb, ← budget7.generalPosition_iff_valuation_eq.1 (c2 V hb)] using this
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D D' a a' => simp [a, a', mul_add]
  | single T r =>
    have key : ∀ p q : ℤ, 0 < p * mean2 ψ + q →
        0 ≤ p * B (Finsupp.single T 1) N + q * B (Finsupp.single T 1) (eval2 K t) := fun p q hpq => by
      simpa [Rat.smul_def] using hB.hNonneg61 T _ (hPositive p q hpq)
    rw [← mul_one r, ← smul_eq_mul r, ← Finsupp.smul_single, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      Rat.smul_def, Rat.smul_def, mul_left_comm]
    congr 1
    generalize B (Finsupp.single T 1) N = α at key
    generalize B (Finsupp.single T 1) (eval2 K t) = β at key
    have hβ : 0 ≤ β := by simpa using key 0 1 (by simp)
    have two : ∀ e : ℤ, e * (mean2 ψ * β) ≤ e * α := fun e => le_of_forall_pos_le_add fun ε hε => by
      obtain ⟨q, hqLower, hqUpper⟩ := exists_rat_btwn (sub_lt_self (e * mean2 ψ) (div_pos hε (add_pos_of_nonneg_of_pos hβ one_pos)))
      have hd : (0 : ℝ) < q.den := Nat.cast_pos.2 q.den_pos
      have hq : (q.num : ℝ) = q * q.den := by exact_mod_cast (Rat.mul_den_eq_num q).symm
      have h1 := key (q.den * e) (-q.num) (by push_cast; rw [hq]; nlinarith)
      push_cast at h1
      rw [hq] at h1
      have h2 : 0 ≤ e * α - q * β := le_of_mul_le_mul_left (a := (q.den : ℝ)) (by linarith) hd
      have h3 : ε / (β + 1) * β ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith
      nlinarith
    have h1 := two 1
    have h2 := two (-1)
    push_cast at h1 h2
    linarith

end ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness
