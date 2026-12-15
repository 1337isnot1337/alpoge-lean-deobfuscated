/- Reading edition
Combines discriminant and size estimates with global good models and integral coefficient
bounds to derive the Szpiro-type inequality from local equivalence of heights.
-/

import P.Varieties.E.EquationAndFormLawImplications

set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField
namespace ProjectiveVarieties2
namespace SzpiroBoundAux
theorem bound_le_exp_log_pow {D P : ℝ} {t c₁ c₂ k : ℕ} (d : 1 ≤ D) (p : 1 ≤ P) (h : (t : ℝ) ≤ c₁ * D ^ c₁) (hk : c₂ + (c₁ + c₁ + 1) * c₂ ≤ k) :
    c₂ * (t * P * D) ^ c₂ ≤ Real.exp (1 + Real.log P + Real.log D) ^ k := by
  rw [Real.exp_add, Real.exp_add, Real.exp_log (one_pos.trans_le p), Real.exp_log (one_pos.trans_le d), mul_assoc, mul_assoc]
  have e := Real.add_one_le_exp 1
  have a : D ≤ P * D := le_mul_of_one_le_left (by linarith) p
  have b : 2 * (P * D) ≤ Real.exp 1 * (P * D) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  generalize Real.exp 1 * (P * D) = E at b ⊢
  generalize P * D = Q at a b ⊢
  have n : ∀ m : ℕ, (m : ℝ) ≤ E ^ m := fun m =>
    (show (m : ℝ) ≤ 2 ^ m by exact_mod_cast Nat.lt_two_pow_self.le).trans (pow_le_pow_left₀ two_pos.le (by linarith) m)
  have hENonneg : 0 ≤ E := by linarith
  have hDNonneg : 0 ≤ D := by linarith
  have hQNonneg : 0 ≤ Q := by linarith
  have x : t * Q ≤ E ^ (c₁ + c₁ + 1) := by
    rw [pow_succ, pow_add]
    exact mul_le_mul (h.trans (mul_le_mul (n _) (pow_le_pow_left₀ hDNonneg (by linarith) _) (by positivity) (by positivity))) (by linarith) hQNonneg
      (by positivity)
  refine le_trans ?_ (pow_le_pow_right₀ (by linarith) hk)
  rw [pow_add, pow_mul]
  exact mul_le_mul (n _) (pow_le_pow_left₀ (by positivity) x _) (by positivity) (by positivity)
end SzpiroBoundAux

theorem height_bound_of_local_equivalence : FormLaws → SmoothHypersurfaces2.SizeHeightComparison → NiceFormInvariance → IdealFromAlternatingForm → GlobalGoodModelExists → ∀ a b, 0 < a → IntegralCoefficientBound a b → Szpiro2 a b := by
  intro B sh hGlConj hCastInt gb a b a0 hDomainMul N n d r
  choose c₁ h₁ using fun s => gb s N n d a b r a0
  choose c₂ h₂ using fun s => hDomainMul s N n d r
  refine ⟨r * (∑ s ∈ Finset.range (SmoothHypersurfaces2.degreeMonomials N d).card, (c₂ s + (c₁ s + c₁ s + 1) * c₂ s) : ℕ), fun K _ _ hr S I h ln hSProp => ?_⟩
  have nz : ∀ v ∈ S, Ideal.absNorm v.asIdeal ≠ 0 := fun v _ => mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot
  have P0 : 0 < ∏ v ∈ S, Ideal.absNorm v.asIdeal := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.2 nz)
  have hOneLeProd : (1 : ℝ) ≤ (∏ v ∈ S, Ideal.absNorm v.asIdeal : ℕ) := Nat.one_le_cast.2 P0
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hLogSum : ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) = Real.log (∏ v ∈ S, Ideal.absNorm v.asIdeal : ℕ) := by
    rw [Nat.cast_prod, Real.log_prod]
    exact fun v hvMem => Nat.cast_ne_zero.2 (nz v hvMem)
  have hLogNonneg := add_nonneg (add_nonneg zero_le_one (Real.log_nonneg hOneLeProd)) (Real.log_nonneg D1)
  rw [hLogSum]
  rcases hCastInt N n d a b K I a0 h ln with z | ⟨s, hs, F, hFSpec16, rfl⟩
  · refine ⟨1, {g | g ∈ I ∧ g.IsHomogeneous d}, by rw [(B.move N K I 1).1]; exact h.cut, fun f hf => ⟨hf.2, fun α => ?_⟩⟩
    obtain rfl : f = 0 := z.le hf.1
    exact Height.logHeight₁_zero.trans_le (mul_nonneg (by positivity) hLogNonneg)
  obtain ⟨u, g, t, t0, ht, fl⟩ := h₁ s K hr S F hFSpec16 h hSProp
  obtain ⟨g1, e1⟩ := ((hGlConj s N n d a b K F).1 hFSpec16).1 g
  obtain ⟨g2, e2⟩ := ((hGlConj s N n d a b K _).1 g1).2.1 u
  obtain ⟨g', hg⟩ := h₂ s K hr _ _ (mul_pos t0 P0) g2 fl
  obtain ⟨hgLeft, hgRight⟩ := ((hGlConj s N n d a b K _).1 g2).1 g'
  rw [e2, e1, (B.move N K _ g).2.2.1] at hgRight
  obtain ⟨e, -, he⟩ := (B.components3 s N d).1
  refine ⟨g * g', Set.range (components3 d (linearSubst4 g'.val (C (u : K) * linearSubst4 g.val F))), fun f => by rw [← hgRight]; exact Iff.rfl, ?_⟩
  rintro _ ⟨β, rfl⟩
  refine ⟨hgLeft.nice.1.1 β, fun α => ?_⟩
  have nb := SzpiroBoundAux.bound_le_exp_log_pow D1 hOneLeProd ht (Finset.single_le_sum (f := fun s => c₂ s + (c₁ s + c₁ s + 1) * c₂ s) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 hs))
  rw [← Nat.cast_mul] at nb
  have := (sh K _).2.1 _ (one_le_pow₀ (Real.one_le_exp hLogNonneg)) ⟨(hg (e β α)).1, fun ι => ((hg (e β α)).2 ι).trans nb⟩
  rwa [hr, Real.log_pow, Real.log_exp, ← mul_assoc, ← he] at this
end ProjectiveVarieties2
