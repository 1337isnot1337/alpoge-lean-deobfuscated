/- Reading edition
Uses existence of models with prescribed periods and a smallness constant to build a
computable bound linear in the second parameter, assembling the stated model estimate.
-/

import P.SurfaceInequalities.B.BmyEffectiveInputStatements

noncomputable section

namespace ArithmeticCore.Vojta

open BogomolovMiyaokaYauTheory BogomolovMiyaokaYauTheory.TangentFrame
open Module ValuedFunctionFields NumberField Coordinates4 Polynomial Val
open scoped NNReal Classical

theorem period_model_bound_holds : GrowthParameterReduction := by
  intro pl V hF cg existsModel lm ⟨c₁, hc1Cont, hc₁⟩
  refine ⟨fun p => c₁ p.1 * (p.2 + 2), by fun_prop, fun d J => ?_⟩
  obtain ⟨A, eA, hA, hp⟩ := hc₁ d
  refine ⟨A * (J + 2), by rw [eA], by positivity, ?_⟩
  clear eA hc₁
  intro F K _ _ _ _ _ _ n C hd P X s r N g n₀ n₁ b u η B e S ν hLogNonneg hmo hgen hg h₀ h₁ hodd hLogHeightRat ⟨κ, hκ, hPosBounds, hValPos⟩ hS
  have hL := (pl.plain F).2.2.2.1
  have hB : 0 ≤ B := by simpa using hPosBounds ∅
  have hn : 0 ≤ ∑ l ∈ S, logAbsNorm l := Finset.sum_nonneg fun l _ => (P.log_abs_norm_pos5 l).le
  have hNonneg : 0 ≤ (J : ℝ) * (B + logAbsDiscriminant2 F + 1) := by positivity
  have hJ' : 0 ≤ (J : ℝ) * ∑ l ∈ S, logAbsNorm l := by positivity
  have h4 : ∃ q : F, q ≠ 0 ∧ ht (fun _ : Fin g => up q) ≤ A * (J + 2) * (B + ∑ l ∈ S, logAbsNorm l + logAbsDiscriminant2 F + 1) ∧
      ∀ l ∈ S, l q = l (P.π l) := by
    obtain ⟨z, hz, hz'⟩ := hp F hd Unit S (fun l _ => P.π l) logAbsNorm fun l _ =>
      ⟨(P.log_abs_norm_pos5 l).le, fun _ => (P.place_uniformizer_lt_one l).le.trans (Real.one_le_exp (P.log_abs_norm_pos5 l).le)⟩
    have hHeightLe47 : ht (fun x => up (z x)) ≤ A * (J + 2) * (B + ∑ l ∈ S, logAbsNorm l + logAbsDiscriminant2 F + 1) := by
      refine hz'.trans ?_
      rw [Finset.sum_add_distrib, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hA
    have h5 : ∀ l ∈ S, l (z ()) = l (P.π l) := fun l hl => by
      have hzBound11 := hz l hl ()
      rw [← P.size] at hzBound11
      have y2 := l.add_le (z () - P.π l) (P.π l)
      have hAddLe := l.add_le (z ()) (P.π l - z ())
      have hSymm : l (P.π l - z ()) = l (z () - P.π l) := l.1.map_sub _ _
      rw [sub_add_cancel, max_eq_right hzBound11.le] at y2
      rw [add_sub_cancel, hSymm] at hAddLe
      exact le_antisymm y2 ((le_max_iff.1 hAddLe).resolve_right hzBound11.not_ge)
    by_cases h0 : z () = 0
    · refine ⟨1, one_ne_zero, (pl.part.1 _ _ _ _ fun j => by simp).2.trans hHeightLe47, fun l hl => ?_⟩
      have := h5 l hl
      rw [h0, map_zero] at this
      exact (this.not_lt (P.place_uniformizer_pos l)).elim
    · exact ⟨z (), h0, (pl.part.1 Unit (Fin g) (fun x => up (z x)) (fun _ => up (z ()))
        fun j => .inr (.inr ⟨(), rfl⟩)).2.trans hHeightLe47, h5⟩
  obtain ⟨q, hq, hq', hq''⟩ := h4
  have h1 : ∀ l, ∃ c₀ : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F, l ∈ S → (∀ w i j, l (c₀ w i j) ≤ Real.exp (κ l)) ∧
      ∀ c : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F,
        (∀ w i j, l (c w i j - c₀ w i j) < Real.exp (-(κ l + (J + 1 : ℕ) * logAbsNorm l))) →
          (∀ w ∈ auxiliaryWeights n₀ n₁, (c w).det ≠ 0) ∧ ∀ v β, IsCompatible6 v l → ⇑v = Val.valuationReal β →
            Good β X b (auxiliaryWeights n₀ n₁) (changeBasisFamily e c) (ν l).ν ∧ ValuationSeparation2 v X n₀ n₁ (changeBasisFamily e c) (up q) (ν l).ν (ν l).m 0 := fun l => by
    by_cases hl : l ∈ S
    swap
    · exact ⟨0, fun h => (hl h).elim⟩
    obtain ⟨v, t, hWitness, ht, ev, hEval⟩ := hValPos l (hS l hl).1
    obtain ⟨G, g1, g2⟩ := (hS l hl).2
    have hModel := existsModel F K n C X s N g _ b l _ G hLogNonneg hgen hg (fun w => mem_three_point_weights h₀ h₁) (hS l hl).1 g1
    obtain ⟨T, g1, -⟩ := g1
    obtain ⟨c₀, h, h'⟩ := lm F K n C X s g _ b l _ e G v t (κ l) hLogNonneg.branch hgen hg (fun w => mem_three_point_weights h₀ h₁)
      (by simp [auxiliaryWeights]) hLogHeightRat (fun w hw => (g1 w (mem_three_point_weights h₀ h₁ hw)).2) hModel hWitness ht ev hEval
    have lq : l q < 1 := hq'' l hl ▸ P.place_uniformizer_lt_one l
    refine ⟨c₀, fun _ => ⟨h, fun c hc => ?_⟩⟩
    obtain ⟨adjPair, hkAddTwo, hLower⟩ := h' c (q ^ (J + 1)) (by rw [map_pow]; exact pow_lt_one₀ (apply_nonneg _ _) lq J.succ_ne_zero)
      fun w _ i j => (mul_le_mul_of_nonneg_right (hc w i j).le (Real.exp_pos _).le).trans_eq (by
        rw [map_pow, hq'' l hl, P.size, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring)
    refine ⟨adjPair, fun v β hWitness hβ => ⟨hkAddTwo v β hWitness hβ, uniform_spread_gain_of_admissible hWitness.1 (b := b) ((hWitness.apply_up_lt_one_iff q).2 lq).le (ν l).m_le_succ
      (((hF K X).1 g _ hgen hg (by omega)).2 _ (g1 _ (by omega)).1) (hβ ▸ (hModel v β hWitness hβ).controlled_approx_of_same_point _ (by simp [auxiliaryWeights]))
      (hβ ▸ (hkAddTwo v β hWitness hβ).controlled_approx_of_same_point _ (by simp [auxiliaryWeights])) (by simpa only [map_pow] using hLower v hWitness)
      (g2 n₀ n₁ h₀ h₁ hodd q v hWitness lq (hq'' l hl ▸ P.top l))⟩⟩
  choose c₀ hc₀ using h1
  choose z hz hz' using fun w => hp F hd (Fin (dim g w) × Fin (dim g w)) S (fun l x => c₀ l w x.1 x.2)
    (fun l => κ l + (J + 1 : ℕ) * logAbsNorm l) fun l hl => by
      have := mul_nonneg (J + 1).cast_nonneg (P.log_abs_norm_pos5 l).le
      exact ⟨add_nonneg (hκ l) this, fun x => ((hc₀ l hl).1 w _ _).trans (Real.exp_le_exp.2 (by linarith))⟩
  have hHeightLe47 : ∀ w, ht (fun x => up (z w x)) ≤ A * (J + 2) * (B + ∑ l ∈ S, logAbsNorm l + logAbsDiscriminant2 F + 1) := fun w => by
    have hzBound11 := hPosBounds S
    refine (hz' w).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
    push_cast
    exact mul_le_mul_of_nonneg_left (by nlinarith) hA
  rcases S.eq_empty_or_nonempty with rfl | ⟨l₀, hl₀⟩
  · exact ⟨fun _ _ => 1, q, ⟨hq, hq', fun _ w _ => ⟨by simp, fun i => (pl.part.1 _ _ _ _ fun j => by
      by_cases h : i = j <;> simp [Matrix.one_apply, h]).2.trans (hHeightLe47 w)⟩⟩, by simp⟩
  have h3 := fun l hl => (hc₀ l hl).2 (fun w => .of fun i j => z w (i, j)) fun w i j => hz w l hl (i, j)
  refine ⟨fun _ w => .of fun i j => z w (i, j), q, ⟨hq, hq', fun _ w hw => ⟨(h3 l₀ hl₀).1 w hw, fun i =>
    (pl.part.1 _ _ _ _ fun j => .inr (.inr ⟨(i, j), rfl⟩)).2.trans (hHeightLe47 w)⟩⟩,
    fun l hl => ⟨hq'' l hl, fun v hWitness k => ?_⟩⟩
  obtain ⟨β, hβ⟩ := V.init3 Qbar v (abs_nat_cast_le_one hWitness.1)
  refine ⟨cg F K n C P X s r N g _ n₀ n₁ b u η _ q v β l hLogNonneg hmo (by omega) hodd hWitness hβ hq
    (hq'' l hl ▸ P.place_uniformizer_lt_one l) (fun w hw j γ hγ => ?_) ((h3 l hl).2 v β hWitness hβ).1, ((h3 l hl).2 v β hWitness hβ).2⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, map_mul, C.hFixed66, hγ, hLogHeightRat w hw i γ hγ]

end ArithmeticCore.Vojta
