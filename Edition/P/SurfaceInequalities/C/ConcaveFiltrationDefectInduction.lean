/- Reading edition
Proves slope comparison inequalities, additivity of rank growth and degree, and a
three-term identity for the defect, then inducts on rank growth to bound defects of nearly
concave filtrations.
-/

import P.SurfaceInequalities.I.InequalityParameterPropositions

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.AuxiliaryCoordinates2

open Module

namespace recursive_bound_holds

variable {K W N : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N]

lemma le_of_forall_pos_add_sq {X M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (h : ∀ η : ℝ, 0 < η → X ≤ M * (δ + η) ^ 2) : X ≤ 4 * M * δ ^ 2 := by
  rcases hδ.lt_or_eq with hδ | hδ
  · have := h δ hδ
    nlinarith
  · subst hδ
    by_contra hX
    push Not at hX
    have hXPos : 0 < X := by nlinarith
    have hMinPos : 0 < min 1 (X / (M + 1)) := lt_min one_pos (div_pos hXPos (by linarith))
    have hMinLeOne : min 1 (X / (M + 1)) ≤ 1 := min_le_left _ _
    have hMinLeRatio : min 1 (X / (M + 1)) ≤ X / (M + 1) := min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at hMinLeRatio
    have := h _ hMinPos
    nlinarith [mul_le_mul_of_nonneg_left hMinLeOne (mul_nonneg hM hMinPos.le)]

lemma slope_compare_left {ρ r1 t g d d1 δ η : ℝ} (hρ : 0 < ρ) (hTNonneg19 : 0 ≤ t) (hTLe26 : t ≤ r1)
    (hr1 : r1 ≤ ρ) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hB : ρ * g - t * d ≤ δ)
    (h1 : δ - η ≤ ρ * d1 - r1 * d) : r1 * g ≤ t * d1 + (δ + η) := by
  have hR1Nonneg : 0 ≤ r1 := hTNonneg19.trans hTLe26
  have k : ρ * (r1 * g) ≤ ρ * (t * d1 + (δ + η)) := by
    nlinarith [mul_le_mul_of_nonneg_left hB hR1Nonneg, mul_le_mul_of_nonneg_left h1 hTNonneg19,
      mul_nonneg (by linarith : (0:ℝ) ≤ ρ - r1 + t) hδ,
      mul_nonneg (by linarith : (0:ℝ) ≤ ρ - t) hη]
  exact le_of_mul_le_mul_left k hρ

lemma slope_compare_right {r1 r2 u g d1 d2 δ η : ℝ} (hr1 : 0 ≤ r1) (hPos61 : 0 < r2) (hu0 : 0 ≤ u)
    (hu1 : u ≤ r2) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hB : (r1 + r2) * (d1 + g) - (r1 + u) * (d1 + d2) ≤ δ)
    (h1 : δ - η ≤ (r1 + r2) * d1 - r1 * (d1 + d2)) : r2 * g ≤ u * d2 + (δ + η) := by
  have hρ : 0 < r1 + r2 := by linarith
  have k : (r1 + r2) * (r2 * g) ≤ (r1 + r2) * (u * d2 + (δ + η)) := by
    nlinarith [mul_le_mul_of_nonneg_left hB hPos61.le,
      mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ r2 - u),
      mul_nonneg (by linarith : (0:ℝ) ≤ r1 + r2 - u) hδ,
      mul_nonneg (by linarith : (0:ℝ) ≤ r1 + u) hη]
  exact le_of_mul_le_mul_left k hρ

lemma combined_bound2 {P P0 r1 r2 R C X d1 d2 extra3 E : ℝ} (hP0 : 0 < P0) (hP0Le2 : P0 ≤ P) (hr1 : 1 ≤ r1)
    (hPos61 : 1 ≤ r2) (hR : r1 + r2 ≤ R) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hDecomp49 : r1 * r2 * X = (r1 + r2) * r2 * d1 + (r1 + r2) * r1 * d2 + extra3)
    (h1 : P * d1 ≤ C * E) (h2 : P * d2 ≤ C * E) (h3 : P * extra3 ≤ E) :
    P0 * X ≤ (2 * R ^ 2 * C + 1) * E := by
  have hRNonneg : 0 ≤ R := by linarith
  have hCE : 0 ≤ C * E := mul_nonneg hC hE
  have hNonneg17 : 0 ≤ R ^ 2 * (C * E) := mul_nonneg (sq_nonneg R) hCE
  rcases le_or_gt X 0 with hX | hX
  · nlinarith [mul_nonpos_iff.2 (Or.inl ⟨hP0.le, hX⟩)]
  · have hP : 0 < P := hP0.trans_le hP0Le2
    have a1 : P0 * X ≤ P * X := mul_le_mul_of_nonneg_right hP0Le2 hX.le
    have a2 : P * X ≤ P * (r1 * r2 * X) := by
      have h12 : 1 ≤ r1 * r2 := by nlinarith
      have : X ≤ r1 * r2 * X := by nlinarith
      exact mul_le_mul_of_nonneg_left this hP.le
    have a3 : P * (r1 * r2 * X) =
        (r1 + r2) * r2 * (P * d1) + (r1 + r2) * r1 * (P * d2) + P * extra3 := by
      rw [hDecomp49]; ring
    have hR2Sq : (r1 + r2) * r2 ≤ R ^ 2 := by nlinarith
    have hR1Sq : (r1 + r2) * r1 ≤ R ^ 2 := by nlinarith
    have c1 : (r1 + r2) * r2 * (P * d1) ≤ R ^ 2 * (C * E) :=
      (mul_le_mul_of_nonneg_left h1 (by nlinarith)).trans (mul_le_mul_of_nonneg_right hR2Sq hCE)
    have c2 : (r1 + r2) * r1 * (P * d2) ≤ R ^ 2 * (C * E) :=
      (mul_le_mul_of_nonneg_left h2 (by nlinarith)).trans (mul_le_mul_of_nonneg_right hR1Sq hCE)
    nlinarith

lemma finrank_le_of_le (hf : Module.Finite K W) {A B : Submodule K W} (h : A ≤ B) :
    (finrank K A : ℝ) ≤ finrank K B := by
  have := hf
  exact_mod_cast Submodule.finrank_mono h

lemma growthRate_nonneg2 (hf : Module.Finite K W) {A B : Submodule K W} (h : A ≤ B) : 0 ≤ rankDifference A B := by
  unfold rankDifference; linarith [finrank_le_of_le hf h]

lemma growthRate_mono_right (hf : Module.Finite K W) {A B C : Submodule K W} (h : B ≤ C) :
    rankDifference A B ≤ rankDifference A C := by
  unfold rankDifference; linarith [finrank_le_of_le hf h]

lemma growthRate_add (A B C : Submodule K W) : rankDifference A C = rankDifference A B + rankDifference B C := by
  unfold rankDifference; ring

lemma growthRate_eq_nat (hf : Module.Finite K W) {A B : Submodule K W} (h : A ≤ B) :
    ∃ n : ℕ, rankDifference A B = n ∧ (n = 0 → A = B) := by
  have := hf
  have hm : finrank K A ≤ finrank K B := Submodule.finrank_mono h
  refine ⟨finrank K B - finrank K A, ?_, fun h0 => Submodule.eq_of_le_of_finrank_eq h (by omega)⟩
  unfold rankDifference; push_cast [hm]; ring

lemma degree_additive (Z : IntersectionData K W N) (s : ℝ) (A B C : Submodule K W) :
    degreeDifference Z s A C = degreeDifference Z s A B + degreeDifference Z s B C := by
  simp only [degreeDifference, map_sub]; ring

lemma form_sub_smul_expand {Z : IntersectionData K W N} (hDataZ : Z.BoxEstimates) (a b : ℚ) (x y : N) :
    Z.B (a • x - b • y) (a • x - b • y) =
      (a : ℝ) ^ 2 * Z.B x x - 2 * a * b * Z.B x y + (b : ℝ) ^ 2 * Z.B y y := by
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Rat.smul_def]
  rw [hDataZ.symm y x]; ring

lemma pairing_combination_eq (Z : IntersectionData K W N) (A B C : Submodule K W) (s : ℝ) (a b : ℚ) :
    Z.B Z.H (a • (Z.c B - Z.c A) - b • (Z.c C - Z.c B)) +
      s * Z.B Z.f (a • (Z.c B - Z.c A) - b • (Z.c C - Z.c B)) =
      a * degreeDifference Z s A B - b * degreeDifference Z s B C := by
  simp only [degreeDifference, map_sub, map_smul, Rat.smul_def]; ring

lemma defect_three_term_identity {Z : IntersectionData K W N} (hDataZ : Z.BoxEstimates) (A B C : Submodule K W) (a b : ℚ)
    (ha : (a : ℝ) = rankDifference B C) (hb : (b : ℝ) = rankDifference A B) :
    rankDifference A B * rankDifference B C * discriminantDefect Z A C = (rankDifference A B + rankDifference B C) * rankDifference B C * discriminantDefect Z A B +
      (rankDifference A B + rankDifference B C) * rankDifference A B * discriminantDefect Z B C +
      Z.B (a • (Z.c B - Z.c A) - b • (Z.c C - Z.c B))
        (a • (Z.c B - Z.c A) - b • (Z.c C - Z.c B)) := by
  rw [form_sub_smul_expand hDataZ, ha, hb]
  have hc : Z.c C - Z.c A = (Z.c B - Z.c A) + (Z.c C - Z.c B) := by abel
  have hr : rankDifference A C = rankDifference A B + rankDifference B C := growthRate_add A B C
  simp only [discriminantDefect, hc, hr, map_add, LinearMap.add_apply]
  rw [hDataZ.symm (Z.c C - Z.c B) (Z.c B - Z.c A)]
  ring


lemma defect_nonpos_of_concave (Z : IntersectionData K W N) (hDataZ : Z.BoxEstimates) {s : ℝ} (hs : 0 ≤ s) {A A' : Submodule K W}
    (hALe19 : A ≤ A') (hGrowthMono3 : ∀ A'', A ≤ A'' → A'' ≤ A' →
      rankDifference A A' * Z.B Z.f (Z.c A'' - Z.c A) ≤ rankDifference A A'' * Z.B Z.f (Z.c A' - Z.c A)) :
    (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * discriminantDefect Z A A' ≤ 0 := by
  have hb := hDataZ.interpMono A A' hALe19 hGrowthMono3
  have hd : discriminantDefect Z A A' ≤ 0 := by unfold discriminantDefect; linarith
  have hP0 : 0 ≤ Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H := by nlinarith [hDataZ.coordinateForm.1, hDataZ.coordinateForm.2]
  nlinarith [mul_nonpos_iff.2 (Or.inl ⟨hP0, hd⟩)]

lemma defect_bound_induction_step (Z : IntersectionData K W N) (hDataZ : Z.BoxEstimates) (he : 0 < Z.B Z.f Z.H)
    (hidx : ∀ s : ℝ, 0 ≤ s → ∀ D, (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * Z.B D D ≤
      (Z.B Z.H D + s * Z.B Z.f D) ^ 2)
    (r : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (ih : ∀ s δ : ℝ, 0 ≤ s → 0 ≤ δ → ∀ A A', A ≤ A' → rankDifference A A' ≤ (r : ℝ) →
      (∀ A'', A ≤ A'' → A'' ≤ A' → rankDifference A A' * degreeDifference Z s A A'' ≤ rankDifference A A'' * degreeDifference Z s A A' + δ) →
      (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * discriminantDefect Z A A' ≤ C * δ ^ 2)
    (s δ : ℝ) (hs : 0 ≤ s) (hδ : 0 ≤ δ) (A A' : Submodule K W) (hALe19 : A ≤ A')
    (hr : rankDifference A A' ≤ ((r + 1 : ℕ) : ℝ))
    (hyp : ∀ A'', A ≤ A'' → A'' ≤ A' → rankDifference A A' * degreeDifference Z s A A'' ≤ rankDifference A A'' * degreeDifference Z s A A' + δ) :
    (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * discriminantDefect Z A A' ≤
      4 * (2 * ((r : ℝ) + 1) ^ 2 * C + 1) * δ ^ 2 := by
  have hf := hDataZ.fin
  push_cast at hr
  have hM : 0 ≤ 2 * ((r : ℝ) + 1) ^ 2 * C + 1 := by
    linarith [mul_nonneg (sq_nonneg ((r : ℝ) + 1)) hC]
  have hGrowthNonneg : 0 ≤ rankDifference A A' := growthRate_nonneg2 hf hALe19
  by_cases hGrowthMono3 : ∀ A'', A ≤ A'' → A'' ≤ A' →
      rankDifference A A' * Z.B Z.f (Z.c A'' - Z.c A) ≤ rankDifference A A'' * Z.B Z.f (Z.c A' - Z.c A)
  · have := defect_nonpos_of_concave Z hDataZ hs hALe19 hGrowthMono3
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hM) (sq_nonneg δ)]
  push Not at hGrowthMono3
  obtain ⟨witnessSpace, hWitnessLower, hWitnessUpper, hWitnessProp⟩ := hGrowthMono3
  obtain ⟨e1, he1⟩ : ∃ e1 : Submodule K W → ℝ, ∀ B, e1 B =
      rankDifference A A' * Z.B Z.f (Z.c B - Z.c A) - rankDifference A B * Z.B Z.f (Z.c A' - Z.c A) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ → Submodule K W → ℝ, ∀ t B, x t B =
      rankDifference A A' * degreeDifference Z t A B - rankDifference A B * degreeDifference Z t A A' := ⟨_, fun _ _ => rfl⟩
  have hXLinear : ∀ t B, x t B = x 0 B + t * e1 B := by
    intro t B; rw [hx, hx, he1]; simp only [degreeDifference]; ring
  have hE1Pos : 0 < e1 witnessSpace := by rw [he1]; linarith
  obtain ⟨C0, hC0Bound⟩ := hDataZ.bound
  obtain ⟨tailBound, hTailNonneg, hTailBound⟩ : ∃ tailBound : ℝ, 0 ≤ tailBound ∧ ∀ B, A ≤ B → B ≤ A' → e1 B ≤ tailBound := by
    refine ⟨max (rankDifference A A' * (C0 - Z.B Z.f (Z.c A)) + rankDifference A A' * |Z.B Z.f (Z.c A' - Z.c A)|) 0,
      le_max_right _ _, fun B h1 h2 => ?_⟩
    refine le_trans ?_ (le_max_left _ _)
    have hsub : Z.B Z.f (Z.c B - Z.c A) = Z.B Z.f (Z.c B) - Z.B Z.f (Z.c A) := map_sub _ _ _
    have hr0 := growthRate_nonneg2 hf h1
    have hr1 : rankDifference A B ≤ rankDifference A A' := growthRate_mono_right hf h2
    rw [he1, hsub]
    linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right (hC0Bound B) (Z.B Z.f (Z.c A))) hGrowthNonneg,
      mul_le_mul_of_nonneg_left (neg_abs_le (Z.B Z.f (Z.c A' - Z.c A))) hr0,
      mul_le_mul_of_nonneg_right hr1 (abs_nonneg (Z.B Z.f (Z.c A' - Z.c A)))]
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, ∀ t, t ∈ S ↔ s ≤ t ∧ ∀ B, A ≤ B → B ≤ A' → x t B ≤ δ :=
    ⟨{t | s ≤ t ∧ ∀ B, A ≤ B → B ≤ A' → x t B ≤ δ}, fun _ => Iff.rfl⟩
  have hsS : s ∈ S := (hS s).2 ⟨le_rfl, fun B h1 h2 => by rw [hx]; linarith [hyp B h1 h2]⟩
  have hbdd : BddAbove S := by
    refine ⟨(δ - x 0 witnessSpace) / e1 witnessSpace, fun t ht => ?_⟩
    have := ((hS t).1 ht).2 witnessSpace hWitnessLower hWitnessUpper
    rw [hXLinear t witnessSpace] at this
    rw [le_div_iff₀ hE1Pos]; linarith
  have hs1 : s ≤ sSup S := le_csSup hbdd hsS
  have hInterval : ∀ B, A ≤ B → B ≤ A' → x (sSup S) B ≤ δ := by
    intro B h1 h2
    rcases le_or_gt (e1 B) 0 with hb | hb
    · have := ((hS s).1 hsS).2 B h1 h2
      rw [hXLinear s B] at this; rw [hXLinear (sSup S) B]
      linarith [mul_le_mul_of_nonpos_right hs1 hb]
    · have : sSup S ≤ (δ - x 0 B) / e1 B := by
        refine csSup_le ⟨s, hsS⟩ fun t ht => ?_
        have := ((hS t).1 ht).2 B h1 h2
        rw [hXLinear t B] at this
        rw [le_div_iff₀ hb]; linarith
      rw [le_div_iff₀ hb] at this; rw [hXLinear (sSup S) B]; linarith
  have hSupNonneg : 0 ≤ sSup S := hs.trans hs1
  refine le_of_forall_pos_add_sq hM hδ fun η hη => ?_
  have ht : 0 < η / (tailBound + 1) := div_pos hη (by linarith)
  have hEtaScaled : η / (tailBound + 1) * tailBound ≤ η := by
    have : η / (tailBound + 1) * (tailBound + 1) = η := div_mul_cancel₀ _ (by linarith)
    linarith
  have hnot : sSup S + η / (tailBound + 1) ∉ S := fun h => by
    have := le_csSup hbdd h; linarith
  rw [hS] at hnot
  push Not at hnot
  obtain ⟨B, hB1, hBUpper, hBNot⟩ := hnot (by linarith)
  have hlo : δ - η ≤ x (sSup S) B := by
    rw [hXLinear (sSup S) B]; rw [hXLinear _ B] at hBNot
    linarith [mul_le_mul_of_nonneg_left (hTailBound B hB1 hBUpper) ht.le]
  have hhi : x (sSup S) B ≤ δ := hInterval B hB1 hBUpper
  obtain ⟨n1, hn1, hN1Eq⟩ := growthRate_eq_nat hf hB1
  obtain ⟨secondIndex, hn2, hN2_3⟩ := growthRate_eq_nat hf hBUpper
  have hr1 : 1 ≤ rankDifference A B := by
    rcases Nat.eq_zero_or_pos n1 with h0 | h0
    · exfalso
      have hAB := hN1Eq h0
      subst hAB
      rw [hx] at hBNot
      simp [degreeDifference, rankDifference] at hBNot
      linarith
    · rw [hn1]; exact_mod_cast h0
  have hPos61 : 1 ≤ rankDifference B A' := by
    rcases Nat.eq_zero_or_pos secondIndex with h0 | h0
    · exfalso
      have hAB := hN2_3 h0
      subst hAB
      rw [hx, sub_self] at hBNot
      linarith
    · rw [hn2]; exact_mod_cast h0
  have hsplit : rankDifference A A' = rankDifference A B + rankDifference B A' := growthRate_add A B A'
  have hDegAdd : degreeDifference Z (sSup S) A A' = degreeDifference Z (sSup S) A B + degreeDifference Z (sSup S) B A' :=
    degree_additive Z _ A B A'
  have hLoSplit := hlo
  rw [hx, hsplit, hDegAdd] at hLoSplit
  have hHiSplit := hhi
  rw [hx, hsplit, hDegAdd] at hHiSplit
  have ih1 := ih (sSup S) (δ + η) hSupNonneg (by linarith) A B hB1 (by linarith)
    (fun B' h1 h2 => by
      have := hInterval B' h1 (h2.trans hBUpper)
      rw [hx] at this
      have hl := hlo
      rw [hx] at hl
      exact slope_compare_left (by linarith) (growthRate_nonneg2 hf h1) (growthRate_mono_right hf h2) (by linarith) hδ hη.le
        this hl)
  have ih2 := ih (sSup S) (δ + η) hSupNonneg (by linarith) B A' hBUpper (by linarith)
    (fun B' h1 h2 => by
      have := hInterval B' (hB1.trans h1) h2
      rw [hx, hsplit, hDegAdd, degree_additive Z _ A B B', growthRate_add A B B'] at this
      have hu1 : rankDifference B B' ≤ rankDifference B A' := growthRate_mono_right hf h2
      exact slope_compare_right (by linarith) (by linarith) (growthRate_nonneg2 hf h1) hu1 hδ hη.le this hLoSplit)
  have ha : ((secondIndex : ℚ) : ℝ) = rankDifference B A' := by rw [hn2]; push_cast; rfl
  have hb : ((n1 : ℚ) : ℝ) = rankDifference A B := by rw [hn1]; push_cast; rfl
  have hDecomp49 := defect_three_term_identity hDataZ A B A' (secondIndex : ℚ) (n1 : ℚ) ha hb
  have hxi := hidx (sSup S) hSupNonneg ((secondIndex : ℚ) • (Z.c B - Z.c A) - (n1 : ℚ) • (Z.c A' - Z.c B))
  rw [pairing_combination_eq Z A B A' (sSup S) (secondIndex : ℚ) (n1 : ℚ), ha, hb] at hxi
  have hsq : (rankDifference B A' * degreeDifference Z (sSup S) A B - rankDifference A B * degreeDifference Z (sSup S) B A') ^ 2 ≤ (δ + η) ^ 2 := by
    apply sq_le_sq' <;> linarith
  refine combined_bound2 (P := Z.B Z.H Z.H + 2 * sSup S * Z.B Z.f Z.H)
    (by linarith [hDataZ.coordinateForm.1, mul_nonneg hs he.le])
    (by linarith [mul_le_mul_of_nonneg_right hs1 he.le]) hr1 hPos61 (by linarith) hC (sq_nonneg _)
    ?_ ih1 ih2 (hxi.trans hsq)
  exact hDecomp49

end recursive_bound_holds

theorem recursive_bound_holds : IndexToDefectBound := by
  intro hI K W N _ _ _ _ _ Z hDataZ
  obtain ⟨he, hidx, -, -⟩ := hI K W N Z hDataZ
  intro r
  induction r with
  | zero =>
    refine ⟨0, le_refl _, fun s δ hs hδ A A' hALe19 hr _ => ?_⟩
    have hr0 : rankDifference A A' = 0 :=
      le_antisymm (by exact_mod_cast hr) (recursive_bound_holds.growthRate_nonneg2 hDataZ.fin hALe19)
    have := recursive_bound_holds.defect_nonpos_of_concave Z hDataZ hs hALe19 (fun B h1 h2 => by
      have hB : rankDifference A B = 0 :=
        le_antisymm (hr0 ▸ recursive_bound_holds.growthRate_mono_right hDataZ.fin h2) (recursive_bound_holds.growthRate_nonneg2 hDataZ.fin h1)
      rw [hr0, hB]; simp)
    simpa using this
  | succ r ih =>
    obtain ⟨C, hC, hCBound⟩ := ih
    refine ⟨4 * (2 * ((r : ℝ) + 1) ^ 2 * C + 1), ?_, fun s δ hs hδ A A' hALe19 hr hyp =>
      recursive_bound_holds.defect_bound_induction_step Z hDataZ he hidx r C hC hCBound s δ hs hδ A A' hALe19 hr hyp⟩
    nlinarith [mul_nonneg (sq_nonneg ((r : ℝ) + 1)) hC]

end ArithmeticCore.BogomolovMiyaokaYauTheory.AuxiliaryCoordinates2
