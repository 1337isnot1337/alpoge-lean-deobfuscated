/- Reading edition
Produces an explicit computable bound of the form four times a constant times a quadratic
expression in the second parameter, using a three ball smallness estimate.
-/

import P.SurfaceInequalities.B.BmyEffectiveInputStatements
import P.SurfaceInequalities.F.FinitePlaceNormComparisons

noncomputable section

namespace ArithmeticCore.Vojta

open BogomolovMiyaokaYauTheory BogomolovMiyaokaYauTheory.TangentFrame Module NumberField Coordinates4 MvPolynomial
open scoped Classical

theorem quadratic_constant_bound_holds : BadPlacesReduction := by
  rintro hPart ⟨c₀, hContinuous, hSp⟩
  refine ⟨fun p => 4 * p.1 * c₀ p * (p.2 + p.2 * p.2), by fun_prop, fun d s => ?_⟩
  obtain ⟨D, hDEq, hD⟩ := hSp d s
  refine ⟨4 * d * D * (s + s * s), by rw [hDEq], by positivity, ?_⟩
  intro F _ _ _ hF b hb
  obtain ⟨E, _, _, _, hEndpoint, hFE, hFiniteBound, -⟩ := hD F hF b hb
  obtain ⟨P⟩ := hPart.exists_primes_under_ker_containing_and_avoiding F
  choose elems4 hcb using hFiniteBound
  have hf : ∀ a : F, ∃ c : E, up c = up a := fun a => hFE (up a) ⟨a, rfl⟩
  choose f hf using hf
  have hinj : Function.Injective (up : E → Qbar) := (algebraMap E Qbar).injective
  have hfp : ∀ n : ℕ, f (n : F) = (n : E) := fun n => hinj (by rw [hf]; simp)
  set X : Finset E := Finset.univ.image elems4 ∪
    (Finset.univ.filter (fun pair9 : Fin s × Fin s => pair9.1 ≠ pair9.2)).image (fun pair9 => elems4 pair9.1 - elems4 pair9.2)
    with hEq74
  have hNonzero : ∀ c ∈ X, c ≠ 0 := by
    intro c hc
    simp only [hEq74, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter] at hc
    rcases hc with ⟨i, rfl⟩ | ⟨⟨i, j⟩, hij, rfl⟩
    · intro h0
      apply hb.ne i
      rw [← hcb i, h0]
      exact map_zero _
    · intro h0
      apply hij
      apply hb.inj
      rw [← hcb i, ← hcb j]
      exact congrArg up (sub_eq_zero.mp h0)
  have hCardLe : (X.card : ℝ) ≤ s + s * s := by
    have h1 := Finset.card_union_le (Finset.univ.image elems4)
      ((Finset.univ.filter (fun pair9 : Fin s × Fin s => pair9.1 ≠ pair9.2)).image
        (fun pair9 => elems4 pair9.1 - elems4 pair9.2))
    have h2 := (Finset.card_image_le (s := Finset.univ) (f := elems4))
    have h3 := (Finset.card_image_le
      (s := Finset.univ.filter (fun pair9 : Fin s × Fin s => pair9.1 ≠ pair9.2))
      (f := fun pair9 => elems4 pair9.1 - elems4 pair9.2))
    have h4 := Finset.card_filter_le (Finset.univ : Finset (Fin s × Fin s))
      (fun pair9 : Fin s × Fin s => pair9.1 ≠ pair9.2)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h2 h4
    have : X.card ≤ s + s * s := by rw [hEq74]; omega
    exact_mod_cast this
  have hPart2 := hPart.part
  have hHtNonneg : 0 ≤ ht b := (hPart2.1 (Fin s) (Fin s) b b (fun j => Or.inr (Or.inr ⟨j, rfl⟩))).1
  have hLogHeightLe : ∀ i, Height.logHeight₁ (elems4 i) ≤ finrank ℚ E * ht b := by
    intro i
    have h1 := hPart2.2 E (Fin 1) (fun _ => elems4 i) 0
    have h2 := (hPart2.1 (Fin s) (Fin 1) b (fun _ => b i) (fun _ => Or.inr (Or.inr ⟨i, rfl⟩))).2
    simp only [hcb] at h1
    calc Height.logHeight₁ (elems4 i) ≤ finrank ℚ E * ht (fun _ : Fin 1 => b i) := h1
      _ ≤ finrank ℚ E * ht b := by gcongr
  have hHeightBound : ∀ c ∈ X, Height.logHeight₁ c ≤ finrank ℚ E * (1 + 2 * ht b) := by
    have hLogTwoLeOne : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      linarith
    have hFinrankNonneg : (0 : ℝ) ≤ finrank ℚ E := by positivity
    intro c hc
    simp only [hEq74, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter] at hc
    rcases hc with ⟨i, rfl⟩ | ⟨⟨i, j⟩, hij, rfl⟩
    · have := hLogHeightLe i
      nlinarith
    · have h1 := Height.logHeight₁_sub_le (elems4 i) (elems4 j)
      rw [NumberField.totalWeight_eq_finrank] at h1
      have := hLogHeightLe i
      have := hLogHeightLe j
      nlinarith
  set W : Set (FinitePlace E) := {w | ∃ c ∈ X, w c ≠ 1} with hEmpty10
  have hW : W.Finite := by
    have : W = ⋃ c ∈ X, Function.mulSupport (fun w : FinitePlace E => w c) := by
      ext w
      simp [hEmpty10, Function.mem_mulSupport]
    rw [this]
    exact Set.Finite.biUnion X.finite_toSet
      (fun c hc => FinitePlace.hasFiniteMulSupport (hNonzero c hc))
  set R : FinitePlace F → FinitePlace E → Prop :=
    fun l w => ∀ x : 𝓞 F, l (x : F) < 1 ↔ w (f x) < 1 with hRDef
  have hUnique : ∀ w l₁ l₂, R l₁ w → R l₂ w → l₁ = l₂ := fun w l₁ l₂ h₁ h₂ =>
    SpreadPlaceBound.finitePlace_ext_of_lt_one_iff l₁ l₂ (fun x => (h₁ x).trans (h₂ x).symm)
  have hFinite : {l : FinitePlace F | ∃ w ∈ W, R l w}.Finite := by
    have : {l : FinitePlace F | ∃ w ∈ W, R l w} = ⋃ w ∈ W, {l | R l w} := by
      ext
      simp
    rw [this]
    exact Set.Finite.biUnion hW
      (fun w _ => Set.Subsingleton.finite (fun l₁ h₁ l₂ h₂ => hUnique w l₁ l₂ h₁ h₂))
  refine ⟨hFinite.toFinset, ?_, ?_⟩
  · have hS' : ∀ l ∈ hFinite.toFinset, ∃ w ∈ W, R l w := fun l hl => by simpa using hl
    choose g hMemW hInj39 using hS'
    set G : hFinite.toFinset → FinitePlace E := fun x => g x.1 x.2 with hGEq2
    have hginj : Set.InjOn G (hFinite.toFinset.attach : Set hFinite.toFinset) := by
      intro x₁ _ x₂ _ he
      apply Subtype.ext
      have h₂ := hInj39 x₂.1 x₂.2
      have hGEq : g x₁.1 x₁.2 = g x₂.1 x₂.2 := he
      rw [← hGEq] at h₂
      exact hUnique _ _ _ (hInj39 x₁.1 x₁.2) h₂
    have hLogNonneg : ∀ w : FinitePlace E, 0 ≤ logAbsNorm w := fun w => Real.log_nonneg
      (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le)
    have hDigitLe : ∀ x ∈ hFinite.toFinset.attach, logAbsNorm x.1 ≤ d * logAbsNorm (G x) := by
      intro ⟨l, hl⟩ _
      have hR := hInj39 l hl
      show logAbsNorm l ≤ d * logAbsNorm (g l hl)
      have hp := P.prime l
      have hl' : ((P.p l : ℕ) : 𝓞 F) ∈ l.maximalIdeal.asIdeal := by
        rw [← SpreadPlaceBound.finite_place_lt_one_iff_mem_maximal_ideal]
        simpa using P.lt l
      have hw' : ((P.p l : ℕ) : 𝓞 E) ∈ (g l hl).maximalIdeal.asIdeal := by
        rw [← SpreadPlaceBound.finite_place_lt_one_iff_mem_maximal_ideal]
        have := (hR (P.p l : 𝓞 F)).mp (by simpa using P.lt l)
        simpa [hfp] using this
      calc logAbsNorm l ≤ finrank ℚ F * logAbsNorm (g l hl) := SpreadPlaceBound.logNorm_le_finrank_mul l (g l hl) _ hp hl' hw'
        _ ≤ d * logAbsNorm (g l hl) := by
          have := hLogNonneg (g l hl)
          gcongr
    have hSumLe : ∑ w ∈ hW.toFinset, logAbsNorm w ≤ ∑ c ∈ X, 2 * Height.logHeight₁ c := by
      calc ∑ w ∈ hW.toFinset, logAbsNorm w
          ≤ ∑ w ∈ hW.toFinset, ∑ c ∈ X, (Real.posLog (w c) + Real.posLog (w c⁻¹)) := by
            apply Finset.sum_le_sum
            intro w hw
            obtain ⟨c, hc, hwc⟩ : ∃ c ∈ X, w c ≠ 1 := by simpa [hEmpty10] using hw
            calc logAbsNorm w ≤ Real.posLog (w c) + Real.posLog (w c⁻¹) := SpreadPlaceBound.logNorm_le_posLog_sum w (hNonzero c hc) hwc
              _ ≤ _ := Finset.single_le_sum
                  (f := fun c => Real.posLog (w c) + Real.posLog (w c⁻¹))
                  (fun c _ => add_nonneg Real.posLog_nonneg Real.posLog_nonneg) hc
        _ = ∑ c ∈ X, ∑ w ∈ hW.toFinset, (Real.posLog (w c) + Real.posLog (w c⁻¹)) :=
            Finset.sum_comm
        _ ≤ _ := by
            apply Finset.sum_le_sum
            intro c hc
            rw [Finset.sum_add_distrib]
            have h1 := SpreadPlaceBound.sum_log_pos_finite_places_le_log_height hW.toFinset (hNonzero c hc)
            have h2 := SpreadPlaceBound.sum_log_pos_finite_places_le_log_height hW.toFinset (inv_ne_zero (hNonzero c hc))
            rw [Height.logHeight₁_inv] at h2
            linarith
    have hNonneg : 0 ≤ 1 + 2 * ht b := by linarith
    calc ∑ l ∈ hFinite.toFinset, logAbsNorm l = ∑ x ∈ hFinite.toFinset.attach, logAbsNorm x.1 :=
          (Finset.sum_attach _ _).symm
      _ ≤ ∑ x ∈ hFinite.toFinset.attach, d * logAbsNorm (G x) := Finset.sum_le_sum hDigitLe
      _ = ∑ w ∈ hFinite.toFinset.attach.image G, d * logAbsNorm w :=
          (Finset.sum_image (f := fun w => (d : ℝ) * logAbsNorm w) hginj).symm
      _ ≤ ∑ w ∈ hW.toFinset, d * logAbsNorm w := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro w hw
            simp only [Finset.mem_image] at hw
            obtain ⟨⟨l, hl⟩, -, rfl⟩ := hw
            simpa using hMemW l hl
          · intro w _ _
            exact mul_nonneg (by positivity) (hLogNonneg w)
      _ = d * ∑ w ∈ hW.toFinset, logAbsNorm w := (Finset.mul_sum ..).symm
      _ ≤ d * ∑ c ∈ X, 2 * Height.logHeight₁ c := by gcongr
      _ ≤ d * ∑ c ∈ X, 2 * (D * (1 + 2 * ht b)) := by
          gcongr with c hc
          calc Height.logHeight₁ c ≤ finrank ℚ E * (1 + 2 * ht b) := hHeightBound c hc
            _ ≤ D * (1 + 2 * ht b) := by
              gcongr
      _ = d * (X.card * (2 * (D * (1 + 2 * ht b)))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ d * ((s + s * s) * (2 * (D * (1 + 2 * ht b)))) := by gcongr
      _ ≤ 4 * d * D * (s + s * s) * (ht b + 1) := by
          have : (0 : ℝ) ≤ d * D * (s + s * s) := by positivity
          nlinarith
  · intro l hl v hMemPlace
    obtain ⟨hPlace, t, ht, hvt⟩ := hMemPlace
    have hp := P.prime l
    have hvp : v (P.p l : Qbar) < 1 := by
      have h1 := hvt (P.p l : F)
      have e : up ((P.p l : ℕ) : F) = (P.p l : Qbar) := map_natCast _ _
      rw [e] at h1
      rw [h1]
      exact Real.rpow_lt_one (SpreadPlaceBound.finitePlace_nonneg3 _ _) (P.lt l) ht
    obtain ⟨w, -, t', ht', hwt⟩ := hPart.restrict E v hPlace ⟨P.p l, hp.ne_zero, hvp⟩
    have hR : R l w := by
      intro x
      have e1 := SpreadPlaceBound.rpow_lt_one_iff (SpreadPlaceBound.finitePlace_nonneg3 l (x : F)) ht
      have e2 := SpreadPlaceBound.rpow_lt_one_iff (SpreadPlaceBound.finitePlace_nonneg3 w (f x)) ht'
      rw [← e1, ← e2, ← hvt, ← hwt, hf]
    have hNotMem : w ∉ W := fun hw => hl (by
      simp only [Set.Finite.mem_toFinset]
      exact ⟨w, hw, hR⟩)
    have hUnit : ∀ c ∈ X, v (up c) = 1 := by
      intro c hc
      have : w c = 1 := by
        by_contra h
        exact hNotMem ⟨c, hc, h⟩
      rw [hwt, this, Real.one_rpow]
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · rw [← hcb i]
      exact hUnit _ (Finset.mem_union_left _ (Finset.mem_image_of_mem elems4 (Finset.mem_univ i)))
    · have h := hUnit (elems4 i - elems4 j) (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩))
      rwa [show up (elems4 i - elems4 j) = up (elems4 i) - up (elems4 j) from map_sub _ _ _, hcb, hcb] at h

end ArithmeticCore.Vojta
