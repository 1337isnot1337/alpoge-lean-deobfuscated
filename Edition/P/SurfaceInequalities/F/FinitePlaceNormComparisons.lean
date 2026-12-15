/- Reading edition
Compares norms of maximal ideals with values at finite places, characterizes places by
their unit-ball membership, and compares local norms across extensions to derive a spread
bound over places.
-/

import P.SurfaceInequalities.P.PointCoordinatePrerequisites

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

open Module NumberField Coordinates4 MvPolynomial
open scoped Classical

namespace SpreadPlaceBound

open Real IsDedekindDomain

variable {K : Type} [Field K] [NumberField K]

lemma norm_le_of_one_lt (w : FinitePlace K) {x : K} (h : 1 < w x) :
    (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≤ w x := by
  rw [← FinitePlace.norm_embedding_eq] at h ⊢
  set v := w.maximalIdeal
  set y := FinitePlace.embedding v x
  have hy : Valued.v y ≠ 0 := by
    intro h0
    rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_pos_apply _ h0] at h
    norm_num at h
  rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply _ hy] at h ⊢
  have hN : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  push_cast at h ⊢
  set k := (WithZero.unzero hy).toAdd
  have hk : 0 < k := by
    by_contra hk
    push Not at hk
    have := zpow_le_one_of_nonpos₀ hN.le hk
    linarith
  calc (Ideal.absNorm v.asIdeal : ℝ) = (Ideal.absNorm v.asIdeal : ℝ) ^ (1 : ℤ) := by simp
    _ ≤ _ := zpow_le_zpow_right₀ hN.le (by omega)

lemma logNorm_le_posLog_sum (w : FinitePlace K) {x : K} (hx : x ≠ 0) (h : w x ≠ 1) :
    logAbsNorm w ≤ log⁺ (w x) + log⁺ (w x⁻¹) := by
  have h0 : 0 < w x := FinitePlace.pos_iff.mpr hx
  have hN : (1 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  unfold logAbsNorm
  rcases lt_or_gt_of_ne h with h1 | h1
  · have h2 : 1 < w x⁻¹ := by rw [map_inv₀]; exact one_lt_inv₀ h0 |>.mpr h1
    have := norm_le_of_one_lt w h2
    have := Real.log_le_log (by linarith) this
    have : log (w x⁻¹) ≤ log⁺ (w x⁻¹) := by rw [Real.posLog_apply]; exact le_max_right _ _
    have : 0 ≤ log⁺ (w x) := Real.posLog_nonneg
    linarith
  · have := norm_le_of_one_lt w h1
    have := Real.log_le_log (by linarith) this
    have : log (w x) ≤ log⁺ (w x) := by rw [Real.posLog_apply]; exact le_max_right _ _
    have : 0 ≤ log⁺ (w x⁻¹) := Real.posLog_nonneg
    linarith

end SpreadPlaceBound

namespace SpreadPlaceBound

open Real IsDedekindDomain

lemma rpow_lt_one_iff {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) : x ^ t < 1 ↔ x < 1 :=
  ⟨fun h => by
    by_contra h'
    push Not at h'
    exact absurd h (not_lt.mpr (Real.one_le_rpow h' ht.le)),
   fun h => Real.rpow_lt_one hx h ht⟩

variable {K : Type} [Field K] [NumberField K]

lemma finitePlace_nonneg3 (l : FinitePlace K) (x : K) : 0 ≤ l x := by
  rw [FinitePlace.coe_apply]
  exact AbsoluteValue.nonneg _ _

lemma finite_place_lt_one_iff_mem_maximal_ideal (l : FinitePlace K) (x : 𝓞 K) : l (x : K) < 1 ↔ x ∈ l.maximalIdeal.asIdeal := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_lt_one_iff_mem (K := K) (v := l.maximalIdeal) x

lemma finitePlace_ext_of_lt_one_iff (l₁ l₂ : FinitePlace K) (h : ∀ x : 𝓞 K, l₁ (x : K) < 1 ↔ l₂ (x : K) < 1) : l₁ = l₂ := by
  rw [← FinitePlace.maximalIdeal_inj]
  apply HeightOneSpectrum.asIdeal_injective
  ext x
  rw [← finite_place_lt_one_iff_mem_maximal_ideal, ← finite_place_lt_one_iff_mem_maximal_ideal, h]

lemma sum_log_pos_finite_places_le_log_height (U : Finset (FinitePlace K)) {c : K} (hc : c ≠ 0) :
    ∑ w ∈ U, log⁺ (w c) ≤ Height.logHeight₁ c := by
  have hs : (Function.support fun w : FinitePlace K => log⁺ (w c)).Finite := by
    refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport hc) ?_
    intro w hw
    simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
    intro h1
    exact hw (by rw [h1]; simp)
  have h1 : ∑ w ∈ U, log⁺ (w c) ≤ ∑ᶠ w : FinitePlace K, log⁺ (w c) := by
    rw [finsum_eq_sum_of_support_subset _ (s := U ∪ hs.toFinset) (by
      intro w hw
      simp only [Finset.coe_union, Set.Finite.coe_toFinset, Set.mem_union]
      exact Or.inr hw)]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun _ _ _ => Real.posLog_nonneg)
  have h2 : 0 ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * log⁺ (v c) :=
    Finset.sum_nonneg (fun v _ => mul_nonneg (by positivity) Real.posLog_nonneg)
  rw [NumberField.logHeight₁_eq]
  linarith

lemma logNorm_le_finrank_mul {E : Type} [Field E] [NumberField E] (l : FinitePlace K) (w : FinitePlace E)
    (p : ℕ) (hp : p.Prime) (hl : (p : 𝓞 K) ∈ l.maximalIdeal.asIdeal)
    (hw : (p : 𝓞 E) ∈ w.maximalIdeal.asIdeal) : logAbsNorm l ≤ finrank ℚ K * logAbsNorm w := by
  have h1 : Ideal.absNorm l.maximalIdeal.asIdeal ≤ p ^ finrank ℚ K := by
    have := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hl)
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank] at this
    exact Nat.le_of_dvd (pow_pos hp.pos _) this
  have h2 : p ≤ Ideal.absNorm w.maximalIdeal.asIdeal := by
    have : Fact p.Prime := ⟨hp⟩
    have : w.maximalIdeal.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
      (Ideal.liesOver_span_iff w.maximalIdeal.isPrime.ne_top (Nat.prime_iff_prime_int.mp hp)).mpr
        (by simpa using hw)
    rw [← Ideal.pow_inertiaDeg p]
    exact Nat.le_self_pow (Ideal.inertiaDeg_pos ..).ne' p
  have hNormGtOne : (1 : ℝ) < (Ideal.absNorm l.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm l.maximalIdeal
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  unfold logAbsNorm
  calc log (Ideal.absNorm l.maximalIdeal.asIdeal : ℝ) ≤ log ((p : ℝ) ^ finrank ℚ K) :=
        Real.log_le_log (by linarith) (by exact_mod_cast h1)
    _ = finrank ℚ K * log p := Real.log_pow _ _
    _ ≤ finrank ℚ K * log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
        gcongr

end SpreadPlaceBound

theorem spread_place_bound_holds : SpreadPlaceBound := by
  intro hSet hSp d s
  obtain ⟨D, hD⟩ := hSp d s
  refine ⟨4 * d * D * (s + s * s), by positivity, ?_⟩
  intro F _ _ _ hF b hb
  obtain ⟨E, _, _, _, hEndpoint, hFE, hFiniteBound, -⟩ := hD F hF b hb
  obtain ⟨P⟩ := hSet.exists_primes_under_ker_containing_and_avoiding F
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
  have hPart := hSet.part
  have hHtNonneg : 0 ≤ ht b := (hPart.1 (Fin s) (Fin s) b b (fun j => Or.inr (Or.inr ⟨j, rfl⟩))).1
  have hLogHeightLe : ∀ i, Height.logHeight₁ (elems4 i) ≤ finrank ℚ E * ht b := by
    intro i
    have h1 := hPart.2 E (Fin 1) (fun _ => elems4 i) 0
    have h2 := (hPart.1 (Fin s) (Fin 1) b (fun _ => b i) (fun _ => Or.inr (Or.inr ⟨i, rfl⟩))).2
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
    obtain ⟨w, -, t', ht', hwt⟩ := hSet.restrict E v hPlace ⟨P.p l, hp.ne_zero, hvp⟩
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

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
