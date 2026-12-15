/- Reading edition
Combines specialized filtration estimates with monomial normalization to bound transformed
series and gap minor determinants, using the count of nongaps below twice the genus.
-/

import P.GeometricBounds.C.CellDecompositionStepInterfaces

noncomputable section

open MvPolynomial ArithmeticCore.V.Vojta
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator.SpecializedGapMinorBounds
open LaurentFiltrations
open HahnSeries (single)

variable {BaseRing : Type} [CommRing BaseRing] {g : ℕ}

theorem eight_mul_add_two_le_ex (n : ℕ) : 8 * n + 2 ≤ ex n := by
  unfold ex
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  · have h3 : (n + 2) ^ 3 ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : (n + 2) ^ 3 = (n + 2) * (n + 2) * (n + 2) := by ring
    have h5 : 8 * n + 2 ≤ (n + 2) * (n + 2) * (n + 2) := by nlinarith
    omega

theorem id_le_ex : id ≤ ex := fun n => by
  have := eight_mul_add_two_le_ex n
  simp only [id]
  omega

theorem iterate_ex_le_of_le2 {a b : ℕ} (h : a ≤ b) (n : ℕ) : ex^[a] n ≤ ex^[b] n :=
  Function.monotone_iterate_of_id_le id_le_ex h n

theorem ex_monotone6 : Monotone ex := fun a b h => by
  unfold ex
  calc (a + 2) ^ (a + 2) ≤ (b + 2) ^ (a + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem small_le_third_iterate (g : ℕ) : small g ≤ ex^[3] g := by
  have hX := eight_mul_add_two_le_ex g
  have hm : (4 * g + 2) ^ 4 ≤ ex (ex g) := by
    unfold ex at *
    calc (4 * g + 2) ^ 4 ≤ ((g + 2) ^ (g + 2) + 2) ^ 4 := Nat.pow_le_pow_left (by omega) _
      _ ≤ ((g + 2) ^ (g + 2) + 2) ^ ((g + 2) ^ (g + 2) + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : small g ≤ ex ((4 * g + 2) ^ 4) := by
    unfold small ex
    calc ((4 * g + 2) ^ 4).factorial ≤ ((4 * g + 2) ^ 4) ^ ((4 * g + 2) ^ 4) := Nat.factorial_le_pow _
      _ ≤ ((4 * g + 2) ^ 4 + 2) ^ ((4 * g + 2) ^ 4) := Nat.pow_le_pow_left (by omega) _
      _ ≤ ((4 * g + 2) ^ 4 + 2) ^ ((4 * g + 2) ^ 4 + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  calc small g ≤ ex ((4 * g + 2) ^ 4) := h1
    _ ≤ ex (ex (ex g)) := ex_monotone6 hm
    _ = ex^[3] g := rfl

theorem ring_seminorm_nat_cast_le {T : Type} [CommRing T] (ν : RingSeminorm T) (h1 : ν 1 ≤ 1) (n : ℕ) :
    ν (n : T) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    calc ν ((n : T) + 1) ≤ ν n + ν 1 := map_add_le_add ν _ _
      _ ≤ n + 1 := add_le_add ih h1

theorem count_nongaps_below_two_genus {G : Finset ℕ} (hG : IsGapSet g G) :
    Nat.count (· ∉ G) (2 * g) = g := by
  rw [Nat.count_eq_card_filter_range]
  have hsub : (Finset.range (2 * g)).filter (· ∈ G) = G := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    exact fun hi => (hG.2 i hi).2
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * g)) (· ∈ G)
  rw [hsub, Finset.card_range, hG.1] at h
  omega

theorem nth_nongap_lt_two_genus2 {G : Finset ℕ} (hG : IsGapSet g G) (a : Fin g) :
    Nat.nth (· ∉ G) a < 2 * g :=
  Nat.nth_lt_of_lt_count (by rw [count_nongaps_below_two_genus hG]; exact a.2)

theorem normalized_series_and_gap_minor_bound (hHeightScale5 : SeminormBoundRules) (hMonomialNorm : MonomialNormalizationBound) (C : SaturatedFiltration BaseRing g) (hg : 0 < g)
    (hC : C.IsStandard) (invSmall : BaseRing) (ht : (small g : BaseRing) * invSmall = 1) {N : ℕ} (co : Fin N → ℕ × ℤ)
    (hbound : ∀ (R' : Type) [CommRing R'] (ρ : BaseRing →+* R') (ν : RingSeminorm R'), ν 1 ≤ 1 → ν (ρ invSmall) ≤ 2 →
      (∀ p, ν (ρ (C.coordValue3 co p)) ≤ 2) → ∀ j, HasBoundedCoeffs ν (ex^[20 * (g + j + 1)] g) ((C.map ρ).f j))
    {T : Type} [CommRing T] (κ : BaseRing →+* T) (b : Fin (2 * g) → T) (ν : RingSeminorm T)
    (Φ : T⸨X⸩ ≃ₐ[T] T⸨X⸩) (h1 : ν 1 ≤ 1) (hInvNormLe2 : ν (κ invSmall) ≤ 2) (hcb : ∀ p, ν (κ (C.coordValue3 co p)) ≤ 2)
    (hbNormLe : ∀ h, ν (b h) ≤ 2) (hΦ : IsLeadingScaledAuto 1 Φ)
    (hPhiY2 : Φ ((C.map κ).subst_computed_inputs b) = single (-(2 * g : ℕ) : ℤ) 1) (S : Finset ℕ) :
    (∀ j ≤ 4 * g + 1, HasBoundedCoeffs ν (ex^[20 * (5 * g + 2) + 8] g) (Φ ((C.map κ).f j))) ∧
      ν ((C.map κ).gapMinorDet Φ S) ≤ 2 ^ ex^[20 * (5 * g + 2) + 10] g := by
  classical
  have L := hHeightScale5 T ν h1
  have mono : ∀ {s s' : ℕ} {y : T⸨X⸩}, HasBoundedCoeffs ν s y → s ≤ s' → HasBoundedCoeffs ν s' y := fun hy hss => (L.2.1 _ _ hy).1 _ hss
  set k₀ := 20 * (5 * g + 2) with hk₀
  set s₀ := ex^[k₀] g with hs₀
  have hgLe5 : g ≤ s₀ := by
    have := iterate_ex_le_of_le2 (show 0 ≤ k₀ by omega) g
    simpa using this
  have hSmallLe : small g ≤ s₀ := (small_le_third_iterate g).trans (iterate_ex_le_of_le2 (by omega) g)
  have hf : ∀ j ≤ 4 * g + 1, HasBoundedCoeffs ν s₀ ((C.map κ).f j) := fun j hj =>
    mono (hbound T κ ν h1 hInvNormLe2 hcb j) (iterate_ex_le_of_le2 (by omega) g)
  have two_le : ∀ {s : ℕ}, 1 ≤ s → (2 : ℝ) ≤ 2 ^ s := fun hs => by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ _ := pow_le_pow_right₀ (by norm_num) hs
  have hOneLeS0 : 1 ≤ s₀ := by omega
  have hLinApprox2 : ∀ h : Fin (2 * g), HasBoundedCoeffs ν (2 * s₀) (b h • (C.map κ).f h) := fun h =>
    (L.2.1 _ _ (hf h (by omega))).2.2.2.1 _ ((hbNormLe h).trans (two_le hOneLeS0))
  have hsum : HasBoundedCoeffs ν (2 * (2 * s₀)) (∑ h, b h • (C.map κ).f h) := by
    refine L.2.2.1 (Fin (2 * g)) Finset.univ _ (2 * s₀) ?_ fun h _ => hLinApprox2 h
    rw [Finset.card_univ, Fintype.card_fin]
    calc 2 * g ≤ 2 * s₀ := by omega
      _ ≤ 2 ^ (2 * s₀) := (Nat.lt_two_pow_self).le
  have hSumLinApprox : HasBoundedCoeffs ν (2 * (2 * (2 * s₀))) ((C.map κ).subst_computed_inputs b) := by
    have e : (C.map κ).subst_computed_inputs b = ∑ i : Fin 2, ![(C.map κ).f (2 * g), ∑ h, b h • (C.map κ).f h] i := by
      simp [SaturatedFiltration.subst_computed_inputs, Fin.sum_univ_two]
    rw [e]
    refine L.2.2.1 (Fin 2) Finset.univ _ (2 * (2 * s₀)) ?_ fun i _ => ?_
    · rw [Finset.card_univ, Fintype.card_fin]
      calc 2 ≤ 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 * (2 * s₀)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    · fin_cases i
      · exact mono (hf _ (by omega)) (by omega)
      · exact hsum
  set s₁ := ex s₀ with hs₁
  have hAtS := eight_mul_add_two_le_ex s₀
  have hLinApprox : HasBoundedCoeffs ν s₁ ((C.map κ).subst_computed_inputs b) := mono hSumLinApprox (by omega)
  have hf₁ : ∀ j ≤ 4 * g + 1, HasBoundedCoeffs ν s₁ ((C.map κ).f j) := fun j hj => mono (hf j hj) (by omega)
  have hdvd : 2 * g ∣ small g := Nat.dvd_factorial (by omega)
    ((show 2 * g ≤ 4 * g + 2 by omega).trans (Nat.le_self_pow (by norm_num) _))
  set t : T := ((small g / (2 * g) : ℕ) : T) * κ invSmall with htDef
  have hat : ((2 * g : ℕ) : T) * t = 1 := by
    rw [htDef, ← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
    have := congrArg κ ht
    simpa using this
  have hNuLePow : ν t ≤ 2 ^ s₁ := by
    have e1 : ν t ≤ ((small g / (2 * g) : ℕ) : ℝ) * 2 :=
      (map_mul_le_mul ν _ _).trans (mul_le_mul (ring_seminorm_nat_cast_le ν h1 _) hInvNormLe2 (by positivity) (by positivity))
    have e2 : ((small g / (2 * g) : ℕ) : ℝ) * 2 ≤ ((2 * s₀ : ℕ) : ℝ) := by
      have : small g / (2 * g) ≤ s₀ := (Nat.div_le_self _ _).trans hSmallLe
      have : ((small g / (2 * g) : ℕ) : ℝ) ≤ s₀ := by exact_mod_cast this
      push_cast
      linarith
    have hTwoS0LePow : ((2 * s₀ : ℕ) : ℝ) ≤ 2 ^ s₁ := by
      have : 2 * s₀ < 2 ^ s₁ := lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
      exact_mod_cast this.le
    exact e1.trans (e2.trans hTwoS0LePow)
  have hPhiLinApprox : ∀ j ≤ 4 * g + 1, HasBoundedCoeffs ν (ex^[k₀ + 8] g) (Φ ((C.map κ).f j)) := fun j hj => by
    have h := hMonomialNorm T ν (2 * g) s₁ t ((C.map κ).subst_computed_inputs b) ((C.map κ).f j) Φ (by omega) (by omega) hat h1 hNuLePow hΦ
      hPhiY2 hLinApprox (hf₁ j hj)
    refine mono h ?_
    have e : ex^[6] s₁ = ex^[k₀ + 7] g := by
      rw [show k₀ + 7 = 6 + (k₀ + 1) by omega, Function.iterate_add_apply, Function.iterate_succ_apply' ex k₀ g]
    rw [e]
    exact iterate_ex_le_of_le2 (by omega) g
  refine ⟨hPhiLinApprox, ?_⟩
  set s₂ := ex^[k₀ + 8] g with hs₂
  have hcell : IsGapSet g C.order_nonpos_and_gap_encard_eq := ⟨hC.card, hC.range⟩
  have hEntryBound : ∀ a c : Fin g, ν ((Matrix.of fun a b : Fin g => (Φ ((C.map κ).f (Nat.nth (· ∉ (C.map κ).order_nonpos_and_gap_encard_eq) a))).coeff
      (-(Nat.nth (· ∉ S) b : ℤ))) a c) ≤ 2 ^ ex s₂ := fun a c => by
    have hlt : Nat.nth (· ∉ C.order_nonpos_and_gap_encard_eq) a < 2 * g := nth_nongap_lt_two_genus2 hcell a
    simp only [Matrix.of_apply]
    exact (L.2.1 _ _ (hPhiLinApprox _ (by change Nat.nth (· ∉ C.order_nonpos_and_gap_encard_eq) a ≤ 4 * g + 1; omega))).2.2.2.2.2 _ (by omega)
  have hg₂ : Fintype.card (Fin g) ≤ ex s₂ := by
    rw [Fintype.card_fin]
    have := eight_mul_add_two_le_ex s₂
    have := iterate_ex_le_of_le2 (show 0 ≤ k₀ + 8 by omega) g
    simp only [Function.iterate_zero, id] at this
    omega
  have hLSpec := (L.2.2.2.2 (Fin g) _ (ex s₂) hg₂ hEntryBound).1
  have e : ex (ex s₂) = ex^[k₀ + 10] g := by
    rw [show k₀ + 10 = k₀ + 8 + 1 + 1 by omega, Function.iterate_succ_apply' ex (k₀ + 8 + 1) g,
      Function.iterate_succ_apply' ex (k₀ + 8) g]
  rw [← e]
  exact hLSpec

end ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator.SpecializedGapMinorBounds
