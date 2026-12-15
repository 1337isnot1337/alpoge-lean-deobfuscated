/- Reading edition
Combines normalization and basis change estimates to bound gap minor determinants and
coefficients of the transformed standard filtration under explicit seminorm hypotheses.
-/

import P.GeometricBounds.C.CellDecompositionStepInterfaces
import P.GeometricBounds.L.LinearIterationAndFactorialBounds
import P.GeometricBounds.D.DerivativeDiscriminantWitnesses
import P.GeometricBounds.L.LaurentFiltrationBaseChangeAndDescent

noncomputable section

open MvPolynomial ArithmeticCore.V.Vojta
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator.NormalizedFiltrationBounds
open LaurentFiltrations
open HahnSeries (single)

variable {g : ℕ}

section Norms

variable {A : Type} [CommRing A]

private theorem iterate_ex_comp_apply (k m : ℕ) : ex^[k] (ex^[m] g) = ex^[k + m] g :=
  (Function.iterate_add_apply ex k m g).symm

private theorem iterate_ex_mono {k k' : ℕ} (h : k ≤ k') : ex^[k] g ≤ ex^[k'] g :=
  LinearIterationBounds.monotone_iterate_ex2 g h

private theorem genus_bounds_le_iterate_ex {k : ℕ} (hk : 2 ≤ k) : 4 * g + 2 ≤ ex^[k] g ∧ (4 * g + 2) ^ 2 ≤ ex^[k] g ∧
    6 ≤ ex^[k] g := by
  have hIterBound := LinearIterationBounds.genus_eighth_pow_add_two_le_iterate g hk
  have h1 : 4 * g + 2 ≤ (4 * g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  have h2 : (4 * g + 2) ^ 2 ≤ (4 * g + 2) ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 4 ≤ (4 * g + 2) ^ 2 := by nlinarith
  omega

private theorem mul_le_ex_of_le_add_two2 {c x : ℕ} (hc : c ≤ x + 2) : c * x ≤ ex x := by
  unfold ex
  calc c * x ≤ (x + 2) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hc (by omega)
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem seminorm_nat_cast_le2 (ν : RingSeminorm A) (hν : ν 1 ≤ 1) (k : ℕ) : ν (k : A) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    calc ν ((k : A) + 1) ≤ ν (k : A) + ν 1 := map_add_le_add ν _ _
      _ ≤ k + 1 := by linarith

private theorem nth_nongap_lt_two_genus {C : SaturatedFiltration A g} (hC : C.IsStandard) {a : ℕ} (ha : a < g) :
    Nat.nth (· ∉ C.order_nonpos_and_gap_encard_eq) a < 2 * g := by
  apply Nat.nth_lt_of_lt_count
  rw [Nat.count_eq_card_filter_range]
  have hsub : C.order_nonpos_and_gap_encard_eq ⊆ Finset.range (2 * g) := fun i hi => Finset.mem_range.2 (hC.range i hi).2
  have hf : (Finset.range (2 * g)).filter (· ∉ C.order_nonpos_and_gap_encard_eq) = Finset.range (2 * g) \ C.order_nonpos_and_gap_encard_eq := by
    ext i; simp
  rw [hf, Finset.card_sdiff_of_subset hsub, Finset.card_range, hC.card]
  omega

private theorem normalized_filtration_series_bound (hHeightScale4 : SeminormBoundRules) (series_action_bound : MonomialNormalizationBound) (ν : RingSeminorm A) (hν : ν 1 ≤ 1)
    (hg : 0 < g) {C : SaturatedFiltration A g} {t : A} (ht : (small g : A) * t = 1) (hNuLe12 : ν t ≤ 2)
    (b : Fin (2 * g) → A) (hb : ∀ h, ν (b h) ≤ 2) (hf : ∀ j, HasBoundedCoeffs ν (ex^[20 * (g + j + 1)] g) (C.f j))
    {Φ : A⸨X⸩ ≃ₐ[A] A⸨X⸩} (hΦ : IsLeadingScaledAuto 1 Φ) (hPhiEq21 : Φ (C.subst_computed_inputs b) = single (-(2 * g : ℕ) : ℤ) 1) :
    ∀ j ≤ 4 * g + 1, HasBoundedCoeffs ν (ex^[100 * g + 47] g) (Φ (C.f j)) := by
  have additionLawsExistIff := hHeightScale4 A ν hν
  obtain ⟨s, hs⟩ : ∃ s, s = ex^[100 * g + 40] g := ⟨_, rfl⟩
  have hSixLe : 6 ≤ s := hs ▸ (genus_bounds_le_iterate_ex (by omega)).2.2
  have hSLower3 : 4 * g + 2 ≤ s := hs ▸ (genus_bounds_le_iterate_ex (by omega)).1
  have hmono : ∀ y : A⸨X⸩, ∀ k k' : ℕ, HasBoundedCoeffs ν k y → k ≤ k' → HasBoundedCoeffs ν k' y := fun y k k' h hk =>
    (additionLawsExistIff.2.1 k y h).1 k' hk
  have hf' : ∀ j ≤ 4 * g + 1, HasBoundedCoeffs ν s (C.f j) := fun j hj =>
    hmono _ _ _ (hf j) (by rw [hs]; exact iterate_ex_mono (k := 20 * (g + j + 1)) (k' := 100 * g + 40) (by omega))
  have two_le : ∀ k : ℕ, 1 ≤ k → (2 : ℝ) ≤ 2 ^ k := fun k hk => by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
  have hTerms : ∀ h ∈ (Finset.univ : Finset (Fin (2 * g))), HasBoundedCoeffs ν (2 * s) (b h • C.f h) := fun h _ =>
    (additionLawsExistIff.2.1 s _ (hf' h (by omega))).2.2.2.1 _ ((hb h).trans (two_le s (by omega)))
  have hsum := additionLawsExistIff.2.2.1 (Fin (2 * g)) Finset.univ (fun h => b h • C.f h) (2 * s)
    (by
      rw [Finset.card_univ, Fintype.card_fin]
      exact (show 2 * g ≤ s by omega).trans ((Nat.lt_two_pow_self).le.trans
        (Nat.pow_le_pow_right (by norm_num) (by omega))))
    hTerms
  have hSubst : HasBoundedCoeffs ν (ex^[100 * g + 41] g) (C.subst_computed_inputs b) := by
    have h2 := additionLawsExistIff.2.2.1 (Fin 2) Finset.univ ![C.f (2 * g), ∑ h, b h • C.f h] (2 * (2 * s))
      (by simp; exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
      (fun i _ => by
        fin_cases i
        · exact hmono _ _ _ (hf' (2 * g) (by omega)) (by omega)
        · exact hsum)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    refine hmono _ _ _ h2 ?_
    rw [Function.iterate_succ_apply', ← hs]
    calc 2 * (2 * (2 * s)) = 8 * s := by ring
      _ ≤ ex s := mul_le_ex_of_le_add_two2 (by omega)
  have hdvd : 2 * g ∣ small g := by
    have hSmallEq : small g = ((4 * g + 2) ^ 4).factorial := rfl
    rw [hSmallEq]
    exact Nat.dvd_factorial (by omega) ((show 2 * g ≤ 4 * g + 2 by omega).trans (Nat.le_self_pow (by norm_num) _))
  obtain ⟨k, hk⟩ : ∃ k, k = small g / (2 * g) := ⟨_, rfl⟩
  have hInvEq : ((2 * g : ℕ) : A) * ((k : A) * t) = 1 := by
    rw [← mul_assoc, ← Nat.cast_mul, hk, Nat.mul_div_cancel' hdvd, ht]
  have hIterLe := genus_bounds_le_iterate_ex (g := g) (k := 100 * g + 41) (by omega)
  have hNuLe : ν ((k : A) * t) ≤ 2 ^ ex^[100 * g + 41] g := by
    have hSmallBound := LinearIterationBounds.twice_small_add_one_le_pow_iterate g (k := 2) le_rfl
    have hkle : k ≤ small g := hk ▸ Nat.div_le_self _ _
    calc ν ((k : A) * t) ≤ ν (k : A) * ν t := map_mul_le_mul ν _ _
      _ ≤ (k : ℝ) * 2 := mul_le_mul (seminorm_nat_cast_le2 ν hν k) hNuLe12 (apply_nonneg ν t) (by positivity)
      _ ≤ (2 ^ ex^[2] g : ℕ) := by
        have : k * 2 ≤ 2 ^ ex^[2] g := by omega
        exact_mod_cast this
      _ ≤ 2 ^ ex^[100 * g + 41] g := by
        push_cast
        exact pow_le_pow_right₀ (by norm_num) (iterate_ex_mono (by omega))
  intro j hj
  have hsLe : s ≤ ex^[100 * g + 41] g := by
    rw [hs]; exact iterate_ex_mono (k := 100 * g + 40) (k' := 100 * g + 41) (by omega)
  have hz : HasBoundedCoeffs ν (ex^[100 * g + 41] g) (C.f j) := hmono _ _ _ (hf' j hj) hsLe
  have := series_action_bound A ν (2 * g) (ex^[100 * g + 41] g) ((k : A) * t) (C.subst_computed_inputs b) (C.f j) Φ (by omega) (by omega)
    hInvEq hν hNuLe hΦ hPhiEq21 hSubst hz
  rwa [iterate_ex_comp_apply, show 6 + (100 * g + 41) = 100 * g + 47 by ring] at this

theorem changed_filtration_coeff_bounds (hHeightScale4 : SeminormBoundRules) (series_action_bound : MonomialNormalizationBound)
    (series_action_aux : BasisChangeCoefficientBounds) (ν : RingSeminorm A) (hν : ν 1 ≤ 1) (hg : 0 < g) {C C' : SaturatedFiltration A g}
    (hC : C.IsStandard) (hC' : C'.IsStandard) {t : A} (ht : (small g : A) * t = 1) (hNuLe12 : ν t ≤ 2)
    (b : Fin (2 * g) → A) (hb : ∀ h, ν (b h) ≤ 2) (hf : ∀ j, HasBoundedCoeffs ν (ex^[20 * (g + j + 1)] g) (C.f j))
    {Φ : A⸨X⸩ ≃ₐ[A] A⸨X⸩} (hΦ : IsLeadingScaledAuto 1 Φ) (hPhiEq21 : Φ (C.subst_computed_inputs b) = single (-(2 * g : ℕ) : ℤ) 1)
    (hiso : C.EquivariantBasisChanges C' 1 Φ) {w : A} (hw : C.gapMinorDet Φ C'.order_nonpos_and_gap_encard_eq * w = 1) (hNuW : ν w ≤ 2) :
    ν C'.base_scale_input ≤ 2 ^ ex^[109 * g + 68] g ∧
      ∀ j ≤ 4 * g + 1, ∀ n ≤ ((4 * g + 2) ^ 2 : ℤ), ν ((C'.f j).coeff n) ≤ 2 ^ ex^[109 * g + 68] g := by
  have additionLawsExistIff := hHeightScale4 A ν hν
  have hLinAll := normalized_filtration_series_bound hHeightScale4 series_action_bound ν hν hg ht hNuLe12 b hb hf hΦ hPhiEq21
  have hs := genus_bounds_le_iterate_ex (g := g) (k := 100 * g + 47) (by omega)
  have hNuWBound : ν w ≤ 2 ^ ex^[100 * g + 47] g :=
    hNuW.trans (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ ex^[100 * g + 47] g))
  obtain ⟨hIsoSpec, hIsoAux⟩ := series_action_aux A ν g (ex^[100 * g + 47] g) w C C' Φ hν (by omega) hC hC' hiso hw hNuWBound hLinAll
  rw [iterate_ex_comp_apply] at hIsoSpec hIsoAux
  refine ⟨hIsoAux.trans (pow_le_pow_right₀ (by norm_num) (iterate_ex_mono (by omega))), fun j hj n hn => ?_⟩
  have hIterBound2 := genus_bounds_le_iterate_ex (g := g) (k := 9 * (g + 1) + (100 * g + 47)) (by omega)
  have hn' : n ≤ ((ex^[9 * (g + 1) + (100 * g + 47)] g : ℕ) : ℤ) :=
    hn.trans (by exact_mod_cast hIterBound2.2.1)
  have := (additionLawsExistIff.2.1 _ _ (hIsoSpec j hj)).2.2.2.2.2 n hn'
  refine this.trans (pow_le_pow_right₀ (by norm_num) ?_)
  rw [← Function.iterate_succ_apply' ex]
  exact iterate_ex_mono (by omega)

theorem gap_minor_det_seminorm_bound (hHeightScale4 : SeminormBoundRules) (series_action_bound : MonomialNormalizationBound)
    (ν : RingSeminorm A) (hν : ν 1 ≤ 1) (hg : 0 < g) {C : SaturatedFiltration A g}
    (hC : C.IsStandard) {t : A} (ht : (small g : A) * t = 1) (hNuLe12 : ν t ≤ 2)
    (b : Fin (2 * g) → A) (hb : ∀ h, ν (b h) ≤ 2) (hf : ∀ j, HasBoundedCoeffs ν (ex^[20 * (g + j + 1)] g) (C.f j))
    {Φ : A⸨X⸩ ≃ₐ[A] A⸨X⸩} (hΦ : IsLeadingScaledAuto 1 Φ) (hPhiEq21 : Φ (C.subst_computed_inputs b) = single (-(2 * g : ℕ) : ℤ) 1)
    (S : Finset ℕ) : ν (C.gapMinorDet Φ S) ≤ 2 ^ ex^[109 * g + 68] g := by
  have additionLawsExistIff := hHeightScale4 A ν hν
  have hLinAll := normalized_filtration_series_bound hHeightScale4 series_action_bound ν hν hg ht hNuLe12 b hb hf hΦ hPhiEq21
  have hs := genus_bounds_le_iterate_ex (g := g) (k := 100 * g + 48) (by omega)
  have hentry : ∀ a c : Fin g, ν ((Φ (C.f (Nat.nth (· ∉ C.order_nonpos_and_gap_encard_eq) a))).coeff (-(Nat.nth (· ∉ S) c : ℤ))) ≤
      2 ^ ex^[100 * g + 48] g := by
    intro a c
    have hlt := nth_nongap_lt_two_genus hC a.2
    have := (additionLawsExistIff.2.1 (ex^[100 * g + 47] g) _ (hLinAll (Nat.nth (· ∉ C.order_nonpos_and_gap_encard_eq) a) (by omega))).2.2.2.2.2 (-(Nat.nth (· ∉ S) c : ℤ))
      (by omega)
    rwa [← Function.iterate_succ_apply' ex] at this
  have hEntry := (additionLawsExistIff.2.2.2.2 (Fin g) _ (ex^[100 * g + 48] g) (by rw [Fintype.card_fin]; omega) hentry).1
  unfold SaturatedFiltration.gapMinorDet
  refine hEntry.trans (pow_le_pow_right₀ (by norm_num) ?_)
  rw [← Function.iterate_succ_apply' ex]
  exact iterate_ex_mono (by omega)

end Norms

end ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator.NormalizedFiltrationBounds
