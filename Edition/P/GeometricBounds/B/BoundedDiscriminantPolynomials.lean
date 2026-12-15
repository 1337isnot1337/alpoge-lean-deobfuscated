/- Reading edition
Collects arithmetic bounds on genus dependent exponents and seminorm estimates under ring
maps, and assembles them with universal filtrations and integral closure witnesses to
produce discriminant polynomials of bounded height and degree.
-/

import P.GeometricBounds.C.CellDecompositionStepInterfaces
import P.GeometricBounds.L.LaurentFiltrationBaseChangeAndDescent
import P.GeometricBounds.S.StandardFiltrationRing
import P.GeometricBounds.D.DerivativeDiscriminantWitnesses
import P.GeometricBounds.Q.QuarticIterationBounds
import P.GeometricBounds.D.DerivativeDiscriminantHeightBound

noncomputable section

open MvPolynomial ArithmeticCore.V.Vojta
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator

open DerivativeDiscriminantWitnesses QuarticIterationBounds logGrowthBound

variable {g : ℕ}

private theorem map_aeval6 {A B σ : Type} [CommRing A] [CommRing B] (ρ : A →+* B) (x : σ → A)
    (Q : MvPolynomial σ ℤ) : ρ (aeval x Q) = aeval (ρ ∘ x) Q :=
  MvPolynomial.comp_aeval_apply x ρ.toIntAlgHom Q

private theorem map_restrictCoordinates {A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) (C : SaturatedFiltration A g) {N : ℕ}
    (co : Fin N → ℕ × ℤ) : (C.map ρ).coordValue3 co = ρ ∘ C.coordValue3 co := rfl

private theorem seminorm_natCast_le {A : Type} [CommRing A] (ν : RingSeminorm A) (hν : ν 1 ≤ 1) (m : ℕ) :
    ν (m : A) ≤ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    exact (map_add_le_add ν _ _).trans (by linarith)

private theorem bounded_mono220 {σ : Type} {k k' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 k P) (hk : k ≤ k') :
    Bounded2 k' P :=
  ⟨h.1.trans hk, h.2.trans (Nat.pow_le_pow_right (by norm_num) hk)⟩

private theorem bounded_zero {σ : Type} (k : ℕ) : Bounded2 k (0 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  simp

private theorem map_id2 {A : Type} [CommRing A] (C : SaturatedFiltration A g) : C.map (RingHom.id A) = C := by
  cases C
  simp only [SaturatedFiltration.map, SaturatedFiltration.mk.injEq, true_and]
  funext j
  ext n
  rfl

private theorem two_mul_dvd_small (hg : 0 < g) : 2 * g ∣ small g :=
  Nat.dvd_factorial (by omega) (by nlinarith [Nat.le_self_pow (show 4 ≠ 0 by norm_num) (4 * g + 2)])

private theorem pow_four_add_one_le (hg : 0 < g) : (4 * g + 2) ^ 4 + 1 ≤ 10000 * g ^ 4 := by
  have : 4 * g + 2 ≤ 6 * g := by omega
  have h := Nat.pow_le_pow_left this 4
  rw [mul_pow] at h
  norm_num at h
  have := Nat.one_le_pow 4 g hg
  omega

private theorem mul_le_sq_bound (hg : 0 < g) : 20 * (g + (12 * (4 * g ^ 2 - 1) + 1) + 1) + 42 ≤ 10000 * g ^ 4 := by
  have h1 : g ≤ g ^ 2 := Nat.le_self_pow (by norm_num) g
  have h2 : g ^ 2 ≤ g ^ 4 := Nat.pow_le_pow_right hg (by norm_num)
  have h3 := Nat.one_le_pow 4 g hg
  omega

private theorem two_le_scaled_pow (hg : 0 < g) : 2 ≤ 10000 * g ^ 4 := by
  have := Nat.one_le_pow 4 g hg
  omega

private theorem card_le_iterate (hg : 0 < g) :
    ((4 * g + 2) ^ 4 + 1) ^ (4 * g + 2) * ((4 * g + 2) ^ 4 + 1) ^ (4 * g + 3) ≤ genusBound2 g := by
  have h3 := quartic_le_third_iterate hg
  have hK : (4 * g + 2) ^ 4 + 1 ≤ ex^[3] g := by
    refine le_trans ?_ h3
    exact pow_four_add_one_le hg
  have hE : 8 * g + 5 ≤ ex^[3] g := le_trans (by nlinarith [Nat.one_le_pow 4 g hg, Nat.le_self_pow (show 4 ≠ 0 by norm_num) g]) h3
  rw [← pow_add, show 4 * g + 2 + (4 * g + 3) = 8 * g + 5 by ring]
  refine (pow_le_next_iterate2 hK hE).trans (iterate_le_bound_of_quartic_count hg ?_)
  nlinarith [Nat.one_le_pow 4 g hg]

theorem bounded_discriminant_polynomials : DiscriminantPolynomialStep := by
  intro hBaseInput11 hBaseEstimates hSeries hStage hActionEstimates cell_stage_estimates g N S co hg hS hCoordInjective hrange
  obtain ⟨R, _, t, C, ht, hTSpec, hCS, hsurj, huniv, hRest⟩ := hActionEstimates g N S co hg hS hrange
  set K := (4 * g + 2) ^ 4 with hKEq
  set M := 12 * (4 * g ^ 2 - 1) + 1 with hMDef
  set n₀ := 20 * (g + M + 1) with hn₀
  have hu : IsUnit (small g : R) := ⟨⟨_, t, ht, by rw [mul_comm]; exact ht⟩, rfl⟩
  set t₂ : R := ((small g / (2 * g) : ℕ) : R) * t with hProductEq5
  have ht₂ : ((2 * g : ℕ) : R) * t₂ = 1 := by
    rw [hProductEq5, ← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' (two_mul_dvd_small hg), ht]
  let ι := (Fin (4 * g + 2) → Fin (K + 1)) × (Fin (4 * g + 3) → Fin (K + 1))
  let firstIndex : ι → Fin (4 * g + 2) → ℕ := fun i h => (i.1 h : ℕ)
  let secondIndex : ι → Fin (4 * g + 3) → ℕ := fun i h => (i.2 h : ℕ)
  have hd : ∀ i, ∃ d, C.IsDerivativeDiscriminantWitness t₂ (firstIndex i) (secondIndex i) d := fun i => exists_derivative_discriminant hStage hTSpec hg hu ht₂ _ _
  choose d hDeltaBound5 using hd
  obtain ⟨ν, hNuSpec, hNuBound, hrep⟩ := hBaseEstimates.1 R (Option (Fin N)) (fun o => o.elim t (C.coordValue3 co)) hsurj
  have hLowerN := quartic_le_third_iterate hg
  have hThreeLeN2 : 3 ≤ n₀ := by omega
  have hn : 10000 * g ^ 4 ≤ ex^[n₀] g := hLowerN.trans (iterate_ex_le_of_le hThreeLeN2 g)
  have hf : ∀ j ≤ M, HasBoundedCoeffs ν (ex^[n₀] g) (C.f j) := by
    intro j hj
    have h := hRest R (RingHom.id R) ν hNuSpec (hNuBound none) (fun p => hNuBound (some p)) j
    rw [map_id2] at h
    exact ((hSeries R ν hNuSpec).2.1 _ _ h).1 _ (iterate_ex_le_of_le (by omega) g)
  have hSmallLe : small g ≤ ex^[5] g := small_le_fivefold_ex g
  have h2 : 2 ≤ ex^[5] g := (two_le_scaled_pow hg).trans (hLowerN.trans (iterate_ex_le_of_le (by norm_num) g))
  have hNuTwoBound : ν t₂ ≤ 2 ^ ex^[n₀] g := by
    have h1 : ν t₂ ≤ (small g / (2 * g) : ℕ) * 2 :=
      (map_mul_le_mul ν _ _).trans (mul_le_mul (seminorm_natCast_le ν hNuSpec _) (hNuBound none) (apply_nonneg _ _)
        (Nat.cast_nonneg _))
    have h3 : (small g / (2 * g)) * 2 ≤ ex^[n₀] g :=
      ((Nat.mul_le_mul_right 2 (Nat.div_le_self _ _)).trans
        (by rw [mul_comm]; exact mul_le_iterate_ex_succ h2 hSmallLe)).trans (iterate_ex_le_of_le (by omega) g)
    refine h1.trans ?_
    exact_mod_cast (h3.trans (Nat.lt_two_pow_self).le)
  have hK : K ≤ ex^[n₀] g := (Nat.le_succ _).trans ((pow_four_add_one_le hg).trans hn)
  have hNuDBound : ∀ i, ν (d i) ≤ 2 ^ ex^[n₀ + 40] g := fun i =>
    derivative_discriminant_bound hStage hSeries hg (hDeltaBound5 i) (StandardFiltrationRing.is_monic_pole_f_of_two_mul_genus_le2 hTSpec le_rfl)
      (StandardFiltrationRing.is_monic_pole_f_of_two_mul_genus_le2 hTSpec (by omega)) (is_monic_pole_subst_computed_inputs hTSpec (by omega) _) (is_monic_pole_subst_computed_inputs hTSpec (by omega) _)
      (fun F₁ hF₁ => first_scaled_derivative_monic_pole hStage hTSpec hg ht₂ F₁ hF₁)
      (fun F₂ hF₂ y hy => second_derivative_sum_monic_pole hStage hTSpec hg hu _ _ F₂ hF₂ hy)
      ν hNuSpec n₀ hn hf hNuTwoBound (fun h => (Nat.le_of_lt_succ (i.1 h).2).trans hK)
      (fun h => (Nat.le_of_lt_succ (i.2 h).2).trans hK)
  set s := ex^[n₀ + 40] g with hs
  have hP : ∀ i, ∃ P, Bounded2 (s + 1) P ∧ aeval (fun o : Option (Fin N) => o.elim t (C.coordValue3 co)) P = d i :=
    fun i => hrep (d i) s (hNuDBound i)
  choose P hPb hNatDegEq using hP
  have hP₀ : ∀ i, ∃ P₀ : MvPolynomial (Fin N) ℤ, Bounded2 ((s + 1) * (small g + 1)) P₀ ∧
      ∀ (A : Type) [CommRing A] (x : Fin N → A) (u : A), (small g : ℕ) * u = 1 →
        aeval x P₀ = (small g : A) ^ (s + 1) * aeval (fun o : Option (Fin N) => o.elim u x) (P i) :=
    fun i => hBaseEstimates.2 (Fin N) (small g) (s + 1) (P i) (hPb i)
  choose P₀ hSizeAux15 hPZeroEq using hP₀
  have hsize : (s + 1) * (small g + 1) ≤ genusBound2 g := by
    have hTwoLeS : 2 ≤ s := h2.trans (iterate_ex_le_of_le (by omega) g)
    have hss : small g ≤ s := hSmallLe.trans (iterate_ex_le_of_le (by omega) g)
    have hA : 2 * s ≤ ex^[n₀ + 41] g := mul_le_iterate_ex_succ hTwoLeS le_rfl
    have hB : (2 * s) * (2 * s) ≤ ex^[n₀ + 42] g := mul_le_iterate_ex_succ hA hA
    have hC : (s + 1) * (small g + 1) ≤ (2 * s) * (2 * s) := Nat.mul_le_mul (by omega) (by omega)
    exact hC.trans (hB.trans (iterate_le_bound_of_quartic_count hg (mul_le_sq_bound hg)))
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hcard : Fintype.card ι ≤ genusBound2 g := by
    simp only [ι, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact card_le_iterate hg
  refine ⟨fun l => if h : (l : ℕ) < Fintype.card ι then P₀ (e.symm ⟨l, h⟩) else 0, fun l => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact bounded_mono220 (hSizeAux15 _) hsize
    · exact bounded_zero _
  intro R' _ D hu' hDSpec hSumBound hDLe L _ _ ρ
  set D' := D.map ρ with hD'
  have hBaseSpec : D'.IsStandard := BaseChange.isStandard_map2 ρ hDSpec
  have hBaseSum : D'.MatchedGenerated := BaseChange.matched_generated_map ρ hSumBound
  have hSmallNeZero : (small g : L) ≠ 0 := by
    have := hu'.map ρ
    rw [map_natCast] at this
    exact this.ne_zero
  obtain ⟨ρ', hRhoSpec⟩ := huniv L D' hSmallNeZero hBaseSpec hBaseSum (by rw [hD', ← hDLe]; rfl)
  have hSmallMulInv2 : (small g : L) * ρ' t = 1 := by rw [← map_natCast ρ', ← map_mul, ht, map_one]
  have hEvalEq : ∀ i, ρ (aeval (D.coordValue3 co) (P₀ i)) = (small g : L) ^ (s + 1) * ρ' (d i) := by
    intro i
    rw [map_aeval6, ← map_restrictCoordinates, ← hD', ← hRhoSpec, map_restrictCoordinates, ← map_aeval6, hPZeroEq i R (C.coordValue3 co) t ht,
      map_mul, map_pow, map_natCast, hNatDegEq]
  have hiff : ∀ i, ρ (aeval (D.coordValue3 co) (P₀ i)) ≠ 0 ↔ ρ' (d i) ≠ 0 := by
    intro i
    rw [hEvalEq]
    exact ⟨fun h h' => h (by rw [h', mul_zero]), fun h => mul_ne_zero (pow_ne_zero _ hSmallNeZero) h⟩
  have hTwoGMulInv : ((2 * g : ℕ) : L) * ρ' t₂ = 1 := by rw [← map_natCast ρ', ← map_mul, ht₂, map_one]
  rw [cell_stage_estimates L g D' (ρ' t₂) hg hSmallNeZero hTwoGMulInv hBaseSpec]
  have hSmallUnit4 : IsUnit (small g : L) := isUnit_iff_ne_zero.2 hSmallNeZero
  constructor
  · rintro ⟨l, hl⟩
    dsimp only at hl
    split_ifs at hl with h
    · set i := e.symm ⟨l, h⟩
      refine ⟨firstIndex i, secondIndex i, ρ' (d i), fun h' => (Nat.le_of_lt_succ (i.1 h').2),
        fun h' => (Nat.le_of_lt_succ (i.2 h').2), ?_, (hiff i).1 hl⟩
      rw [← hRhoSpec]
      exact derivative_discriminant_map hStage hTSpec hg hu ht₂ (hDeltaBound5 i) ρ'
    · exact absurd (by simp) hl
  · rintro ⟨b, b', d', hb, hb', hd', hRel⟩
    let i : ι := (fun h => ⟨b h, Nat.lt_succ_of_le (hb h)⟩, fun h => ⟨b' h, Nat.lt_succ_of_le (hb' h)⟩)
    have hIndexFst : firstIndex i = b := rfl
    have hIndexSnd : secondIndex i = b' := rfl
    have hRelImage : D'.IsDerivativeDiscriminantWitness (ρ' t₂) b b' (ρ' (d i)) := by
      rw [← hRhoSpec, ← hIndexFst, ← hIndexSnd]
      exact derivative_discriminant_map hStage hTSpec hg hu ht₂ (hDeltaBound5 i) ρ'
    have heq := derivative_discriminant_unique hStage hBaseSpec hg hSmallUnit4 hTwoGMulInv hd' hRelImage
    refine ⟨⟨e i, (e i).2.trans_le hcard⟩, ?_⟩
    dsimp only
    simp only [(e i).2, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
    rw [hiff i, ← heq]
    exact hRel

end ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator
