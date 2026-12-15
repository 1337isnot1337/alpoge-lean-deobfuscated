/- Reading edition
Proves an extension height bound by transferring integrality, algebraicity, and
transcendence bases between ℚ and the bottom intermediate field, then clearing
denominators coprime to a prime polynomial.
-/

import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.B.BoundedIntegerPolynomialClosure
import P.Arithmetic.D.DegreeBoundFromInvertedCoordinate
import P.Arithmetic.V.ValuativeTracePolynomiality
import P.Arithmetic.I.InvertingIndependentCoordinates
import P.GeometricBounds.D.DivisorialLogJacobianPipelineSpec

noncomputable section

namespace ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm

open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta
open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta

namespace bounded_denominator_reduction

variable {K : Type} [Field K] [CharZero K]

def ratEquivBot : ℚ ≃+* (⊥ : IntermediateField ℚ K) :=
  (IntermediateField.botEquiv ℚ K).symm.toRingEquiv

theorem aeval_map_equiv_rat_bot {σ : Type} (T : σ → K) (c : MvPolynomial σ ℚ) :
    aeval T (MvPolynomial.mapEquiv σ (ratEquivBot (K := K)) c) = aeval T c := by
  rw [MvPolynomial.mapEquiv_apply]
  change eval₂ (algebraMap _ K) T (map _ c) = eval₂ (algebraMap ℚ K) T c
  rw [eval₂_map]
  congr 1

theorem exists_rat_polynomial_map_equiv_eq {σ : Type} (c : MvPolynomial σ (⊥ : IntermediateField ℚ K)) :
    ∃ c' : MvPolynomial σ ℚ, MvPolynomial.mapEquiv σ (ratEquivBot (K := K)) c' = c :=
  ⟨_, RingEquiv.apply_symm_apply _ c⟩

theorem mem_adjoin_rat_of_mem_adjoin_bot {S : Set K} {x : K}
    (hx : x ∈ Algebra.adjoin (⊥ : IntermediateField ℚ K) S) : x ∈ Algebra.adjoin ℚ S := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap r =>
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 r.2
    have h : algebraMap (⊥ : IntermediateField ℚ K) K r = algebraMap ℚ K a := ha.symm
    rw [h]
    exact Subalgebra.algebraMap_mem _ a
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem mem_adjoin_bot_of_mem_adjoin_rat {S : Set K} {x : K} (hx : x ∈ Algebra.adjoin ℚ S) :
    x ∈ Algebra.adjoin (⊥ : IntermediateField ℚ K) S := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap r =>
    rw [IsScalarTower.algebraMap_apply ℚ (⊥ : IntermediateField ℚ K) K]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem aeval_bot_mem_adjoin_rat {n : ℕ} (T : Fin n → K)
    (c : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ K)) :
    aeval T c ∈ Algebra.adjoin ℚ (Set.range T) := by
  apply mem_adjoin_rat_of_mem_adjoin_bot
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨c, rfl⟩

theorem is_integral_of_mem_subalgebra9 {R : Type} [CommRing R] [Algebra R K] (A : Subalgebra R K) {x : K}
    (hx : x ∈ A) : IsIntegral A x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : A))

def subalgebraInclusion3 {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] [Algebra R₁ K] [Algebra R₂ K]
    (A₁ : Subalgebra R₁ K) (A₂ : Subalgebra R₂ K) (h : ∀ x ∈ A₁, x ∈ A₂) : A₁ →+* A₂ where
  toFun a := ⟨a, h a a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem is_integral_of_subalgebra_subset {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] [Algebra R₁ K] [Algebra R₂ K]
    (A₁ : Subalgebra R₁ K) (A₂ : Subalgebra R₂ K) (h : ∀ x ∈ A₁, x ∈ A₂) {x : K}
    (hx : IsIntegral A₁ x) : IsIntegral A₂ x := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map (subalgebraInclusion3 A₁ A₂ h), hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hpx

theorem is_algebraic_of_subalgebra_subset {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] [Algebra R₁ K]
    [Algebra R₂ K] (A₁ : Subalgebra R₁ K) (A₂ : Subalgebra R₂ K) (h : ∀ x ∈ A₁, x ∈ A₂) {x : K}
    (hx : IsAlgebraic A₁ x) : IsAlgebraic A₂ x := by
  obtain ⟨p, hp0, hpx⟩ := hx
  have hf : Function.Injective (subalgebraInclusion3 A₁ A₂ h) := fun a b hab => by
    have h' := congrArg Subtype.val hab
    exact Subtype.ext h'
  refine ⟨p.map (subalgebraInclusion3 A₁ A₂ h), (Polynomial.map_ne_zero_iff hf).2 hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hpx
  exact hpx

theorem transcendence_basis_bot_of_rat {n : ℕ} {T : Fin n → K} (hT : IsTranscendenceBasis ℚ T) :
    IsTranscendenceBasis (⊥ : IntermediateField ℚ K) T := by
  obtain ⟨hind, halg⟩ := isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.1 hT
  refine isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.2 ⟨?_, ?_⟩
  · refine algebraicIndependent_iff.2 fun p hp => ?_
    obtain ⟨c, rfl⟩ := exists_rat_polynomial_map_equiv_eq p
    rw [aeval_map_equiv_rat_bot] at hp
    rw [algebraicIndependent_iff.1 hind c hp, map_zero]
  · exact ⟨fun x => is_algebraic_of_subalgebra_subset _ _ (fun y hy => mem_adjoin_bot_of_mem_adjoin_rat hy)
      (halg.isAlgebraic x)⟩

theorem fg_top_over_bot_of_adjoin_eq_top2 {ι : Type} [Fintype ι] (y : ι → K)
    (hy : IntermediateField.adjoin ℚ (Set.range y) = ⊤) :
    (⊤ : IntermediateField (⊥ : IntermediateField ℚ K) K).FG := by
  classical
  refine ⟨Finset.univ.image y, ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  apply IntermediateField.restrictScalars_injective ℚ
  rw [IntermediateField.restrictScalars_adjoin, IntermediateField.restrictScalars_top,
    eq_top_iff, ← hy]
  exact IntermediateField.adjoin.mono _ _ _ Set.subset_union_right

theorem valuation_eq_one_of_le_of_inv_le {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {x : K}
    (h1 : v x ≤ 1) (h2 : v x⁻¹ ≤ 1) (hx : x ≠ 0) : v x = 1 := by
  refine le_antisymm h1 (not_lt.1 fun hlt => ?_)
  have h : v (x * x⁻¹) < 1 := by
    rw [map_mul]
    calc v x * v x⁻¹ ≤ v x * 1 := mul_le_mul_right h2 _
      _ < 1 := by rwa [mul_one]
  rw [mul_inv_cancel₀ hx, map_one] at h
  exact lt_irrefl _ h

theorem det_mem_valuation_subring8 {n : ℕ} (O : ValuationSubring K) (M : Matrix (Fin n) (Fin n) K)
    (h : ∀ i j, M i j ∈ O) : M.det ∈ O := by
  rw [Matrix.det_apply]
  refine sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (prod_mem fun i _ => h _ _) _

theorem clear {n : ℕ} (T : Fin n → K) (q : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ K))
    (hq : Prime q) (R : Subalgebra ℚ K)
    (hR : ∀ x, x ∈ R ↔ ∃ a b : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ K),
      ¬ q ∣ b ∧ x * aeval T b = aeval T a)
    (x : K) (hx : IsIntegral R x) :
    ∃ c : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ K), ¬ q ∣ c ∧
      IsIntegral (Algebra.adjoin ℚ (Set.range T)) (aeval T c * x) := by
  classical
  obtain ⟨p, hp, hpx⟩ := hx
  choose A Control hBAux hAB using fun k => (hR (p.coeff k : K)).1 (p.coeff k).2
  obtain ⟨N, hN⟩ : ∃ N, p.natDegree = N := ⟨_, rfl⟩
  refine ⟨∏ k ∈ Finset.range (N + 1), Control k, ?_, ?_⟩
  · rw [hq.dvd_finsetProd_iff]
    rintro ⟨k, -, hk⟩
    exact hBAux k hk
  set c := ∏ k ∈ Finset.range (N + 1), Control k with hcEq
  have hcR : aeval T c ∈ R := (hR _).2 ⟨c, 1, hq.not_dvd_one, by simp⟩
  set s : R := ⟨aeval T c, hcR⟩
  have hRoot5 := Polynomial.scaleRoots_eval₂_eq_zero (algebraMap R K) (s := s) hpx
  have hMon : ((p.scaleRoots s).map (algebraMap R K)).Monic :=
    ((Polynomial.monic_scaleRoots_iff s).2 hp).map _
  have hlift : (p.scaleRoots s).map (algebraMap R K) ∈
      Polynomial.lifts (algebraMap (Algebra.adjoin ℚ (Set.range T)) K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro k
    rw [Polynomial.coeff_map, Polynomial.coeff_scaleRoots, map_mul, map_pow, hN]
    suffices h : (p.coeff k : K) * aeval T c ^ (N - k) ∈ Algebra.adjoin ℚ (Set.range T) from
      ⟨⟨_, h⟩, rfl⟩
    rcases lt_trichotomy k N with hk | hk | hk
    · have hsplit : (p.coeff k : K) * aeval T c =
          aeval T (A k * ∏ j ∈ (Finset.range (N + 1)).erase k, Control j) := by
        have hc : c = Control k * ∏ j ∈ (Finset.range (N + 1)).erase k, Control j :=
          (Finset.mul_prod_erase _ _ (Finset.mem_range.2 (by omega))).symm
        rw [hc, map_mul, ← mul_assoc, hAB k, map_mul]
      obtain ⟨e, he⟩ : ∃ e, N - k = e + 1 := ⟨N - k - 1, by omega⟩
      rw [he, pow_succ', ← mul_assoc, hsplit]
      exact mul_mem (aeval_bot_mem_adjoin_rat T _) (pow_mem (aeval_bot_mem_adjoin_rat T c) e)
    · rw [hk, Nat.sub_self, pow_zero, mul_one, ← hN, hp.coeff_natDegree]
      simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  obtain ⟨Q, hQ, -, hQ2⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift hMon
  refine ⟨Q, hQ2, ?_⟩
  rw [← Polynomial.eval_map, hQ, Polynomial.eval_map]
  exact hRoot5

end bounded_denominator_reduction

theorem bounded_denominator_reduction : BoundedIntegralDenominatorReduction := by
  intro hDBound3 hPL G hU5 g d X product_le_saturatedFamily
  obtain ⟨H, hHNonneg, hErrorBound, hEntropyBound⟩ := hU5 g d X product_le_saturatedFamily
  refine ⟨H, hHNonneg, hErrorBound, fun m f hf => ?_⟩
  by_contra hρ
  have hTB := _root_.ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm.bounded_denominator_reduction.transcendence_basis_bot_of_rat X.basis
  obtain ⟨q, v, R, B, e, hq, hvRho, hvAux, hR, hB, -, hMatVec, hunit⟩ :=
    hDBound3 X.K ⊥ (_root_.ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm.bounded_denominator_reduction.fg_top_over_bot_of_adjoin_eq_top2 X.y X.top) X.n X.τ hTB _
      (fun h => hρ (_root_.ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm.bounded_denominator_reduction.is_integral_of_subalgebra_subset _ _
        (fun x hx =>
          _root_.ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm.bounded_denominator_reduction.mem_adjoin_rat_of_mem_adjoin_bot hx) h))
  obtain ⟨q', rfl⟩ := _root_.ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm.bounded_denominator_reduction.exists_rat_polynomial_map_equiv_eq q
  have hq' : Prime q' := (MulEquiv.prime_iff (MvPolynomial.mapEquiv (Fin X.n)
    (_root_.ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm.bounded_denominator_reduction.ratEquivBot (K := X.K)))).1 hq
  set O := v.valuationSubring with hODef
  have hE := v.isEquiv_valuation_valuationSubring
  have hmem : ∀ x, x ∈ O ↔ v x ≤ 1 := fun x => v.mem_valuationSubring_iff x
  have hR2 : ∀ x ∈ R, v x ≤ 1 := fun x hx =>
    hMatVec x ((hB x).2 (_root_.ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm.bounded_denominator_reduction.is_integral_of_mem_subalgebra9 R hx))
  have haAux11 : ∀ c : MvPolynomial (Fin X.n) (⊥ : IntermediateField ℚ X.K), aeval X.τ c ∈ R :=
    fun c => (hR _).2 ⟨c, 1, hq.not_dvd_one, by simp⟩
  have hEvalValLeOne : ∀ c : MvPolynomial (Fin X.n) ℚ, v (aeval X.τ c) ≤ 1 := fun c => by
    rw [← _root_.ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm.bounded_denominator_reduction.aeval_map_equiv_rat_bot]
    exact hR2 _ (haAux11 _)
  have hBaseEvalVal : ∀ c : MvPolynomial (Fin X.n) (⊥ : IntermediateField ℚ X.K),
      ¬ MvPolynomial.mapEquiv (Fin X.n)
        (_root_.ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm.bounded_denominator_reduction.ratEquivBot (K := X.K)) q' ∣ c →
      v (aeval X.τ c) = 1 := by
    intro c hc
    have hNonzero : aeval X.τ c ≠ 0 := by
      intro h0
      apply hc
      rw [algebraicIndependent_iff.1 hTB.1 c h0]
      exact dvd_zero _
    have hinv : (aeval X.τ c)⁻¹ ∈ R := (hR _).2 ⟨1, c, hc, by rw [map_one, inv_mul_cancel₀ hNonzero]⟩
    exact _root_.ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm.bounded_denominator_reduction.valuation_eq_one_of_le_of_inv_le v
      (hR2 _ (haAux11 c)) (hR2 _ hinv) hNonzero
  have hEvalValEqOne : ∀ c : MvPolynomial (Fin X.n) ℚ, ¬ q' ∣ c → v (aeval X.τ c) = 1 := by
    intro c hc
    rw [← _root_.ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm.bounded_denominator_reduction.aeval_map_equiv_rat_bot]
    exact hBaseEvalVal _ (by rwa [map_dvd_iff])
  have hcont : ContainsRationalsAndCoordinates O X.τ := by
    refine ⟨fun r => (hmem _).2 ?_, fun j => (hmem _).2 ?_⟩
    · have h : (r : X.K) = aeval X.τ (MvPolynomial.C r) := by
        rw [aeval_C]
        exact (eq_ratCast (algebraMap ℚ X.K) r).symm
      rw [h]
      exact hEvalValLeOne _
    · have h : X.τ j = aeval X.τ (MvPolynomial.X j : MvPolynomial (Fin X.n) ℚ) :=
        (aeval_X _ _).symm
      rw [h]
      exact hEvalValLeOne _
  have hPrimeValLtOne : O.valuation (aeval X.τ q') < 1 := by
    rw [_root_.ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm.bounded_denominator_reduction.aeval_map_equiv_rat_bot] at hvAux
    exact hE.lt_one_iff_lt_one.1 hvAux
  obtain ⟨hDivEq2, hlog⟩ := (hPL d X O).1 q' hq' hcont hPrimeValLtOne
    (fun c hc => hE.eq_one_iff_eq_one.1 (hEvalValEqOne c hc))
  obtain ⟨u, hu, hMain3⟩ := hf O hDivEq2
  have hfv : v f ≤ v (placeVolumeSum X.D u) ^ m := by
    rw [← map_pow]
    refine hE.le_iff_le.2 ?_
    rw [map_pow]
    exact hMain3
  have hFactorLower : aeval X.τ H = aeval X.τ (MvPolynomial.map (algebraMap ℤ ℚ) H) :=
    (MvPolynomial.aeval_map_algebraMap ℚ _ _).symm
  refine absurd hvRho (not_lt.2 ?_)
  by_cases hCoeffAbs : q' ∣ MvPolynomial.map (algebraMap ℤ ℚ) H
  · obtain ⟨r, hr⟩ := hCoeffAbs
    have hHAux3 : v (aeval X.τ H) ≤ v (aeval X.τ q') := by
      rw [hFactorLower, hr, map_mul, map_mul]
      exact mul_le_of_le_one_right' (hEvalValLeOne r)
    have hL : v (aeval X.τ q' * placeVolumeSum X.D u) ≤ 1 := (hmem _).1 (hlog u)
    calc v (aeval X.τ H ^ m * f) = v (aeval X.τ H) ^ m * v f := by rw [map_mul, map_pow]
      _ ≤ v (aeval X.τ q') ^ m * v (placeVolumeSum X.D u) ^ m :=
          mul_le_mul' (pow_le_pow_left' hHAux3 m) hfv
      _ = v (aeval X.τ q' * placeVolumeSum X.D u) ^ m := by rw [map_mul,   mul_pow]
      _ ≤ 1 := pow_le_one' hL m
  · have hOneLeH : v (aeval X.τ H) = 1 := by
      rw [hFactorLower]
      exact hEvalValEqOne _ hCoeffAbs
    obtain ⟨hGood, hDerivative⟩ := hEntropyBound O hcont (hE.eq_one_iff_eq_one.1 hOneLeH)
    have hDivMem : ∀ x y, x ∈ O → v y = 1 → x / y ∈ O := fun x y hx hy => by
      rw [hmem, map_div₀, hy, div_one]
      exact (hmem _).1 hx
    have hAux : ∀ z ∈ B, v z = 1 → ∀ j, X.D j z / z ∈ O := by
      intro z hz hLt j
      obtain ⟨c, hc, hint⟩ :=
        _root_.ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm.bounded_denominator_reduction.clear X.τ _ hq R hR z ((hB z).1 hz)
      have hc1 := hBaseEvalVal c hc
      have hzBound7 : v (aeval X.τ c * z) = 1 := by rw [map_mul, hc1, hLt, one_mul]
      have h1 : X.D j (aeval X.τ c * z) ∈ O := hDerivative _ hint j
      have h2 : X.D j (aeval X.τ c) ∈ O :=
        hDerivative _ (_root_.ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm.bounded_denominator_reduction.is_integral_of_mem_subalgebra9 _
          (_root_.ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm.bounded_denominator_reduction.aeval_bot_mem_adjoin_rat X.τ c)) j
      have hcNeZero : aeval X.τ c ≠ 0 := fun h => by simp [h] at hc1
      have hzAux12 : z ≠ 0 := fun h => by simp [h] at hLt
      have auxiliaryBlockCompatibility : X.D j z / z =
          X.D j (aeval X.τ c * z) / (aeval X.τ c * z) - X.D j (aeval X.τ c) / aeval X.τ c := by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        field_simp
        ring
      rw [auxiliaryBlockCompatibility]
      exact sub_mem (hDivMem _ _ h1 hzBound7) (hDivMem _ _ h2 hc1)
    have hentry : ∀ j i, X.D j (u i) / u i ∈ O := by
      intro j i
      have hu1 : v (u i) = 1 := hE.eq_one_iff_eq_one.2 (hu hGood i)
      obtain ⟨a, ha, b, hb, hvb, hab⟩ := hunit (u i) hu1
      have hbNeZero : b ≠ 0 := fun h => by simp [h] at hvb
      have hva : v a = 1 := by rw [← hab, map_mul, hu1, hvb, one_mul]
      have hane : a ≠ 0 := fun h => by simp [h] at hva
      have hy : u i = a / b := (eq_div_iff hbNeZero).2 hab
      have auxiliaryBlockCompatibility : X.D j (u i) / u i = X.D j a / a - X.D j b / b := by
        rw [hy, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        field_simp
      rw [auxiliaryBlockCompatibility]
      exact sub_mem (hAux a ha hva j) (hAux b hb hvb j)
    have hvProp : v (placeVolumeSum X.D u) ≤ 1 :=
      (hmem _).1 (_root_.ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm.bounded_denominator_reduction.det_mem_valuation_subring8 O _
        fun j i => hentry j i)
    calc v (aeval X.τ H ^ m * f) = v f := by rw [map_mul, map_pow, hOneLeH, one_pow, one_mul]
      _ ≤ v (placeVolumeSum X.D u) ^ m := hfv
      _ ≤ 1 := pow_le_one' hvProp m

end ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
