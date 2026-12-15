/- Reading edition
Defines exceptional roots and a good high region where one q-power dominates, and proves
this region admits a cover count controlled by roots, log height, and parameters.
-/

import Mathlib
import P.AdditionalResults.Q.QExpansionTruncationSetup
import P.AdditionalResults.R.RestrictionCoverCombinators
import P.AdditionalResults.P.PolynomialRootDistanceBounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.A.StripRestriction

open Polynomial Metric ModularUnlikelyIntersections.A.DiskCovering

noncomputable section

section

variable {ι : Type} [Fintype ι] {J : ι → Type} [∀ a, Fintype (J a)] {N δ : ℕ}

def coefficientNormSum (K : ℕ) (g : Fin N → ℂ → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (a : ι)
    (l : Fin (K + 1)) : ℝ :=
  ∑ α, ∑ i, ‖taylorCoeffMatrix K g (w a α) l i‖

def auxiliaryStatement2 (K : ℕ) (g : Fin N → ℂ → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (a : ι) (α : J a)
    (l : Fin (K + 1)) : ℂ[X] :=
  polyOfCoeffs13 (fun i => taylorCoeffMatrix K g (w a α) l i)

def exceptionalRoots (K : ℕ) (g : Fin N → ℂ → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) : Finset ℂ := by
  classical
  exact insert 0 (Finset.univ.biUnion fun x : (Σ a, J a × Fin (K + 1)) =>
    (auxiliaryStatement2 K g w x.1 x.2.1 x.2.2).roots.toFinset)

def integerFrequencies (K : ℕ) : Fin (K + 1) → ℤ := fun l => ((l : ℕ) : ℤ)

def goodRegion (K : ℕ) (g : Fin N → ℂ → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (L Y : ℝ) : Set ℂ :=
  {u | u ∈ R ∧ u.im ≤ Y ∧ L * ‖expTwoPiI u‖ ≤ 1 ∧
    (∀ a, Good (coefficientNormSum K g w a) (integerFrequencies K) L (-2 * Real.pi * u.im)) ∧ ∀ z ∈ exceptionalRoots K g w, 1 ≤ ‖u - z‖}

theorem weighted_norm_pow_le_of_exp_le {K : ℕ} (b : Fin (K + 1) → ℝ) (L : ℝ) (u : ℂ) (k : Fin (K + 1))
    (h : ∀ l, l ≠ k → L * b l * Real.exp ((integerFrequencies K l : ℝ) * (-2 * Real.pi * u.im)) ≤
      b k * Real.exp ((integerFrequencies K k : ℝ) * (-2 * Real.pi * u.im))) :
    ∀ l, l ≠ k → L * b l * ‖expTwoPiI u‖ ^ (l : ℕ) ≤ b k * ‖expTwoPiI u‖ ^ (k : ℕ) := by
  intro l hl
  rw [norm_expTwoPiI2, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  simpa [integerFrequencies] using h l hl

theorem truncated_eq_sum {K : ℕ} (g : Fin N → ℂ → ℂ) (v : Fin (δ + 1) → Fin N → ℂ) (u : ℂ) :
    truncatedExponentialPolynomial K g v u = ∑ l : Fin (K + 1), expTwoPiI u ^ (l : ℕ) * ∑ i, taylorCoeffMatrix K g v l i * u ^ (i : ℕ) := by
  unfold truncatedExponentialPolynomial truncatedQExpansion
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [expTwoPiI_nat_mul3]
  ring

theorem restricts_on_good_region (hInterp7 : hFamilyBound2) {K : ℕ} (g : Fin N → ℂ → ℂ) (c : ∀ a, ℂ → J a → ℂ)
    (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (r η L MinimalLieDomainGaloisTransport Y : ℝ) (m : ℕ)
    (hr0 : 0 < r) (hEtaPos18 : 0 ≤ η) (hFourLeL : 4 ≤ L) (hGaloisTransport3 : 0 ≤ MinimalLieDomainGaloisTransport) (hY : 1 ≤ Y)
    (hIndexJ : ∀ a, Fintype.card (J a) ≤ m)
    (hSizeLe21 : (MinimalLieDomainGaloisTransport + K) * m * (δ + 1) * 2 ^ δ * (Y + 2) ^ (2 * δ) ≤ η * L)
    (hT : ∀ a α, ∀ u, ‖expTwoPiI u‖ ≤ 1 / 4 → ‖polyQCombination g (w a α) u - truncatedExponentialPolynomial K g (w a α) u‖ ≤
      MinimalLieDomainGaloisTransport * ‖taylorCoeffMatrix K g (w a α)‖ * ‖expTwoPiI u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ)
    (hNonzero : ∀ a, ∃ α, taylorCoeffMatrix K g (w a α) ≠ 0)
    (hc : ∀ a α, ∀ u ∈ upperHalf, c a u α = polyQCombination g (w a α) u) :
    RestrictsWithDiagonal c r η (goodRegion K g w L Y) ((exceptionalRoots K g w).card * (Real.log (Y + 1) / Real.log 2 + 2) *
      (K + 1) ^ Fintype.card ι * (8 / (r * (1 / (2 * (δ : ℝ) + 2))) + 2) ^ 2) := by
  classical
  have hReciprocalPos : 0 < 1 / (2 * (δ : ℝ) + 2) := by positivity
  have hZeroMem : (0 : ℂ) ∈ exceptionalRoots K g w := by unfold exceptionalRoots; exact Finset.mem_insert_self _ _
  have hRootsMem : ∀ a α l, ∀ z ∈ (auxiliaryStatement2 K g w a α l).roots, z ∈ exceptionalRoots K g w := by
    intro a α l z hz
    unfold exceptionalRoots
    exact Finset.mem_insert_of_mem
      (Finset.mem_biUnion.2 ⟨⟨a, (α, l)⟩, Finset.mem_univ _, Multiset.mem_toFinset.2 hz⟩)
  have hExistsNearest : ∀ u : ℂ, ∃ z ∈ exceptionalRoots K g w, ∀ z' ∈ exceptionalRoots K g w, ‖u - z‖ ≤ ‖u - z'‖ := fun u =>
    (exceptionalRoots K g w).exists_min_image (fun z => ‖u - z‖) ⟨0, hZeroMem⟩
  choose nearestCenter hFirstMoment hzAux13 using hExistsNearest
  let kf : ℂ → ι → Fin (K + 1) := fun u a =>
    if h : Good (coefficientNormSum K g w a) (integerFrequencies K) L (-2 * Real.pi * u.im) then h.choose else 0
  have hLogTwoPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨logIndex, hLogLower, hLogBound25⟩ := exists_floor_finset (Real.log 2) 0 (Real.log (Y + 1)) hLogTwoPos
  have hOffsetNonneg : ∀ a l, 0 ≤ coefficientNormSum K g w a l := fun a l =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hNormBound : ∀ u ∈ goodRegion K g w L Y, ‖u‖ ≤ Y + 1 := by
    rintro u ⟨⟨h1, h2, h3⟩, h4, -⟩
    refine (Complex.norm_le_abs_re_add_abs_im u).trans ?_
    rw [abs_of_nonneg h1, abs_of_nonneg (by linarith)]
    linarith
  have hDistBounds : ∀ u ∈ goodRegion K g w L Y, 1 ≤ ‖u - nearestCenter u‖ ∧ ‖u - nearestCenter u‖ ≤ Y + 1 := fun u hu =>
    ⟨hu.2.2.2.2 _ (hFirstMoment u), (hzAux13 u 0 hZeroMem).trans (by simpa using hNormBound u hu)⟩
  have hq : ∀ u ∈ goodRegion K g w L Y, 0 < ‖expTwoPiI u‖ ∧ ‖expTwoPiI u‖ ≤ 1 / 4 := by
    intro u hu
    have h3 := hu.2.2.1
    have hp : 0 < ‖expTwoPiI u‖ := by rw [norm_expTwoPiI2]; exact Real.exp_pos _
    refine ⟨hp, ?_⟩
    nlinarith
  have hkf : ∀ u ∈ goodRegion K g w L Y, ∀ a, ∀ l, l ≠ kf u a →
      L * coefficientNormSum K g w a l * ‖expTwoPiI u‖ ^ (l : ℕ) ≤ coefficientNormSum K g w a (kf u a) * ‖expTwoPiI u‖ ^ (kf u a : ℕ) := by
    intro u hu a
    have h := hu.2.2.2.1 a
    have : kf u a = h.choose := by simp only [kf, dif_pos h]
    rw [this]
    exact weighted_norm_pow_le_of_exp_le _ L u _ h.choose_spec
  have hOffsetPos : ∀ u ∈ goodRegion K g w L Y, ∀ a, 0 < coefficientNormSum K g w a (kf u a) := by
    intro u hu a
    obtain ⟨α0, hα0⟩ := hNonzero a
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hα0
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hl
    have hbl : 0 < coefficientNormSum K g w a l := by
      refine lt_of_lt_of_le (norm_pos_iff.2 hi) ?_
      exact (Finset.single_le_sum (f := fun i => ‖taylorCoeffMatrix K g (w a α0) l i‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun α => ∑ i, ‖taylorCoeffMatrix K g (w a α) l i‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ α0))
    by_cases hlk : l = kf u a
    · rw [← hlk]; exact hbl
    · have h1 := hkf u hu a l hlk
      have hqp := (hq u hu).1
      have h2 : 0 < L * coefficientNormSum K g w a l * ‖expTwoPiI u‖ ^ (l : ℕ) := by positivity
      have h3 : 0 < coefficientNormSum K g w a (kf u a) * ‖expTwoPiI u‖ ^ (kf u a : ℕ) := lt_of_lt_of_le h2 h1
      exact pos_of_mul_pos_left h3 (by positivity)

  have hFn : ∀ a (k : Fin (K + 1)) (u0 : ℂ), (∀ z ∈ exceptionalRoots K g w, 1 ≤ ‖u0 - z‖) →
      coefficientNormSum K g w a k ≤ (Fintype.card (J a) : ℝ) * (((δ : ℝ) + 1) *
        (2 ^ δ * (1 + ‖u0‖) ^ δ * ‖(fun α => (auxiliaryStatement2 K g w a α k).eval u0)‖)) := by
    intro a k u0 hCellMem2
    have hCoeffBound : ∀ α i, ‖taylorCoeffMatrix K g (w a α) k i‖ ≤
        2 ^ δ * (1 + ‖u0‖) ^ δ * ‖(fun α => (auxiliaryStatement2 K g w a α k).eval u0)‖ := by
      intro α i
      have hc' : (auxiliaryStatement2 K g w a α k).coeff i = taylorCoeffMatrix K g (w a α) k i := coeff_polyOfCoeffs5 _ i
      rw [← hc']
      refine (norm_coeff_le_of_roots _ u0 (fun z hz => hCellMem2 z (hRootsMem a α k z hz)) _).trans ?_
      have hd : (auxiliaryStatement2 K g w a α k).natDegree ≤ δ := natDegree_polyOfCoeffs_le _
      have hu1 : (1 : ℝ) ≤ 1 + ‖u0‖ := by linarith [norm_nonneg u0]
      have e1 : (2 : ℝ) ^ (auxiliaryStatement2 K g w a α k).natDegree ≤ 2 ^ δ := pow_le_pow_right₀ (by norm_num) hd
      have e2 : (1 + ‖u0‖) ^ (auxiliaryStatement2 K g w a α k).natDegree ≤ (1 + ‖u0‖) ^ δ := pow_le_pow_right₀ hu1 hd
      have hEvalLeNorm : ‖(auxiliaryStatement2 K g w a α k).eval u0‖ ≤ ‖(fun α => (auxiliaryStatement2 K g w a α k).eval u0)‖ :=
        norm_le_pi_norm (fun α => (auxiliaryStatement2 K g w a α k).eval u0) α
      have : (0 : ℝ) ≤ (1 + ‖u0‖) ^ (auxiliaryStatement2 K g w a α k).natDegree := by positivity
      calc _ ≤ 2 ^ δ * (1 + ‖u0‖) ^ (auxiliaryStatement2 K g w a α k).natDegree * ‖(auxiliaryStatement2 K g w a α k).eval u0‖ := by
            gcongr
        _ ≤ 2 ^ δ * (1 + ‖u0‖) ^ δ * ‖(auxiliaryStatement2 K g w a α k).eval u0‖ := by gcongr
        _ ≤ _ := by gcongr
    unfold coefficientNormSum
    refine (Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun i _ => hCoeffBound α i).trans ?_
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine restricts_of_fiberwise c r η _ (fun u => (nearestCenter u, ⌊Real.log ‖u - nearestCenter u‖ / Real.log 2⌋, kf u))
    (exceptionalRoots K g w ×ˢ logIndex ×ˢ Finset.univ) _ _ ?_ ?_ (by positivity) ?_
  · intro u hu
    obtain ⟨hOneLeNorm2, hMem⟩ := hDistBounds u hu
    simp only [Finset.mem_product, Finset.mem_univ, and_true]
    exact ⟨hFirstMoment u, hLogBound25 _ (Real.log_nonneg hOneLeNorm2) (Real.log_le_log (by linarith) hMem)⟩
  · simp only [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_pow]
    have h1 : max (Real.log (Y + 1) - 0) 0 = Real.log (Y + 1) := by
      rw [sub_zero]
      exact max_eq_left (Real.log_nonneg (by linarith))
    rw [h1] at hLogLower
    push_cast
    have : (0 : ℝ) ≤ (exceptionalRoots K g w).card := by positivity
    have : (0 : ℝ) ≤ ((K : ℝ) + 1) ^ Fintype.card ι := by positivity
    calc ((exceptionalRoots K g w).card : ℝ) * ((logIndex.card : ℝ) * ((K : ℝ) + 1) ^ Fintype.card ι)
        ≤ (exceptionalRoots K g w).card * ((Real.log (Y + 1) / Real.log 2 + 2) * ((K : ℝ) + 1) ^ Fintype.card ι) := by
          gcongr
      _ = _ := by ring
  · rintro ⟨ζ, n, hFiberEq⟩ -
    set h := Real.exp (n * Real.log 2) with hh
    have hFiberProp : ∀ u ∈ {u | u ∈ goodRegion K g w L Y ∧
        (nearestCenter u, ⌊Real.log ‖u - nearestCenter u‖ / Real.log 2⌋, kf u) = (ζ, n, hFiberEq)},
        u ∈ goodRegion K g w L Y ∧ nearestCenter u = ζ ∧ kf u = hFiberEq ∧ h ≤ ‖u - ζ‖ ∧ ‖u - ζ‖ < 2 * h := by
      rintro u ⟨hu, hf⟩
      simp only [Prod.mk.injEq] at hf
      obtain ⟨hz, hn, hk⟩ := hf
      refine ⟨hu, hz, hk, ?_⟩
      have hOneLeNorm2 := (hDistBounds u hu).1
      have hDistPos : 0 < ‖u - nearestCenter u‖ := by linarith
      have hfl := Int.floor_le (Real.log ‖u - nearestCenter u‖ / Real.log 2)
      have hlt := Int.lt_floor_add_one (Real.log ‖u - nearestCenter u‖ / Real.log 2)
      rw [hn] at hfl hlt
      rw [le_div_iff₀ hLogTwoPos] at hfl
      rw [div_lt_iff₀ hLogTwoPos] at hlt
      rw [← hz]
      constructor
      · rw [hh, ← Real.exp_log hDistPos]
        exact Real.exp_le_exp.2 hfl
      · rw [hh, ← Real.exp_log hDistPos]
        have : Real.exp ((n + 1) * Real.log 2) = 2 * Real.exp (n * Real.log 2) := by
          rw [add_mul, one_mul, Real.exp_add, Real.exp_log two_pos]
          ring
        rw [← this]
        exact Real.exp_lt_exp.2 hlt
    have hCellMem2 : ∀ u ∈ {u | u ∈ goodRegion K g w L Y ∧
        (nearestCenter u, ⌊Real.log ‖u - nearestCenter u‖ / Real.log 2⌋, kf u) = (ζ, n, hFiberEq)},
        ∀ a α, ∀ z ∈ (auxiliaryStatement2 K g w a α (hFiberEq a)).roots, h ≤ ‖u - z‖ := by
      intro u hu a α z hz
      obtain ⟨-, hz', -, hFiberData, -⟩ := hFiberProp u hu
      rw [← hz'] at hFiberData
      exact hFiberData.trans (hzAux13 u z (hRootsMem a α _ z hz))
    apply hInterp7 ι J c (fun a z α => (auxiliaryStatement2 K g w a α (hFiberEq a)).eval z) _ ζ h (1 / (2 * (δ : ℝ) + 2)) r η
      (Real.exp_pos _) hReciprocalPos hr0 hEtaPos18
    · intro u hu
      rw [mem_ball, dist_eq_norm]
      exact (hFiberProp u hu).2.2.2.2
    · intro u0 hu0 a
      obtain ⟨hH, -, hk, -⟩ := hFiberProp u0 hu0
      have hFnBound2 := hFn a (hFiberEq a) u0 hH.2.2.2.2
      refine ⟨differentiableOn_pi.2 fun α => (Polynomial.differentiable _).differentiableOn, ?_, ?_⟩
      · intro h0
        have hEvalAt := hOffsetPos u0 hH a
        rw [hk] at hEvalAt
        have hEvalZero : (fun α => (auxiliaryStatement2 K g w a α (hFiberEq a)).eval u0) = 0 := h0
        rw [hEvalZero, norm_zero] at hFnBound2
        simp at hFnBound2
        linarith
      · intro z hz
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun α => ?_
        refine (norm_eval_le_two_near (auxiliaryStatement2 K g w a α (hFiberEq a)) (natDegree_polyOfCoeffs_le _) u0 z h
          (fun ρ' hRho => hCellMem2 u0 hu0 a α ρ' hRho) hz).trans ?_
        exact mul_le_mul_of_nonneg_left
          (norm_le_pi_norm (fun α => (auxiliaryStatement2 K g w a α (hFiberEq a)).eval u0) α) (by norm_num)
    · intro u hu u0 hu0 a
      obtain ⟨hH, -, hk, -⟩ := hFiberProp u hu
      obtain ⟨hBaseMem, -, -, -⟩ := hFiberProp u0 hu0
      have hFnBound2 := hFn a (hFiberEq a) u0 hBaseMem.2.2.2.2
      obtain ⟨hqp, hq4⟩ := hq u hH
      refine ⟨(expTwoPiI u ^ (hFiberEq a : ℕ))⁻¹, ?_⟩
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun α => ?_
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hc a α u (fundStrip_subset_upper hH.1), auxiliaryStatement2, eval_polyOfCoeffs2]
      have hKfSpec := hkf u hH a
      rw [hk] at hKfSpec
      have hest := exists_scheme_bound_of_orthogonality (taylorCoeffMatrix K g (w a α)) (coefficientNormSum K g w a) (hFiberEq a) L MinimalLieDomainGaloisTransport (expTwoPiI u) u (polyQCombination g (w a α) u)
        (fun l => Finset.single_le_sum (f := fun α => ∑ i, ‖taylorCoeffMatrix K g (w a α) l i‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ α))
        (by linarith) hGaloisTransport3 (norm_pos_iff.1 hqp) (by linarith) hH.2.2.1 hKfSpec
        (by rw [← truncated_eq_sum]; exact hT a α u hq4)
      refine hest.trans ?_
      set X := ‖(fun α => (auxiliaryStatement2 K g w a α (hFiberEq a)).eval u0)‖ with hX
      have hXNonneg : 0 ≤ X := norm_nonneg _
      have hPowBound : ∀ v ∈ goodRegion K g w L Y, (1 + ‖v‖) ^ δ ≤ (Y + 2) ^ δ := fun v hv =>
        pow_le_pow_left₀ (by positivity) (by linarith [hNormBound v hv]) δ
      have hLPos : 0 < L := by linarith
      rw [div_le_iff₀ hLPos]
      have hOffsetSpec := hOffsetNonneg a (hFiberEq a)
      have hOffsetBound : coefficientNormSum K g w a (hFiberEq a) ≤ (m : ℝ) * (((δ : ℝ) + 1) * (2 ^ δ * (Y + 2) ^ δ * X)) := by
        refine hFnBound2.trans ?_
        have : (Fintype.card (J a) : ℝ) ≤ m := by exact_mod_cast hIndexJ a
        have := hPowBound u0 hBaseMem
        gcongr
      have hPowSplit : (Y + 2) ^ (2 * δ) = (Y + 2) ^ δ * (Y + 2) ^ δ := by rw [two_mul, pow_add]
      rw [hPowSplit] at hSizeLe21
      have hK0 : (0 : ℝ) ≤ MinimalLieDomainGaloisTransport + K := by positivity
      calc (1 + ‖u‖) ^ δ * coefficientNormSum K g w a (hFiberEq a) * (MinimalLieDomainGaloisTransport + K)
          ≤ (Y + 2) ^ δ * ((m : ℝ) * (((δ : ℝ) + 1) * (2 ^ δ * (Y + 2) ^ δ * X))) * (MinimalLieDomainGaloisTransport + K) := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul (hPowBound u hH) hOffsetBound hOffsetSpec (by positivity)) hK0
        _ = ((MinimalLieDomainGaloisTransport + K) * m * (δ + 1) * 2 ^ δ * ((Y + 2) ^ δ * (Y + 2) ^ δ)) * X := by ring
        _ ≤ (η * L) * X := mul_le_mul_of_nonneg_right hSizeLe21 hXNonneg
        _ = η * X * L := by ring

end

end

end ModularUnlikelyIntersections.A.StripRestriction
