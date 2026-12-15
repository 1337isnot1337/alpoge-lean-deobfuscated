/- Reading edition
Defines a configuration pairing a split prime ideal and balanced algebraic integer with
nearby split primes admitting small-house uniformizing perturbations, and proves such
clusters exist with large logarithmic prime sums.
-/

module

public import P.ZeroEstimates.S.SplitPrimesLogDensityAndDyadicBound
public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.Combinatorics.Pigeonhole
public import P.ZeroEstimates.I.IdealFactorizationAndHouseBounds
public import P.ZeroEstimates.U.UniformBoxGridCardinalityEstimate
public import P.ZeroEstimates.U.UniformLogAbsorptionAtLargeScales

@[expose] public section

namespace ZeroEstimates

open Filter NumberField HasUniformBoxBound


variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]

def IsSplitPrimeCluster (m₀ : ℕ) (C ζ : ℝ) (Y : ℕ) (S : Finset ℕ) (𝔞 : Ideal (𝓞 L)) (H : 𝓞 L)
    (𝔓 : ℕ → Ideal (𝓞 L)) : Prop :=
  𝔞.IsPrime ∧ Ideal.absNorm 𝔞 = Y ∧ Y ∈ splitPrimes L ∧
    (∀ x ∈ 𝔞, H ∣ (m₀ : 𝓞 L) * x) ∧
    (∀ φ : L →+* ℂ, (Y : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) ≤ C * ‖φ (H : L)‖ ∧
      ‖φ (H : L)‖ ≤ C * (Y : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L)) ∧
    ∀ P ∈ S, P ∈ splitPrimes L ∧ Y < P ∧ (P : ℝ) ≤ Y * (1 + ζ) ∧
      𝔓 P ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ H ∉ 𝔓 P ∧
      ∃ w : 𝓞 L, house (w : L) ≤ ζ * (Y : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) ∧
        H + (m₀ : 𝓞 L) * w ∈ 𝔓 P ∧ H + (m₀ : 𝓞 L) * w ∉ 𝔓 P ^ 2

theorem exists_dense_splitPrimeCluster {A : ℝ} (hA : 0 < A) :
    ∃ (B C : ℝ) (m₀ : ℕ), 0 < C ∧ 0 < m₀ ∧ ∀ᶠ x : ℝ in atTop, ∀ ζ : ℝ,
      x ^ (-(A / (3 * Module.finrank ℚ L))) ≤ ζ → ζ ≤ 1 → ∃ (Y : ℕ) (S : Finset ℕ) (𝔞 : Ideal (𝓞 L)) (H : 𝓞 L)
        (𝔓 : ℕ → Ideal (𝓞 L)), x ^ A ≤ Y ∧ (Y : ℝ) ≤ x ^ B ∧ m₀ < Y ∧
          IsSplitPrimeCluster L m₀ C ζ Y S 𝔞 H 𝔓 ∧
          ζ ^ (Module.finrank ℚ L + 1) * Y / C ≤ ∑ P ∈ S, Real.log P := by
  classical
  set d := Module.finrank ℚ L with hdDef
  have hd : 0 < d := Module.finrank_pos
  obtain ⟨cg, genBound, hcg, hGenBoundPos, hgen⟩ := exists_balanced_splitPrime_generator L
  set m₀ : ℕ := Nat.factorial ⌈genBound⌉₊ with hm₀
  have hm : 0 < m₀ := Nat.factorial_pos _
  have hm' : (0 : ℝ) < m₀ := by exact_mod_cast hm
  choose! gen2 hGenSpec4 primeElem hPrimeSpec10 using hgen
  have hSpanNeBot : Ideal.span {(m₀ : 𝓞 L)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hm.ne'
  haveI : Finite (𝓞 L ⧸ Ideal.span {(m₀ : 𝓞 L)}) := Ideal.finiteQuotientOfFreeOfNeBot _ hSpanNeBot
  letI : Fintype (𝓞 L ⧸ Ideal.span {(m₀ : 𝓞 L)}) := Fintype.ofFinite _
  set q : ℕ := Fintype.card (𝓞 L ⧸ Ideal.span {(m₀ : 𝓞 L)}) with hq
  have hQPos : 0 < q := Fintype.card_pos
  set K : ℝ := q * (3 * (8 * genBound / m₀ + 3) ^ d) with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨B, c, hc, hBoundSpec⟩ := exists_dyadic_splitPrimes_log_sum L hA
  set C : ℝ := max (max (4 * K / c) (1 / cg)) genBound with hC
  have hFourKDivCLe : 4 * K / c ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hInvCgLeC : 1 / cg ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hGenBoundLeC : genBound ≤ C := le_max_right _ _
  have hCPos : 0 < C := lt_of_lt_of_le hGenBoundPos hGenBoundLeC
  refine ⟨B + 1, C, m₀, hCPos, hm, ?_⟩
  filter_upwards [hBoundSpec, eventually_log_le_scaled_zeta_pow hA (by positivity : (0 : ℝ) < c / (2 * K)) hd,
    eventually_ge_atTop 2, (tendsto_rpow_atTop hA).eventually_gt_atTop (m₀ : ℝ)]
    with x hx hLogBound28 hx2 hxm
  intro ζ hζ hζ1
  obtain ⟨Y₀, hXPowLeYZero, hYZeroUpper, hsum⟩ := hx
  have hx0 : 0 < x := by linarith
  have hZetaPos : 0 < ζ := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hζ
  have hYZeroPos : 0 < Y₀ := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hXPowLeYZero
  set s : ℝ := m₀ * ζ * Y₀ ^ ((1 : ℝ) / d) / 2 with hs
  have hs0 : 0 < s := by positivity
  set N : ℕ := ⌈genBound * (2 * Y₀) ^ ((1 : ℝ) / d) / s⌉₊ with hN
  set T : Finset ℕ := (Finset.Icc ⌈Y₀⌉₊ ⌊2 * Y₀⌋₊).filter (· ∈ splitPrimes L) with hT
  have hTm : ∀ P ∈ T, P ∈ splitPrimes L ∧ Y₀ ≤ P ∧ (P : ℝ) ≤ 2 * Y₀ := by
    intro P hP
    rw [hT, Finset.mem_filter, Finset.mem_Icc] at hP
    exact ⟨hP.2, Nat.ceil_le.mp hP.1.1, (Nat.le_floor_iff (by positivity)).mp hP.1.2⟩
  set key : ℕ → (𝓞 L ⧸ Ideal.span {(m₀ : 𝓞 L)}) × (InfinitePlace L → ℤ × ℤ) × ℕ := fun P =>
    (Ideal.Quotient.mk _ (primeElem P), infinitePlaceGridIndex s ((primeElem P : 𝓞 L) : L), ⌊(P : ℝ) / (ζ * Y₀)⌋₊) with hAux
  set keys := (Finset.univ : Finset (𝓞 L ⧸ Ideal.span {(m₀ : 𝓞 L)})) ×ˢ
    (infinitePlaceIntegerBox (K := L) N ×ˢ Finset.range (⌊2 / ζ⌋₊ + 1)) with hCardEq13
  have hmaps : ∀ P ∈ T, key P ∈ keys := by
    intro P hP
    obtain ⟨hPs, -, hP2⟩ := hTm P hP
    have hPGenData := hPrimeSpec10 P hPs
    have hh : house ((primeElem P : 𝓞 L) : L) ≤ genBound * (2 * Y₀) ^ ((1 : ℝ) / d) := by
      rw [ZeroEstimates.house_le_iff_forall_embedding_norm_le (by positivity)]
      intro σ
      refine (hPGenData.2.2.2.2.2 σ).2.trans ?_
      gcongr
    have hHouseBoundConsequence := grid_index_mem_layer_band (R := genBound * (2 * Y₀) ^ ((1 : ℝ) / d)) hs0 hh
    rw [hCardEq13, hAux]
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range]
    refine ⟨hHouseBoundConsequence, ?_⟩
    rw [Nat.lt_succ_iff]
    apply Nat.floor_le_floor
    rw [div_le_div_iff₀ (by positivity) hZetaPos]
    nlinarith
  have hcard : (keys.card : ℝ) ≤ K / ζ ^ (d + 1) := by
    have h1 : keys.card = q * ((2 * N + 1) ^ d * (⌊2 / ζ⌋₊ + 1)) := by
      rw [hCardEq13, Finset.card_product, Finset.card_product, Finset.card_univ, card_layer_band,
        Finset.card_range]
    rw [h1, Nat.cast_mul, hK, mul_div_assoc]
    gcongr
    exact box_grid_cardinality_le hd hm hGenBoundPos.le hZetaPos hζ1 hYZeroPos
  set b : ℝ := c * Y₀ * ζ ^ (d + 1) / K with hb
  have hBPos : 0 < b := by rw [hb]; positivity
  have hTNonempty : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hsum
    linarith [mul_pos hc hYZeroPos]
  have hKeysMulBLeLogSum : keys.card • b ≤ ∑ P ∈ T, Real.log P := by
    rw [nsmul_eq_mul]
    calc (keys.card : ℝ) * b ≤ K / ζ ^ (d + 1) * b := by gcongr
      _ = c * Y₀ := by
        rw [hb]
        field_simp
      _ ≤ _ := hsum
  obtain ⟨y, -, hy⟩ := Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum hmaps
    ⟨_, hmaps _ hTNonempty.choose_spec⟩ hKeysMulBLeLogSum
  set F := T.filter (fun P => key P = y) with hF
  have hFNonempty : F.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hy
    linarith
  set Y := F.min' hFNonempty with hYDef
  have hYMemF : Y ∈ F := F.min'_mem hFNonempty
  have hYMemT : Y ∈ T := (Finset.mem_filter.mp hYMemF).1
  have hKeyYEq : key Y = y := (Finset.mem_filter.mp hYMemF).2
  obtain ⟨hYGenHyp, hYZeroLeY, hYLeTwiceYZero⟩ := hTm Y hYMemT
  obtain ⟨hYGen, hNormY, hYGenAux, -, hYGenBound, hYGenExtra⟩ := hPrimeSpec10 Y hYGenHyp
  have hYPrime : Y.Prime := hYGenHyp.1
  have hXPowLeY : x ^ A ≤ Y := hXPowLeYZero.trans hYZeroLeY
  have hMZeroLtY : m₀ < Y := by exact_mod_cast hxm.trans_le hXPowLeY
  refine ⟨Y, F.erase Y, gen2 Y, primeElem Y, gen2, hXPowLeY, ?_, hMZeroLtY,
    ⟨hYGen.1, hNormY, hYGenHyp, dvd_modulus_mul_of_mem_ideal hYGenAux hYGenBound, ?_, ?_⟩, ?_⟩
  · have hxB := Real.rpow_nonneg hx0.le B
    calc (Y : ℝ) ≤ 2 * Y₀ := hYLeTwiceYZero
      _ ≤ x * x ^ B := by nlinarith
      _ = x ^ (B + 1) := by rw [Real.rpow_add_one hx0.ne', mul_comm]
  · intro φ
    obtain ⟨h1, h2⟩ := hYGenExtra φ
    constructor
    · calc (Y : ℝ) ^ ((1 : ℝ) / d) = 1 / cg * (cg * (Y : ℝ) ^ ((1 : ℝ) / d)) := by
            rw [← mul_assoc, one_div_mul_cancel hcg.ne', one_mul]
        _ ≤ C * ‖φ (primeElem Y : L)‖ := mul_le_mul hInvCgLeC h1 (by positivity) hCPos.le
    · exact h2.trans (mul_le_mul_of_nonneg_right hGenBoundLeC (by positivity))
  · intro P hP
    rw [Finset.mem_erase] at hP
    obtain ⟨hPNeY, hPMemF⟩ := hP
    have hPMemT : P ∈ T := (Finset.mem_filter.mp hPMemF).1
    have hKeyPEq : key P = y := (Finset.mem_filter.mp hPMemF).2
    obtain ⟨hPs, hYZeroLeP, hP2⟩ := hTm P hPMemT
    obtain ⟨hPGen, hNormP, hPGenAux, -, hPGenBound, -⟩ := hPrimeSpec10 P hPs
    have hPp : P.Prime := hPs.1
    have hYLtP : Y < P := lt_of_le_of_ne (F.min'_le P hPMemF) (Ne.symm hPNeY)
    have hMZeroLtP : m₀ < P := hMZeroLtY.trans hYLtP
    have hKeyPEqKeyY := hKeyPEq.trans hKeyYEq.symm
    simp only [hAux, Prod.mk.injEq] at hKeyPEqKeyY
    obtain ⟨hFirstKeyEq, hSecondKeyEq, hq3⟩ := hKeyPEqKeyY
    refine ⟨hPs, hYLtP, ?_, hPGen,
      not_mem_of_distinct_prime_norms hPp hYPrime hm hMZeroLtP hPNeY hPGen hNormP hYGen.1 hNormY hYGenAux hYGenBound, ?_⟩
    · have hZetaYZeroPos : 0 < ζ * Y₀ := by positivity
      have e1 : (P : ℝ) / (ζ * Y₀)     < ⌊(P : ℝ) / (ζ * Y₀)⌋₊ + 1 := Nat.lt_floor_add_one _
      have e2 : (⌊(Y : ℝ) / (ζ * Y₀)⌋₊ : ℝ) ≤ (Y : ℝ) / (ζ * Y₀) := Nat.floor_le (by positivity)
      rw [hq3] at e1
      have hScaledPLtScaledYAddOne : (P : ℝ) / (ζ * Y₀) < (Y : ℝ) / (ζ * Y₀) + 1 := by linarith
      rw [div_lt_iff₀ hZetaYZeroPos, add_mul, div_mul_cancel₀ _ hZetaYZeroPos.ne', one_mul] at hScaledPLtScaledYAddOne
      nlinarith
    · have hh : house (((primeElem P - primeElem Y : 𝓞 L)) : L) ≤ m₀ * (ζ * Y₀ ^ ((1 : ℝ) / d)) := by
        have h3 := house_sub_le_of_grid_index_eq hs0 hSecondKeyEq
        push_cast
        calc _ ≤ 2 * s := h3
          _ = _ := by rw [hs]; ring
      obtain ⟨w, hw, hWBound⟩ := exists_congruence_quotient_house_le hm hFirstKeyEq hh
      refine ⟨w, hWBound.trans ?_, ?_, ?_⟩
      · gcongr
      · rw [← hw]
        exact mem_of_span_eq_ideal_mul hPGenAux
      · rw [← hw]
        exact not_mem_prime_sq_of_span_eq_mul hPp hm hMZeroLtP hPGen hPGenAux hPGenBound
  · have hsplit : ∑ P ∈ F.erase Y, Real.log P + Real.log Y = ∑ P ∈ F, Real.log P :=
      Finset.sum_erase_add _ _ hYMemF
    have hLogYLeLogTwiceYZero : Real.log Y ≤ Real.log (2 * Y₀) :=
      Real.log_le_log (by exact_mod_cast hYPrime.pos) hYLeTwiceYZero
    have hl := hLogBound28 Y₀ ζ hXPowLeYZero hζ
    have hmid : c / (2 * K) * Y₀ * ζ ^ (d + 1) = b / 2 := by
      rw [hb]
      field_simp
    have hlhs : ζ ^ (d + 1) * Y / C ≤ b / 2 := by
      rw [div_le_iff₀ hCPos]
      calc ζ ^ (d + 1) * Y ≤ ζ ^ (d + 1) * (2 * Y₀) := by gcongr
        _ = b / 2 * (4 * K / c) := by
          rw [hb]
          field_simp
          ring
        _ ≤ b / 2 * C := mul_le_mul_of_nonneg_left hFourKDivCLe (by linarith)
    linarith

end ZeroEstimates
