/- Reading edition
Combines a finite subset bound, Euler product approximation and auxiliary counting
estimates at cutoff X raised to the power 1/90 to obtain a model count bound.
-/

module
public import P.Consequences.S.SieveEulerProductSpecifications

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open ArithmeticResults.DiscriminantCounting

private theorem conductor_product_le_full_conductor (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ) :
    conductorAwayFromTwoThree A B ≤ conductorWithLocalExponents f A B :=
  Nat.le_mul_of_pos_left _ (by positivity)

private theorem finite_of_uniform_finset_card_bound {s : Set (ℤ × ℤ)} (c : ℝ)
    (h : ∀ t : Finset (ℤ × ℤ), ↑t ⊆ s → (t.card : ℝ) ≤ c) : s.Finite := by
  by_contra hs
  obtain ⟨t, hSubset, ht⟩ := Set.Infinite.exists_subset_card_eq hs (⌊c⌋₊ + 1)
  have hc := h t hSubset
  rw [ht] at hc
  push_cast at hc
  linarith [Nat.lt_floor_add_one c]

private theorem cutoff_pow_mul_eq_rpow {X : ℝ} (hX : 0 < X) :
    (X ^ ((1 : ℝ) / 90)) ^ 14 * X ^ ((2 : ℝ) / 3) = X ^ ((37 : ℝ) / 45) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hX.le, ← Real.rpow_add hX]
  norm_num

private theorem cutoff_neg_rpow_eq {X : ℝ} (hX : 0 ≤ X) :
    (X ^ ((1 : ℝ) / 90)) ^ (-(1 : ℝ) / 36) = X ^ (-(1 : ℝ) / 3240) := by
  rw [← Real.rpow_mul hX]
  norm_num

theorem model_count_of_cutoff_estimates : CountEstimateFromEulerProduct := by
  intro hTailContraction hCases C₁ C₂ hDensity hCut hUnfoldBound f hf n X hX
  classical
  have hXPos : (0 : ℝ) < X := by linarith
  have hε : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  have hsub : ∀ q ∈ modelsOfConductorAtMost f X, IsMinimalPair q.1 q.2 ∧ discriminantForm q.1 q.2 ≠ 0 ∧
      (conductorAwayFromTwoThree q.1 q.2 : ℝ) ≤ X := fun q ⟨hr, hd, hc⟩ =>
    ⟨hr, hd, le_trans (by exact_mod_cast conductor_product_le_full_conductor f q.1 q.2) hc⟩
  have hfin : (modelsOfConductorAtMost f X).Finite :=
    finite_of_uniform_finset_card_bound _ fun t ht => hDensity 0 X hX t fun q hq => hsub q (ht hq)
  refine ⟨hfin, ?_⟩
  let low : ℤ × ℤ → Prop := fun q => ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2
  have hcard : ((modelsOfConductorAtMost f X).ncard : ℝ) =
      (hfin.toFinset.filter low).card + (hfin.toFinset.filter fun q => ¬ low q).card := by
    rw [Set.ncard_eq_toFinset_card _ hfin,
      ← Finset.card_filter_add_card_filter_not (s := hfin.toFinset) low]
    push_cast
    rfl
  set Y : ℝ := X ^ ((1 : ℝ) / 90) with hYDef
  have hY : 1 ≤ Y := Real.one_le_rpow hX (by norm_num)
  have hYX : Y ≤ X :=
    (Real.rpow_le_rpow_of_exponent_le hX (by norm_num : (1 : ℝ) / 90 ≤ 1)).trans_eq
      (Real.rpow_one X)
  have hLowBound := hUnfoldBound f hf (3 * n + 2) X Y hY hYX (hfin.toFinset.filter low) fun q => by
    simp [low]
  have hHighBound := hCut n X hX (hfin.toFinset.filter fun q => ¬ low q) fun q hq => by
    obtain ⟨hMem, hq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hr, hd, hc⟩ := hsub q (hfin.mem_toFinset.mp hMem)
    exact ⟨hr, hd, hc, not_le.mp hq⟩
  have htail := (hTailContraction f hf).2 Y hY
  obtain ⟨-, hA₁, hPosCaseEq, -⟩ := hCases 1 (Or.inl rfl)
  obtain ⟨-, hA₂, hNegCaseEq, -⟩ := hCases (-1) (Or.inr rfl)
  have hExpEq : (5 : ℝ) / 6 + 3 / (((3 * n + 2 : ℕ) : ℝ) + 1) = 5 / 6 + 1 / ((n : ℝ) + 1) := by
    push_cast
    field_simp
    ring
  set E : ℝ := X ^ ((5 : ℝ) / 6 - 1 / 3240 + 1 / ((n : ℝ) + 1))
  have hle : ∀ a : ℝ, a ≤ 5 / 6 - 1 / 3240 + 1 / ((n : ℝ) + 1) → X ^ a ≤ E :=
    fun a ha => Real.rpow_le_rpow_of_exponent_le hX ha
  have hLowerLeE : Y ^ 14 * X ^ ((2 : ℝ) / 3) ≤ E := by
    rw [hYDef, cutoff_pow_mul_eq_rpow hXPos]
    exact hle _ (by linarith)
  have hMainEq : X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * Y ^ (-(1 : ℝ) / 36) = E := by
    rw [hYDef, cutoff_neg_rpow_eq hXPos.le, ← Real.rpow_add hXPos]
    congr 1
    ring
  have hhead : Y ^ (-(1 : ℝ) / 36) * X ^ ((5 : ℝ) / 6) ≤ E := by
    rw [hYDef, cutoff_neg_rpow_eq hXPos.le, ← Real.rpow_add hXPos]
    exact hle _ (by linarith)
  have hPowLeE : X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) ≤ E := hle _ (by linarith)
  rw [hExpEq, mul_assoc _ (X ^ _) (Y ^ _), hMainEq] at hLowBound
  have hmid : |archimedeanVolumeFactor * ((∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, weightedResidueAverage f m) -
      ∏' p : Nat.Primes, conductorLocalFactor f p) * X ^ ((5 : ℝ) / 6)| ≤ 2 * fixedCountingBound * E := by
    have hT : 0 ≤ archimedeanVolumeFactor := by unfold archimedeanVolumeFactor; linarith
    rw [abs_mul, abs_mul, abs_of_nonneg hT, abs_of_nonneg (Real.rpow_nonneg hXPos.le _)]
    calc archimedeanVolumeFactor * |(∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, weightedResidueAverage f m) -
          ∏' p : Nat.Primes, conductorLocalFactor f p| * X ^ ((5 : ℝ) / 6)
        ≤ 2 * (fixedCountingBound * Y ^ (-(1 : ℝ) / 36)) * X ^ ((5 : ℝ) / 6) := by
          gcongr
          unfold archimedeanVolumeFactor
          linarith
      _ = 2 * fixedCountingBound * (Y ^ (-(1 : ℝ) / 36) * X ^ ((5 : ℝ) / 6)) := by ring
      _ ≤ 2 * fixedCountingBound * E := mul_le_mul_of_nonneg_left hhead (by positivity)
  have hHighBound2 := hHighBound.trans (mul_le_mul_of_nonneg_left hPowLeE (by positivity))
  rw [hcard, conductorLeadingConstant]
  push_cast [explicitCountingErrorBound]
  rw [abs_le] at hLowBound hmid ⊢
  constructor <;> nlinarith [hLowBound.1, hLowBound.2, hmid.1, hmid.2, hHighBound2, hLowerLeE,
    (Nat.cast_nonneg _ : (0 : ℝ) ≤ ((Finset.filter (fun q => ¬ low q) hfin.toFinset).card : ℝ))]

end ArithmeticResults.ConductorCount2
