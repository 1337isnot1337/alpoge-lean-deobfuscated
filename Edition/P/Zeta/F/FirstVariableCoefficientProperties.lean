/- Reading edition
Shows the first-variable coefficient is nonnegative, bounded, supported in a window,
constant on floor cells, and collects these with floor arithmetic into structural
properties of the uniformization.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.CorrelationBound

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {Support2 : ZeroDensityData L β₀ A a c B} {K₀ Q cH windowProfileFamily2 bound5 upperExponent : ℕ}

section Helpers

theorem firstVariableCoeff_nonneg (η : ℝ) (ψ : ℕ → ℕ) (s : ℕ) (u : ℝ) :
    0 ≤ shiftedStepFunction η (fun j => (ψ j : ℝ)) s u := by
  simp only [shiftedStepFunction]; split_ifs <;> positivity

theorem firstVariableCoeff_le {η : ℝ} {ψ : ℕ → ℕ} {m : ℕ} (h : ∀ j, ψ j ≤ m) (s : ℕ) (u : ℝ) :
    shiftedStepFunction η (fun j => (ψ j : ℝ)) s u ≤ m := by
  simp only [shiftedStepFunction]; split_ifs
  · exact_mod_cast h _
  · positivity

theorem support_of_firstVariableCoeff_ne_zero {η β₀ : ℝ} (hη : 0 < η) {ψ : ℕ → ℕ} {s : ℕ}
    (hz : ∀ j : ℕ, β₀ < ((j : ℝ) + 1) * η → ψ j = 0) {u : ℝ}
    (h : shiftedStepFunction η (fun j => (ψ j : ℝ)) s u ≠ 0) :
    (s : ℝ) * η ≤ u ∧ u < s * η + β₀ ∧ ∃ j, ψ j ≠ 0 := by
  simp only [shiftedStepFunction] at h
  split_ifs at h with hs
  · have hj : ψ ⌊(u - s * η) / η⌋₊ ≠ 0 := by exact_mod_cast h
    refine ⟨hs, ?_, ⟨_, hj⟩⟩
    have h1 : ((⌊(u - s * η) / η⌋₊ : ℝ) + 1) * η ≤ β₀ := by
      by_contra hc; exact hj (hz _ (not_le.1 hc))
    have h2 : (u - s * η) / η < ⌊(u - s * η) / η⌋₊ + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hη] at h2
    linarith
  · exact absurd rfl h

theorem firstVariableCoeff_eq_of_floor_eq {η : ℝ} (hη : 0 < η) (ψ : ℕ → ℝ) (s : ℕ) {u u' : ℝ}
    (h : ⌊u / η⌋ = ⌊u' / η⌋) : shiftedStepFunction η ψ s u = shiftedStepFunction η ψ s u' := by
  have key : ∀ v : ℝ, shiftedStepFunction η ψ s v =
      if (s : ℤ) ≤ ⌊v / η⌋ then ψ (⌊v / η⌋ - s).toNat else 0 := by
    intro v
    have h1 : ((s : ℝ) * η ≤ v) ↔ (s : ℤ) ≤ ⌊v / η⌋ := by
      rw [Int.le_floor, le_div_iff₀ hη, Int.cast_natCast]
    simp only [shiftedStepFunction]
    by_cases hWitness : (s : ℝ) * η ≤ v
    · simp only [hWitness, h1.1 hWitness, ite_true]
      congr 1
      rw [show (v - s * η) / η = v / η - s by field_simp, ← Int.floor_toNat, Int.floor_sub_natCast]
    · have h2 : ¬ ((s : ℤ) ≤ ⌊v / η⌋) := fun h' => hWitness (h1.2 h')
      simp only [hWitness, h2, ite_false]
  rw [key u, key u', h]

theorem floor_div_eq_floor_floor_div (y : ℝ) {M : ℕ} (hM : 0 < M) : ⌊y / M⌋ = ⌊(⌊y⌋ : ℝ) / M⌋ := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : ((⌊(⌊y⌋ : ℝ) / M⌋ : ℤ) : ℝ) ≤ (⌊y⌋ : ℝ) / M := Int.floor_le _
  have h2 : (⌊y⌋ : ℝ) / M < ⌊(⌊y⌋ : ℝ) / M⌋ + 1 := Int.lt_floor_add_one _
  have h3 : (⌊y⌋ : ℝ) ≤ y := Int.floor_le y
  have h4 : y < ⌊y⌋ + 1 := Int.lt_floor_add_one y
  rw [le_div_iff₀ hM'] at h1
  rw [div_lt_iff₀ hM'] at h2
  have h5 : ⌊y⌋ < (⌊(⌊y⌋ : ℝ) / M⌋ + 1) * (M : ℤ) := by exact_mod_cast h2
  have hFloorLe : ((⌊y⌋ : ℝ) + 1) ≤ (⌊(⌊y⌋ : ℝ) / M⌋ + 1) * M := by
    exact_mod_cast (show ⌊y⌋ + 1 ≤ (⌊(⌊y⌋ : ℝ) / M⌋ + 1) * (M : ℤ) by omega)
  rw [Int.floor_eq_iff, le_div_iff₀ hM', div_lt_iff₀ hM']
  constructor <;> linarith

theorem succ_eq_mul_of_floor_div_ne {M : ℕ} (hM : 0 < M) {k : ℤ} (h : ⌊(k : ℝ) / M⌋ ≠ ⌊((k : ℝ) + 1) / M⌋) :
    k + 1 = ⌊((k : ℝ) + 1) / M⌋ * M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hMPos9 : (0 : ℤ) < M := by exact_mod_cast hM
  have a := Int.floor_le ((k : ℝ) / M)
  have b := Int.lt_floor_add_one ((k : ℝ) / M)
  have c := Int.floor_le (((k : ℝ) + 1) / M)
  have d := Int.lt_floor_add_one (((k : ℝ) + 1) / M)
  rw [le_div_iff₀ hM'] at a c
  rw [div_lt_iff₀ hM'] at b d
  have a' : ⌊(k : ℝ) / M⌋ * (M : ℤ) ≤ k := by exact_mod_cast a
  have b' : k < (⌊(k : ℝ) / M⌋ + 1) * (M : ℤ) := by exact_mod_cast b
  have c' : ⌊((k : ℝ) + 1) / M⌋ * (M : ℤ) ≤ k + 1 := by exact_mod_cast c
  have d' : k + 1 < (⌊((k : ℝ) + 1) / M⌋ + 1) * (M : ℤ) := by exact_mod_cast d
  rcases lt_trichotomy ⌊(k : ℝ) / M⌋ ⌊((k : ℝ) + 1) / M⌋ with hl | hl | hl
  · have := Int.mul_le_mul_of_nonneg_right (show ⌊(k : ℝ) / M⌋ + 1 ≤ ⌊((k : ℝ) + 1) / M⌋ by omega) hMPos9.le
    linarith
  · exact absurd hl h
  · have := Int.mul_le_mul_of_nonneg_right (show ⌊((k : ℝ) + 1) / M⌋ + 1 ≤ ⌊(k : ℝ) / M⌋ by omega) hMPos9.le
    linarith

end Helpers

theorem uniformization_properties (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent) (hx : 1 ≤ Support2.x) (b : Fin Support2.I) :
    (∀ τ u, 0 ≤ Support2.stepFiber b τ u) ∧ (∀ τ u, Support2.stepFiber b τ u ≤ Support2.sc.n) ∧
      (∀ τ u, u < 0 ∨ Real.log Support2.x ≤ u → Support2.stepFiber b τ u = 0) ∧ (∀ τ, IsStepConstant R.agreeOn (Support2.stepFiber b τ)) ∧
      ∀ τ, jumpCount R.agreeOn (Support2.stepFiber b τ) (-1) (⌈Real.log Support2.x / R.agreeOn⌉ + 1) ≤ Support2.K + 2 := by
  have hx0 : 0 < Support2.x := by linarith
  have hη : 0 < Support2.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) Support2.hEtaLower4
  have hM : 0 < R.M₀ := R.hMZeroPos
  have hM' : (0 : ℝ) < R.M₀ := by exact_mod_cast hM
  have hSumFilter : ∀ τ u, Support2.stepFiber b τ u = ∑ ν ∈ Finset.univ.filter (fun ν => Support2.matrixBlock ν = b),
      shiftedStepFunction Support2.η (fun j => (Support2.ψ ν τ j : ℝ)) (Support2.start ν) u := fun τ u => rfl
  have hpres : ∀ ν τ u, shiftedStepFunction Support2.η (fun j => (Support2.ψ ν τ j : ℝ)) (Support2.start ν) u ≠ 0 →
      (Support2.start ν : ℝ) * Support2.η ≤ u ∧ u < Support2.start ν * Support2.η + β₀ ∧ ∃ j, Support2.ψ ν τ j ≠ 0 :=
    fun ν τ u h => support_of_firstVariableCoeff_ne_zero hη (Support2.ψ_zero ν τ) h
  have hcong : ∀ τ u u', ⌊u / Support2.η⌋ = ⌊u' / Support2.η⌋ → Support2.stepFiber b τ u = Support2.stepFiber b τ u' := by
    intro τ u u' h
    rw [hSumFilter, hSumFilter]
    exact Finset.sum_congr rfl fun ν _ => firstVariableCoeff_eq_of_floor_eq hη _ _ h
  have hRDef : R.agreeOn = Support2.η / R.M₀ := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro τ u
    rw [hSumFilter]
    exact Finset.sum_nonneg fun ν _ => firstVariableCoeff_nonneg _ _ _ _
  · intro τ u
    rw [hSumFilter]
    have hn : Support2.x ≤ (Support2.sc.n : ℝ) := by rw [Support2.hSieve2.n_eq]; exact Nat.le_ceil _
    by_cases imported_bound_spec : ∀ ν ∈ Finset.univ.filter (fun ν => Support2.matrixBlock ν = b),
        shiftedStepFunction Support2.η (fun j => (Support2.ψ ν τ j : ℝ)) (Support2.start ν) u = 0
    · rw [Finset.sum_eq_zero imported_bound_spec]; positivity
    · push Not at imported_bound_spec
      obtain ⟨originData, hOriginMem, h0⟩ := imported_bound_spec
      rw [Finset.sum_eq_single_of_mem originData hOriginMem]
      · calc _ ≤ (Support2.num originData : ℝ) := firstVariableCoeff_le (Support2.psi_le_num originData τ) _ _
          _ ≤ Support2.x := Support2.num_le originData
          _ ≤ _ := hn
      · intro ν hν hNeOrigin
        by_contra h1
        obtain ⟨a1, a2, a3⟩ := hpres ν τ u h1
        obtain ⟨hPresMem, hPresEq, hPresBound⟩ := hpres originData τ u h0
        have hb : Support2.matrixBlock ν = Support2.matrixBlock originData := by
          rw [(Finset.mem_filter.1 hν).2, (Finset.mem_filter.1 hOriginMem).2]
        rcases Support2.pairwise_first_rows_independent ν originData hNeOrigin hb τ a3 hPresBound with h | h <;> linarith
  · intro τ u hu
    rw [hSumFilter]
    refine Finset.sum_eq_zero fun ν _ => ?_
    by_contra h
    obtain ⟨a1, a2, -⟩ := hpres ν τ u h
    have h0 : (0 : ℝ) ≤ Support2.start ν * Support2.η := by positivity
    have h2 := Support2.hStartLe ν
    rcases hu with hu | hu <;> linarith
  · intro τ u
    apply hcong
    rw [hRDef]
    have e1 : u / Support2.η = u / (Support2.η / R.M₀) / R.M₀ := by field_simp
    have e2 : Support2.η / R.M₀ * ⌊u / (Support2.η / R.M₀)⌋ / Support2.η = (⌊u / (Support2.η / R.M₀)⌋ : ℝ) / R.M₀ := by
      field_simp
    rw [e1, e2]
    exact floor_div_eq_floor_floor_div _ hM
  · intro τ
    have hWitness : Real.log Support2.x / R.agreeOn = ((Support2.K * R.M₀ : ℕ) : ℝ) := by
      rw [hRDef, ← Support2.primeField]; push_cast; field_simp
    have he : ∀ t : ℝ, t * (Support2.η / R.M₀) / Support2.η = t / R.M₀ := fun t => by field_simp
    have hMPos9 : (0 : ℤ) < R.M₀ := by exact_mod_cast hM
    rw [jumpCount, hWitness, Int.ceil_natCast]
    have hFilterSpec : ∀ k ∈ (Finset.Ico (-1 : ℤ) ((Support2.K * R.M₀ : ℕ) + 1)).filter
        (fun k : ℤ => Support2.stepFiber b τ (k * R.agreeOn) ≠ Support2.stepFiber b τ ((k + 1) * R.agreeOn)),
        k + 1 = ⌊((k : ℝ) + 1) / R.M₀⌋ * R.M₀ := by
      intro k hk
      apply succ_eq_mul_of_floor_div_ne hM
      intro h
      apply (Finset.mem_filter.1 hk).2
      apply hcong
      rw [hRDef, he, he]
      exact h
    calc _ ≤ (Finset.Icc (0 : ℤ) (Support2.K + 1)).card := by
          apply Finset.card_le_card_of_injOn (fun k : ℤ => ⌊((k : ℝ) + 1) / R.M₀⌋)
          · intro k hk
            have h1 := hFilterSpec k hk
            have h2 := (Finset.mem_filter.1 hk).1
            rw [Finset.mem_Ico] at h2
            push_cast at h2
            simp only [Finset.mem_coe, Finset.mem_Icc]
            constructor
            · by_contra hc
              have := Int.mul_le_mul_of_nonneg_right
                (show ⌊((k : ℝ) + 1) / R.M₀⌋ ≤ -1 by omega) hMPos9.le
              linarith
            · by_contra hc
              have := Int.mul_le_mul_of_nonneg_right
                (show (Support2.K : ℤ) + 2 ≤ ⌊((k : ℝ) + 1) / R.M₀⌋ by omega) hMPos9.le
              linarith
          · intro k hk k' hk' hkNe
            have h1 := hFilterSpec k hk
            have h2 := hFilterSpec k' hk'
            simp only at hkNe
            rw [hkNe] at h1
            linarith
      _ = Support2.K + 2 := by rw [Int.card_Icc]; omega

end ZetaTheory.CorrelationBound
