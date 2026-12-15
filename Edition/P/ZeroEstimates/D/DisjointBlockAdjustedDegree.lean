/- Reading edition
Combines reciprocal grid bounds for integer steps with an adjusted degree estimate for
pairwise disjoint blocks to establish the disjoint block degree bound.
-/

module

public import P.Auxiliary.M.MidpointSplittingDefectBound
public import P.Auxiliary.T.TwistedEnergyUnderRenamingAction
public import P.Auxiliary.S.SymmetricPowerGenericFiber
public import P.ZeroEstimates.B.BoxDefectLowerEstimate
public import P.ZeroEstimates.B.BoxScaleAndFractionalPowerEstimates

@[expose] public section

noncomputable section
namespace ZeroEstimates.BoxEstimates
open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel MetricCone

variable {A : ArithmeticModel} (d : DegreeTheory A)

theorem gridBounded_of_isIntegerStep {y : A.M.F} {R N : ℕ} (hN : 0 < N) (h : LocalModels.IsIntegerStep y R) : GridBounded y (N : ℝ)⁻¹ R := by
  obtain ⟨h1, h2, h3⟩ := h
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨fun a => ?_, h2, fun a ha => ?_⟩
  · have e : a / (N : ℝ)⁻¹ = a * N := by rw [div_inv_eq_mul]
    rw [e]
    have c1 : a * N ≤ (⌈a * N⌉ : ℝ) := Int.le_ceil _
    have c2 : ⌈a * (N : ℝ)⌉ ≤ ⌈a⌉ * (N : ℤ) := Int.ceil_le.mpr (by
      push_cast; exact mul_le_mul_of_nonneg_right (Int.le_ceil a) hN'.le)
    have hCeilLe : (⌈a * (N : ℝ)⌉ : ℝ) ≤ (⌈a⌉ : ℝ) * N := by exact_mod_cast c2
    have hab : a ≤ (N : ℝ)⁻¹ * ⌈a * N⌉ := by
      calc a = (N : ℝ)⁻¹ * (a * N) := by field_simp
        _ ≤ (N : ℝ)⁻¹ * ⌈a * N⌉ := mul_le_mul_of_nonneg_left c1 (inv_nonneg.mpr hN'.le)
    have hb : (N : ℝ)⁻¹ * ⌈a * N⌉ ≤ (⌈a⌉ : ℝ) := by
      calc (N : ℝ)⁻¹ * ⌈a * N⌉ ≤ (N : ℝ)⁻¹ * ((⌈a⌉ : ℝ) * N) :=
            mul_le_mul_of_nonneg_left hCeilLe (inv_nonneg.mpr hN'.le)
        _ = ⌈a⌉ := by field_simp
    have hc : ⌈(N : ℝ)⁻¹ * ⌈a * N⌉⌉ = ⌈a⌉ :=
      le_antisymm (Int.ceil_le.mpr hb) (Int.ceil_mono hab)
    rw [h1 a, h1 ((N : ℝ)⁻¹ * ⌈a * N⌉), hc]
  · rw [h1 a]
    have hlt : (R : ℤ) < ⌈a⌉ := Int.lt_ceil.mpr (by exact_mod_cast ha)
    have hle : ((R : ℝ) + 1) ≤ (⌈a⌉ : ℝ) := by
      have : (R : ℤ) + 1 ≤ ⌈a⌉ := hlt
      exact_mod_cast this
    apply le_antisymm _ bot_le
    calc y.step (⌈a⌉ : ℝ) ≤ y.step ((R : ℝ) + 1) := y.anti hle
      _ = ⊥ := h3

theorem neg_adjustedD_le_of_disjoint_blocks {B : ℕ} [NeZero B] {I : Fin B → Finset CoordSlot}
    (hI : Pairwise fun i j => Disjoint (I i) (I j)) (ν : LocalPointData A) (c : Nat.Primes → Fin B) {a : ℝ}
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ diagonal_equalizer_stable (agreeOn (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
    (size_le : ∀ i, MidpointSplitting.size ν c i ≤ a) {C : ℝ} (hC : 18 * 96 + 33 ≤ C)
    {y : A.M.F} {R : ℕ} (compatibility_of_successive_data : A.isFiniteBasic y) (hGridBounded6 : ∀ N : ℕ, 0 < N → GridBounded y (N : ℝ)⁻¹ R)
    (hNormLe22 : norm2 y.center2 ≤ R) :
    -d.adjustedD ν y ≤ 5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * norm2 y.center2 +
      C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a) := by
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast NeZero.pos B
  obtain ⟨hBetaLower, hBetaUpper2, hBetaLe, hBetaLeB, hBetaFifth⟩ := three_quarters_power_bounds hB1
  have ha0 : 0 ≤ a := le_trans (MidpointSplitting.size_nonneg ν c ⟨0, NeZero.pos B⟩) (size_le _)
  have hNormNonneg : 0 ≤ norm2 y.center2 := dist_nonneg
  have hRNonneg : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hLogTwoLe : Real.log 2 ≤ Real.log (2 + R * B * a) :=
    Real.log_le_log (by norm_num) (by have h0 : 0 ≤ (R : ℝ) * B * a := (by positivity); linarith)
  have hHalfLeLogTwo : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hℓ : (1 / 2 : ℝ) ≤ Real.log (2 + R * B * a) := le_trans hHalfLeLogTwo hLogTwoLe
  have hNegLe : -d.adjustedD ν y ≤ B * a * norm2 y.center2 := by
    have := MidpointSplitting.neg_height_restrict_le d ν c size_le Finset.univ compatibility_of_successive_data
    rwa [MidpointSplitting.restrict_univ2] at this
  have hTermNonneg : 0 ≤ 5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * norm2 y.center2 := by positivity
  have hCNonneg : (0 : ℝ) ≤ C := by linarith
  by_cases hSmallCase : a ≤ 1 ∨ R = 0
  · have h1 : (B : ℝ) * a * norm2 y.center2 ≤ B * R := by
      rcases hSmallCase with h | h
      · have : a * norm2 y.center2 ≤ 1 * R := mul_le_mul h hNormLe22 hNormNonneg (by norm_num)
        have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg B : (0 : ℝ) ≤ B)
        linarith
      · have : norm2 y.center2 ≤ 0 := by rw [h] at hNormLe22; simpa using hNormLe22
        have : norm2 y.center2 = 0 := le_antisymm this hNormNonneg
        rw [this, h]; simp
    have h2 : (B : ℝ) * R ≤ (B : ℝ) ^ (3 / 2 : ℝ) * R := mul_le_mul_of_nonneg_right hBetaFifth hRNonneg
    have h3 : (B : ℝ) ^ (3 / 2 : ℝ) * R ≤ C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a) := by
      have hp : 0 ≤ (B : ℝ) ^ (3 / 2 : ℝ) * R := by positivity
      have : (1 : ℝ) ≤ C * Real.log (2 + R * B * a) := by
        have := mul_le_mul (show (1761 : ℝ) ≤ C by linarith) hℓ (by norm_num) hCNonneg
        linarith
      have := mul_le_mul_of_nonneg_left this hp
      linarith
    linarith
  · push_neg at hSmallCase
    obtain ⟨hAGtOne, hRNe⟩ := hSmallCase
    have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hRNe
    have ha : 0 < a := by linarith
    set β := (B : ℝ) ^ (3 / 4 : ℝ) with hBetaDef
    set N := ⌈2 * (B : ℝ) * a ^ 2⌉₊ with hNSpec
    have hNLower : 2 * (B : ℝ) * a ^ 2 ≤ N := Nat.le_ceil _
    have hN : 0 < N := Nat.ceil_pos.mpr (by positivity)
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    set δ := (N : ℝ)⁻¹ with hDeltaDef
    have hδ : 0 < δ := inv_pos.mpr hN'
    have hRNDelta : ((R * N : ℕ) : ℝ) * δ = R := by rw [hDeltaDef]; push_cast; field_simp
    have hr1 : (1 : ℝ) ≤ ((R * N : ℕ) : ℝ) := by
      have : 1 ≤ R * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hRNe hN.ne')
      exact_mod_cast this
    have hr : δ ≤ ((R * N : ℕ) : ℝ) * δ := le_mul_of_one_le_left hδ.le hr1
    set ϱ := norm2 y.center2 + 1 / a with hRhoDef3
    have hRhoPos : 0 < ϱ := by positivity
    have hOneLeARho : 1 ≤ a * ϱ := by
      rw [hRhoDef3, mul_add, mul_one_div_cancel ha.ne']
      have := mul_nonneg ha.le hNormNonneg
      linarith
    set Λ := 2 * β * a / ϱ with hLambdaDef
    have hΛ : 0 < Λ := by positivity
    set ε := 96 * (((R * N : ℕ) : ℝ) * δ) * Real.log (2 * (((R * N : ℕ) : ℝ) * δ) / δ) / 2 +
      3 / 2 * Λ * (((R * N : ℕ) : ℝ) * δ) * δ with hEpsDef
    have hLogNonneg : 0 ≤ Real.log (2 * (((R * N : ℕ) : ℝ) * δ) / δ) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hδ]; linarith
    have hε : 0 < ε := by
      have : 0 < 3 / 2 * Λ * (((R * N : ℕ) : ℝ) * δ) * δ := by positivity
      have : 0 ≤ 96 * (((R * N : ℕ) : ℝ) * δ) * Real.log (2 * (((R * N : ℕ) : ℝ) * δ) / δ) / 2 := by
        positivity
      linarith
    have hz : y ∈ MidpointSplitting.ExtendedGridPoint A δ (((R * N : ℕ) : ℝ) * δ) := ⟨compatibility_of_successive_data, by rw [hRNDelta]; exact hGridBounded6 N hN⟩
    obtain ⟨t, ht, htBound⟩ := MidpointSplitting.finite_bddAbove d ν c hI fixed size_le (boxDefectLowerBound_of_le d le_rfl) hδ hΛ hε hr
      le_rfl hz
    have hBetaSq : β ^ 2 = (B : ℝ) * √(B : ℝ) := by rw [hBetaLower, hBetaUpper2]
    have hch := half_mul_sq_add_le hBetaLe hBetaSq (Nat.cast_nonneg B) ha hRhoPos hε.le rfl ht
    have hCenteredSqLe : norm2 y.center2 ^ 2 ≤ ϱ ^ 2 := by
      have : norm2 y.center2 ≤ ϱ := by
        have h0 : 0 < 1 / a := (by positivity)
        rw [hRhoDef3]; linarith
      exact pow_le_pow_left₀ hNormNonneg this 2
    have hScaledCenteredSqLe : Λ / 2 * norm2 y.center2 ^ 2 ≤ Λ / 2 * ϱ ^ 2 := mul_le_mul_of_nonneg_left hCenteredSqLe (by positivity)
    have hEpsLe : ε ≤ 192 * R * Real.log (2 + R * B * a) + 3 / 2 * R := by
      have e1 : 2 * (R : ℝ) / δ = 2 * R * N := by
        rw [hDeltaDef, div_inv_eq_mul]
      have hm := log_two_mul_ceil_le hR1 hB1 hAGtOne.le
      have hLambdaDelta : Λ * δ ≤ 1 := by
        rw [hLambdaDef, hDeltaDef, div_mul_eq_mul_div, div_le_one (by positivity)]
        have h1 : 2 * β * a ≤ 2 * B * a := by
          have := mul_le_mul_of_nonneg_right hBetaLeB ha.le
          linarith
        have h2 : 2 * (B : ℝ) * a ≤ 2 * B * a ^ 2 * ϱ := by
          have : 2 * (B : ℝ) * a * 1 ≤ 2 * B * a * (a * ϱ) := mul_le_mul_of_nonneg_left hOneLeARho (by positivity)
          linarith
        have h3 : 2 * (B : ℝ) * a ^ 2 * ϱ ≤ N * ϱ := mul_le_mul_of_nonneg_right hNLower hRhoPos.le
        calc 2 * β * a * (N : ℝ)⁻¹ ≤ (N * ϱ) * (N : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hN'.le)
          _ = ϱ := by field_simp
      rw [hEpsDef, hRNDelta, e1]
      have : 3 / 2 * Λ * R * δ ≤ 3 / 2 * R := by
        have := mul_le_mul_of_nonneg_left hLambdaDelta (by positivity : (0 : ℝ) ≤ 3 / 2 * R)
        linarith
      have : 96 * (R : ℝ) * Real.log (2 * R * N) / 2 ≤ 192 * R * Real.log (2 + R * B * a) := by
        have := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ 48 * R)
        linarith
      linarith
    have hsum : -d.adjustedD ν y ≤ 3 * β * a * ϱ + 9 * β ^ 2 * ε := by linarith
    have hExpand : 3 * β * a * ϱ = 3 * β * a * norm2 y.center2 + 3 * β := by
      rw [hRhoDef3]; field_simp
    have hBetaLe2 : 3 * β ≤ 3 * β ^ 2 * R := by
      have e1 : β * 1 ≤ β * β := mul_le_mul_of_nonneg_left hBetaLe (by linarith)
      have e2 : β ^ 2 * 1 ≤ β ^ 2 * R := mul_le_mul_of_nonneg_left hR1 (sq_nonneg _)
      have hSqEq : β ^ 2 = β * β := sq β
      linarith [e1, e2, hSqEq]
    have hSqNonneg : 0 ≤ β ^ 2 := sq_nonneg β
    have hMulEpsLe : 9 * β ^ 2 * ε ≤ 9 * β ^ 2 * (192 * R * Real.log (2 + R * B * a) + 3 / 2 * R) :=
      mul_le_mul_of_nonneg_left hEpsLe (by positivity)
    have hfin : -d.adjustedD ν y ≤ 3 * β * a * norm2 y.center2 + 1761 * β ^ 2 * R * Real.log (2 + R * B * a) := by
      have : 33 / 2 * β ^ 2 * R ≤ 33 * β ^ 2 * R * Real.log (2 + R * B * a) := by
        have hp : 0 ≤ β ^ 2 * R := by positivity
        have := mul_le_mul_of_nonneg_left hℓ hp
        linarith
      linarith
    rw [hBetaLower] at hfin
    have hp : 0 ≤ (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a) := by
      have : 0 ≤ Real.log (2 + R * B * a) := by linarith
      positivity
    have h5 : 3 * β * a * norm2 y.center2 ≤ 5 * β * a * norm2 y.center2 := by
      have : 0 ≤ β * a * norm2 y.center2 := by positivity
      linarith
    have hFinalLe : 1761 * ((B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a)) ≤
        C * ((B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a)) := mul_le_mul_of_nonneg_right (by linarith) hp
    linarith

theorem disjointBlockDegreeBound_of_le {C : ℝ} (hC : 18 * 96 + 33 ≤ C) : d.DisjointBlockDegreeBound C := by
  intro B I g ν c a hI hfix hsize y R compatibility_of_successive_data hy
  haveI : NeZero B := ⟨by rintro rfl; exact (c ⟨2, Nat.prime_two⟩).elim0⟩
  have hMoveSupp : ∀ ℓ ∈ (MidpointSplitting.move ν g⁻¹).supp, ∀ h ∈ diagonal_equalizer_stable (agreeOn (I (c ℓ))),
      h • (MidpointSplitting.move ν g⁻¹).n ℓ = (MidpointSplitting.move ν g⁻¹).n ℓ := by
    intro ℓ hℓ h hh
    show h • (g⁻¹ • ν.n ℓ) = g⁻¹ • ν.n ℓ
    have := hfix ℓ hℓ h hh
    calc h • (g⁻¹ • ν.n ℓ) = g⁻¹ • ((g * h * g⁻¹) • ν.n ℓ) := by
          rw [smul_smul, smul_smul]; congr 1; group
      _ = g⁻¹ • ν.n ℓ := by rw [this]
  have hsize' : ∀ i, MidpointSplitting.size (MidpointSplitting.move ν g⁻¹) c i ≤ a := fun i => by
    rw [MidpointSplitting.size_move]; exact hsize i
  have key := neg_adjustedD_le_of_disjoint_blocks d hI (MidpointSplitting.move ν g⁻¹) c hMoveSupp hsize' hC
    (y := A.toEquivariantModel.modularAction g⁻¹ y) (compatibility_of_successive_data.modularAction g⁻¹)
    (fun N hN => MidpointSplitting.bounds_modular_action g⁻¹ (gridBounded_of_isIntegerStep hN hy))
    (by rw [MidpointSplitting.norm_truncation_modular_action]; exact IntegralEvaluation.norm_truncation_le hy)
  rw [MidpointSplitting.height_move_modular_action d ν g⁻¹ compatibility_of_successive_data, MidpointSplitting.norm_truncation_modular_action] at key
  exact key

end ZeroEstimates.BoxEstimates
