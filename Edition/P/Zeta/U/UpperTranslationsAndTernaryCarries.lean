/- Reading edition
Proves upper translations are bijective, divisible shifts preserve merged lower values,
and expansion carries admit a ternary encoding under modulus separation.
-/

module

public import P.Zeta.A.ActionReweightingAndCarryDefinitions

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.ScaledBoxTransfer.UpperTranslations

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.WeightedStepFiberCompatibility.PairedProjectionTests

variable {σ Pl Rest : Type} (e : PairDecomposition Pl Rest σ)
  {Q' : σ → ℕ}

theorem translate_up_apply_up (c : Pl → ℤ) (b : Box Q') (π : Pl) :
    translateSlot e 0 c b (e.up π) = b (e.up π) + ((c π : ℤ) : ZMod (Q' (e.up π))) := by
  simp [translateSlot, PairDecomposition.up]

theorem translate_up_apply_lo (c : Pl → ℤ) (b : Box Q') (π : Pl) : translateSlot e 0 c b (e.lo π) = b (e.lo π) := by
  simp [translateSlot, PairDecomposition.lo]

theorem translate_up_apply_rest (c : Pl → ℤ) (b : Box Q') (i : Rest) :
    translateSlot e 0 c b (e (Sum.inr i)) = b (e (Sum.inr i)) := by
  simp [translateSlot]

theorem translate_up_translate_up (c c' : Pl → ℤ) (b : Box Q') :
    translateSlot e 0 c (translateSlot e 0 c' b) = translateSlot e 0 (c + c') b := by
  funext α
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π, j⟩ | i
  · fin_cases j
    · show translateSlot e 0 c (translateSlot e 0 c' b) (e.up π) = translateSlot e 0 (c + c') b (e.up π)
      rw [translate_up_apply_up, translate_up_apply_up, translate_up_apply_up, Pi.add_apply, Int.cast_add]
      abel
    · show translateSlot e 0 c (translateSlot e 0 c' b) (e.lo π) = translateSlot e 0 (c + c') b (e.lo π)
      rw [translate_up_apply_lo, translate_up_apply_lo, translate_up_apply_lo]
  · rw [translate_up_apply_rest, translate_up_apply_rest, translate_up_apply_rest]

theorem translate_up_zero (b : Box Q') : translateSlot e 0 (0 : Pl → ℤ) b = b := by
  funext α
  simp only [translateSlot]
  split <;> simp

theorem translate_variable_bijective (c : Pl → ℤ) : Function.Bijective (translateSlot (Q' := Q') e 0 c) := by
  refine Function.bijective_iff_has_inverse.2 ⟨translateSlot e 0 (-c), fun b => ?_, fun b => ?_⟩
  · rw [translate_up_translate_up, neg_add_cancel, translate_up_zero]
  · rw [translate_up_translate_up, add_neg_cancel, translate_up_zero]

theorem val_add_mod_eq_of_dvd {M a : ℕ} [NeZero M] (hM : a ∣ M) (x : ZMod M) {k : ℤ} (hk : (a : ℤ) ∣ k) :
    (x + (k : ZMod M)).val % a = x.val % a := by
  have h1 : (((x + (k : ZMod M)).val : ℕ) : ZMod a) = ((x.val : ℕ) : ZMod a) := by
    rw [ZMod.natCast_val, ZMod.natCast_val, ZMod.cast_add hM, ZMod.cast_intCast hM,
      (ZMod.intCast_zmod_eq_zero_iff_dvd k a).2 hk, add_zero]
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 h1

section PlaceEmbedding2
variable {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : PairDecomposition Pl Rest σ)

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] in
theorem scaled_modulus_up2 (a : ℕ) (q : σ → ℕ) (π : Pl) : e.scaledModuli a q (e.up π) = a * q (e.up π) := by
  simp [PairDecomposition.scaledModuli, PairDecomposition.up]

theorem merged_low_translate_up_of_dvd {Q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.scaledModuli a Q α)] (c : Pl → ℤ) (hc : ∀ π, (a : ℤ) ∣ c π)
    (b : Box (e.scaledModuli a Q)) (π : Pl) : e.recoveredLowerValue a (translateSlot e 0 c b) π = e.recoveredLowerValue a b π := by
  unfold PairDecomposition.recoveredLowerValue
  rw [translate_up_apply_lo, translate_up_apply_up, val_add_mod_eq_of_dvd ⟨Q (e.up π), scaled_modulus_up2 e a Q π⟩ _ (hc π)]

def decodeTernaryCarry : Fin 3 → ℤ := ![0, 1, -1]

theorem expansion_carry_bounds {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.scaledModuli a q α)] (hOneLeA3 : 1 ≤ a)
    (hALeTwo2 : a ≤ 2) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi) (hwH : (wi : ℝ) ≤ Hn) (hOneLeHn3 : 1 ≤ Hn)
    (hGapBound4 : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (hIndexJ : 4 ≤ J) (c : Box (e.scaledModuli a q)) (π : Pl) :
    -1 ≤ e.rescalingCarry a wi c π ∧ e.rescalingCarry a wi c π ≤ 1 := by
  unfold PairDecomposition.rescalingCarry
  set Y : ℤ := ((e.ex a wi c (e.up π)).val : ℤ) with hYDef7
  set X : ℤ := ((e.ex a wi c (e.lo π)).val : ℤ) with hXDef6
  set L : ℤ := ((c (e.up π)).val : ℤ) with hLDef4
  have hY : Y < q (e.up π) := by rw [hYDef7]; exact_mod_cast ZMod.val_lt _
  have hX : X < q (e.lo π) := by rw [hXDef6]; exact_mod_cast ZMod.val_lt _
  have hL : L < (a : ℤ) * q (e.up π) := by
    have h1 := lt_of_lt_of_eq (ZMod.val_lt (c (e.up π))) (scaled_modulus_up2 e a q π)
    rw [hLDef4]; exact_mod_cast h1
  have hYNonneg : 0 ≤ Y := by rw [hYDef7]; positivity
  have hXNonneg : 0 ≤ X := by rw [hXDef6]; positivity
  have hLNonneg : 0 ≤ L := by rw [hLDef4]; positivity
  have hOneLeQ : (1 : ℤ) ≤ q (e.up π) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have hXBound : ((a : ℝ) * wi + 1) * X < (a : ℝ) * q (e.up π) := by
    have hXLeQ : (X : ℝ) ≤ q (e.lo π) := by exact_mod_cast hX.le
    have hXCastNonneg : (0 : ℝ) ≤ X := by exact_mod_cast hXNonneg
    have hACastLeTwo : (a : ℝ) ≤ 2 := by exact_mod_cast hALeTwo2
    have hOneLeACast : (1 : ℝ) ≤ a := by exact_mod_cast hOneLeA3
    have hWiCastNonneg : (0 : ℝ) ≤ wi := by exact_mod_cast hw
    have hOneLeQUp : (1 : ℝ) ≤ q (e.up π) := by exact_mod_cast hOneLeQ
    have hQLoNonneg : (0 : ℝ) ≤ q (e.lo π) := by positivity
    have h1 : (a : ℝ) * wi + 1 ≤ 3 * Hn := by nlinarith
    have h2 : ((a : ℝ) * wi + 1) * X ≤ 3 * Hn * q (e.lo π) := by
      calc ((a : ℝ) * wi + 1) * X ≤ 3 * Hn * X := by nlinarith
        _ ≤ 3 * Hn * q (e.lo π) := by nlinarith
    have h3 : 4 * (Hn * q (e.lo π)) ≤ q (e.up π) := by
      have := hGapBound4 π
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Hn) hQLoNonneg]
    nlinarith
  have hint : ((a : ℤ) * wi + 1) * X < (a : ℤ) * q (e.up π) := by exact_mod_cast hXBound
  have hD : (0 : ℤ) < (a : ℤ) * q (e.up π) := by
    have : (1 : ℤ) ≤ a := by exact_mod_cast hOneLeA3
    nlinarith
  set D : ℤ := (a : ℤ) * q (e.up π) with hDStep
  set N : ℤ := (a : ℤ) * (Y + wi * X) + X - L with hNBound2
  have hN1 : N < 2 * D := by
    have : (a : ℤ) * Y < D := by
      rw [hDStep]; exact mul_lt_mul_of_pos_left hY (by exact_mod_cast hOneLeA3)
    rw [hNBound2]; nlinarith
  have hN2 : -D < N := by
    have : 0 ≤ (a : ℤ) * (Y + wi * X) + X := by positivity
    rw [hNBound2]; linarith
  have h1 := Int.ediv_mul_le N hD.ne'
  have h2 := Int.lt_ediv_add_one_mul_self N hD
  constructor
  · by_contra hc
    push_neg at hc
    have : N / D + 1 ≤ -1 := by omega
    nlinarith
  · by_contra hc
    push_neg at hc
    have : 2 ≤ N / D := by omega
    nlinarith

theorem expansion_carry_eq_decode {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.scaledModuli a q α)] (hOneLeA3 : 1 ≤ a)
    (hALeTwo2 : a ≤ 2) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi) (hwH : (wi : ℝ) ≤ Hn) (hOneLeHn3 : 1 ≤ Hn)
    (hGapBound4 : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (hIndexJ : 4 ≤ J) (c : Box (e.scaledModuli a q)) (π : Pl) :
    e.rescalingCarry a wi c π = decodeTernaryCarry (e.rescalingCarryClass a wi c π) := by
  obtain ⟨h1, h2⟩ := expansion_carry_bounds e hOneLeA3 hALeTwo2 hw hwH hOneLeHn3 hGapBound4 hIndexJ c π
  unfold PairDecomposition.rescalingCarryClass
  split_ifs with h0 hDistConeLe
  · simp [decodeTernaryCarry, h0]
  · simp [decodeTernaryCarry, hDistConeLe]
  · simp [decodeTernaryCarry]; omega

end PlaceEmbedding2

end ZetaTheory.WeightedStepFiberCompatibility.ScaledBoxTransfer.UpperTranslations
