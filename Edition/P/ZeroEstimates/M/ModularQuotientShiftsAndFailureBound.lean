/- Reading edition
Defines inverse modular translations using a remainder quotient and bounds the probability
that a nondegenerate residue pair fails the specified arithmetic condition.
-/

module

public import P.ZeroEstimates.D.DigitShiftBijectionAndProbabilities

@[expose] public section

noncomputable section
namespace ZeroEstimates
namespace PairConstruction
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MeasureTheory

variable (P Ω : ℕ) {q D : ℕ}

def shiftEquiv2 : ZMod q × ZMod D ≃ ZMod q × ZMod D where
  toFun c := (shiftDown P c.1 c.2, c.2)
  invFun c := (c.1 + ((P * c.2.val : ℕ) : ZMod q), c.2)
  left_inv c := by simp [shiftDown]
  right_inv c := by simp [shiftDown]

def subRemainderQuotientEquiv : ZMod q × ZMod D ≃ ZMod q × ZMod D where
  toFun c := (c.1, digitGap P Ω c.1 c.2)
  invFun c := (c.1, c.2 + ((innerDigit P Ω c.1 : ℕ) : ZMod D))
  left_inv c := by simp [digitGap]
  right_inv c := by simp [digitGap]

def addRemainderQuotientEquiv : ZMod q × ZMod D ≃ ZMod q × ZMod D where
  toFun c := (c.1, c.2 + ((innerDigit P Ω c.1 : ℕ) : ZMod D))
  invFun c := (c.1, c.2 - ((innerDigit P Ω c.1 : ℕ) : ZMod D))
  left_inv c := by simp
  right_inv c := by simp

theorem remainder_quotient_lt_omega (hPos22 : 0 < Ω) (a : ZMod q) : innerDigit P Ω a < Ω :=
  lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ hPos22)

theorem prob_arithmetic_condition_failure_le [NeZero q] [NeZero D] (hP : 1 ≤ P) (hPos22 : 1 ≤ Ω) {X'' : SampleDomain → ZMod q} {Y₀ : SampleDomain → ZMod D}
    (hU : Uniform2 (pair2 X'' Y₀)) :
    prob (fun ω => ¬ Good P Ω (X'' ω) (Y₀ ω)) ≤ 10 * ((P : ℝ) * D / q + (Ω : ℝ) / D + (P : ℝ) / Ω) := by
  have hPp : 0 < P := hP
  have hOmegaPos2 : 0 < Ω := hPos22
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hD : (D : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
  have hqp : (0 : ℝ) < q := lt_of_le_of_ne (Nat.cast_nonneg _) hq.symm
  have hDPos : (0 : ℝ) < D := lt_of_le_of_ne (Nat.cast_nonneg _) hD.symm
  have hOmegaPosReal : (0 : ℝ) < Ω := by exact_mod_cast hOmegaPos2
  have hOneLeOmega : (1 : ℝ) ≤ Ω := by exact_mod_cast hPos22
  have hCardProdEq : ((Fintype.card (ZMod q × ZMod D) : ℕ) : ℝ) = (q : ℝ) * D := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]; push_cast; ring
  have hX : Uniform2 (pair2 (fun ω => shiftDown P (X'' ω) (Y₀ ω)) Y₀) := hU.comp (uniform_fibers_equiv (shiftEquiv2 P))
  have hNondeg : Uniform2 (fun ω => digitGap P Ω (X'' ω) (Y₀ ω)) :=
    Locality.nondegenerate_snd_of_pair (E := X'') (E' := fun ω => digitGap P Ω (X'' ω) (Y₀ ω))
      (hU.comp (uniform_fibers_equiv (subRemainderQuotientEquiv P Ω)))
  have hA : prob (fun ω => (X'' ω).val < P * (Y₀ ω).val) ≤ (P : ℝ) * D / q := by
    refine le_trans (prob_le_card_div_of_uniform hU (fun c : ZMod q × ZMod D => c.1.val < P * c.2.val) (P * D * D) ?_) ?_
    · intro inst
      calc (Finset.univ.filter fun c : ZMod q × ZMod D => c.1.val < P * c.2.val).card
          ≤ (Finset.range (P * D) ×ˢ (Finset.univ : Finset (ZMod D))).card := by
            apply Finset.card_le_card_of_injOn (fun c => (c.1.val, c.2))
            · intro c hc
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Finset.mem_coe,
                Finset.mem_filter] at hc
              simp only [Finset.coe_product, Finset.coe_range, Finset.coe_univ, Set.mem_prod, Set.mem_Iio,
                Set.mem_univ, and_true, Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_univ]
              exact lt_of_lt_of_le hc (Nat.mul_le_mul_left P (ZMod.val_lt _).le)
            · intro c _ c' _ h
              obtain ⟨h1, h2⟩ := Prod.mk.inj h
              exact Prod.ext (ZMod.val_injective _ h1) h2
        _ = P * D * D := by simp [Finset.card_product, ZMod.card]
    · rw [hCardProdEq, div_le_div_iff₀ (mul_pos hqp hDPos) hqp]; push_cast; nlinarith [hqp, hDPos]
  have hB : prob (fun ω => (Y₀ ω).val < innerDigit P Ω (X'' ω)) ≤ (Ω : ℝ) / D := by
    refine le_trans (prob_le_card_div_of_uniform hU (fun c : ZMod q × ZMod D => c.2.val < innerDigit P Ω c.1) (q * Ω) ?_) ?_
    · intro inst
      calc (Finset.univ.filter fun c : ZMod q × ZMod D => c.2.val < innerDigit P Ω c.1).card
          ≤ ((Finset.univ : Finset (ZMod q)) ×ˢ Finset.range Ω).card := by
            apply Finset.card_le_card_of_injOn (fun c => (c.1, c.2.val))
            · intro c hc
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Finset.mem_coe,
                Finset.mem_filter] at hc
              simp only [Finset.coe_product, Finset.coe_range, Finset.coe_univ, Set.mem_prod, Set.mem_Iio,
                Set.mem_univ, true_and, Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_univ]
              exact lt_trans hc (remainder_quotient_lt_omega P Ω hOmegaPos2 c.1)
            · intro c _ c' _ h
              obtain ⟨h1, h2⟩ := Prod.mk.inj h
              exact Prod.ext h1 (ZMod.val_injective _ h2)
        _ = q * Ω := by simp [Finset.card_product, ZMod.card]
    · rw [hCardProdEq, div_le_div_iff₀ (mul_pos hqp hDPos) hDPos]; push_cast; nlinarith [hqp, hDPos]
  have hC : prob (fun ω => P * (digitGap P Ω (X'' ω) (Y₀ ω)).val % Ω < P) ≤ (P : ℝ) / Ω + (Ω : ℝ) / D := by
    refine le_trans (prob_le_card_div_of_uniform hNondeg (fun c : ZMod D => P * c.val % Ω < P) (P * D / Ω + 1) ?_) ?_
    · intro inst
      calc (Finset.univ.filter fun c : ZMod D => P * c.val % Ω < P).card
          ≤ (Finset.range (P * D / Ω + 1)).card := by
            apply Finset.card_le_card_of_injOn (fun c => P * c.val / Ω)
            · intro c _
              simp only [Finset.coe_range, Set.mem_Iio, Finset.mem_coe, Finset.mem_range]
              exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.mul_le_mul_left P (ZMod.val_lt c).le))
            · intro c hc c' hc' h
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Finset.mem_coe,
                Finset.mem_filter] at hc hc'
              have h' : P * c.val / Ω = P * c'.val / Ω := h
              have K := Nat.div_add_mod (P * c.val) Ω
              have K' := Nat.div_add_mod (P * c'.val) Ω
              rw [h'] at K
              apply ZMod.val_injective
              rcases lt_trichotomy c.val c'.val with hl | he | hg
              · have := Nat.mul_le_mul_left P (Nat.succ_le_of_lt hl)
                rw [Nat.mul_succ] at this
                omega
              · exact he
              · have := Nat.mul_le_mul_left P (Nat.succ_le_of_lt hg)
                rw [Nat.mul_succ] at this
                omega
        _ = P * D / Ω + 1 := Finset.card_range _
    · rw [ZMod.card, div_le_iff₀ hDPos]
      have h1 : ((P * D / Ω : ℕ) : ℝ) ≤ (P : ℝ) * D / Ω := by
        have := Nat.cast_div_le (α := ℝ) (m := P * D) (n := Ω)
        push_cast at this
        exact this
      have h2 : ((P : ℝ) / Ω + Ω / D) * D = P * D / Ω + Ω := by
        rw [add_mul, div_mul_cancel₀ (Ω : ℝ) hD, div_mul_eq_mul_div]
      push_cast
      rw [h2]
      linarith
  have hE : prob (fun ω => D ≤ (Y₀ ω).val + innerDigit P Ω (shiftDown P (X'' ω) (Y₀ ω))) ≤ (Ω : ℝ) / D := by
    refine le_trans (prob_le_card_div_of_uniform hX (fun c : ZMod q × ZMod D => D ≤ c.2.val + innerDigit P Ω c.1) (q * Ω) ?_) ?_
    · intro inst
      calc (Finset.univ.filter fun c : ZMod q × ZMod D => D ≤ c.2.val + innerDigit P Ω c.1).card
          ≤ ((Finset.univ : Finset (ZMod q)) ×ˢ Finset.range Ω).card := by
            apply Finset.card_le_card_of_injOn (fun c => (c.1, D - 1 - c.2.val))
            · intro c hc
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Finset.mem_coe,
                Finset.mem_filter] at hc
              simp only [Finset.coe_product, Finset.coe_range, Finset.coe_univ, Set.mem_prod, Set.mem_Iio,
                Set.mem_univ, true_and, Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_univ]
              have := remainder_quotient_lt_omega P Ω hOmegaPos2 c.1
              omega
            · intro c _ c' _ h
              obtain ⟨h1, h2⟩ := Prod.mk.inj h
              have hb := ZMod.val_lt c.2
              have hb' := ZMod.val_lt c'.2
              exact Prod.ext h1 (ZMod.val_injective _ (by omega))
        _ = q * Ω := by simp [Finset.card_product, ZMod.card]
    · rw [hCardProdEq, div_le_div_iff₀ (mul_pos hqp hDPos) hDPos]; push_cast; nlinarith [hqp, hDPos]
  have hsub : ∀ ω, ¬ Good P Ω (X'' ω) (Y₀ ω) →
      ((((X'' ω).val < P * (Y₀ ω).val ∨ (Y₀ ω).val < innerDigit P Ω (X'' ω)) ∨
        P * (digitGap P Ω (X'' ω) (Y₀ ω)).val % Ω < P) ∨
        D ≤ (Y₀ ω).val + innerDigit P Ω (shiftDown P (X'' ω) (Y₀ ω))) := by
    intro ω h
    simp only [Good, not_and_or, not_le, not_lt] at h
    tauto
  have hProbLeAdd := le_trans (measure_mono5 hsub) (prob_or_le_add _ _)
  have hProbOrLeAdd := prob_or_le_add (fun ω => (X'' ω).val < P * (Y₀ ω).val ∨ (Y₀ ω).val < innerDigit P Ω (X'' ω))
    (fun ω => P * (digitGap P Ω (X'' ω) (Y₀ ω)).val % Ω < P)
  have hProbPairLeAdd := prob_or_le_add (fun ω => (X'' ω).val < P * (Y₀ ω).val) (fun ω => (Y₀ ω).val < innerDigit P Ω (X'' ω))
  have h0 : (0 : ℝ) ≤ (P : ℝ) * D / q := by positivity
  have hOmegaDivDNonneg : (0 : ℝ) ≤ (Ω : ℝ) / D := by positivity
  have hPDivOmegaNonneg : (0 : ℝ) ≤ (P : ℝ) / Ω := by positivity
  linarith

end PairConstruction
end ZeroEstimates
