/- Reading edition
Collects an arithmetic inequality on powers and asserts the existence of a threshold
constant beyond which suitably structured carry-lift data satisfy the assembled
conclusion, cautiously stated via undefined predicates.
-/

module
public import P.AuxiliaryBounds.S.SphereCapTranslatedCopyData

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.ParameterAssembly
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem StepBounds2.add_mul_pow_le_of_exponent_bound {B Y G q : ℝ} {n j e c : ℕ} (hB : 2 ≤ B) (hY : 1 ≤ Y) (hOneLeG14 : 1 ≤ G)
    (hG : G ≤ B ^ 4) (hj : j ≤ 2 * n + 1) (hc : e + 12 * n + 17 ≤ c * (n + 1))
    (hq : Y * B ^ (c * (n + 1)) ≤ q) : (Y * B ^ e + G ^ (n + 3)) * G ^ j ≤ q := by
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hGNonneg : (0 : ℝ) ≤ G := by linarith
  have hYNonneg : (0 : ℝ) ≤ Y := by linarith
  have h1 : G ^ j ≤ B ^ (8 * n + 4) := by
    calc G ^ j ≤ (B ^ 4) ^ j := pow_le_pow_left₀ hGNonneg hG j
      _ = B ^ (4 * j) := by rw [← pow_mul]
      _ ≤ B ^ (8 * n + 4) := pow_le_pow_right₀ hB1 (by omega)
  have h2 : G ^ (n + 3) ≤ B ^ (4 * n + 12) := by
    calc G ^ (n + 3) ≤ (B ^ 4) ^ (n + 3) := pow_le_pow_left₀ hGNonneg hG _
      _ = B ^ (4 * n + 12) := by rw [← pow_mul]; ring_nf
  have hA : Y * B ^ e * G ^ j ≤ Y * B ^ (e + 12 * n + 16) := by
    calc Y * B ^ e * G ^ j ≤ Y * B ^ e * B ^ (8 * n + 4) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hYNonneg (by positivity))
      _ = Y * B ^ (e + (8 * n + 4)) := by rw [pow_add]; ring
      _ ≤ Y * B ^ (e + 12 * n + 16) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (by omega)) hYNonneg
  have hC : G ^ (n + 3) * G ^ j ≤ Y * B ^ (e + 12 * n + 16) := by
    calc G ^ (n + 3) * G ^ j ≤ B ^ (4 * n + 12) * B ^ (8 * n + 4) :=
          mul_le_mul h2 h1 (pow_nonneg hGNonneg j) (by positivity)
      _ = B ^ (12 * n + 16) := by rw [← pow_add]; ring_nf
      _ ≤ B ^ (e + 12 * n + 16) := pow_le_pow_right₀ hB1 (by omega)
      _ ≤ Y * B ^ (e + 12 * n + 16) := le_mul_of_one_le_left (by positivity) hY
  have hE : Y * B ^ (e + 12 * n + 16) * B ≤ q := by
    calc Y * B ^ (e + 12 * n + 16) * B = Y * B ^ (e + 12 * n + 17) := by rw [pow_succ]; ring
      _ ≤ Y * B ^ (c * (n + 1)) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 hc) hYNonneg
      _ ≤ q := hq
  have hYMulNonneg : 0 ≤ Y * B ^ (e + 12 * n + 16) := mul_nonneg hYNonneg (by positivity)
  calc (Y * B ^ e + G ^ (n + 3)) * G ^ j = Y * B ^ e * G ^ j + G ^ (n + 3) * G ^ j := by ring
    _ ≤ Y * B ^ (e + 12 * n + 16) + Y * B ^ (e + 12 * n + 16) := add_le_add hA hC
    _ = Y * B ^ (e + 12 * n + 16) * 2 := by ring
    _ ≤ Y * B ^ (e + 12 * n + 16) * B := mul_le_mul_of_nonneg_left hB hYMulNonneg
    _ ≤ q := hE

theorem exists_assembly_constant (cF : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → RectangleRepresentation g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)]
      (X : ∀ α, SampleDomain → ResidueVector w.D (q α)) (V : ∀ α, SampleDomain → Θ α) (Ps : Finset (Place2 L)) (s : κ → Place2 L → ℝ),
      SphereCapInput w c sc g σ iA tA S q X V Ps s →
      (∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T) →
      ∀ γ : CopyIndex2 κ Ps sc.n, copyModulus (Ps := Ps) g sc.T sc.n q γ ≠ 0 ∧
        sc.Y ^ sc.n * (g.β * sc.T ^ 30) ^ (cF : ℝ) ≤ copyModulus (Ps := Ps) g sc.T sc.n q γ ∧
        (Fintype.card w.D : ℝ) * Real.log (copyModulus (Ps := Ps) g sc.T sc.n q γ) ≤ sc.T := by
  refine ⟨30 * cF + 100, ?_⟩
  intro c hc w sc g σ κ _ _ iA tA S q _ Θ _ _ X V Ps s hH hTDef
  obtain ⟨⟨-, ⟨-, -, hTLowerTen, -⟩⟩, -⟩ := hH.hGood14
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hOneLeBeta : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ hOneLeT) hTLowerTen
  have hBetaPos : (0 : ℝ) < g.β := g.beta_pos
  have hTLeBetaT : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left hTPos.le hOneLeBeta
  have hTwoLeBetaT : (2 : ℝ) ≤ g.β * sc.T := by linarith [sc.hundred_le_T]
  have hB1 : (1 : ℝ) ≤ g.β * sc.T := by linarith
  have hY : (1 : ℝ) ≤ sc.Y := by
    obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w)
      (by rw [sc.ω.weightSum3]; norm_num)
    have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.primeGe P hP
    have hPLeY : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
    linarith
  have hOneLeYPow : (1 : ℝ) ≤ sc.Y ^ sc.n := one_le_pow₀ hY
  have hPowCompare : (g.β * sc.T ^ 30) ^ (cF : ℝ) ≤ (g.β * sc.T) ^ (30 * cF) := by
    rw [Real.rpow_natCast, pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hOneLeBeta (by norm_num)) (by positivity)
  have key : ∀ γ : CopyIndex2 κ Ps sc.n,
      sc.Y ^ sc.n * (g.β * sc.T) ^ (30 * cF) ≤ (copyModulus (Ps := Ps) g sc.T sc.n q γ : ℝ) ∧
        ∃ a, copyModulus (Ps := Ps) g sc.T sc.n q γ ≤ q a := by
    rintro (a | ⟨p, a, j⟩)
    · refine ⟨?_, a, le_rfl⟩
      show _ ≤ ((q a : ℕ) : ℝ)
      calc sc.Y ^ sc.n * (g.β * sc.T) ^ (30 * cF) ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1
              (le_trans (by omega : 30 * cF ≤ c) (Nat.le_mul_of_pos_right c (Nat.succ_pos _))))
              (by linarith)
        _ ≤ q a := hH.side a
    · show _ ≤ ((stageModulus (underlyingPrime p.1) (copyScale g sc.T) sc.n (q a) (j.1 + 1) : ℕ) : ℝ) ∧
        ∃ a', stageModulus (underlyingPrime p.1) (copyScale g sc.T) sc.n (q a) (j.1 + 1) ≤ q a'
      have hP2 : 2 ≤ underlyingPrime p.1 := p.1.1.P.2.two_le
      obtain ⟨-, -, hPBound, -⟩ := hH.primeDivisors p.1 p.2
      have hd : 1 ≤ Fintype.card w.D := by haveI := w.ω.index_nonempty; exact Fintype.card_pos
      have hP1 : (1 : ℝ) ≤ (underlyingPrime p.1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ underlyingPrime p.1)
      have hPLeT : (underlyingPrime p.1 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ hP1 (by omega)) hPBound
      have hX : copyScale g sc.T = (g.β * sc.T) ^ 3 := rfl
      have hX1 : 1 < copyScale g sc.T := by rw [hX]; exact one_lt_pow₀ (by linarith) (by norm_num)
      obtain ⟨hXLower, hXUpper, -⟩ := power_ceiling_bounds_and_dvd hP2 hX1
      have hOneLeG14 : (1 : ℝ) ≤ (powerCeiling (underlyingPrime p.1) (copyScale g sc.T) : ℝ) := by linarith
      have hLeBetaTFour : (powerCeiling (underlyingPrime p.1) (copyScale g sc.T) : ℝ) ≤ (g.β * sc.T) ^ 4 := by
        calc (powerCeiling (underlyingPrime p.1) (copyScale g sc.T) : ℝ) ≤ (underlyingPrime p.1 : ℝ) * copyScale g sc.T := hXUpper.le
          _ ≤ (g.β * sc.T) * (g.β * sc.T) ^ 3 := by
            rw [hX]; exact mul_le_mul_of_nonneg_right (hPLeT.trans hTLeBetaT) (by positivity)
          _ = (g.β * sc.T) ^ 4 := by ring
      obtain ⟨hb1, hb2⟩ := scaled_stage_modulus_bounds (underlyingPrime p.1) (copyScale g sc.T) sc.n (q a) (j.1 + 1)
      have hs : (stageDivisor (underlyingPrime p.1) (copyScale g sc.T) sc.n : ℝ) =
          (powerCeiling (underlyingPrime p.1) (copyScale g sc.T) : ℝ) ^ (sc.n + 3) := by
        rw [stageDivisor, Nat.cast_pow]
      rw [hs] at hb2
      have hk := StepBounds2.add_mul_pow_le_of_exponent_bound (e := 30 * cF) (c := c) hTwoLeBetaT hOneLeYPow hOneLeG14 hLeBetaTFour (j := j.1 + 1)
        (by have := j.2; omega)
        (by have h1 := Nat.mul_le_mul_right sc.n (show 100 ≤ c by omega); nlinarith) (hH.side a)
      have hPowPos : (0 : ℝ) < (powerCeiling (underlyingPrime p.1) (copyScale g sc.T) : ℝ) ^ (j.1 + 1) := pow_pos (by linarith) _
      refine ⟨le_of_mul_le_mul_right (by nlinarith [hk, hb2]) hPowPos, a, ?_⟩
      have hValPos : 0 < powerCeiling (underlyingPrime p.1) (copyScale g sc.T) := by
        have h0 : (0 : ℝ) < (powerCeiling (underlyingPrime p.1) (copyScale g sc.T) : ℝ) := by linarith
        exact_mod_cast h0
      exact le_trans (Nat.le_mul_of_pos_right _ (pow_pos hValPos _)) hb1
  intro γ
  obtain ⟨hM, a, hle⟩ := key γ
  have hM1 : (1 : ℝ) ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (30 * cF) :=
    one_le_mul_of_one_le_of_one_le hOneLeYPow (one_le_pow₀ hB1)
  have hpos : (0 : ℝ) < copyModulus (Ps := Ps) g sc.T sc.n q γ := by linarith
  refine ⟨by exact_mod_cast hpos.ne', ?_, ?_⟩
  · calc sc.Y ^ sc.n * (g.β * sc.T ^ 30) ^ (cF : ℝ) ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (30 * cF) :=
          mul_le_mul_of_nonneg_left hPowCompare (by linarith)
      _ ≤ _ := hM
  · calc (Fintype.card w.D : ℝ) * Real.log (copyModulus (Ps := Ps) g sc.T sc.n q γ)
        ≤ (Fintype.card w.D : ℝ) * Real.log (q a) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hpos (by exact_mod_cast hle)) (by positivity)
      _ ≤ sc.T := hTDef a

end ZeroEstimates.Field.Quantitative2.LowerBound.ParameterAssembly
