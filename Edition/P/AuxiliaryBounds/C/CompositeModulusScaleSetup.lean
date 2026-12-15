/- Reading edition
Establishes nonvanishing of the composite moduli, reduces copied coordinates to smaller
moduli, and constructs a base scale with compatible one-step and upgraded scales under
explicit parameter inequalities.
-/

module
public import P.AuxiliaryBounds.P.PrimeComponentConstruction
public import P.AuxiliaryBounds.C.CombinedEstimateHypotheses
public import P.AuxiliaryBounds.I.InfiniteDepthScalingInequalities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : Setup2 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {targetModulus : κ → ℕ} [∀ α, NeZero (targetModulus α)] {commonModulus : ℕ} [NeZero commonModulus]

namespace CompositeModulusEstimates

variable (D : CompositeModulusData w c c₁ k κ targetModulus commonModulus)

theorem neZero_m0 (hParameters : CompositeModulusData w c c₁ k κ targetModulus commonModulus) : NeZero w.m0 := ⟨Nat.pos_iff_ne_zero.mp w.reduction8.hMZeroPos3⟩

instance instNeZeroBaseProduct : NeZero D.N₀ :=
  ⟨Finset.prod_ne_zero_iff.mpr fun Q _ => Q.2.ne_zero⟩

instance instNeZeroModulus2 (α : κ) : NeZero (D.M α) := by
  have h := NeZero.ne (targetModulus α)
  rw [D.hModulusProduct α] at h
  exact ⟨mul_ne_zero (NeZero.ne D.N₀) (right_ne_zero_of_mul (left_ne_zero_of_mul h))⟩

instance instNeZeroFirstModulus : NeZero D.v₁ := by
  refine ⟨fun h => ?_⟩
  have h1 := D.hTPowLeVOne
  rw [h, Nat.cast_zero] at h1
  have h2 : 0 < D.sc.T ^ c := pow_pos (by linarith [D.sc.hundred_le_T]) c
  linarith

instance instNeZeroPrimeModulus (α : κ) : NeZero (D.v' α) := by
  have h := NeZero.ne commonModulus
  rw [D.hQFactorization α] at h
  exact ⟨right_ne_zero_of_mul h⟩

def reduceToModulus (X : κ × Fin D.N → SampleDomain → ResidueVector w.D commonModulus) (i : κ × Fin D.N) : SampleDomain → ResidueVector w.D (D.M i.1) :=
  fun o => midResidues w.m0 (D.M i.1) (X i o)

def isBaseScaleAt (a : ℕ) (s : InfiniteDepthScaling) : Prop :=
  s.ω = D.innerScale.ω ∧ s.n = D.innerScale.n ∧ s.lo = D.innerScale.lo ∧ s.Y = D.innerScale.Y ∧ s.T = D.innerScale.T ∧ s.τ = D.innerScale.τ ∧
    s.G = D.innerScale.G ∧ s.e = (D.innerScale.T ^ a)⁻¹ ∧ w.HasBalancedWitness a s D.g

def IsDepthOneSpecialization (s s₁ : InfiniteDepthScaling) : Prop :=
  s₁.n = 1 ∧ s₁.ω = s.ω ∧ s₁.T = s.T ∧ s₁.e = s.e ∧ s₁.τ = s.τ ∧ s₁.G = s.G ∧ s₁.lo = s.lo ∧ s₁.Y = s.Y

def Auxiliary6 (w : Setup2 L) (s sU : InfiniteDepthScaling) : Prop :=
  sU.ω = s.ω ∧ sU.n = s.n ∧ sU.lo = s.lo ∧ sU.Y = s.Y ∧ sU.T = s.T ∧ sU.τ = s.τ ∧
    sU.e = s.T ^ 2 * s.e ∧ sU.G = 50 * w.supportedSet * ((Fintype.card w.D : ℝ) + 2) ^ 2 * s.T * s.G ∧
    60 * (Fintype.card w.D : ℝ) * s.e ≤ sU.e ∧ (Fintype.card w.D : ℝ) * s.e + sU.e / 2 ≤ 1 / 10 ∧
    Real.log (s.G / s.e) ≤ sU.T

theorem exists_scale_triple (a : ℕ) (ha : 20 ≤ a) (hc₁ : 4 * a + 4 ≤ c₁) (hk : 20 * c₁ + 2 ≤ k) :
    ∃ s s₁ sU : InfiniteDepthScaling, isBaseScaleAt D a s ∧ IsDepthOneSpecialization s s₁ ∧ Auxiliary6 w s sU := by
  obtain ⟨-, -, -, -, -, -, hInvBetaLeTau, hτ, he, -, -, -, hApply⟩ := D.hInnerScale
  set sc := D.innerScale with hScaled8
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : 0 < sc.T := by linarith
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hac : a ≤ c₁ := by omega
  have hTPowAPos : 0 < sc.T ^ a := pow_pos hTPos a
  have hG : sc.T ≤ sc.G := sc.threshold_le_half
  have hGNonneg : 0 ≤ sc.G := by linarith
  have hHundredLeBoxBound : (100 : ℝ) ≤ w.supportedSet := w.reduction8.hundred
  have hd : (Fintype.card w.D : ℝ) ≤ w.supportedSet := w.reduction8.filtrationScore_le_genericInner
  have hCardDNonneg : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hBoxBoundPowTenLeT : w.supportedSet ^ 10 ≤ sc.T := hApply.2.2.2
  have hScaleAtA : w.HasWitnessAtScale a sc D.g sc.T := Setup2.HasWitnessAtScale.mono_exponent w hApply.2 hOneLeT hac
  have hsplit : sc.T ^ a = sc.T ^ (a - 2) * sc.T ^ 2 := by rw [← pow_add]; congr 1; omega
  have hTSqMulInvPowEq : sc.T ^ 2 * (sc.T ^ a)⁻¹ = (sc.T ^ (a - 2))⁻¹ := by
    rw [hsplit]; field_simp
  have hUle : sc.T ^ 2 * (sc.T ^ a)⁻¹ ≤ 1 / sc.T := by
    rw [hTSqMulInvPowEq, one_div]
    exact inv_anti₀ hTPos (le_self_pow₀ hOneLeT (by omega))
  have hInvPowLeTSqMulInvPow : (sc.T ^ a)⁻¹ ≤ sc.T ^ 2 * (sc.T ^ a)⁻¹ :=
    le_mul_of_one_le_left (inv_nonneg.mpr hTPowAPos.le) (one_le_pow₀ hOneLeT)
  have hTauLeInvPowDivTPowFour : sc.τ ≤ ((sc.T ^ a)⁻¹ / sc.T) ^ 4 := by
    have h1 : ((sc.T ^ a)⁻¹ / sc.T) ^ 4 = (sc.T ^ (4 * a + 4))⁻¹ := by
      field_simp; ring
    rw [h1]
    exact hτ.trans (inv_anti₀ (pow_pos hTPos _) (pow_le_pow_right₀ hOneLeT hc₁))
  have hELeInvTPowA : sc.e ≤ (sc.T ^ a)⁻¹ := by
    rw [he]; exact inv_anti₀ hTPowAPos (pow_le_pow_right₀ hOneLeT hac)
  have hGDivInvPowTwentyLeLambda : (sc.G / (sc.T ^ a)⁻¹) ^ 20 ≤ sc.ω.Λ := by
    refine le_trans ?_ sc.card_le2
    have h2 : sc.G / (sc.T ^ a)⁻¹ ≤ sc.G / sc.e := div_le_div_of_nonneg_left hGNonneg sc.tPowInvPos hELeInvTPowA
    exact pow_le_pow_left₀ (div_nonneg hGNonneg (inv_nonneg.mpr hTPowAPos.le)) h2 20
  have hK1 : (1 : ℝ) ≤ 50 * w.supportedSet * ((Fintype.card w.D : ℝ) + 2) ^ 2 := by nlinarith
  have hBoxCardFactorLeT : 50 * w.supportedSet * ((Fintype.card w.D : ℝ) + 2) ^ 2 ≤ sc.T := by
    have h1 : ((Fintype.card w.D : ℝ) + 2) ^ 2 ≤ (2 * w.supportedSet) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 : 50 * w.supportedSet * ((Fintype.card w.D : ℝ) + 2) ^ 2 ≤ 200 * w.supportedSet ^ 3 := by nlinarith
    have h3 : 200 * w.supportedSet ^ 3 ≤ w.supportedSet ^ 5 := by
      have : (200 : ℝ) ≤ w.supportedSet ^ 2 := by nlinarith
      have h4 : 0 ≤ w.supportedSet ^ 3 := pow_nonneg (by linarith) 3
      nlinarith
    have h5 : w.supportedSet ^ 5 ≤ w.supportedSet ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  let s : InfiniteDepthScaling :=
    { ω := sc.ω, n := sc.n, T := sc.T, e := (sc.T ^ a)⁻¹, τ := sc.τ, G := sc.G, lo := sc.lo, Y := sc.Y
      bounded2 := sc.bounded2, one_le_n := sc.one_le_n, depthBound2 := sc.depthBound2, hundred_le_T := sc.hundred_le_T, threshold_le_half := sc.threshold_le_half
      tPowInvPos := inv_pos.mpr hTPowAPos, power_bound := hInvPowLeTSqMulInvPow.trans hUle, eps_pos := sc.eps_pos, tLe := hTauLeInvPowDivTPowFour, card_le2 := hGDivInvPowTwentyLeLambda }
  let s₁ : InfiniteDepthScaling :=
    { s with n := 1, one_le_n := le_rfl
             depthBound2 := by rw [Nat.cast_one, one_mul]; exact sc.log_Y_le_T }
  have hK0 : (0 : ℝ) ≤ 50 * w.supportedSet * ((Fintype.card w.D : ℝ) + 2) ^ 2 := by linarith
  have hTSqMulInvPowPos : 0 < sc.T ^ 2 * (sc.T ^ a)⁻¹ := mul_pos (pow_pos hTPos 2) (inv_pos.mpr hTPowAPos)
  have hTGMulInvPowNonneg : 0 ≤ sc.T * sc.G * (sc.T ^ a)⁻¹ := mul_nonneg (mul_nonneg hTPos.le hGNonneg) (inv_nonneg.mpr hTPowAPos.le)
  have hScaledRatioPowTwenty : (50 * w.supportedSet * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc.T * sc.G / (sc.T ^ 2 * (sc.T ^ a)⁻¹)) ^ 20
      ≤ sc.ω.Λ := by
    refine le_trans ?_ hGDivInvPowTwentyLeLambda
    refine pow_le_pow_left₀ (div_nonneg (mul_nonneg (mul_nonneg hK0 hTPos.le) hGNonneg) hTSqMulInvPowPos.le) ?_ 20
    rw [div_le_div_iff₀ hTSqMulInvPowPos (inv_pos.mpr hTPowAPos)]
    nlinarith [mul_le_mul_of_nonneg_left hBoxCardFactorLeT hTGMulInvPowNonneg]
  let sU : InfiniteDepthScaling :=
    { s with e := sc.T ^ 2 * (sc.T ^ a)⁻¹, G := 50 * w.supportedSet * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc.T * sc.G
             tPowInvPos := hTSqMulInvPowPos, power_bound := hUle
             threshold_le_half := by
               have : sc.T ≤ sc.T * sc.G := le_mul_of_one_le_right hTPos.le (by linarith)
               nlinarith
             tLe := by
               refine hTauLeInvPowDivTPowFour.trans (pow_le_pow_left₀ (div_nonneg (inv_nonneg.mpr hTPowAPos.le) hTPos.le) ?_ 4)
               exact div_le_div_of_nonneg_right hInvPowLeTSqMulInvPow hTPos.le
             card_le2 := hScaledRatioPowTwenty }
  have hCardDLeT : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have : w.supportedSet ≤ w.supportedSet ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have he0 : 0 ≤ (sc.T ^ a)⁻¹ := inv_nonneg.mpr hTPowAPos.le
  have hSixtyTLeTSq : 60 * sc.T ≤ sc.T ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) hTPos.le
  refine ⟨s, s₁, sU, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨⟨⟨le_rfl, hInvBetaLeTau⟩, hScaleAtA.1⟩, hScaleAtA⟩⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, s.log_ratio_le_T⟩⟩
  · show 60 * (Fintype.card w.D : ℝ) * (sc.T ^ a)⁻¹ ≤ sc.T ^ 2 * (sc.T ^ a)⁻¹
    have : 60 * (Fintype.card w.D : ℝ) ≤ sc.T ^ 2 := by linarith
    exact mul_le_mul_of_nonneg_right this he0
  · show (Fintype.card w.D : ℝ) * (sc.T ^ a)⁻¹ + sc.T ^ 2 * (sc.T ^ a)⁻¹ / 2 ≤ 1 / 10
    have h1 : (Fintype.card w.D : ℝ) * (sc.T ^ a)⁻¹ ≤ sc.T ^ 2 * (sc.T ^ a)⁻¹ := by
      have : (Fintype.card w.D : ℝ) ≤ sc.T ^ 2 := by linarith
      exact mul_le_mul_of_nonneg_right this he0
    have h2 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hT
    linarith

end CompositeModulusEstimates
end ZeroEstimates.Field.Quantitative2
