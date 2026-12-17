/- Reading edition
Low extracts the residue modulo q0^m. Top keeps the high part of a residue
modulo q0^k and inserts a new low part, returning a full residue. The file
proves value, recombination and injectivity identities for this split. It then
bounds one Gram pairing for a low-digit shift, under a scale condition, a
uniformity hypothesis and an assumed bound for the high quotient.
Name warnings: top is not the top digit alone. qCondition is used as a
logarithm bound. threshold_le_half is used only as T at most G, with no half.
The SelectedCoordinatePairs namespace defines no selected coordinate pairs
here.
-/

module

public import P.ZeroEstimates.D.DyadicBandProfilesAndScaleParameters
import P.ZeroEstimates.V.VanishingWeightShiftStability
import P.Zeta.G.GramMonotonicityInProfiles
import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3
import P.PrimeCoordinates.R.RationalFiniteDegreeElements
import P.PrimeCoordinates.L.LocalEntropyAndDisagreementBounds
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
import P.PrimeCoordinates.I.IntegerLiftsAndBoxPairsOfDigits
import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
import P.Auxiliary.C.ConeMetricInnerProductLemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SelectedCoordinatePairs.DigitSplit

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone

theorem div_mod_of_lt {Q a b : ℕ} (hb : b < Q) : (a * Q + b) / Q = a ∧ (a * Q + b) % Q = b := by
  have hQ : 0 < Q := Nat.lt_of_le_of_lt (Nat.zero_le _) hb
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hQ, Nat.div_eq_of_lt hb, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

theorem top_digit_value_lt {q₀ m k : ℕ} [NeZero q₀] (hMKLe : m ≤ k) (c : ZMod (q₀ ^ k)) {x : ℕ} (hx : x < q₀ ^ m) :
    c.val / q₀ ^ m * q₀ ^ m + x < q₀ ^ k := by
  have hN : q₀ ^ k = q₀ ^ (k - m) * q₀ ^ m := by rw [← pow_add, Nat.sub_add_cancel hMKLe]
  have hV : c.val / q₀ ^ m < q₀ ^ (k - m) :=
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt c) (by rw [hN, mul_comm]))
  calc c.val / q₀ ^ m * q₀ ^ m + x < c.val / q₀ ^ m * q₀ ^ m + q₀ ^ m := Nat.add_lt_add_left hx _
    _ = (c.val / q₀ ^ m + 1) * q₀ ^ m := by ring
    _ ≤ q₀ ^ (k - m) * q₀ ^ m := Nat.mul_le_mul_right _ hV
    _ = q₀ ^ k := hN.symm

def low (q₀ m k : ℕ) (c : ZMod (q₀ ^ k)) : ZMod (q₀ ^ m) := (c.val : ZMod (q₀ ^ m))

def top (q₀ m k : ℕ) (c : ZMod (q₀ ^ k)) (x : ZMod (q₀ ^ m)) : ZMod (q₀ ^ k) :=
  ((c.val / q₀ ^ m * q₀ ^ m + x.val : ℕ) : ZMod (q₀ ^ k))

section Digits

variable {q₀ m k : ℕ} [NeZero q₀]

theorem low_val_eq_mod (c : ZMod (q₀ ^ k)) : (low q₀ m k c).val = c.val % q₀ ^ m := by
  unfold low; rw [ZMod.val_natCast]

theorem top_val_eq_div_mul_add (hMKLe : m ≤ k) (c : ZMod (q₀ ^ k)) (x : ZMod (q₀ ^ m)) :
    (top q₀ m k c x).val = c.val / q₀ ^ m * q₀ ^ m + x.val := by
  unfold top; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (top_digit_value_lt hMKLe c (ZMod.val_lt x))]

theorem top_val_div_pow (hMKLe : m ≤ k) (c : ZMod (q₀ ^ k)) (x : ZMod (q₀ ^ m)) :
    (top q₀ m k c x).val / q₀ ^ m = c.val / q₀ ^ m := by
  rw [top_val_eq_div_mul_add hMKLe]; exact (div_mod_of_lt (ZMod.val_lt x)).1

theorem top_val_mod_eq (hMKLe : m ≤ k) (c : ZMod (q₀ ^ k)) (x : ZMod (q₀ ^ m)) :
    (top q₀ m k c x).val % q₀ ^ m = x.val := by
  rw [top_val_eq_div_mul_add hMKLe]; exact (div_mod_of_lt (ZMod.val_lt x)).2

theorem top_add_low_eq (c : ZMod (q₀ ^ k)) (x : ZMod (q₀ ^ m)) :
    top q₀ m k c x + (((low q₀ m k c).val : ℤ) : ZMod (q₀ ^ k)) = c + (x.val : ZMod (q₀ ^ k)) := by
  rw [low_val_eq_mod, Int.cast_natCast]
  unfold top
  rw [← Nat.cast_add]
  conv_rhs => rw [← ZMod.natCast_zmod_val c]
  rw [← Nat.cast_add]
  congr 1
  rw [Nat.add_right_comm, Nat.div_add_mod']

theorem top_low_injective (hMKLe : m ≤ k) :
    Function.Injective fun p : ZMod (q₀ ^ k) × ZMod (q₀ ^ m) => (top q₀ m k p.1 p.2, low q₀ m k p.1) := by
  rintro ⟨c, x⟩ ⟨c', x'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have e1 := congrArg ZMod.val h1
  have e2 : c.val % q₀ ^ m = c'.val % q₀ ^ m := by
    rw [← low_val_eq_mod, ← low_val_eq_mod, h2]
  have hDivPowEq : c.val / q₀ ^ m = c'.val / q₀ ^ m := by
    rw [← top_val_div_pow hMKLe c x, ← top_val_div_pow hMKLe c' x', e1]
  have hc : c.val = c'.val :=
    calc c.val = c.val / q₀ ^ m * q₀ ^ m + c.val % q₀ ^ m := (Nat.div_add_mod' _ _).symm
      _ = c'.val / q₀ ^ m * q₀ ^ m + c'.val % q₀ ^ m := by rw [hDivPowEq, e2]
      _ = c'.val := Nat.div_add_mod' _ _
  have hx : x.val = x'.val := by
    rw [← top_val_mod_eq hMKLe c x, ← top_val_mod_eq hMKLe c' x', e1]
  exact Prod.ext (ZMod.val_injective _ hc) (ZMod.val_injective _ hx)

end Digits

theorem gram_low_digit_shift_le (w : ZeroEstimates.Setup2) {sc : InfiniteDepthScaling} {q₀ m k : ℕ} [NeZero q₀] (hMKLe : m ≤ k)
    {a η : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc (q₀ ^ k) a) (J' : w.VanishingWeights sc (q₀ ^ k) η)
    (hle : ∀ j μ, a j μ ≤ η j μ) (hLowDigitScaleBound : 4 * (q₀ : ℝ) ^ m ≤ sc.τ * (q₀ : ℝ) ^ k) {ε₀ : ℝ}
    (hQuotientPairingBound : ∀ X : SampleDomain → ZMod (q₀ ^ k), Uniform2 X →
      pairing2 (J'.Y X) (partitionValue w.A.toEquivariantModel fun o => (X o).val / q₀ ^ m) ≤ ε₀)
    {M : SampleDomain → ZMod (q₀ ^ k)} {X₀ : SampleDomain → ZMod (q₀ ^ m)} (hPairUniform : Uniform2 (pair2 M X₀)) :
    pairing2 (J.Y fun o => M o + ((X₀ o).val : ZMod (q₀ ^ k))) (partitionValue w.A.toEquivariantModel M) ≤
      ε₀ + 1000 * sc.e * sc.T + 50 * sc.e * Real.sqrt sc.T := by
  classical
  set L := fun o => M o + ((X₀ o).val : ZMod (q₀ ^ k))
  set r : SampleDomain → ZMod (q₀ ^ m) := fun o => low q₀ m k (M o)
  set L₀ : SampleDomain → ZMod (q₀ ^ k) := fun o => top q₀ m k (M o) (X₀ o)
  set V : SampleDomain → ℕ := fun o => (L₀ o).val / q₀ ^ m
  have hUniformM : Uniform2 M := nondegenerate_fst_of_pair hPairUniform
  have hML : Loc M := hUniformM.1
  have hUniformPair : Uniform2 (pair2 L₀ r) :=
    nondegenerate_comp_equiv hPairUniform (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (top_low_injective hMKLe)))
  obtain ⟨hUniformL0, hUniformR, hind⟩ := nondegenerate_pair_iff.mp hUniformPair
  have hLocR : Loc r := hUniformR.1
  have hrM : determinedBy r M := fun ω ω' h => by
    show low q₀ m k (M ω) = low q₀ m k (M ω'); rw [h]
  have hLZeroDetermined : determinedBy V L₀ := fun ω ω' h => by
    show (L₀ ω).val / q₀ ^ m = (L₀ ω').val / q₀ ^ m; rw [h]
  have hLocV : Loc V := Loc.of_determined hUniformL0.1 hLZeroDetermined
  have hVEqDivPow : ∀ o, V o = (M o).val / q₀ ^ m := fun o => top_val_div_pow hMKLe (M o) (X₀ o)
  have hN : Real.log ((q₀ ^ k : ℕ) : ℝ) ≤ sc.T := J.qCondition
  have hHMEq : H M = Real.log ((q₀ ^ k : ℕ) : ℝ) := by rw [hUniformM.H, ZMod.card]
  have hEntropyRLeG : H r ≤ sc.G := le_trans (entropy_le_of_measurable hML hrM) (by rw [hHMEq]; exact hN.trans sc.threshold_le_half)
  have hEntropyVLeT : H V ≤ sc.T := le_trans (entropy_le_of_measurable hUniformL0.1 hLZeroDetermined) (by rw [hUniformL0.H, ZMod.card]; exact hN)
  have hNormMLeSqrtT : norm2 (partitionValue w.A.toEquivariantModel M) ≤ √sc.T := by
    rw [← Real.sqrt_sq (normOf_nonneg _), normFromZero_partitionElement_sq hML, hHMEq]; exact Real.sqrt_le_sqrt hN
  have h1 := MetricCone.inner_box_left_of_compatible (partitionValue w.A.toEquivariantModel M) (partitionValue w.A.toEquivariantModel r) (J.Y L)
  have h2 : pairing2 (partitionValue w.A.toEquivariantModel M) (partitionValue w.A.toEquivariantModel r) = H r := gram_partitionElement_of_coarser hML hrM
  let liftToInt : ZMod (q₀ ^ m) → ℤ := fun c => (c.val : ℤ)
  have hκ : ∀ c, |((liftToInt c : ℤ) : ℝ)| ≤ sc.τ * ((q₀ ^ k : ℕ) : ℝ) / 4 := by
    intro c
    have hc : (c.val : ℝ) < (q₀ : ℝ) ^ m := by exact_mod_cast ZMod.val_lt c
    show |((c.val : ℤ) : ℝ)| ≤ _
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    push_cast
    linarith
  have hVanishingWeightsDistBound := Setup2.VanishingWeights.dist_shift_box_add_partition_le w J hUniformL0 hLocR hind hEntropyRLeG liftToInt hκ
  have hLEq : shift2 L₀ (liftToInt ∘ r) = L := by
    funext o; exact top_add_low_eq (M o) (X₀ o)
  rw [hLEq] at hVanishingWeightsDistBound
  have h3 := MetricCone.abs_inner_sub_le_norm_mul_dist (partitionValue w.A.toEquivariantModel M) (partitionValue w.A.toEquivariantModel r ⊞₂ J.Y L)
    (partitionValue w.A.toEquivariantModel r ⊞₂ J.Y L₀)
  have h4 : dist (partitionValue w.A.toEquivariantModel r ⊞₂ J.Y L) (partitionValue w.A.toEquivariantModel r ⊞₂ J.Y L₀) ≤ 50 * sc.e := by
    rw [box_comm (partitionValue w.A.toEquivariantModel r), box_comm (partitionValue w.A.toEquivariantModel r)]; exact hVanishingWeightsDistBound
  have hNormDistBound : norm2 (partitionValue w.A.toEquivariantModel M) *
      dist (partitionValue w.A.toEquivariantModel r ⊞₂ J.Y L) (partitionValue w.A.toEquivariantModel r ⊞₂ J.Y L₀) ≤ √sc.T * (50 * sc.e) :=
    mul_le_mul hNormMLeSqrtT h4 dist_nonneg (Real.sqrt_nonneg _)
  have hIndepRV : Indep r V := hind.symm.mono (factors_through_self r) hLZeroDetermined
  have hProjMEq : partitionValue w.A.toEquivariantModel M = partitionValue w.A.toEquivariantModel r ⊞₂ partitionValue w.A.toEquivariantModel V := by
    rw [← (partitionElement_pair_of_indep hIndepRV).1]
    refine partitionElement_eq_of_refines (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · have h' : r ω = r ω' ∧ V ω = V ω' := Prod.mk.inj h
      have e1 : (M ω).val % q₀ ^ m = (M ω').val % q₀ ^ m :=
        (low_val_eq_mod (M ω)).symm.trans ((congrArg ZMod.val h'.1).trans (low_val_eq_mod (M ω')))
      have e2 : (M ω).val / q₀ ^ m = (M ω').val / q₀ ^ m := (hVEqDivPow ω).symm.trans (h'.2.trans (hVEqDivPow ω'))
      refine ZMod.val_injective _ ?_
      calc (M ω).val = (M ω).val / q₀ ^ m * q₀ ^ m + (M ω).val % q₀ ^ m := (Nat.div_add_mod' _ _).symm
        _ = (M ω').val / q₀ ^ m * q₀ ^ m + (M ω').val % q₀ ^ m := by rw [e1, e2]
        _ = (M ω').val := Nat.div_add_mod' _ _
    · show (r ω, V ω) = (r ω', V ω')
      rw [Prod.mk.injEq]
      exact ⟨by show low q₀ m k (M ω) = low q₀ m k (M ω'); rw [h], by rw [hVEqDivPow, hVEqDivPow, h]⟩
  have hModelAux := (DigitPartitionGeometry.gram_and_box_add_smul_of_indep (W := w.A.toEquivariantModel) hind.symm (polar_partitionElement hLocR) (partitionElement_fixedByStabilizer hLocR)
    (Invariant2.mono (partitionElement_fixedByStabilizer hLocV) hLZeroDetermined) (J.fix L₀ hUniformL0) 1 1).1
  simp only [one_smul, NNReal.coe_one, one_mul] at hModelAux
  rw [normFromZero_partitionElement_sq hLocR] at hModelAux
  have h5 : pairing2 (partitionValue w.A.toEquivariantModel M) (partitionValue w.A.toEquivariantModel r ⊞₂ J.Y L₀) =
      H r + pairing2 (J.Y L₀) (partitionValue w.A.toEquivariantModel V) := by
    rw [hProjMEq, inner_comm (J.Y L₀)]
    linarith [hModelAux]
  have hmono := ZetaTheory.SelectedCoordinatePairs.gram_partition_mono_of_le w J J' hle hUniformL0 hLocV hEntropyVLeT
  have hf : pairing2 (J'.Y L₀) (partitionValue w.A.toEquivariantModel V) ≤ ε₀ := hQuotientPairingBound L₀ hUniformL0
  rw [inner_comm]
  linarith [(abs_sub_le_iff.mp h3).1]

end ZetaTheory.SelectedCoordinatePairs.DigitSplit
