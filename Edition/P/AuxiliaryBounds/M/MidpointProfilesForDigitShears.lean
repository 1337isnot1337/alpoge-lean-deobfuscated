/- Reading edition
Defines lower and upper midpoint profiles and a gap energy, proves they stay decreasing,
computes distances to the midpoint of a digit sum and its shear, and lifts digit
coordinates by appending a top digit.
-/

module
public import P.AuxiliaryBounds.P.ProjectiveFramesAndLayeredDigitSums
public import P.AuxiliaryBounds.C.ConeMomentBounds
public import P.AuxiliaryBounds.D.DigitSumMidpointDistances
public import P.AuxiliaryBounds.D.DigitSumSeparationBound

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : SampleDomain → ZMod (p ^ n)}

def lowerMidProfile (a c : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0
  | 0 => a 0
  | m + 1 => fun μ => min (a (m + 1) μ) ((a (m + 1) μ + c m μ) / 2)

def upperMidProfile (a c : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun m μ => max (c m μ) ((a (m + 1) μ + c m μ) / 2)

def gapEnergy (p n : ℕ) [Fact p.Prime] (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (a (m + 1) - c m)) (ZeroEstimates.cut2 p (a (m + 1) - c m))

private theorem isDecreasingProfile_lowerMid_succ (ha : IsDecreasingProfile (n + 1) a) (hc : IsDecreasingProfile n c) : IsDecreasingProfile (n + 1) (lowerMidProfile a c) := by
  obtain ⟨seqA, ⟨A, hA⟩, hMonoA, hZeroA⟩ := ha
  obtain ⟨seqC, -, ac, zc⟩ := hc
  refine ⟨fun m => ?_, ⟨A, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · cases m with
    | zero => exact seqA 0
    | succ m => exact (seqA (m + 1)).min (((seqA (m + 1)).add (seqC m)).div_const 2)
  · cases m with
    | zero => exact hA 0 μ
    | succ m => exact (min_le_left _ _).trans (hA (m + 1) μ)
  · cases m with
    | zero => exact (min_le_left _ _).trans (hMonoA 0 μ)
    | succ m =>
      exact min_le_min (hMonoA (m + 1) μ) (by gcongr; exacts [hMonoA (m + 1) μ, ac m μ])
  · cases m with
    | zero => omega
    | succ m =>
      funext μ
      simp [lowerMidProfile, hZeroA (m + 1) hm]

private theorem isDecreasingProfile_upperMid_succ (ha : IsDecreasingProfile (n + 1) a) (hc : IsDecreasingProfile n c) : IsDecreasingProfile (n + 1) (upperMidProfile a c) := by
  obtain ⟨seqA, ⟨A, hA⟩, hMonoA, hZeroA⟩ := ha
  obtain ⟨seqC, ⟨C, hC⟩, ac, zc⟩ := hc
  refine ⟨fun m => (seqC m).max (((seqA (m + 1)).add (seqC m)).div_const 2), ⟨A + C, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · refine max_le ((hC m μ).trans le_add_self) ?_
    calc (a (m + 1) μ + c m μ) / 2 ≤ a (m + 1) μ + c m μ := half_le_self (by positivity)
      _ ≤ A + C := add_le_add (hA _ μ) (hC m μ)
  · exact max_le_max (ac m μ) (by gcongr; exacts [hMonoA (m + 1) μ, ac m μ])
  · funext μ
    simp [upperMidProfile, zc m (by omega), hZeroA (m + 1) (by omega)]

private theorem lowerMid_succ_le_upperMid (a c : ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) : lowerMidProfile a c (m + 1) μ ≤ upperMidProfile a c m μ :=
  (min_le_right _ _).trans (le_max_right _ _)

variable {E₁ E₂ : SampleDomain → ZMod (p ^ (n + 1))}

private theorem midDist_sum_eq_half_gap (ha : IsDecreasingProfile (n + 1) a) (hc : IsDecreasingProfile n c) :
    logDistanceSq2 p (n + 1) a (lowerMidProfile a c) + logDistanceSq2 p (n + 1) c (upperMidProfile a c) = gapEnergy p n a c / 2 := by
  have key : ∀ m, weightDistSq p (ZeroEstimates.cut2 p (a (m + 1))) (ZeroEstimates.cut2 p (lowerMidProfile a c (m + 1))) =
      weightInner p (ZeroEstimates.cut2 p (a (m + 1) - c m)) (ZeroEstimates.cut2 p (a (m + 1) - c m)) / 4 ∧
      weightDistSq p (ZeroEstimates.cut2 p (c m)) (ZeroEstimates.cut2 p (upperMidProfile a c m)) =
      weightInner p (ZeroEstimates.cut2 p (a (m + 1) - c m)) (ZeroEstimates.cut2 p (a (m + 1) - c m)) / 4 := by
    intro m
    constructor
    · simp only [weightDistSq, weightInner]
      rw [← integral_div]
      congr 1
      funext μ
      by_cases h : μ ∈ admissibleInterval p
      · simp only [ZeroEstimates.cut2, Set.indicator_of_mem h, Pi.sub_apply, lowerMidProfile]
        rw [MidpointGeometry.sq_sub_min_midpoint]
        ring
      · simp [ZeroEstimates.cut2, h]
    · simp only [weightDistSq, weightInner]
      rw [← integral_div]
      congr 1
      funext μ
      by_cases h : μ ∈ admissibleInterval p
      · simp only [ZeroEstimates.cut2, Set.indicator_of_mem h, Pi.sub_apply, upperMidProfile]
        rw [MidpointGeometry.sq_sub_max_midpoint]
        ring
      · simp [ZeroEstimates.cut2, h]
  have h0 : weightDistSq p (ZeroEstimates.cut2 p (a 0)) (ZeroEstimates.cut2 p (lowerMidProfile a c 0)) = 0 := by
    simp [lowerMidProfile, weightDistSq]
  have hn : weightDistSq p (ZeroEstimates.cut2 p (c n)) (ZeroEstimates.cut2 p (upperMidProfile a c n)) = 0 := by
    have h1 : c n = 0 := hc.2.2.2 n le_rfl
    have h2 : a (n + 1) = 0 := ha.2.2.2 (n + 1) le_rfl
    have h3 : upperMidProfile a c n = 0 := by
      funext μ
      simp [upperMidProfile, h1, h2]
    simp [weightDistSq, h1, h3, ZeroEstimates.cut2]
  unfold logDistanceSq2 gapEnergy
  rw [Finset.sum_range_succ', Finset.sum_range_succ, h0, hn, add_zero, add_zero, ← Finset.sum_add_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [(key m).1, (key m).2]
  ring

private theorem digitSum_shear_mid_eq (ha : IsDecreasingProfile (n + 1) a) (hc : IsDecreasingProfile n c) (hE : Uniform2 (pair2 E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    layeredDigitSum S (n + 1) (lowerMidProfile a c) (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂
        layeredDigitSum S (n + 1) (upperMidProfile a c) E₂ =
      layeredDigitSum S (n + 1) (lowerMidProfile a c) E₁ ⊞₂ layeredDigitSum S (n + 1) (upperMidProfile a c) E₂ := by
  have h := layeredDigitSum_shear_invariant S (isDecreasingProfile_lowerMid_succ ha hc) (isDecreasingProfile_upperMid_succ ha hc) 1
    (fun m μ _ => by simpa using lowerMid_succ_le_upperMid a c m μ) β (κ : ZMod (p ^ (n + 1))) hE
  simpa using h

private theorem dist_sq_to_mid_eq (ha : IsDecreasingProfile (n + 1) a) (hc : IsDecreasingProfile n c) (hE : Uniform2 (pair2 E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    dist (layeredDigitSum S (n + 1) a E₁ ⊞₂ layeredDigitSum S (n + 1) c E₂)
        (layeredDigitSum S (n + 1) (lowerMidProfile a c) E₁ ⊞₂ layeredDigitSum S (n + 1) (upperMidProfile a c) E₂) ^ 2 = gapEnergy p n a c / 2 ∧
      dist (layeredDigitSum S (n + 1) a (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂ layeredDigitSum S (n + 1) c E₂)
        (layeredDigitSum S (n + 1) (lowerMidProfile a c) E₁ ⊞₂ layeredDigitSum S (n + 1) (upperMidProfile a c) E₂) ^ 2 = gapEnergy p n a c / 2 := by
  have hc1 := MidpointGeometry.isDecreasingProfile_mono2 hc (Nat.le_succ n)
  have hA := isDecreasingProfile_lowerMid_succ ha hc
  have hC := isDecreasingProfile_upperMid_succ ha hc
  constructor
  · rw [MidpointGeometry.dist_sq_digitSum_pair S ha hA hc1 hC hE, midDist_sum_eq_half_gap ha hc]
  · rw [← digitSum_shear_mid_eq S ha hc hE β κ,
      MidpointGeometry.dist_sq_digitSum_pair S ha hA hc1 hC (ExpansionData2.nondegenerate_update_unimodular hE β _), midDist_sum_eq_half_gap ha hc]

private theorem gap_le_dist_sq (ha : IsDecreasingProfile (n + 1) a) (hc : IsDecreasingProfile n c) (hE : Uniform2 (pair2 E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    2 * gapEnergy p n a c ≤
      dist (layeredDigitSum S (n + 1) a E₁ ⊞₂ layeredDigitSum S (n + 1) c E₂)
        (layeredDigitSum S (n + 1) a (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂ layeredDigitSum S (n + 1) c E₂) ^ 2 := by
  unfold gapEnergy
  exact ZeroEstimates.DigitSeparation.digitSum_dist_sq_lower S ha hc hE β κ

theorem mid_eq_mid_profiles_succ (ha : IsDecreasingProfile (n + 1) a) (hc : IsDecreasingProfile n c) (hE : Uniform2 (pair2 E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    mid (layeredDigitSum S (n + 1) a E₁ ⊞₂ layeredDigitSum S (n + 1) c E₂)
        (layeredDigitSum S (n + 1) a (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂ layeredDigitSum S (n + 1) c E₂) =
      layeredDigitSum S (n + 1) (lowerMidProfile a c) E₁ ⊞₂ layeredDigitSum S (n + 1) (upperMidProfile a c) E₂ := by
  have h := dist_sq_to_mid_eq S ha hc hE β κ
  exact MidpointGeometry.midpoint_eq_of_dist_sq h.1 h.2 (gap_le_dist_sq S ha hc hE β κ)

private def liftDigit2 (n : ℕ) (f : ZMod (p ^ n)) (t : ZMod p) : ZMod (p ^ (n + 1)) :=
  ((f.val + p ^ n * t.val : ℕ) : ZMod (p ^ (n + 1)))

private theorem appendTopDigit_lt (n : ℕ) (f : ZMod (p ^ n)) (t : ZMod p) : f.val + p ^ n * t.val < p ^ (n + 1) := by
  have hf : f.val < p ^ n := ZMod.val_lt f
  have ht : t.val < p := ZMod.val_lt t
  calc f.val + p ^ n * t.val < p ^ n + p ^ n * t.val := by omega
    _ = p ^ n * (t.val + 1) := by ring
    _ ≤ p ^ n * p := Nat.mul_le_mul_left _ ht
    _ = p ^ (n + 1) := (pow_succ p n).symm

private theorem val_appendTopDigit (n : ℕ) (f : ZMod (p ^ n)) (t : ZMod p) :
    (liftDigit2 n f t).val = f.val + p ^ n * t.val :=
  ZMod.val_cast_of_lt (appendTopDigit_lt n f t)

private theorem appendTopDigit_injective (n : ℕ) {f f' : ZMod (p ^ n)} {t t' : ZMod p} (h : liftDigit2 n f t = liftDigit2 n f' t') :
    f = f' ∧ t = t' := by
  have hValEq := congrArg ZMod.val h
  rw [val_appendTopDigit, val_appendTopDigit] at hValEq
  have hf : f.val < p ^ n := ZMod.val_lt f
  have hf' : f'.val < p ^ n := ZMod.val_lt f'
  have hp : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have h1 : f.val = f'.val := by
    have := congrArg (· % p ^ n) hValEq
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf, Nat.mod_eq_of_lt hf'] at this
    exact this
  have h2 : t.val = t'.val := by
    have := congrArg (· / p ^ n) hValEq
    simp only [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hf, Nat.div_eq_of_lt hf', zero_add] at this
    exact this
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

private theorem reduce_appendTopDigit (n : ℕ) (f : ZMod (p ^ n)) (t : ZMod p) : reduce2 p n (liftDigit2 n f t) = f := by
  unfold reduce2
  rw [val_appendTopDigit, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

private def appendTopDigitPair (n : ℕ) (x : (ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ZMod p)) :
    ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) :=
  (liftDigit2 n x.1.1 x.2.1, liftDigit2 n x.1.2 x.2.2)

private theorem appendTopDigitPair_bijective (n : ℕ) : Function.Bijective (appendTopDigitPair (p := p) n) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h => ?_, ?_⟩
  · obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ := x
    obtain ⟨⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩ := y
    simp only [appendTopDigitPair, Prod.mk.injEq] at h
    obtain ⟨e₁, e₂⟩ := appendTopDigit_injective n h.1
    obtain ⟨e₃, e₄⟩ := appendTopDigit_injective n h.2
    subst e₁ e₂ e₃ e₄
    rfl
  · simp only [Fintype.card_prod, ZMod.card]
    ring

private theorem exists_nondegenerate_pair_lift {F₁ F₂ : SampleDomain → ZMod (p ^ n)} (hF : Uniform2 (pair2 F₁ F₂)) :
    ∃ E₁ E₂ : SampleDomain → ZMod (p ^ (n + 1)), Uniform2 (pair2 E₁ E₂) ∧ reduce2 p n ∘ E₁ = F₁ ∧ reduce2 p n ∘ E₂ = F₂ := by
  obtain ⟨T, hT, hi⟩ := exists_nondegenerate_indep (ZMod p × ZMod p) hF.1
  have hX : Uniform2 (pair2 (pair2 F₁ F₂) T) := nondegenerate_pair_iff.2 ⟨hF, hT, hi.symm⟩
  have hU := Locality.nondegenerate_comp_equiv hX (Equiv.ofBijective _ (appendTopDigitPair_bijective (p := p) n))
  refine ⟨fun ω => liftDigit2 n (F₁ ω) (T ω).1, fun ω => liftDigit2 n (F₂ ω) (T ω).2, hU, ?_, ?_⟩
  · funext ω
    exact reduce_appendTopDigit n _ _
  · funext ω
    exact reduce_appendTopDigit n _ _

private theorem isDecreasingProfile_lowerMid (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) : IsDecreasingProfile n (lowerMidProfile a c) := by
  obtain ⟨seqA, ⟨A, hA⟩, hMonoA, hZeroA⟩ := ha
  obtain ⟨seqC, -, ac, zc⟩ := hc
  refine ⟨fun m => ?_, ⟨A, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · cases m with
    | zero => exact seqA 0
    | succ m => exact (seqA (m + 1)).min (((seqA (m + 1)).add (seqC m)).div_const 2)
  · cases m with
    | zero => exact hA 0 μ
    | succ m => exact (min_le_left _ _).trans (hA (m + 1) μ)
  · cases m with
    | zero => exact (min_le_left _ _).trans (hMonoA 0 μ)
    | succ m =>
      exact min_le_min (hMonoA (m + 1) μ) (by gcongr; exacts [hMonoA (m + 1) μ, ac m μ])
  · cases m with
    | zero => exact hZeroA 0 hm
    | succ m =>
      funext μ
      simp [lowerMidProfile, hZeroA (m + 1) hm]

private theorem isDecreasingProfile_upperMid (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) : IsDecreasingProfile n (upperMidProfile a c) := by
  obtain ⟨seqA, ⟨A, hA⟩, hMonoA, hZeroA⟩ := ha
  obtain ⟨seqC, ⟨C, hC⟩, ac, zc⟩ := hc
  refine ⟨fun m => (seqC m).max (((seqA (m + 1)).add (seqC m)).div_const 2), ⟨A + C, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · refine max_le ((hC m μ).trans le_add_self) ?_
    calc (a (m + 1) μ + c m μ) / 2 ≤ a (m + 1) μ + c m μ := half_le_self (by positivity)
      _ ≤ A + C := add_le_add (hA _ μ) (hC m μ)
  · exact max_le_max (ac m μ) (by gcongr; exacts [hMonoA (m + 1) μ, ac m μ])
  · funext μ
    simp [upperMidProfile, zc m hm, hZeroA (m + 1) (by omega)]

private theorem digitSum_lift_eq {x : ℕ → ℝ → ℝ≥0} (hx : IsDecreasingProfile n x) {L : SampleDomain → ZMod (p ^ (n + 1))} (hL : Uniform2 L)
    {F : SampleDomain → ZMod (p ^ n)} (hF : reduce2 p n ∘ L = F) : layeredDigitSum S (n + 1) x L = layeredDigitSum S n x F := by
  rw [(layered_digit_sum_truncate S hx (Nat.le_succ n) hL).2, hF]

theorem mid_eq_mid_profiles {F₁ F₂ : SampleDomain → ZMod (p ^ n)} (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) (hF : Uniform2 (pair2 F₁ F₂))
    (β κ : (ZMod (p ^ n))ˣ) :
    mid (layeredDigitSum S n a F₁ ⊞₂ layeredDigitSum S n c F₂)
        (layeredDigitSum S n a (fun ω => β * F₁ ω + (p : ZMod (p ^ n)) * κ * F₂ ω) ⊞₂ layeredDigitSum S n c F₂) =
      layeredDigitSum S n (lowerMidProfile a c) F₁ ⊞₂ layeredDigitSum S n (upperMidProfile a c) F₂ := by
  obtain ⟨E₁, E₂, hE, h₁, h₂⟩ := exists_nondegenerate_pair_lift hF
  have hd : p ^ n ∣ p ^ (n + 1) := pow_dvd_pow p (Nat.le_succ n)
  obtain ⟨β', hβ⟩ := ZMod.unitsMap_surjective hd β
  obtain ⟨κ', hκ⟩ := ZMod.unitsMap_surjective hd κ
  have hr : ∀ y : ZMod (p ^ (n + 1)), reduce2 p n y = ZMod.castHom hd (ZMod (p ^ n)) y :=
    fun y => reduce_eq_castHom (Nat.le_succ n) y
  have hβ' : reduce2 p n (β' : ZMod (p ^ (n + 1))) = β := by
    rw [hr, ← hβ, ZMod.unitsMap_val]; rfl
  have hκ' : reduce2 p n (κ' : ZMod (p ^ (n + 1))) = κ := by
    rw [hr, ← hκ, ZMod.unitsMap_val]; rfl
  have hp' : reduce2 p n ((p : ℕ) : ZMod (p ^ (n + 1))) = ((p : ℕ) : ZMod (p ^ n)) := by
    rw [hr, map_natCast]
  have hEvenOddComp : reduce2 p n ∘ (fun ω => (β' : ZMod (p ^ (n + 1))) * E₁ ω + (p : ZMod (p ^ (n + 1))) * (κ' : ZMod (p ^ (n + 1))) * E₂ ω) =
      fun ω => (β : ZMod (p ^ n)) * F₁ ω + (p : ZMod (p ^ n)) * (κ : ZMod (p ^ n)) * F₂ ω := by
    funext ω
    have e₁ : reduce2 p n (E₁ ω) = F₁ ω := congrFun h₁ ω
    have e₂ : reduce2 p n (E₂ ω) = F₂ ω := congrFun h₂ ω
    simp only [Function.comp_apply]
    rw [reduce_add (Nat.le_succ n), reduce_mul (Nat.le_succ n), reduce_mul (Nat.le_succ n), reduce_mul (Nat.le_succ n),
      hβ', hκ', hp', e₁, e₂]
  have hA := isDecreasingProfile_lowerMid ha hc
  have hC := isDecreasingProfile_upperMid ha hc
  have hs := (ExpansionData2.nondegenerate_update_unimodular hE β' ((p : ZMod (p ^ (n + 1))) * (κ' : ZMod (p ^ (n + 1))))).of_pair_left
  have h := mid_eq_mid_profiles_succ S (MidpointGeometry.isDecreasingProfile_mono2 ha (Nat.le_succ n)) hc hE β' κ'
  rw [digitSum_lift_eq S ha hE.of_pair_left h₁, digitSum_lift_eq S hc hE.snd h₂, digitSum_lift_eq S hA hE.of_pair_left h₁,
    digitSum_lift_eq S hC hE.snd h₂] at h
  rw [digitSum_lift_eq S ha (by simpa only [mul_assoc] using hs) hEvenOddComp] at h
  exact h

end ZeroEstimates.Cone
