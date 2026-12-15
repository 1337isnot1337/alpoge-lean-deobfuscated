/- Reading edition
Shows two good combined points with nearly matching integer data stay within 50e after
adding the same partition element of a nondegenerate variable independent of reduction
errors.
-/

module
public import P.AuxiliaryBounds.W.WeightedApproximantFamilies
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.P.PrimePowerReductionOfIntegers
public import P.AuxiliaryBounds.P.PathApproximationScalingBounds
public import P.AuxiliaryBounds.N.NumberFieldReductionDistanceTransfer
public import P.AuxiliaryBounds.C.ConeAffineTwistInvariance
public import P.AuxiliaryBounds.I.IndependentShiftedResiduesAndDigits
public import P.AuxiliaryBounds.S.ShiftIncrementCommutation
public import P.PrimeCoordinates.P.ProbabilityDeterminationAndIndependence

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

namespace Setup2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

theorem dist_shift_good_points_le {sc : InfiniteDepthScaling} (hω : w.Support2 sc.ω) (hc : w.supportedSet ≤ sc.T) {ν : Type} [Fintype ν] [DecidableEq ν]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hs : ∀ i, IsDecreasingProfile sc.n (a i))
    (ha : ∀ i k μ, a i k μ ≤ 1) {V V' : ν → SampleDomain → 𝓞 L} {x x' : w.W.M.F}
    (hx : w.IsGoodCombinedPoint sc a V x) (hx' : w.IsGoodCombinedPoint sc a V' x') {Δ : Type} [Fintype Δ] {Z : SampleDomain → Δ}
    (hDataZ : Loc Z) (hZNondeg : Uniform2 Z) (hH : Real.log (Fintype.card Δ) ≤ sc.G) (κ : ν → Δ → 𝓞 L) {m : ℕ}
    (hm : 0 < m) (hml : (m : ℝ) < sc.lo)
    (hV' : ∀ α, prob (fun t => V' α t ≠ (m : 𝓞 L) * V α t + κ α (Z t)) ≤ sc.τ / 4)
    (hE : ∀ P ∈ sc.ω.S, ∃ E : ν × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ sc.n),
      w.conjugatesNearResidues P sc.n (sc.τ / 4) E V ∧ Indep (fun t i => E i t) Z) :
    dist (x' ⊞₂ partitionValue w.W Z) (x ⊞₂ partitionValue w.W Z) ≤ 50 * sc.e := by
  letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  have hτ : 0 < sc.τ := sc.eps_pos
  have he : 0 < sc.e := sc.tPowInvPos
  have hMostDistLe : sc.ω.ForMostGoodPrimes (1 / 2) fun P =>
      dist (w.reduce2 P x' ⊞₂ w.reduce2 P (partitionValue w.W Z)) (w.reduce2 P x ⊞₂ w.reduce2 P (partitionValue w.W Z)) ≤ 2 * sc.e := by
    refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω hx'.2.2 hx.2.2) (by norm_num) ?_
    rintro P hP ⟨h₁, h₂⟩
    have hSp : P ∈ w.SubFamily := hω hP
    have h7 : 7 ≤ (P : ℕ) := sc.ω.primeGe P hP
    have hLoLeP : sc.lo ≤ (P : ℝ) := (sc.bounded2 P hP).1
    obtain ⟨E, ⟨hENondeg, hEApprox⟩, hEZ⟩ := hE P hP
    have hmLtP : m < (P : ℕ) := by exact_mod_cast hml.trans_le hLoLeP
    have hcop : Nat.Coprime m ((P : ℕ) ^ sc.n) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_comm).1
        ((Nat.Prime.coprime_iff_not_dvd P.2).2 (Nat.not_dvd_of_pos_of_lt hm hmLtP)))
    set u : ν × (L ≃ₐ[ℚ] L) → (ZMod ((P : ℕ) ^ sc.n))ˣ := fun _ => ZMod.unitOfCoprime m hcop with hu
    have hu' : ∀ i, ((u i : (ZMod ((P : ℕ) ^ sc.n))ˣ) : ZMod ((P : ℕ) ^ sc.n)) = (m : ZMod ((P : ℕ) ^ sc.n)) :=
      fun i => ZMod.coe_unitOfCoprime m hcop
    set κ' : ν × (L ≃ₐ[ℚ] L) → Δ → ZMod ((P : ℕ) ^ sc.n) := fun i c => w.primePowerReduction P sc.n (i.2 • κ i.1 c) with hκ'
    set E' : ν × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ sc.n) :=
      fun i o => (u i : ZMod ((P : ℕ) ^ sc.n)) * E i o + κ' i (Z o) with hRenamed
    have hs₁ := Indep.shearMatrix hENondeg hEZ fun _ => Equiv.piCongrRight fun i => Units.mulLeft (u i)
    have hs₂ := Indep.shearMatrix hs₁.1 hs₁.2 fun c => Equiv.addRight fun i => κ' i c
    have hEPrimeNondeg : Uniform2 (fun o i => E' i o) := hs₂.1
    have hEPrimeGatherError : ∀ α τ', prob (fun o => E' (α, τ') o ≠ w.primePowerReduction P sc.n (τ' • V' α o)) ≤ sc.τ := by
      intro α τ'
      have hb := AuxiliaryTheory.PrimeCoordinates.TowerApproximation.event_measure_le_add_of_imp_or (hEApprox α τ') (hV' α) (A := fun o =>
        E' (α, τ') o ≠ w.primePowerReduction P sc.n (τ' • V' α o)) (fun o h1 h2 => by
          simp only [not_not, ne_eq] at h1 h2 ⊢
          have hActionFixesM : τ' • ((m : 𝓞 L)) = (m : 𝓞 L) := by
            first
              | (rw [← nsmul_one, smul_comm, smul_one])
              | exact map_natCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ') m
          rw [h2, smul_add, smul_mul', map_add, w.primePowerReduction_mul hSp, hActionFixesM, w.gatherAt_natCast hSp, ← h1]
          simp only [hRenamed, hκ', hu'])
      linarith
    have d₁ := h₁ E' ⟨hEPrimeNondeg, hEPrimeGatherError⟩
    have d₂ := h₂ E ⟨hENondeg, fun α τ' => (hEApprox α τ').trans (by linarith)⟩
    have hcone : (coneSum Finset.univ fun i => w.toBase5.cone2 P sc.n (a i) (E' i)) ⊞₂ partitionValue (w.A.res P) Z =
        (coneSum Finset.univ fun i => w.toBase5.cone2 P sc.n (a i) (E i)) ⊞₂ partitionValue (w.A.res P) Z := by
      have key := cone_affine_twist_add_partition_eq (w.sys P h7) hs (fun i μ _ => ha i 0 μ) u κ' hENondeg hEZ
      have hPushforwardEq := congrArg (w.core P).shiftIncrement key
      erw [(w.core P).shift_increment_box, (w.core P).shift_increment_box, (w.core P).pushforward_partition_element hDataZ] at hPushforwardEq
      simp only [Cone.coneSum2, ZeroEstimates.shift_increment_finset_box_sum] at hPushforwardEq
      simp only [ZeroEstimates.Setup2.cone2, dif_pos h7]
      exact hPushforwardEq
    rw [w.reduceAt_partitionElement hSp hDataZ]
    calc dist (w.reduce2 P x' ⊞₂ partitionValue (w.A.res P) Z) (w.reduce2 P x ⊞₂ partitionValue (w.A.res P) Z)
        ≤ dist (w.reduce2 P x' ⊞₂ partitionValue (w.A.res P) Z)
            ((coneSum Finset.univ fun i => w.toBase5.cone2 P sc.n (a i) (E' i)) ⊞₂ partitionValue (w.A.res P) Z) +
          dist ((coneSum Finset.univ fun i => w.toBase5.cone2 P sc.n (a i) (E' i)) ⊞₂ partitionValue (w.A.res P) Z)
            (w.reduce2 P x ⊞₂ partitionValue (w.A.res P) Z) := dist_triangle _ _ _
      _ ≤ (sc.e + 0) + (sc.e + 0) := by
          refine add_le_add (le_trans (dist_box_eq_of_compatible _ _ _ _) ?_) ?_
          · erw [dist_self]; exact add_le_add d₁ le_rfl
          · rw [hcone]
            refine le_trans (dist_box_eq_of_compatible _ _ _ _) ?_
            erw [dist_self]; exact add_le_add ((dist_comm _ _).trans_le d₂) le_rfl
      _ = 2 * sc.e := by ring
  have hG : 100 ≤ sc.G := le_trans sc.hundred_le_T sc.threshold_le_half
  have he1 : sc.e ≤ 1 := le_trans sc.power_bound (by rw [div_le_one (by linarith [sc.hundred_le_T])]; linarith [sc.hundred_le_T])
  have hOneLeCardD : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  have hCNonneg : 0 ≤ w.supportedSet := le_trans (by norm_num) (le_trans hOneLeCardD w.card_index_le_scale)
  have hF0 : (partitionValue w.W Z).mean2 = 0 := (w.W.degree_norm_embed (partitionPath_isAdapted hDataZ)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have hSqrtSq : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hHZLeSqrtGSq : H Z ≤ √sc.G ^ 2 := by rw [hSqrtSq]; exact (ZeroEstimates.entropy_le_log_card hDataZ).trans hH
  have hFa := pathApprox_partitionElement w hDataZ hsq he he1 hHZLeSqrtGSq
  rw [hSqrtSq] at hFa
  have hsG : √sc.G ≤ sc.G := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have key := w.dist_boxAdd_le_of_most_reductions sc hω hc hx'.2.1 hx.2.1 hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _))
    (mul_nonneg hCNonneg (by linarith)) (by nlinarith [mul_le_mul_of_nonneg_left (show √sc.G + 1 ≤ 3000 * sc.G by linarith) hCNonneg]) hMostDistLe
  linarith

end Setup2

end ZeroEstimates.Field.Quantitative2
