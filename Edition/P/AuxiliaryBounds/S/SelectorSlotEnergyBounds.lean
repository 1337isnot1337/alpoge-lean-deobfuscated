/- Reading edition
Bounds the self cross energy of vanishing weight profiles by n log Y, then shows the
squared norm of a selector slot sum is close to the Galois pairing sum and hence
explicitly bounded.
-/

module
public import P.AuxiliaryBounds.G.GaloisMomentCombinedPointFamilies
public import P.AuxiliaryBounds.S.SelectorSlotCombinedGoodPoints
public import P.AuxiliaryBounds.C.ConeBoxSumNormIdentity
public import P.AuxiliaryBounds.P.PrimeSelectionForSlotSums

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.SlotExtension
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

private theorem crossEnergy_self_le2 {sc : InfiniteDepthScaling} {ν : Type} {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (stepSet2 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ stepSet2, a i = 0)
    (J : ∀ i : stepSet2, w.VanishingWeights sc i.1.2 (AlgNumbers i.1.1) (a i.1)) {P : Nat.Primes} (hPMem5 : P ∈ sc.ω.S) (γ : ν)
    (τ' : L ≃ₐ[ℚ] L) : crossEnergy sc.n (a (γ, τ')) (a (γ, τ')) ≤ sc.n * Real.log sc.Y := by
  have h7 : (7 : ℝ) ≤ P := by exact_mod_cast sc.ω.primeGe P hPMem5
  have hOneLeY4 : 1 ≤ sc.Y := by linarith [(sc.bounded2 P hPMem5).2]
  by_cases h : (γ, τ') ∈ stepSet2
  · have Ji := J ⟨(γ, τ'), h⟩
    have hs : ∀ m μ, a (γ, τ') m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h' =>
      ⟨(Ji.supp m μ h').1, by linarith [(Ji.supp m μ h').2, (sc.bounded2 P hPMem5).1, (sc.bounded2 P hPMem5).2]⟩
    exact crossEnergy_le_log_Y Ji.toBoundedStep.1 Ji.le_one hOneLeY4 hs
  · rw [ha0 _ h]
    have : crossEnergy sc.n (0 : ℕ → ℝ → ℝ≥0) 0 = 0 := by simp [crossEnergy]
    rw [this]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hOneLeY4)

theorem abs_normSq_selectorSlotSum_sub_le {sc : InfiniteDepthScaling} {ν : Type} {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (stepSet2 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ stepSet2, a i = 0)
    (J : ∀ i : stepSet2, w.VanishingWeights sc i.1.2 (AlgNumbers i.1.1) (a i.1)) (hc : w.supportedSet ≤ sc.T) {o : ℝ}
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc.e * sc.T ^ 2 ≤ o) (γ : ν)
    {X : SampleDomain → ResidueVector w.D (AlgNumbers γ)} (hX : Uniform2 X) :
    |norm2 (w.selectorSlotSum stepSet2 J γ X) ^ 2 - Setup2.galoisPairingSum sc a γ| ≤ o := by
  classical
  obtain ⟨P, hPMem5, s, hs, E, hE, hd⟩ := SlotApprox.exists_prime_approx_slotSum_finset w stepSet2 ha0 J hc γ hX
  have h7 := sc.ω.primeGe P hPMem5
  have hlo : sc.lo ≤ (P : ℝ) := (sc.bounded2 P hPMem5).1
  have hGammaPairMem : ∀ τ' ∈ s, (γ, τ') ∈ stepSet2 := fun τ' h => (hs τ').1 h
  have hcone := SlotApprox.norm_sq_finsetBoxSum_cone_eq_sum w P h7 s (a := fun τ' => a (γ, τ'))
    (fun τ' h => (J ⟨(γ, τ'), hGammaPairMem τ' h⟩).toBoundedStep) hE
  have hSumEq30 : Setup2.galoisPairingSum sc a γ = ∑ τ' ∈ s, crossEnergy sc.n (a (γ, τ')) (a (γ, τ')) := by
    unfold Setup2.galoisPairingSum
    refine (Finset.sum_subset (Finset.subset_univ s) fun τ' _ h => ?_).symm
    rw [ha0 _ fun h' => h ((hs τ').2 h')]
    simp [crossEnergy]
  have hBoxSumNormSqEq : norm2 (coneSum s fun τ' => w.toBase5.cone2 P sc.n (a (γ, τ')) (E τ')) ^ 2 = Setup2.galoisPairingSum sc a γ := by
    rw [hcone, hSumEq30]
    refine Finset.sum_congr rfl fun τ' h => ?_
    have Ji := J ⟨(γ, τ'), hGammaPairMem τ' h⟩
    exact blockMinGram_eq_crossEnergy w.uniform_zilber_pink_of_reduction hlo Ji.supp Ji.supp
  set c := norm2 (coneSum s fun τ' => w.toBase5.cone2 P sc.n (a (γ, τ')) (E τ')) with hCDef13
  set x := norm2 (w.selectorSlotSum stepSet2 J γ X)
  set D : ℝ := (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) with hD
  have hD1 : 1 ≤ D := by
    rw [hD]; exact_mod_cast Fintype.card_pos
  have hT := sc.hundred_le_T
  have he := sc.tPowInvPos
  have hETLeOne : sc.e * sc.T ≤ 1 := by
    have := mul_le_mul_of_nonneg_right sc.power_bound (by linarith : (0 : ℝ) ≤ sc.T)
    rwa [div_mul_cancel₀ 1 (by linarith : sc.T ≠ 0)] at this
  have hGammaTermLeDT : Setup2.galoisPairingSum sc a γ ≤ D * sc.T := by
    unfold Setup2.galoisPairingSum
    calc ∑ τ', crossEnergy sc.n (a (γ, τ')) (a (γ, τ')) ≤ ∑ automorphism3 : L ≃ₐ[ℚ] L, sc.T :=
          Finset.sum_le_sum fun τ' _ => (crossEnergy_self_le2 w stepSet2 ha0 J hPMem5 γ τ').trans sc.depthBound2
      _ = D * sc.T := by simp [hD]
  have hc0 : 0 ≤ c := normOf_nonneg _
  have hCLeDT : c ≤ D * sc.T := by
    have h1 : 1 ≤ D * sc.T := by nlinarith
    nlinarith [hBoxSumNormSqEq, hGammaTermLeDT]
  have hx0 : 0 ≤ x := normOf_nonneg _
  set δ := 100 * D * sc.e * sc.T with hδ
  have hDeltaNonneg : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 100 * D := by
    rw [hδ, mul_assoc (100 * D)]; nlinarith
  have hxc : x ≤ c + δ := by linarith [(abs_le.1 hd).2]
  have hsq : |x ^ 2 - c ^ 2| ≤ δ * (2 * c + δ) := by
    rw [show x ^ 2 - c ^ 2 = (x - c) * (x + c) by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ x + c)]
    exact mul_le_mul hd (by linarith) (by linarith) hDeltaNonneg
  rw [← hBoxSumNormSqEq]
  refine hsq.trans ?_
  have hk : 0 ≤ D ^ 2 * sc.e * sc.T := by positivity
  calc δ * (2 * c + δ) ≤ δ * (2 * (D * sc.T) + 100 * D) := by gcongr
    _ = 200 * (D ^ 2 * sc.e * sc.T ^ 2) + 10000 * (D ^ 2 * sc.e * sc.T) := by rw [hδ]; ring
    _ ≤ 1000 * D ^ 2 * sc.e * sc.T ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hT hk]
    _ ≤ o := ho

theorem normSq_selectorSlotSum_le {sc : InfiniteDepthScaling} {ν : Type} {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (stepSet2 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ stepSet2, a i = 0)
    (J : ∀ i : stepSet2, w.VanishingWeights sc i.1.2 (AlgNumbers i.1.1) (a i.1)) (hc : w.supportedSet ≤ sc.T) {o : ℝ}
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc.e * sc.T ^ 2 ≤ o) (γ : ν)
    {X : SampleDomain → ResidueVector w.D (AlgNumbers γ)} (hX : Uniform2 X) (hoLeOne : o ≤ 1) :
    norm2 (w.selectorSlotSum stepSet2 J γ X) ^ 2 ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1 := by
  classical
  obtain ⟨P, hPMem5, -⟩ := SlotApprox.exists_prime_approx_slotSum_finset w stepSet2 ha0 J hc γ hX
  have h7 : (7 : ℝ) ≤ P := by exact_mod_cast sc.ω.primeGe P hPMem5
  have hOneLeY4 : 1 ≤ sc.Y := by linarith [(sc.bounded2 P hPMem5).2]
  have hg := abs_normSq_selectorSlotSum_sub_le w stepSet2 ha0 J hc ho γ hX
  have hk : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, w.card_index_eq_finrank2]
  have hOneLeCardD : (1 : ℝ) ≤ Fintype.card w.D := by
    rw [← hk]; exact_mod_cast Fintype.card_pos
  have hnl : 0 ≤ (sc.n : ℝ) * Real.log sc.Y := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hOneLeY4)
  have hSumEq30 : Setup2.galoisPairingSum sc a γ ≤ Fintype.card w.D * (sc.n * Real.log sc.Y) := by
    unfold Setup2.galoisPairingSum
    calc ∑ τ', crossEnergy sc.n (a (γ, τ')) (a (γ, τ')) ≤ ∑ automorphism3 : L ≃ₐ[ℚ] L, (sc.n * Real.log sc.Y) :=
          Finset.sum_le_sum fun τ' _ => crossEnergy_self_le2 w stepSet2 ha0 J hPMem5 γ τ'
      _ = Fintype.card w.D * (sc.n * Real.log sc.Y) := by simp [← hk]
  have hCardDLeTwiceSq : (Fintype.card w.D : ℝ) ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 := by nlinarith
  have := (abs_le.1 hg).2
  calc norm2 (w.selectorSlotSum stepSet2 J γ X) ^ 2 ≤ Fintype.card w.D * (sc.n * Real.log sc.Y) + 1 := by linarith
    _ ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * (sc.n * Real.log sc.Y) + 1 := by gcongr
    _ = 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1 := by ring

end ZeroEstimates.Field.Quantitative2.SlotExtension
