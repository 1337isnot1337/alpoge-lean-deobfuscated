/- Reading edition
Computes Gram data for combined approximants built from sections at modulus Q and
approximants at a smaller modulus q, given q·T¹⁰ ≤ Q and nondegenerate paired inputs.
-/

module
public import P.Zeta.C.CellStableGradedFamily
public import P.ZeroEstimates.I.IndependentBoxSumIdentities
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.S.ShearedBoxFamilies
public import P.Zeta.A.ActionCloseness
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
public import P.PrimeCoordinates.R.RationalFiniteDegreeElements
public import P.PrimeCoordinates.F.FixedProjectionsAndAckermannDistanceBounds
public import P.Auxiliary.F.FiniteRangeFiltrationIntegrals
public import P.Auxiliary.B.BoxMidpointGramIdentities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.ShearedNodeEstimates

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem gram_combinedApproximant {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : ℕ} [NeZero Q]
    [NeZero q] {a : ℕ → ℝ → ℝ≥0} (hq : (q : ℝ) * sc.T ^ 10 ≤ Q) (hQ : Real.log Q ≤ sc.T / 2)
    (J : σ → w.VanishingWeights sc Q a) (ζ : CellStableFamily w sc q a) {B : SampleDomain → σ → ZMod Q} {Z : SampleDomain → σ → ZMod q}
    (hPrimeQ : Uniform2 fun o => (B o, Z o)) :
    pairing2 (w.combinedApproximant (q := fun _ => Q) (a := fun _ => a) J (fun α o => B o α + ((Z o α).val : ZMod Q)))
             (partitionValue w.A.toEquivariantModel B) ≤
      Real.sqrt (Fintype.card σ) / sc.T * norm2 (partitionValue w.A.toEquivariantModel B) := by
  classical
  set F := partitionValue w.A.toEquivariantModel B with hF
  have hpi : Uniform2 (fun o α => (B o α, Z o α)) := by
    exact TransferCertificate.nondegenerate_comp_balanced
      (TransferCertificate.uniform_fibers_equiv (Equiv.arrowProdEquivProdArrow σ (fun _ => ZMod Q) (fun _ => ZMod q)).symm) _ hPrimeQ
  obtain ⟨hPairNondegenerate, hind⟩ := (nondegenerate_family_iff (E := fun α o => (B o α, Z o α))).1 hpi
  obtain ⟨hB, hZNondegenerate, hPairIndep5⟩ := nondegenerate_pair_iff.1 hPrimeQ
  obtain ⟨hBPointwise, hBIndependent⟩ := (nondegenerate_family_iff (E := fun α o => B o α)).1 hB
  have hX : Uniform2 fun o => liftAdd (B o) (Z o) :=
    TransferCertificate.nondegenerate_comp_balanced IsAdmissibleZeta.shiftAdd_isBalanced _ hPrimeQ
  obtain ⟨hXNondeg5, -⟩ := (nondegenerate_family_iff (E := fun α o => liftAdd (B o) (Z o) α)).1 hX
  set a : σ → w.A.M.F := fun α => (J α).Y (fun o => B o α + ((Z o α).val : ZMod Q)) with ha
  set b : σ → w.A.M.F := fun α => ζ.Y (fun o => Z o α) with hb
  set f : σ → w.A.M.F := fun α => partitionValue w.A.toEquivariantModel (fun o => B o α) with hf
  have hAPairAndZero : ∀ α, Invariant2 (fun o => (B o α, Z o α)) (a α) ∧ (a α).mean2 = 0 := fun α =>
    ⟨((J α).fix _ (hXNondeg5 α)).mono (Locality.determined_comp (fun o => (B o α, Z o α)) fun p => p.1 + (p.2.val : ZMod Q)),
      (J α).mean _ (hXNondeg5 α)⟩
  have hfb : ∀ α, Invariant2 (fun o => (B o α, Z o α)) (b α) ∧ (b α).mean2 = 0 := fun α =>
    ⟨(ζ.fix _ (Locality.nondegenerate_snd_of_pair (hPairNondegenerate α))).mono (Locality.determined_comp (fun o => (B o α, Z o α)) Prod.snd),
      ζ.mean _ (Locality.nondegenerate_snd_of_pair (hPairNondegenerate α))⟩
  have hff : ∀ α, Invariant2 (fun o => (B o α, Z o α)) (f α) ∧ (f α).mean2 = 0 := fun α =>
    ⟨(partitionElement_fixedByStabilizer (hBPointwise α).1).mono (Locality.determined_comp (fun o => (B o α, Z o α)) Prod.fst),
      TransferCertificate.partitionElement_firstMoment_zero _ (hBPointwise α).1⟩
  have hFf : coneSum Finset.univ f = F := ZeroEstimates.finset_box_sum_partition_eq_joint w.A hBIndependent fun α => (hBPointwise α).1
  have h1 : (2 * (1 / 2 : ℝ≥0)) = 1 := by norm_num
  have hL := ZeroEstimates.box_sum_box_add_two_smul w.A hind a f hAPairAndZero hff (1 / 2)
  have hR := ZeroEstimates.box_sum_box_add_two_smul w.A hind b f hfb hff (1 / 2)
  rw [h1, one_smul, hFf] at hL hR
  simp only [one_smul] at hL hR
  have hcell : ∀ α, dist (a α ⊞₂ f α) (b α ⊞₂ f α) ≤ 1 / sc.T := by
    intro α
    have h := ζ.cell Q hq hQ (J α) (fun o => B o α) (fun o => Z o α) (hPairNondegenerate α)
    have he : shift2 (fun o => B o α) (lift2 fun o => Z o α) = fun o => B o α + ((Z o α).val : ZMod Q) := by
      funext o
      simp [shift2, lift2]
    rw [he] at h
    exact h
  have hfix : ∀ k, Invariant2 (fun o => (B o k, Z o k)) (a k ⊞₂ f k) ∧ (a k ⊞₂ f k).mean2 = 0 := fun k =>
    ⟨TowerApproximation.fixed_box (hAPairAndZero k).1 (hff k).1, by rw [Filtration2.degree_box, (hAPairAndZero k).2, (hff k).2, add_zero]⟩
  have hBAddFPairAndZero : ∀ k, Invariant2 (fun o => (B o k, Z o k)) (b k ⊞₂ f k) ∧ (b k ⊞₂ f k).mean2 = 0 := fun k =>
    ⟨TowerApproximation.fixed_box (hfb k).1 (hff k).1, by rw [Filtration2.degree_box, (hfb k).2, (hff k).2, add_zero]⟩
  have hIndependentEstimate := ZeroEstimates.dist_finset_box_sum_sq_eq_sum_of_indep w.A hind _ _ hfix hBAddFPairAndZero
  have hT : (0 : ℝ) < sc.T := by linarith [sc.hundred_le_T]
  have hBoxSumDistLe : dist (coneSum Finset.univ fun k => a k ⊞₂ f k) (coneSum Finset.univ fun k => b k ⊞₂ f k) ≤
      Real.sqrt (Fintype.card σ) / sc.T := by
    have hs : dist (coneSum Finset.univ fun k => a k ⊞₂ f k) (coneSum Finset.univ fun k => b k ⊞₂ f k) ^ 2 ≤
        (Real.sqrt (Fintype.card σ) / sc.T) ^ 2 := by
      rw [hIndependentEstimate, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      calc ∑ k, dist (a k ⊞₂ f k) (b k ⊞₂ f k) ^ 2 ≤ ∑ _k : σ, (1 / sc.T) ^ 2 :=
            Finset.sum_le_sum fun k _ => pow_le_pow_left₀ dist_nonneg (hcell k) 2
        _ = (Fintype.card σ : ℝ) / sc.T ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_pow, one_pow]; ring
    exact (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 hs
  have hpz : Invariant2 Z (coneSum Finset.univ b) ∧ (coneSum Finset.univ b).mean2 = 0 :=
    ⟨(StructuralData.stack fun _ : σ => ζ.toStructuralData).fix Z hZNondegenerate, (StructuralData.stack fun _ : σ => ζ.toStructuralData).mean Z hZNondegenerate⟩
  have hBoxSumBAtFZero : pairing2 (coneSum Finset.univ b) F = 0 := by
    have h := DigitPartitions.gram_box_indep hPairIndep5.symm (polar_of_firstMoment_eq_zero hpz.2) hpz.1 ((stabilizer_fixed_closed_subcone B).1.zero) (partitionElement_fixedByStabilizer hB.1)
    rwa [box_zero, gram_zero_left4] at h
  have e1 := MetricCone2.gram_box_smul_self F (coneSum Finset.univ a) 1
  have e2 := MetricCone2.gram_box_smul_self F (coneSum Finset.univ b) 1
  rw [one_smul, hL] at e1
  rw [one_smul, hR] at e2
  have hq4 := inner_four_point_le (coneSum Finset.univ fun k => a k ⊞₂ f k) (coneSum Finset.univ fun k => b k ⊞₂ f k) F 0
  rw [inner_zero_right2, inner_zero_right2] at hq4
  have hn : dist F 0 = norm2 F := rfl
  rw [hn] at hq4
  have hNormFNonneg : 0 ≤ norm2 F := dist_nonneg
  change pairing2 (coneSum Finset.univ a) F ≤ _
  rw [inner_comm] at hBoxSumBAtFZero
  rw [inner_comm (coneSum Finset.univ fun k => a k ⊞₂ f k) F,
    inner_comm (coneSum Finset.univ fun k => b k ⊞₂ f k) F] at hq4
  have hm := mul_le_mul_of_nonneg_right hBoxSumDistLe hNormFNonneg
  rw [inner_comm]
  linarith

end ZetaTheory.SieveParams.ShearedNodeEstimates
