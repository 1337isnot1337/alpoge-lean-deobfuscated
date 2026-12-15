/- Reading edition
Derives a lower bound comparing local place pairings for two weighted row mixtures with a
shared remainder, losing error terms proportional to index cardinality, weight bound, and
test norm.
-/

module

public import P.ZeroEstimates.I.IndependentSectionMassDefect
public import P.ZeroEstimates.F.FlatSubconeBoxSumCalculus
public import P.ZeroEstimates.I.IndependentPartitionPairingBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates

variable {A : ArithmeticModel}

theorem lower_bound_local_pairing_mix_rows (hI : AdaptedPathDistanceIdentity A) (ℓ : Nat.Primes) {σ : Type} [Fintype σ] [DecidableEq σ]
    {Γ₁ Γ₂ GammaOut GammaYOut GammaR BlockCoords GammaAux : σ → Type} [∀ α, Fintype (Γ₁ α)] [∀ α, Fintype (Γ₂ α)] [∀ α, Fintype (GammaOut α)]
    [∀ α, Fintype (GammaYOut α)] [∀ α, Fintype (GammaR α)] {Θ : Type} [Fintype Θ]
    (X'' : ∀ α, SampleDomain → Γ₁ α) (Y₀ : ∀ α, SampleDomain → Γ₂ α) (X : ∀ α, SampleDomain → GammaOut α) (Y' : ∀ α, SampleDomain → GammaYOut α)
    (Rx : ∀ α, SampleDomain → GammaR α) (C : ∀ α, SampleDomain → BlockCoords α) (baseVar4 : ∀ α, SampleDomain → GammaAux α) (G : SampleDomain → Θ)
    (hU : Uniform2 (pair2 (fun ω α => ((X'' α ω, Y₀ α ω), Rx α ω)) G))
    (hC : ∀ α, determinedBy (C α) (pair2 (X'' α) (Y₀ α))) (hOneLeC10 : ∀ α, Indep (C α) (X'' α))
    (hXY : ∀ α, Uniform2 (pair2 (X α) (Y' α))) (hDeterminedRev : ∀ α, determinedBy (pair2 (X α) (Y' α)) (pair2 (X'' α) (Y₀ α)))
    (hDetermined14 : ∀ α, determinedBy (pair2 (X'' α) (Y₀ α)) (pair2 (X α) (Y' α))) (hBaseDetX : ∀ α, determinedBy (baseVar4 α) (X α))
    {φ : ℝ} (hφ : ∀ α, dist (partitionValue A.toEquivariantModel (pair2 (X'' α) (C α)))
      (partitionValue A.toEquivariantModel (pair2 (baseVar4 α) (Y' α))) ≤ φ)
    {y : A.M.F} (hy0 : y.mean2 = 0) (hy : Invariant2 (fun ω α => X α ω) y) {o : ℝ} (hONonneg : 0 ≤ o)
    (ho : ∀ α, -o ≤ pairing2 y (partitionValue A.toEquivariantModel (C α))) {r : A.M.F} (hr0 : r.mean2 = 0) (hr : Invariant2 G r)
    (s : σ → ℝ≥0) {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀) :
    (A.pl ℓ).b y ((A.pl ℓ).nu2 (mixRows A.toEquivariantModel X'' s ⊞₂ r)) - Fintype.card σ * s₀ * o -
        norm2 y * (Fintype.card σ * s₀ * φ) ≤
      (A.pl ℓ).b y ((A.pl ℓ).nu2 (mixRows A.toEquivariantModel (fun α => pair2 (baseVar4 α) (Rx α)) s ⊞₂ r)) := by
  set T : ∀ α, SampleDomain → (Γ₁ α × Γ₂ α) × GammaR α := fun α => pair2 (pair2 (X'' α) (Y₀ α)) (Rx α) with hTEq4
  have hU' : Uniform2 (pair2 (fun ω α => T α ω) G) := hU
  obtain ⟨hFamilyNondegenerate, -, hPairIndep⟩ := nondegenerate_pair_iff.1 hU'
  obtain ⟨hCoordNondegenerate, hFamilyIndep⟩ := nondegenerate_family_iff.1 hFamilyNondegenerate
  have hDigitIndep := indep_coord_of_digit_index_ne hU'
  have hPairIndepRx : ∀ α, Indep (pair2 (X'' α) (Y₀ α)) (Rx α) := fun α => (nondegenerate_pair_iff.1 (hCoordNondegenerate α)).2.2
  have hPairDeterminedByT : ∀ α, determinedBy (pair2 (X'' α) (Y₀ α)) (T α) := fun α => Locality.fst_factors_through_pair _ _
  have hRxDeterminedByT : ∀ α, determinedBy (Rx α) (T α) := fun α => Locality.snd_factors_through_pair _ _
  have hXDoubleDeterminedByT : ∀ α, determinedBy (X'' α) (T α) := fun α => determined_by_trans (Locality.fst_factors_through_pair _ _) (hPairDeterminedByT α)
  have hCDeterminedByT : ∀ α, determinedBy (C α) (T α) := fun α => determined_by_trans (hC α) (hPairDeterminedByT α)
  have hXDeterminedByPair : ∀ α, determinedBy (X α) (pair2 (X'' α) (Y₀ α)) :=
    fun α => determined_by_trans (Locality.fst_factors_through_pair _ _) (hDeterminedRev α)
  have hYPrimeDeterminedByPair : ∀ α, determinedBy (Y' α) (pair2 (X'' α) (Y₀ α)) :=
    fun α => determined_by_trans (Locality.snd_factors_through_pair _ _) (hDeterminedRev α)
  have hXDeterminedByT : ∀ α, determinedBy (X α) (T α) := fun α => determined_by_trans (hXDeterminedByPair α) (hPairDeterminedByT α)
  have hYPrimeDeterminedByT : ∀ α, determinedBy (Y' α) (T α) := fun α => determined_by_trans (hYPrimeDeterminedByPair α) (hPairDeterminedByT α)
  have hExtraDeterminedByT : ∀ α, determinedBy (baseVar4 α) (T α) := fun α => determined_by_trans (hBaseDetX α) (hXDeterminedByT α)
  have hExtraDeterminedByPair : ∀ α, determinedBy (baseVar4 α) (pair2 (X'' α) (Y₀ α)) := fun α => determined_by_trans (hBaseDetX α) (hXDeterminedByPair α)
  have hL : ∀ α, Loc (T α) := fun α => (hCoordNondegenerate α).1
  have i₁ : ∀ α, Indep (C α) (pair2 (X'' α) (pair2 (fun ω (β : {β // β ≠ α}) => T β ω) G)) := fun α =>
    indep_pair_of_indep_chain (hOneLeC10 α) ((hDigitIndep α).mono (pair_determinedBy_restrict_union (hCDeterminedByT α) (hXDoubleDeterminedByT α)) (Locality.factors_through_self _))
  have hXIndepYPrime : ∀ α, Indep (X α) (Y' α) := fun α => (nondegenerate_pair_iff.1 (hXY α)).2.2
  have i₃ : ∀ α, Indep (Y' α) (pair2 (X α) (pair2 (fun ω (β : {β // β ≠ α}) => T β ω) G)) := fun α =>
    indep_pair_of_indep_chain (hXIndepYPrime α).symm ((hDigitIndep α).mono (pair_determinedBy_restrict_union (hYPrimeDeterminedByT α) (hXDeterminedByT α)) (Locality.factors_through_self _))
  have i₄ : ∀ α, Indep (Rx α)
      (pair2 (pair2 (X'' α) (Y₀ α)) (pair2 (fun ω (β : {β // β ≠ α}) => T β ω) G)) := fun α =>
    indep_pair_of_indep_chain (hPairIndepRx α).symm ((hDigitIndep α).mono (pair_determinedBy_restrict_union (hRxDeterminedByT α) (hPairDeterminedByT α)) (Locality.factors_through_self _))

  set a : σ → A.M.F := fun α => s α • partitionValue A.toEquivariantModel (X'' α)
  set v : σ → A.M.F := fun α => s α • partitionValue A.toEquivariantModel (baseVar4 α)
  have ha : ∀ α, a α ∈ {z : A.M.F | z.mean2 = 0 ∧ PrimeCoordinates.Invariant2 (T α) z} :=
    fun α => smul_partition_mem_zeroMoment_fixed (hL α) (hXDoubleDeterminedByT α) (s α)
  have hVMemFixedZeroMoment : ∀ α, v α ∈ {z : A.M.F | z.mean2 = 0 ∧ PrimeCoordinates.Invariant2 (T α) z} :=
    fun α => smul_partition_mem_zeroMoment_fixed (hL α) (hExtraDeterminedByT α) (s α)
  have hAFixedByXDouble : ∀ α, PrimeCoordinates.Invariant2 (X'' α) (a α) :=
    fun α => (stabilizer_fixed_closed_subcone _).1.smul _ _ (partitionElement_fixedByStabilizer ((hL α).of_determined (hXDoubleDeterminedByT α)))
  have hVFixedByX : ∀ α, PrimeCoordinates.Invariant2 (X α) (v α) :=
    fun α => ((stabilizer_fixed_closed_subcone _).1.smul _ _ (partitionElement_fixedByStabilizer ((hL α).of_determined (hExtraDeterminedByT α)))).mono (hBaseDetX α)
  have hVFixedByPair : ∀ α, PrimeCoordinates.Invariant2 (pair2 (X'' α) (Y₀ α)) (v α) :=
    fun α => ((stabilizer_fixed_closed_subcone _).1.smul _ _ (partitionElement_fixedByStabilizer ((hL α).of_determined (hExtraDeterminedByT α)))).mono (hExtraDeterminedByPair α)
  set ψ : (σ → A.M.F) → ℝ := fun x => (A.pl ℓ).b y ((A.pl ℓ).nu2 (coneSum Finset.univ x ⊞₂ r)) with hψ
  have s₁ := pairing_gain_sum_updates hI ℓ hFamilyIndep hPairIndep hr hr0 hy0 ha hAFixedByXDouble i₁ hCDeterminedByT s
  have hWeightedGramLower : -(Fintype.card σ * s₀ * o) ≤ ∑ α, (s α : ℝ) * pairing2 y (partitionValue A.toEquivariantModel (C α)) := by
    have h : ∀ α ∈ Finset.univ, -((s₀ : ℝ) * o) ≤ (s α : ℝ) * pairing2 y (partitionValue A.toEquivariantModel (C α)) := by
      intro α _
      have h₁ : (s α : ℝ) ≤ s₀ := hs α
      have h₂ : (0 : ℝ) ≤ s α := (s α).2
      nlinarith [ho α]
    have := Finset.sum_le_sum h
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    linarith
  set ac : σ → A.M.F := fun α => a α ⊞₂ s α • partitionValue A.toEquivariantModel (C α)
  set e : σ → A.M.F := fun α => v α ⊞₂ s α • partitionValue A.toEquivariantModel (Y' α)
  have hac : ∀ α, ac α = s α • partitionValue A.toEquivariantModel (pair2 (X'' α) (C α)) := fun α => by
    simp only [ac, a]
    rw [(partitionElement_pair_of_indep (hOneLeC10 α).symm).1, smul_box]
  have he : ∀ α, e α = s α • partitionValue A.toEquivariantModel (pair2 (baseVar4 α) (Y' α)) := fun α => by
    simp only [e, v]
    rw [(partitionElement_pair_of_indep ((hXIndepYPrime α).mono (hBaseDetX α) (Locality.factors_through_self _))).1, smul_box]
  have hK : ∀ α, IsBoxCone {z : A.M.F | z.mean2 = 0 ∧ PrimeCoordinates.Invariant2 (T α) z} := fun α => zeroMoment_fixed_closed _
  have hAcMemFixedZeroMoment : ∀ α, ac α ∈ {z : A.M.F | z.mean2 = 0 ∧ PrimeCoordinates.Invariant2 (T α) z} :=
    fun α => (hK α).box _ (ha α) _ (smul_partition_mem_zeroMoment_fixed (hL α) (hCDeterminedByT α) (s α))
  have hem : ∀ α, e α ∈ {z : A.M.F | z.mean2 = 0 ∧ PrimeCoordinates.Invariant2 (T α) z} :=
    fun α => (hK α).box _ (hVMemFixedZeroMoment α) _ (smul_partition_mem_zeroMoment_fixed (hL α) (hYPrimeDeterminedByT α) (s α))
  have hFixedZeroMomentImp : ∀ x : σ → A.M.F, (∀ α, x α ∈ {z : A.M.F | z.mean2 = 0 ∧ PrimeCoordinates.Invariant2 (T α) z}) →
      (coneSum Finset.univ x ⊞₂ r).mean2 = 0 := fun x hx => by
    rw [Filtration2.degree_box, (zeroMoment_fixed_closed (A := A) (fun ω α => T α ω)).coneSum (fun β _ =>
      ⟨(hx β).1, (hx β).2.mono fun ω ω' h => congrFun h β⟩) |>.1, hr0, add_zero]
  have hdist : dist (coneSum Finset.univ ac ⊞₂ r) (coneSum Finset.univ e ⊞₂ r) ≤ Fintype.card σ * s₀ * φ := by
    refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (dist_finset_box_sum_le_sum_dist _ _ _).trans ?_
    have h : ∀ α ∈ Finset.univ, dist (ac α) (e α) ≤ (s₀ : ℝ) * φ := by
      intro α _
      rw [hac, he, MetricCone.dist_smul_smul]
      have h₀ := dist_nonneg.trans (hφ α)
      exact mul_le_mul (hs α) (hφ α) dist_nonneg s₀.2
    refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have s₂ := abs_pairing_image_sub_le (A.pl ℓ) hy0 hy0 (hFixedZeroMomentImp ac hAcMemFixedZeroMoment) (hFixedZeroMomentImp e hem)
  rw [dist_self, zero_mul, add_zero] at s₂
  have hny : 0 ≤ norm2 y := dist_nonneg
  have s₂' : ψ ac - norm2 y * (Fintype.card σ * s₀ * φ) ≤ ψ e := by
    have := (abs_le.1 s₂).2
    nlinarith [mul_le_mul_of_nonneg_left hdist hny]
  have s₃ := pairing_le_sum_updates hI ℓ hFamilyIndep hPairIndep hr hr0 hy0 hVMemFixedZeroMoment hVFixedByX (fun α => Locality.nondegenerate_snd_of_pair (hXY α)) i₃ hYPrimeDeterminedByT
    (fun α => fixed_by_stabilizer_of_determined_by2 hy hXDeterminedByT α (Locality.factors_through_self _)) s
  have s₄ := pairing_gain_sum_updates hI ℓ hFamilyIndep hPairIndep hr hr0 hy0 hVMemFixedZeroMoment hVFixedByPair i₄ hRxDeterminedByT s
  have hWeightedGramRxZero : ∑ α, (s α : ℝ) * pairing2 y (partitionValue A.toEquivariantModel (Rx α)) = 0 := by
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [(gram_pair_of_indep_fixed (i₄ α).symm (fixed_by_stabilizer_of_determined_by2 hy hXDeterminedByT α (hXDeterminedByPair α))).2, mul_zero]
  have hVAddScaledRxEq : (fun α => v α ⊞₂ s α • partitionValue A.toEquivariantModel (Rx α)) =
      fun α => s α • partitionValue A.toEquivariantModel (pair2 (baseVar4 α) (Rx α)) := funext fun α => by
    simp only [v]
    rw [(partitionElement_pair_of_indep ((hPairIndepRx α).mono (hExtraDeterminedByPair α) (Locality.factors_through_self _))).1, smul_box]
  rw [hVAddScaledRxEq, hWeightedGramRxZero, add_zero] at s₄
  have hMixXDoubleEq : mixRows A.toEquivariantModel X'' s = coneSum Finset.univ a := rfl
  have hMixPairEq : mixRows A.toEquivariantModel (fun α => pair2 (baseVar4 α) (Rx α)) s =
      coneSum Finset.univ fun α => s α • partitionValue A.toEquivariantModel (pair2 (baseVar4 α) (Rx α)) := rfl
  rw [hMixXDoubleEq, hMixPairEq]
  change ψ a - _ - _ ≤ ψ (fun α => s α • partitionValue A.toEquivariantModel (pair2 (baseVar4 α) (Rx α)))
  have s₁' : ψ a + ∑ α, (s α : ℝ) * pairing2 y (partitionValue A.toEquivariantModel (C α)) ≤ ψ ac := s₁
  have hPsiELePsiV : ψ e ≤ ψ v := s₃
  linarith

end ZeroEstimates
