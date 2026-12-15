/- Reading edition
Establishes measurability, union and injectivity facts, splits partition elements into box
sums, and shows that for most good primes layered digit sums approximate partition
elements within T^(−c1).
-/

module

public import P.Zeta.O.OppositeCellStability
public import P.Zeta.R.ReweightedShearedBoxFamily
public import P.ZeroEstimates.P.PlainLimitApproximationDefinitions
public import P.ZeroEstimates.S.SplitVariableCongruenceBounds
public import P.ZeroEstimates.P.ProfileSplittingAndScaleEstimates
public import P.ZeroEstimates.R.ReducedPartitionGramLowerBounds
public import P.ZeroEstimates.F.FlatSubconeBoxSumCalculus
public import P.ZeroEstimates.L.LocalPairingLowerBoundInputs
public import P.Zeta.Z.ZeroExtensionOfProfileApproximations

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.DigitReduction3

open ZeroEstimates ZeroEstimates.Cone AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta ZetaTheory.IsAdmissibleZeta.GradedFamilies2

private theorem measure_mono6 {A B : SampleDomain → Prop} (h : ∀ o, A o → B o) : prob A ≤ prob B :=
  measureReal_mono fun o ho => h o ho

private theorem measure_exists_le_sum2 {ι : Type} [Fintype ι] (A : ι → SampleDomain → Prop) :
    prob (fun o => ∃ i, A i o) ≤ ∑ i, prob (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold prob
  rw [e]
  exact measureReal_biUnion_finset_le _ _

private theorem determinedBy_comp {Γ Δ : Type} (f : Γ → Δ) (Z : SampleDomain → Γ) : determinedBy (fun o => f (Z o)) Z :=
  fun ω ω' h => by simp only [h]

private theorem lowerIndex_injective {Pl Rest σ : Type} (e : PairDecomposition Pl Rest σ) : Function.Injective (lowerIndex e) := by
  rintro (a | a) (b | b) h <;> simp only [lowerIndex, Sum.elim_inl, Sum.elim_inr, PairDecomposition.lo] at h
  · have := e.injective h; simp only [Sum.inl.injEq, Prod.mk.injEq] at this; rw [this.1]
  · exact absurd (e.injective h) (by simp)
  · exact absurd (e.injective h) (by simp)
  · have := e.injective h; simp only [Sum.inr.injEq] at this; rw [this]

private theorem two_mul_mul_inv_pow_le_inv_pow {T : ℝ} (hT : 100 ≤ T) {k c : ℕ} (hKAddTwoLe : k + 2 ≤ c) :
    2 * T * (T ^ c)⁻¹ ≤ (T ^ k)⁻¹ := by
  have hOneLeT5 : 1 ≤ T := by linarith
  have hTPowCPos : 0 < T ^ c := by positivity
  have hTPowKPos : 0 < T ^ k := by positivity
  have hk : T ^ k * T ^ 2 ≤ T ^ c := by rw [← pow_add]; exact pow_le_pow_right₀ hOneLeT5 hKAddTwoLe
  rw [← div_eq_mul_inv, div_le_iff₀ hTPowCPos]
  calc 2 * T ≤ T ^ 2 := by nlinarith
    _ = (T ^ k)⁻¹ * (T ^ k * T ^ 2) := by field_simp
    _ ≤ (T ^ k)⁻¹ * T ^ c := mul_le_mul_of_nonneg_left hk (by positivity)

private theorem partition_eq_box_sum {K : Type} [Field K] (W : EquivariantModel K) {ι : Type} [Fintype ι] [DecidableEq ι]
    {m : ℕ} [NeZero m] {PointFamily : SampleDomain → ι → ZMod m} (hNondeg26 : Uniform2 PointFamily) :
    partitionValue W PointFamily = coneSum Finset.univ fun x => partitionValue W (fun o => PointFamily o x) := by
  obtain ⟨hu, hI⟩ := (nondegenerate_family_iff (E := fun x o => PointFamily o x)).1 hNondeg26
  have h := mix_rows_one_eq_partition_element W hI fun x => (hu x).1
  simp only [ZeroEstimates.mixRows, Pi.one_apply, one_smul] at h
  exact h.symm

private theorem dist_partition_error_le {K : Type} [Field K] (W : EquivariantModel K) {ι : Type} [Fintype ι] [DecidableEq ι]
    {N' q : ι → ℕ} [∀ x, NeZero (N' x)] [∀ x, NeZero (q x)] {m : ℕ} [NeZero m]
    {residueMaps : SampleDomain → ∀ x, ZMod (N' x)} {residueLifts : SampleDomain → ∀ x, ZMod (q x)} (hU : Uniform2 (pair2 residueMaps residueLifts))
    {PointFamily : SampleDomain → ι → ZMod m} (hNondeg26 : Uniform2 PointFamily) {τ : ℝ}
    (hE : ∀ x, prob (fun o => PointFamily o x ≠ ((residueLifts o x).val : ZMod m)) ≤ τ) (hm : ∀ x, m ≤ q x)
    (h₁ : ∑ x, (m : ℝ) / q x ≤ 1) (h₂ : ∑ x, (τ + (m : ℝ) / q x) ≤ 1) :
    ∃ fixedTerm : W.M.F, FixedByFiniteCoordStabilizer fixedTerm ∧ dist (partitionValue W (pair2 residueMaps residueLifts)) (partitionValue W PointFamily ⊞₂ fixedTerm) ≤
      2 * hKBound6 (∑ x, (m : ℝ) / q x) (Real.log (Fintype.card (∀ x, ZMod (q x)))) +
      2 * hKBound6 (∑ x, (τ + (m : ℝ) / q x)) (Real.log (Fintype.card (ι → ZMod m))) := by
  obtain ⟨hZNondeg, hBNondeg3, hUIndep⟩ := nondegenerate_pair_iff.1 hU
  obtain ⟨remPart, Qh, hSplitNondeg, hSplitIndep, hSplitFormula⟩ := exists_independent_residue_decoder (X := fun x o => residueLifts o x) hBNondeg3 hZNondeg.1 hUIndep.symm hm
  set F : SampleDomain → ι → ZMod m := fun o x => remPart x o with hFEq5
  set quotMap : SampleDomain → ∀ x, Fin (q x / m) := fun o x => Qh x o with hQFamilyDef
  let splitEquiv : (∀ x, ZMod m × Fin (q x / m)) ≃ (ι → ZMod m) × (∀ x, Fin (q x / m)) :=
    { toFun := fun f => (fun x => (f x).1, fun x => (f x).2)
      invFun := fun p x => (p.1 x, p.2 x)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hPairNondeg : Uniform2 (pair2 F quotMap) := Locality.nondegenerate_comp_equiv hSplitNondeg splitEquiv
  have hSplitRel := Split2.dist_partition_element_pair_le W hBNondeg3 hPairNondeg hSplitFormula h₁
  have hIndepPairFQ : Indep residueMaps (pair2 F quotMap) :=
    hSplitIndep.symm.mono (Locality.factors_through_self residueMaps) (fun ω ω' h => congrArg (fun t => (t.2.1, t.2.2)) h)
  have hIndepFQ : Indep F quotMap := (nondegenerate_pair_iff.1 hPairNondeg).2.2
  have hIndepFPair : Indep F (pair2 residueMaps quotMap) := (Indep.box_assoc2 hIndepPairFQ hIndepFQ).2
  have hIndepSplit : Indep residueMaps quotMap := hIndepPairFQ.mono (Locality.factors_through_self residueMaps) (Locality.snd_factors_through_pair F quotMap)
  have hLocPairQ : Loc (pair2 residueMaps quotMap) := (nondegenerate_pair_iff.2 ⟨hZNondeg, Locality.nondegenerate_snd_of_pair hPairNondeg, hIndepSplit⟩).1
  have e1 : partitionValue W (pair2 residueMaps residueLifts) = partitionValue W residueMaps ⊞₂ partitionValue W residueLifts := (partitionElement_pair_of_indep (W := W) hUIndep).1
  have e2 : partitionValue W residueMaps ⊞₂ partitionValue W (pair2 F quotMap) = partitionValue W F ⊞₂ partitionValue W (pair2 residueMaps quotMap) := by
    rw [← (partitionElement_pair_of_indep (W := W) hIndepPairFQ).1, ← (partitionElement_pair_of_indep (W := W) hIndepFPair).1]
    exact partitionElement_eq_of_refines (fun ω ω' h => congrArg (fun t => (t.2.1, (t.1, t.2.2))) h)
      (fun ω ω' h => congrArg (fun t => (t.2.1, (t.1, t.2.2))) h)
  have hFE : prob (fun o => F o ≠ PointFamily o) ≤ ∑ x, (τ + (m : ℝ) / q x) := by
    refine (measure_mono6 fun o ho => Function.ne_iff.1 ho).trans ((measure_exists_le_sum2 _).trans
      (Finset.sum_le_sum fun x _ => ?_))
    have a := Split2.mismatch_triangle (fun o => F o x) (fun o => ((residueLifts o x).val : ZMod m)) (fun o => PointFamily o x)
    have b : prob (fun o => F o x ≠ ((residueLifts o x).val : ZMod m)) ≤ (m : ℝ) / q x :=
      Split2.residue_mismatch_le (Z := residueLifts) (F := F) (Q := quotMap) hSplitFormula x
    have c := hE x
    linarith
  have hr : ∀ Y : SampleDomain → ι → ZMod m, (Set.range Y).ncard ≤ Fintype.card (ι → ZMod m) :=
    fun Y => (Set.ncard_le_card _).trans Nat.card_eq_fintype_card.le
  have hSumNonneg : 0 ≤ ∑ x, (τ + (m : ℝ) / q x) := le_trans (Locality.prob_nonneg _) hFE
  have hLocalStep := dist_partitionElement_le_of_prob_ne W (Locality.nondegenerate_fst_of_pair hPairNondeg).1 hNondeg26.1 (hr F) (hr PointFamily) hSumNonneg h₂ hFE
  refine ⟨partitionValue W (pair2 residueMaps quotMap), Invariant2.fixed_by_finite_coord_stabilizer (partitionElement_fixedByStabilizer (W := W) hLocPairQ) hLocPairQ, ?_⟩
  calc dist (partitionValue W (pair2 residueMaps residueLifts)) (partitionValue W PointFamily ⊞₂ partitionValue W (pair2 residueMaps quotMap))
      ≤ dist (partitionValue W (pair2 residueMaps residueLifts)) (partitionValue W residueMaps ⊞₂ partitionValue W (pair2 F quotMap)) +
        dist (partitionValue W residueMaps ⊞₂ partitionValue W (pair2 F quotMap)) (partitionValue W PointFamily ⊞₂ partitionValue W (pair2 residueMaps quotMap)) := dist_triangle _ _ _
    _ ≤ (dist (partitionValue W residueMaps) (partitionValue W residueMaps) + dist (partitionValue W residueLifts) (partitionValue W (pair2 F quotMap))) +
        (dist (partitionValue W F) (partitionValue W PointFamily) + dist (partitionValue W (pair2 residueMaps quotMap)) (partitionValue W (pair2 residueMaps quotMap))) := by
        refine add_le_add ?_ ?_
        · rw [e1]; exact dist_box_eq_of_compatible _ _ _ _
        · rw [e2]; exact dist_box_eq_of_compatible _ _ _ _
    _ ≤ _ := by simp only [dist_self, zero_add, add_zero]; exact add_le_add hSplitRel hLocalStep

open Classical in
theorem most_primes_digit_approx (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (B' : SampleDomain → Box Q) (Z : SampleDomain → Box N), Uniform2 (pair2 B' Z) →
      sc.ω.ForMostGoodPrimes (sc.T ^ c₁)⁻¹ fun P => ∀ (hPrimeGeSeven : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime],
        ∀ E : σ → SampleDomain → ZMod ((P : ℕ) ^ sc.n), Bounds5 sc.τ E (fun α => lift2 fun o => liftAdd (B' o) (Z o) α) →
          ∃ fixedTerm : (w.core P).W'.M.F, FixedByFiniteCoordStabilizer fixedTerm ∧
            dist (w.A.restrictValue P (partitionValue w.A.toEquivariantModel (restrictLower e Z) ⊞₂ partitionValue w.A.toEquivariantModel (restrictLower e B')))
              ((w.core P).shiftIncrement (coneSum Finset.univ (Sum.elim
                (fun π => layeredDigitSum (w.sys P hPrimeGeSeven) sc.n (prefixProfile sc.n fun _ => 1) (E (e.lo π)))
                (fun i => layeredDigitSum (w.sys P hPrimeGeSeven) sc.n (prefixProfile sc.n fun _ => 1) (E (e (Sum.inr i))))) ⊞₂ fixedTerm)) ≤
              (sc.T ^ c₁)⁻¹ := by
  refine ⟨19 * (c₁ + 1) + 2, ?_⟩
  intro c hc w sc g hGSpec hGCond Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ H hcs B' Z hU
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : 0 < sc.T := by linarith
  have hOneLeT5 : 1 ≤ sc.T := by linarith
  have hinj := lowerIndex_injective e
  set boxMap : SampleDomain → Box Q := fun o => liftAdd (B' o) (Z o) with hMatVec
  let eqv : (Box Q × Box N) ≃ (Box Q × Box N) :=
    { toFun := fun V => (liftAdd V.1 V.2, V.2)
      invFun := fun V => (fun α => V.1 α - ((V.2 α).val : ZMod (Q α)), V.2)
      left_inv := fun V => Prod.ext (funext fun α => by simp [liftAdd]) rfl
      right_inv := fun V => Prod.ext (funext fun α => by simp [liftAdd]) rfl }
  have hBoxZNondeg : Uniform2 (pair2 boxMap Z) := Locality.nondegenerate_comp_equiv hU eqv
  obtain ⟨-, hZNondeg, hUIndep2⟩ := nondegenerate_pair_iff.1 hU
  obtain ⟨hBNondeg3, -, hBoxZIndep⟩ := nondegenerate_pair_iff.1 hBoxZNondeg
  have hGridZNondeg : Uniform2 (restrictLower e Z) := GridApproximation.ProfileZeroExtension.nondegenerate_of_injective_reindex N (lowerIndex e) hinj (fun β o => Z o β) hZNondeg
  have hGridBoxNondeg : Uniform2 (restrictLower e boxMap) := GridApproximation.ProfileZeroExtension.nondegenerate_of_injective_reindex Q (lowerIndex e) hinj (fun β o => boxMap o β) hBNondeg3
  have hIndepZBPrime : Indep (restrictLower e Z) (restrictLower e B') :=
    hUIndep2.symm.mono (fun ω ω' h => congrArg (fun z x => z (lowerIndex e x)) h)
      (fun ω ω' h => congrArg (fun z x => z (lowerIndex e x)) h)
  have hIndepZAux : Indep (restrictLower e Z) (restrictLower e boxMap) :=
    hBoxZIndep.symm.mono (fun ω ω' h => congrArg (fun z x => z (lowerIndex e x)) h)
      (fun ω ω' h => congrArg (fun z x => z (lowerIndex e x)) h)
  have hGridPairNondeg : Uniform2 (pair2 (restrictLower e Z) (restrictLower e boxMap)) := nondegenerate_pair_iff.2 ⟨hGridZNondeg, hGridBoxNondeg, hIndepZAux⟩
  have hPartAddEq : partitionValue w.A.toEquivariantModel (restrictLower e Z) ⊞₂ partitionValue w.A.toEquivariantModel (restrictLower e B') =
      partitionValue w.A.toEquivariantModel (pair2 (restrictLower e Z) (restrictLower e boxMap)) := by
    rw [← (partitionElement_pair_of_indep (W := w.A.toEquivariantModel) hIndepZBPrime).1]
    refine partitionElement_eq_of_refines ?_ ?_
    · intro ω ω' h
      simp only [pair2, Prod.mk.injEq] at h ⊢
      refine ⟨h.1, funext fun x => ?_⟩
      have e1 := congrFun h.1 x
      have e2 := congrFun h.2 x
      simp only [restrictLower, hMatVec, liftAdd] at e1 e2 ⊢
      rw [e1] at e2
      exact add_right_cancel e2
    · intro ω ω' h
      simp only [pair2, Prod.mk.injEq] at h ⊢
      refine ⟨h.1, funext fun x => ?_⟩
      have e1 := congrFun h.1 x
      have e2 := congrFun h.2 x
      simp only [restrictLower, hMatVec, liftAdd] at e1 e2 ⊢
      rw [e1, e2]
  have hCardLeT : (Fintype.card (Pl ⊕ Rest) : ℝ) ≤ sc.T := by
    have h1 : Fintype.card (Pl ⊕ Rest) ≤ Fintype.card σ := Fintype.card_le_of_injective _ hinj
    have h2 : (Fintype.card σ : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) := hcs.card_le
    have h3 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
      calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
        _ = sc.T := Real.rpow_one _
    calc (Fintype.card (Pl ⊕ Rest) : ℝ) ≤ Fintype.card σ := by exact_mod_cast h1
      _ ≤ sc.T := h2.trans h3
  have hTauLeInvTPow : sc.τ ≤ (sc.T ^ c)⁻¹ := by
    have he0 := sc.tPowInvPos
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self he0.le hOneLeT5
    have h2 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one hTPos]; linarith [sc.power_bound, (div_le_one hTPos).mpr (show (1 : ℝ) ≤ sc.T from hOneLeT5)]
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    have h3 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one h0 h2 (by norm_num)
    linarith [sc.tauBound2, hGSpec.1.1]
  have hTPowLeBetaTPow : sc.T ^ c ≤ (g.β * sc.T) ^ c := by
    have hOneLeBeta : 1 ≤ g.β := le_trans (one_le_pow₀ hOneLeT5) hGSpec.2.2.2.1
    exact pow_le_pow_left₀ hTPos.le (by nlinarith) c
  have hTPowBound := two_mul_mul_inv_pow_le_inv_pow hT (show 19 * (c₁ + 1) + 2 ≤ c by omega)
  have hInvTPowLeOne : (sc.T ^ (19 * (c₁ + 1)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeT5)
  have hInvTPowNonneg : 0 ≤ (sc.T ^ c)⁻¹ := by positivity
  refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.for_most_good_primes_of_forall_mem sc.ω fun P hP => hP) (by positivity) fun P hP _ => ?_
  intro hPrimeGeSeven _ E hE
  have hPBounds := sc.bounded2 P hP
  have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.prop.pos
  have hPPowLeYPow : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0.le hPBounds.2 _
  have hPPowLeInvTQ : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ (sc.T ^ c)⁻¹ * Q α := by
    intro α
    have hQ := hcs.alphaBound2 α
    calc (((P : ℕ) ^ sc.n : ℕ) : ℝ) = ((P : ℕ) : ℝ) ^ sc.n := by push_cast; ring
      _ ≤ sc.Y ^ sc.n := hPPowLeYPow
      _ = (sc.T ^ c)⁻¹ * (sc.Y ^ sc.n * sc.T ^ c) := by field_simp
      _ ≤ (sc.T ^ c)⁻¹ * (sc.Y ^ sc.n * (g.β * sc.T) ^ c) := by
          have : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) hPPowLeYPow
          gcongr
      _ ≤ (sc.T ^ c)⁻¹ * Q α := by gcongr
  have hPPowDivQLe : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / Q α ≤ (sc.T ^ c)⁻¹ := fun α => by
    rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α)))]
    exact hPPowLeInvTQ α
  have hPPowLeQ : ∀ α, (P : ℕ) ^ sc.n ≤ Q α := fun α => by
    have h1 : (sc.T ^ c)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeT5)
    have hQNonneg : (0 : ℝ) ≤ Q α := Nat.cast_nonneg _
    have h2 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ Q α := by nlinarith [hPPowLeInvTQ α]
    exact_mod_cast h2
  have hSumPPowDivQLe : ∑ x : Pl ⊕ Rest, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / Q (lowerIndex e x) ≤ sc.T * (sc.T ^ c)⁻¹ := by
    calc _ ≤ ∑ _x : Pl ⊕ Rest, (sc.T ^ c)⁻¹ := Finset.sum_le_sum fun x _ => hPPowDivQLe _
      _ = Fintype.card (Pl ⊕ Rest) * (sc.T ^ c)⁻¹ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T * (sc.T ^ c)⁻¹ := mul_le_mul_of_nonneg_right hCardLeT hInvTPowNonneg
  have hSumTauDivQLe : ∑ x : Pl ⊕ Rest, (sc.τ + (((P : ℕ) ^ sc.n : ℕ) : ℝ) / Q (lowerIndex e x)) ≤
      2 * sc.T * (sc.T ^ c)⁻¹ := by
    calc _ ≤ ∑ _x : Pl ⊕ Rest, 2 * (sc.T ^ c)⁻¹ := Finset.sum_le_sum fun x _ => by linarith [hPPowDivQLe (lowerIndex e x)]
      _ = Fintype.card (Pl ⊕ Rest) * (2 * (sc.T ^ c)⁻¹) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T * (2 * (sc.T ^ c)⁻¹) := mul_le_mul_of_nonneg_right hCardLeT (by positivity)
      _ = 2 * sc.T * (sc.T ^ c)⁻¹ := by ring
  have hs1 : sc.T * (sc.T ^ c)⁻¹ ≤ 2 * sc.T * (sc.T ^ c)⁻¹ := by nlinarith
  have hEFirst := (nondegenerate_family_iff.1 hE.1).1
  have hNondeg26 : Uniform2 (fun o x => E (lowerIndex e x) o) :=
    GridApproximation.ProfileZeroExtension.nondegenerate_of_injective_reindex (fun _ => (P : ℕ) ^ sc.n) (lowerIndex e) hinj E hE.1
  have hNeqProp : ∀ x, prob (fun o => (fun o x => E (lowerIndex e x) o) o x ≠
      ((restrictLower e boxMap o x).val : ZMod ((P : ℕ) ^ sc.n))) ≤ sc.τ := by
    intro x
    refine le_trans (measure_mono6 ?_) (hE.2 (lowerIndex e x))
    intro o ho he
    apply ho
    show E (lowerIndex e x) o = _
    rw [he]
    exact Int.cast_natCast _
  obtain ⟨fixedTerm, hWitnessProp, hdist⟩ := dist_partition_error_le (w.core P).W' hGridPairNondeg hNondeg26 hNeqProp (fun x => hPPowLeQ _)
    (hSumPPowDivQLe.trans (hs1.trans (hTPowBound.trans hInvTPowLeOne))) (hSumTauDivQLe.trans (hTPowBound.trans hInvTPowLeOne))
  refine ⟨fixedTerm, hWitnessProp, ?_⟩
  rw [hPartAddEq, ZeroEstimates.DeterminedBy.reduce_partitionElement2 w P hGridPairNondeg.1, ← (w.core P).pushforward_partitionElement hGridPairNondeg.1, (w.core P).isometry_pushforward.dist_eq]
  have hBoxSumElim : coneSum Finset.univ (Sum.elim
      (fun π => layeredDigitSum (w.sys P hPrimeGeSeven) sc.n (prefixProfile sc.n fun _ => 1) (E (e.lo π)))
      (fun i => layeredDigitSum (w.sys P hPrimeGeSeven) sc.n (prefixProfile sc.n fun _ => 1) (E (e (Sum.inr i))))) =
      partitionValue (w.core P).W' (fun o x => E (lowerIndex e x) o) := by
    rw [partition_eq_box_sum _ hNondeg26]
    congr 1
    funext x
    rcases x with π | i
    · simp only [Sum.elim_inl]
      rw [← ZeroEstimates.PairingLowerBounds.smul_partition_eq_layered (w.sys P hPrimeGeSeven) w.uniform_zilber_pink_of_reduction (hEFirst (e.lo π)) 1, one_smul]; rfl
    · simp only [Sum.elim_inr]
      rw [← ZeroEstimates.PairingLowerBounds.smul_partition_eq_layered (w.sys P hPrimeGeSeven) w.uniform_zilber_pink_of_reduction (hEFirst (e (Sum.inr i))) 1, one_smul]; rfl
  rw [hBoxSumElim]
  refine hdist.trans ?_
  have hHundredLeTPow : (100 : ℝ) ≤ sc.T ^ (c₁ + 1) := le_trans hT (le_self_pow₀ hOneLeT5 (by omega))
  have hTS : sc.T ≤ sc.T ^ (c₁ + 1) := le_self_pow₀ hOneLeT5 (by omega)
  have hS0 : 0 < sc.T ^ (c₁ + 1) := by positivity
  have hInvTPowEq : (sc.T ^ (c₁ + 1))⁻¹ ^ 19 = (sc.T ^ (19 * (c₁ + 1)))⁻¹ := by
    rw [inv_pow, ← pow_mul, mul_comm]
  have hTSqLeTPowSq : sc.T ^ 2 ≤ (sc.T ^ (c₁ + 1)) ^ 2 := pow_le_pow_left₀ hTPos.le hTS 2
  have hSplitBoxProp := (Split2.entropy_card_log_le hGridBoxNondeg hTPos.le (fun x => (hcs.hLogQLe6 _).trans (by linarith)) hCardLeT).2
  have hLogPPowLeT : Real.log ((((P : ℕ) ^ sc.n : ℕ) : ℝ)) ≤ sc.T := by
    rw [Nat.cast_pow, Real.log_pow]
    exact le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 hPBounds.2) (Nat.cast_nonneg _)) sc.depthBound2
  have hSplitUniformProp := (Split2.entropy_card_log_le (q := fun _ : Pl ⊕ Rest => (P : ℕ) ^ sc.n) hNondeg26 hTPos.le (fun _ => hLogPPowLeT) hCardLeT).2
  have hSplitSumProp2 := Split2.two_aux_le_inv_pow_six hHundredLeTPow (Finset.sum_nonneg fun x _ => by positivity)
    (hSumPPowDivQLe.trans (hs1.trans (hTPowBound.trans hInvTPowEq.symm.le))) (Real.log_natCast_nonneg _) (hSplitBoxProp.trans hTSqLeTPowSq)
  have hSplitSumProp := Split2.two_aux_le_inv_pow_six hHundredLeTPow (Finset.sum_nonneg fun x _ => by have := sc.tauPos; positivity)
    (hSumTauDivQLe.trans (hTPowBound.trans hInvTPowEq.symm.le)) (Real.log_natCast_nonneg _) (hSplitUniformProp.trans hTSqLeTPowSq)
  have hInvTSuccLe : (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ / 100 := by
    rw [pow_succ, mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hT) (by positivity)
  have hInvTPowSixLe : (sc.T ^ (c₁ + 1))⁻¹ ^ 6 ≤ (sc.T ^ (c₁ + 1))⁻¹ :=
    pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
  have hc0 : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
  calc _ ≤ (sc.T ^ (c₁ + 1))⁻¹ ^ 6 + (sc.T ^ (c₁ + 1))⁻¹ ^ 6 := add_le_add hSplitSumProp2 hSplitSumProp
    _ ≤ (sc.T ^ c₁)⁻¹ := by linarith

end ZetaTheory.IsAdmissibleZeta.DigitReduction3
