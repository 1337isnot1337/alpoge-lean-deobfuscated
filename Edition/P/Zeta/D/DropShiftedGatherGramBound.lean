/- Reading edition
Proves a single-index splitting identity for family gathers, bounds the log cardinality of
low-digit tuples, and reduces the digit-lifted Gram pairing to the low-digit partition
element plus an inverse power error.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.F.FlatBoxSumMetricIdentities
public import P.Zeta.F.FlatBoxSumDecomposition
public import P.Zeta.H.HeightApproximationModulusSelection
public import P.Zeta.D.DigitEquivalenceAndHighDigitReplacement
public import P.PrimeCoordinates.F.FixedProjectionsAndAckermannDistanceBounds
public import P.Auxiliary.F.FiniteBoxSumsAndGramPairings

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DigitDecoupling
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem fixed_by_stabilizer_finset_box_sum7 (E : ZeroDensityData2 L) {Γ : Type} {Z : SampleDomain → Γ} {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F)
    (hu : ∀ i, Invariant2 Z (u i)) : Invariant2 Z (coneSum s u) := by
  suffices h : ∀ l : List σ, Invariant2 Z ((l.map u).foldr (· ⊞₂ ·) 0) from h s.toList
  intro l
  induction l with
  | nil => exact fun g _ => action_zero g
  | cons x l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact TowerApproximation.fixed_box (hu x) ih

theorem family_gather_split_at (E : ZeroDensityData2 L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → GaloisWeightFamily L)
    (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, SampleDomain → ResidueVector E.w.D (q z)) (hIndexJ : E.jointlyNondegenerate X)
    (ha : ∀ z, E.SizeParams m (a z) (q z)) (x : ι) :
    E.combinedOutput a q X = E.ℛ.evalOrZero (a x) (q x) (X x) ⊞₂
      E.combinedOutput (fun z : {z // z ≠ x} => a z.1) (fun z => q z.1) (fun z => X z.1) := by
  have hXNondeg : ∀ z, Uniform2 (X z) := fun z => ((nondegenerate_family_iff (E := X)).1 hIndexJ).1 z
  have hT : ∀ z, ShiftChainCondition E.w E.sc E.depth6 E.B m (a z) :=
    fun z => ⟨(ha z).1, (ha z).2.1, E.g, E.width_params_exist, E.hAdmit, (ha z).2.2.2.1⟩
  set y : ι → E.w.W.M.F := fun z => E.ℛ.evalOrZero (a z) (q z) (X z) with hy
  have hN : ∀ z, InFixedPolar (y z) := fun z => E.ℛ.outputNode (X z) (hT z) (ha z).2.2.2.2 (hXNondeg z)
  have hF : ∀ z, Invariant2 (X z) (y z) := fun z => E.ℛ.fix (X z) (hT z) (ha z).2.2.2.2 (hXNondeg z)
  let e : Option {z // z ≠ x} ≃ ι := Equiv.optionSubtypeNe x
  have hReindexedXNondeg : Uniform2 (fun o (i : Option {z // z ≠ x}) => X (e i) o) :=
    Locality.nondegenerate_comp_equiv hIndexJ (Equiv.piCongrLeft (fun z => ResidueVector E.w.D (q z)) e).symm
  have h1 := ZetaTheory.RealizationSystem.finset_box_sum_reindex_of_flat hIndexJ y hN hF e
  have h2 := ZetaTheory.RealizationSystem.finset_box_sum_option_of_flat hReindexedXNondeg (y ∘ e) (fun i => hN (e i)) (fun i => hF (e i))
  unfold ZeroDensityData2.combinedOutput
  rw [← h1, h2]
  rfl

theorem log_card_copy_sum_family_le (E : ZeroDensityData2 L) {ι : Type} [Fintype ι] [DecidableEq ι] (κ r : ℕ) (hι : (Fintype.card ι : ℝ) ≤ E.Z ^ κ)
    (hr : (r : ℝ) ≤ E.Z ^ 3) : Real.log (Fintype.card (ι → ResidueVector E.w.D (E.P ^ r))) ≤ E.Z ^ (κ + 5) := by
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hD : Nonempty E.w.D := E.w.ω.index_nonempty
  have hP2 : (2 : ℝ) ≤ E.P := by exact_mod_cast E.p.1.P.prop.two_le
  have hPowLeZ : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
  have hP : (E.P : ℝ) ≤ E.Z := (le_self_pow₀ (by linarith) Fintype.card_ne_zero).trans hPowLeZ
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h2 : (Fintype.card E.w.D : ℝ) < 2 ^ Fintype.card E.w.D := by
      exact_mod_cast Nat.lt_two_pow_self
    have h3 : (2 : ℝ) ^ Fintype.card E.w.D ≤ (E.P : ℝ) ^ Fintype.card E.w.D :=
      pow_le_pow_left₀ (by norm_num) hP2 _
    linarith
  have hLogPLeZ : Real.log E.P ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hcard : (Fintype.card (ι → ResidueVector E.w.D (E.P ^ r)) : ℝ) =
      ((E.P : ℝ) ^ r) ^ (Fintype.card E.w.D * Fintype.card ι) := by
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, ← pow_mul]
    push_cast
    ring
  rw [hcard, Real.log_pow, Real.log_pow]
  have hLogPNonneg : 0 ≤ Real.log E.P := Real.log_nonneg (by linarith)
  have hZPos : 0 ≤ E.Z := by linarith
  calc ((Fintype.card E.w.D * Fintype.card ι : ℕ) : ℝ) * (r * Real.log E.P)
      = (Fintype.card ι : ℝ) * ((Fintype.card E.w.D : ℝ) * ((r : ℝ) * Real.log E.P)) := by push_cast; ring
    _ ≤ E.Z ^ κ * (E.Z * (E.Z ^ 3 * E.Z)) := by
        gcongr
    _ = E.Z ^ (κ + 5) := by ring

theorem gram_le_partition_digit_lift : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → GaloisWeightFamily L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) (D : ∀ i, SampleDomain → ResidueVector E.w.D (E.P ^ r))
      (H : ∀ i, SampleDomain → ResidueVector E.w.D (E.complementModulus r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.SizeParams m (b i) (q i)) → (∀ i, E.SizeParams m (c i) (q i)) →
      (∀ i, E.AdmissibleModulus m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      Uniform2 (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      pairing2 (E.S.reduce2 (E.combinedOutput b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ partitionValue E.w.W (fun ω (i : ι) => D i ω))) (E.S.reduce2 (E.combinedOutput c (fun _ => E.top) (fun i => E.liftWithHighMod r (D i) (H i) E.top))) ≤ pairing2 (E.S.reduce2 (partitionValue E.w.W (fun ω (i : ι) => D i ω))) (E.S.reduce2 (E.combinedOutput c (fun _ => E.top) (fun i => E.liftWithHighMod r (D i) (H i) E.top))) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hST⟩ := ZeroDensityData2.gram_box_gather_le_gram_add_inv_pow (L := L) (k + κ)
  obtain ⟨c₂, hTS⟩ := ZeroDensityData2.isFlatAt_boxSum_gather_partition (L := L) (κ + 5)
  obtain ⟨c₃, hThirdEstimate⟩ := StageChainGram.admissible_extension_of_height_approximation (L := L)
  obtain ⟨c₄, hFourthEstimate⟩ := ExistenceBounds.nondegenerate_assembled_copy (L := L)
  refine ⟨max (max c₁ c₂) (max c₃ c₄), ?_⟩
  intro E hE ι _ _ m r b c q _ X D H hι hr hb hc hq2 htop hU
  haveI : E.w.W.IsDense := Ext.isDense E.w.toExt
  have hBoundsFirst : E.withinBounds c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have hBoundsSecond : E.withinBounds c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have hBoundsThird : E.withinBounds c₃ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have hWithinFinalBound : E.withinBounds c₄ := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hZPos : (0 : ℝ) < E.Z := by linarith
  have hCardLeZPow : (Fintype.card ι : ℝ) ≤ E.Z ^ (κ + 5) :=
    hι.trans (pow_le_pow_right₀ hOneLeZ (by omega))
  have hε : (0 : ℝ) ≤ (E.Z ^ (k + κ))⁻¹ := by positivity
  set pairMap : SampleDomain → (ι → ResidueVector E.w.D (E.P ^ r)) × (ι → ResidueVector E.w.D (E.complementModulus r)) :=
    fun ω => ((fun i => D i ω), (fun i => H i ω)) with hDProp
  obtain ⟨hLeftNondeg, hRightPairNondeg, hOuterIndep⟩ := nondegenerate_pair_iff.1 hU
  obtain ⟨hInnerLeftNondeg, hInnerRightNondeg, hInnerIndep⟩ := nondegenerate_pair_iff.1 hRightPairNondeg
  have hU' : Uniform2 (fun ω => ((fun i => fun j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))), pairMap ω)) := by
    let e : ((∀ i, ResidueVector E.w.D (q i)) × (ι → ResidueVector E.w.D (E.P ^ r)) × (ι → ResidueVector E.w.D (E.complementModulus r))) ≃
        ((∀ i, ResidueVector E.w.D (q i)) × (ι → ResidueVector E.w.D (E.P ^ r)) × (ι → ResidueVector E.w.D (E.complementModulus r))) :=
      { toFun := fun p => (fun i j => p.1 i j - (((p.2.1 i j).val : ℕ) : ZMod (q i)), p.2)
        invFun := fun p => (fun i j => p.1 i j + (((p.2.1 i j).val : ℕ) : ZMod (q i)), p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    exact Locality.nondegenerate_comp_equiv hU e
  have hRLeCeilZPow : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have : (r : ℝ) ≤ E.Z ^ 5 := hr.trans (pow_le_pow_right₀ hOneLeZ (by norm_num))
    exact_mod_cast this.trans (Nat.le_ceil _)
  have hFamilyNondeg : ∀ i, Uniform2 (E.liftWithHighMod r (D i) (H i) E.top) := by
    intro i
    refine hFourthEstimate E hWithinFinalBound r (D i) (H i) hr (nondegenerate_pair_iff.2 ⟨((nondegenerate_family_iff (E := D)).1 hInnerLeftNondeg).1 i,
      ((nondegenerate_family_iff (E := H)).1 hInnerRightNondeg).1 i, ?_⟩)
    exact hInnerIndep.mono (fun o o' h => congrFun h i) (fun o o' h => congrFun h i)
  have hSizeParams : ∀ i, E.SizeParams m (c i) E.top := by
    intro i
    obtain ⟨h1, h2, h3, hSizeBound, -⟩ := hc i
    have hOneLeUpsilon : (1 : ℝ) ≤ E.Υ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    have hQLeTop : q i ≤ E.top :=
      (Nat.le_mul_of_pos_right (q i) (Nat.pos_of_ne_zero (NeZero.ne E.Υ))).trans (htop i)
    have hq : (q i : ℝ) ≤ E.top := by exact_mod_cast hQLeTop
    obtain ⟨s1, s2, -⟩ := hq2 i
    have hTopParams : E.AdmissibleModulus m r E.top := ⟨s1.trans hq, s2.trans hQLeTop, Or.inr rfl⟩
    exact ⟨h1, h2, h3, hSizeBound, hThirdEstimate E hBoundsThird m r E.top h1 h3 h2 hr hTopParams⟩
  have hCShiftChain : ∀ i, ShiftChainCondition E.w E.sc E.depth6 E.B m (c i) :=
    fun i => ⟨(hc i).1, (hc i).2.1, E.g, E.width_params_exist, E.hAdmit, (hc i).2.2.2.1⟩
  set v := E.combinedOutput c (fun _ => E.top) (fun i => E.liftWithHighMod r (D i) (H i) E.top) with hWitness
  have hVFixed2 : Invariant2 pairMap v := by
    refine fixed_by_stabilizer_finset_box_sum7 E _ _ fun i => ?_
    refine (E.ℛ.fix _ (hCShiftChain i) (hSizeParams i).2.2.2.2 (hFamilyNondeg i)).mono ?_
    intro o o' h
    have hD : D i o = D i o' := congrFun (congrArg Prod.fst h) i
    have hH : H i o = H i o' := congrFun (congrArg Prod.snd h) i
    show E.liftWithHighMod r (D i) (H i) E.top o = E.liftWithHighMod r (D i) (H i) E.top o'
    unfold ZeroDensityData2.liftWithHighMod ZeroDensityData2.upper_companion
    simp only [Quantitative2.Setup2.galoisIntegerLift, hD, hH]
  have hVFlat : E.IsFlatAt v := by
    have ht := hTS E hBoundsSecond (μ := Empty) m c (fun _ => E.top) (fun i => E.liftWithHighMod r (D i) (H i) E.top)
      (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0) hCardLeZPow (by simp; positivity) hSizeParams hFamilyNondeg
      (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
    have h0 : ∀ u : Empty → E.w.W.M.F, coneSum Finset.univ u = 0 := fun u => by simp [coneSum]
    simp only [one_smul, h0, MetricCone.box_zero] at ht
    exact ht
  set dataMap := partitionValue E.w.W (fun ω (i : ι) => D i ω) with hRefinement
  have hDataFixed : Invariant2 pairMap dataMap := (partitionElement_fixedByStabilizer hInnerLeftNondeg.1).mono (fun o o' h => congrArg Prod.fst h)
  have hDataInFixedPolar : InFixedPolar dataMap := polar_partitionElement hInnerLeftNondeg.1
  suffices Hyp : ∀ n : ℕ, ∀ {ν' : Type} [Fintype ν'] [DecidableEq ν'] (a' : ν' → GaloisWeightFamily L) (q' : ν' → ℕ)
      [∀ i, NeZero (q' i)] (X'' : ∀ i, SampleDomain → ResidueVector E.w.D (q' i)), Fintype.card ν' ≤ n →
      (Fintype.card ν' : ℝ) ≤ E.Z ^ κ → (∀ i, E.SizeParams m (a' i) (q' i)) →
      Uniform2 (fun ω => ((fun i => X'' i ω), pairMap ω)) →
      pairing2 (E.S.reduce2 (E.combinedOutput a' q' X'' ⊞₂ dataMap)) (E.S.reduce2 v) ≤
        pairing2 (E.S.reduce2 dataMap) (E.S.reduce2 v) + (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ by
    have h := Hyp _ b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) le_rfl hι hb hU'
    have h2 : (Fintype.card ι : ℝ) * (E.Z ^ (k + κ))⁻¹ ≤ E.Z ^ κ * (E.Z ^ (k + κ))⁻¹ :=
      mul_le_mul_of_nonneg_right hι hε
    have h3 : E.Z ^ κ * (E.Z ^ (k + κ))⁻¹ = (E.Z ^ k)⁻¹ := by
      rw [show k + κ = κ + k by ring, pow_add, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hZPos.ne'), one_mul]
    linarith
  intro n
  induction n with
  | zero =>
    intro ν' _ _ a' q' _ X'' hcd _ _ _
    have h0 : Fintype.card ν' = 0 := Nat.le_zero.mp hcd
    haveI : IsEmpty ν' := Fintype.card_eq_zero_iff.mp h0
    have hs : E.combinedOutput a' q' X'' = 0 := by
      unfold ZeroDensityData2.combinedOutput
      simp [coneSum]
    rw [hs, MetricCone.zero_box, h0, Nat.cast_zero, zero_mul, add_zero]
  | succ n ih =>
    intro ν' _ _ a' q' _ X'' hcd hν' hF hFamilyNondeg2
    rcases isEmpty_or_nonempty ν' with hem | hNonzero
    · exact ih a' q' X'' (by rw [Fintype.card_eq_zero]; exact Nat.zero_le _) hν' hF hFamilyNondeg2
    obtain ⟨x⟩ := hNonzero
    have hIndexJ : E.jointlyNondegenerate X'' := Locality.nondegenerate_fst_of_pair (E := fun ω i => X'' i ω) (E' := pairMap) hFamilyNondeg2
    have hAtX := family_gather_split_at E m a' q' X'' hIndexJ hF x
    let T' : SampleDomain → (∀ z : {z // z ≠ x}, ResidueVector E.w.D (q' z.1)) × _ := fun ω => ((fun z => X'' z.1 ω), pairMap ω)
    have hP : Uniform2 (fun ω => (X'' x ω, T' ω)) :=
      Locality.nondegenerate_comp_equiv hFamilyNondeg2 ((Equiv.prodCongr (Equiv.piSplitAt x (fun z => ResidueVector E.w.D (q' z)))
        (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))
    have hReducedPairNondeg : Uniform2 (fun ω => ((fun z : {z // z ≠ x} => X'' z.1 ω), pairMap ω)) :=
      Locality.nondegenerate_snd_of_pair (E := X'' x) (E' := T') hP
    have hJs : E.jointlyNondegenerate (fun z : {z // z ≠ x} => X'' z.1) :=
      Locality.nondegenerate_fst_of_pair (E := fun ω (z : {z // z ≠ x}) => X'' z.1 ω) (E' := pairMap) hReducedPairNondeg
    have hXs : ∀ z : {z // z ≠ x}, Uniform2 (X'' z.1) :=
      fun z => ((nondegenerate_family_iff (E := fun z : {z // z ≠ x} => X'' z.1)).1 hJs).1 z
    have hcard : Fintype.card {z // z ≠ x} + 1 = Fintype.card ν' := by
      rw [← Fintype.card_option]
      exact Fintype.card_congr (Equiv.optionSubtypeNe x)
    have hcs : (Fintype.card {z // z ≠ x} : ℝ) ≤ E.Z ^ κ :=
      le_trans (by exact_mod_cast (by omega : Fintype.card {z // z ≠ x} ≤ Fintype.card ν')) hν'
    have hReducedInduction := ih (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1) (fun z => X'' z.1) (by omega) hcs
      (fun z => hF z.1) hReducedPairNondeg
    have hT : ∀ z, ShiftChainCondition E.w E.sc E.depth6 E.B m (a' z) :=
      fun z => ⟨(hF z).1, (hF z).2.1, E.g, E.width_params_exist, E.hAdmit, (hF z).2.2.2.1⟩
    set reducedSum := E.combinedOutput (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1) (fun z => X'' z.1) with hRest
    have hReducedSumFixed : Invariant2 T' reducedSum :=
      (ZetaTheory.RealizationSystem.fixed_by_stabilizer_finset_box_sum4 hJs _
        (fun z => E.ℛ.outputNode (X'' z.1) (hT z.1) (hF z.1).2.2.2.2 (hXs z))
        (fun z => E.ℛ.fix (X'' z.1) (hT z.1) (hF z.1).2.2.2.2 (hXs z))).mono
        (fun o o' h => congrArg Prod.fst h)
    have hDataFixedByPair : Invariant2 T' dataMap := hDataFixed.mono (fun o o' h => congrArg Prod.snd h)
    have hVFixed : Invariant2 T' v := hVFixed2.mono (fun o o' h => congrArg Prod.snd h)
    have hXAtXNondeg : Uniform2 (X'' x) := ((nondegenerate_family_iff (E := X'')).1 hIndexJ).1 x
    have hGatherInFixedPolar : InFixedPolar (E.ℛ.evalOrZero (a' x) (q' x) (X'' x)) := E.ℛ.outputNode (X'' x) (hT x) (hF x).2.2.2.2 hXAtXNondeg
    have hGatherFixed : Invariant2 (X'' x) (E.ℛ.evalOrZero (a' x) (q' x) (X'' x)) := E.ℛ.fix (X'' x) (hT x) (hF x).2.2.2.2 hXAtXNondeg
    have hIndepConsequence := (dist_box_and_assoc_of_indep (nondegenerate_pair_iff.1 hP).2.2 hGatherInFixedPolar hGatherFixed hReducedSumFixed hDataFixedByPair).2
    have hSumFlat : E.IsFlatAt (reducedSum ⊞₂ dataMap) := by
      have ht := hTS E hBoundsSecond (μ := Unit) m (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1)
        (fun z => X'' z.1) (fun _ => ι → ResidueVector E.w.D (E.P ^ r)) (fun _ ω i => D i ω) (fun _ => 1) (fun _ => 1)
        (hcs.trans (pow_le_pow_right₀ hOneLeZ (by omega))) (by simp; exact one_le_pow₀ hOneLeZ)
        (fun z => hF z.1) hXs (fun _ => hInnerLeftNondeg) (fun _ => log_card_copy_sum_family_le E κ r hι hr) (fun _ => le_rfl)
        (fun _ => le_rfl)
      simp only [one_smul, PrimeCoordinates.cone_sum_const, Finset.card_univ, Fintype.card_unit, Nat.cast_one] at ht
      rw [hRest, hRefinement]
      unfold ZeroDensityData2.combinedOutput
      exact ht
    have hs := hST E hBoundsFirst m (q' x) (a' x) (X'' x) T' (reducedSum ⊞₂ dataMap) v (hF x) hP (TowerApproximation.fixed_box hReducedSumFixed hDataFixedByPair)
      hVFixed hSumFlat hVFlat
    rw [hAtX, ← hIndepConsequence]
    have h1 : ((Fintype.card {z // z ≠ x} : ℝ) + 1) * (E.Z ^ (k + κ))⁻¹ ≤
        (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard.le) hε
    rw [add_mul, one_mul] at h1
    linarith

end ZetaTheory.ZeroDensityData2.DigitDecoupling

end
