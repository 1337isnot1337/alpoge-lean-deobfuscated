/- Reading edition
Splits a gathered box sum at a chosen index and bounds a transformed Gram pairing using an
auxiliary family with a common profile.
-/

module
public import P.Zeta.L.LayeredModuliAndLifts
public import P.Zeta.L.LiftedReductionGramComparisons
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
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace GatheredSumSplitting

theorem fixed_by_stabilizer_finset_box_sum8 (E : ZeroDensityData2 L) {Γ : Type} {Z : SampleDomain → Γ} {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F)
    (hu : ∀ i, Invariant2 Z (u i)) : Invariant2 Z (coneSum s u) := by
  suffices h : ∀ l : List σ, Invariant2 Z ((l.map u).foldr (· ⊞₂ ·) 0) from h s.toList
  intro l
  induction l with
  | nil => exact fun g _ => action_zero g
  | cons x l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact TowerApproximation.fixed_box (hu x) ih

end GatheredSumSplitting

namespace GatheredSumSplitting

theorem gathered_sum_split_at (E : ZeroDensityData2 L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → GaloisWeightFamily L)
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

end GatheredSumSplitting

namespace Moduli

theorem lifted_matrix_gram_comparison : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a c : ι → GaloisWeightFamily L) (s : GaloisWeightFamily L) (G : Matrix ι ι ℤ)
      (copyCount3 multiplicity2 : ι → ℕ) [∀ i, NeZero (copyCount3 i)] [∀ i, NeZero (multiplicity2 i)]
      (X : ∀ i, SampleDomain → ResidueVector E.w.D (copyCount3 i)) (D : ∀ i, SampleDomain → ResidueVector E.w.D (multiplicity2 i)) (H : ι → SampleDomain → ResidueVector E.w.D (E.complementModulus r)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.SizeParams m (a i) (copyCount3 i)) → (∀ i, E.SizeParams m s (multiplicity2 i)) → (∀ i, E.SizeParams m (c i) E.top) →
      (∀ i, E.P ^ r ∣ copyCount3 i) → (∀ i, E.P ^ r ∣ multiplicity2 i) → (∀ i, multiplicity2 i * E.Υ ≤ copyCount3 i) → (∀ i, copyCount3 i * E.Υ ≤ E.top) →
      Uniform2 (fun ω => ((fun i => X i ω), ((fun i => D i ω), (fun i => H i ω)))) →
      pairing2 (E.S.reduce2 (E.combinedOutput a copyCount3 (fun i => subCastVal (X i) (D i)) ⊞₂ E.combinedOutput (fun _ => s) multiplicity2 D)) (E.S.reduce2 (E.combinedOutput c (fun _ => E.top) (hGApprox E G r D H))) ≤
        pairing2 (E.S.reduce2 (E.combinedOutput (fun _ => s) multiplicity2 D)) (E.S.reduce2 (E.combinedOutput c (fun _ => E.top) (hGApprox E G r D H))) +
          (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hST⟩ := ZeroDensityData2.gram_box_gather_le_gram_add_inv_pow (L := L) (k + κ)
  obtain ⟨c₂, hTS⟩ := ZeroDensityData2.isFlatAt_boxSum_gather_partition (L := L) (κ + 1)
  refine ⟨max c₁ c₂, ?_⟩
  intro E hE ι _ _ m r a c s G copyCount3 multiplicity2 _ _ X D H hι hr _ hDetAux ha hs hc _ hPD _ _ hU
  haveI : E.w.W.IsDense := Ext.isDense E.w.toExt
  have hWithinBoundsOne : E.withinBounds c₁ := hE.mono (le_max_left _ _)
  have hEAtCTwo : E.withinBounds c₂ := hE.mono (le_max_right _ _)
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hZPos : (0 : ℝ) < E.Z := by linarith
  have hCardIotaLeZPow : (Fintype.card ι : ℝ) ≤ E.Z ^ (κ + 1) :=
    hι.trans (pow_le_pow_right₀ hOneLeZ (by omega))
  have hε : (0 : ℝ) ≤ (E.Z ^ (k + κ))⁻¹ := by positivity
  set pairMap : SampleDomain → (∀ i, ResidueVector E.w.D (multiplicity2 i)) × (ι → ResidueVector E.w.D (E.complementModulus r)) :=
    fun ω => ((fun i => D i ω), (fun i => H i ω)) with hDProp
  obtain ⟨_, hRightPairNondeg, _⟩ := nondegenerate_pair_iff.1 hU
  obtain ⟨hDFamilyNondeg, _, _⟩ := nondegenerate_pair_iff.1 hRightPairNondeg
  have hDNondeg : ∀ i, Uniform2 (D i) := fun i => ((nondegenerate_family_iff (E := D)).1 hDFamilyNondeg).1 i
  have hU' : Uniform2 (fun ω => ((fun i => subCastVal (X i) (D i) ω), pairMap ω)) := by
    let e : ((∀ i, ResidueVector E.w.D (copyCount3 i)) × (∀ i, ResidueVector E.w.D (multiplicity2 i)) × (ι → ResidueVector E.w.D (E.complementModulus r))) ≃
        ((∀ i, ResidueVector E.w.D (copyCount3 i)) × (∀ i, ResidueVector E.w.D (multiplicity2 i)) × (ι → ResidueVector E.w.D (E.complementModulus r))) :=
      { toFun := fun p => (fun i j => p.1 i j - (((p.2.1 i j).val : ℕ) : ZMod (copyCount3 i)), p.2)
        invFun := fun p => (fun i j => p.1 i j + (((p.2.1 i j).val : ℕ) : ZMod (copyCount3 i)), p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    exact Locality.nondegenerate_comp_equiv hU e
  have hRLeCeilZPow : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have : (r : ℝ) ≤ E.Z ^ 5 := hr.trans (pow_le_pow_right₀ hOneLeZ (by norm_num))
    exact_mod_cast this.trans (Nat.le_ceil _)
  have hApproxFamilyNondeg : E.jointlyNondegenerate (hGApprox E G r D H) := LiftComparison.assembleLift_nondegenerate E G r D H hRLeCeilZPow hPD hDetAux hRightPairNondeg
  have hApproxNondeg : ∀ i, Uniform2 (hGApprox E G r D H i) := fun i => ((nondegenerate_family_iff (E := hGApprox E G r D H)).1 hApproxFamilyNondeg).1 i
  have hCShiftChain : ∀ i, ShiftChainCondition E.w E.sc E.depth6 E.B m (c i) :=
    fun i => ⟨(hc i).1, (hc i).2.1, E.g, E.width_params_exist, E.hAdmit, (hc i).2.2.2.1⟩
  have hSShiftChain : ∀ i, ShiftChainCondition E.w E.sc E.depth6 E.B m s :=
    fun i => ⟨(hs i).1, (hs i).2.1, E.g, E.width_params_exist, E.hAdmit, (hs i).2.2.2.1⟩
  set v := E.combinedOutput c (fun _ => E.top) (hGApprox E G r D H) with hWitness
  have hVFixedByPair : Invariant2 pairMap v := by
    refine GatheredSumSplitting.fixed_by_stabilizer_finset_box_sum8 E _ _ fun i => ?_
    refine (E.ℛ.fix _ (hCShiftChain i) (hc i).2.2.2.2 (hApproxNondeg i)).mono ?_
    intro o o' h
    have hD : ∀ j, D j o = D j o' := fun j => congrFun (congrArg Prod.fst h) j
    have hH : ∀ j, H j o = H j o' := fun j => congrFun (congrArg Prod.snd h) j
    show hGApprox E G r D H i o = hGApprox E G r D H i o'
    unfold hGApprox ZeroDensityData2.matrixCombine ZeroDensityData2.upper_companion
    simp only [Quantitative2.Setup2.galoisIntegerLift, hD, hH]
  have hVFlat : E.IsFlatAt v := by
    have ht := hTS E hEAtCTwo (μ := Empty) m c (fun _ => E.top) (hGApprox E G r D H)
      (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0) hCardIotaLeZPow (by simp; positivity) hc hApproxNondeg
      (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
    have h0 : ∀ u : Empty → E.w.W.M.F, coneSum Finset.univ u = 0 := fun u => by simp [coneSum]
    simp only [one_smul, h0, MetricCone.box_zero] at ht
    exact ht
  set B := E.combinedOutput (fun _ => s) multiplicity2 D with hB
  have hFixedB2 : Invariant2 pairMap B :=
    GatheredSumSplitting.fixed_by_stabilizer_finset_box_sum8 E _ _ fun i =>
      (E.ℛ.fix (D i) (hSShiftChain i) (hs i).2.2.2.2 (hDNondeg i)).mono (fun o o' h => congrFun (congrArg Prod.fst h) i)
  suffices Hyp : ∀ n : ℕ, ∀ {ν' : Type} [Fintype ν'] [DecidableEq ν'] (a' : ν' → GaloisWeightFamily L) (q' : ν' → ℕ)
      [∀ i, NeZero (q' i)] (X'' : ∀ i, SampleDomain → ResidueVector E.w.D (q' i)), Fintype.card ν' ≤ n →
      (Fintype.card ν' : ℝ) ≤ E.Z ^ κ → (∀ i, E.SizeParams m (a' i) (q' i)) →
      Uniform2 (fun ω => ((fun i => X'' i ω), pairMap ω)) →
      pairing2 (E.S.reduce2 (E.combinedOutput a' q' X'' ⊞₂ B)) (E.S.reduce2 v) ≤
        pairing2 (E.S.reduce2 B) (E.S.reduce2 v) + (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ by
    have h := Hyp _ a copyCount3 (fun i => subCastVal (X i) (D i)) le_rfl hι ha hU'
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
    have hs0 : E.combinedOutput a' q' X'' = 0 := by
      unfold ZeroDensityData2.combinedOutput
      simp [coneSum]
    rw [hs0, MetricCone.zero_box, h0, Nat.cast_zero, zero_mul, add_zero]
  | succ n ih =>
    intro ν' _ _ a' q' _ X'' hcd hν' hF hFamilyNondeg
    rcases isEmpty_or_nonempty ν' with hem | hNonzero
    · exact ih a' q' X'' (by rw [Fintype.card_eq_zero]; exact Nat.zero_le _) hν' hF hFamilyNondeg
    obtain ⟨x⟩ := hNonzero
    have hIndexJ : E.jointlyNondegenerate X'' := Locality.nondegenerate_fst_of_pair (E := fun ω i => X'' i ω) (E' := pairMap) hFamilyNondeg
    have hAtXAux := GatheredSumSplitting.gathered_sum_split_at E m a' q' X'' hIndexJ hF x
    let T' : SampleDomain → (∀ z : {z // z ≠ x}, ResidueVector E.w.D (q' z.1)) × _ := fun ω => ((fun z => X'' z.1 ω), pairMap ω)
    have hP : Uniform2 (fun ω => (X'' x ω, T' ω)) :=
      Locality.nondegenerate_comp_equiv hFamilyNondeg ((Equiv.prodCongr (Equiv.piSplitAt x (fun z => ResidueVector E.w.D (q' z)))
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
    have hBFixed : Invariant2 T' B := hFixedB2.mono (fun o o' h => congrArg Prod.snd h)
    have hVFixed : Invariant2 T' v := hVFixedByPair.mono (fun o o' h => congrArg Prod.snd h)
    have hXAtXNondeg : Uniform2 (X'' x) := ((nondegenerate_family_iff (E := X'')).1 hIndexJ).1 x
    have hGatherInFixedPolar : InFixedPolar (E.ℛ.evalOrZero (a' x) (q' x) (X'' x)) := E.ℛ.outputNode (X'' x) (hT x) (hF x).2.2.2.2 hXAtXNondeg
    have hGatherFixed : Invariant2 (X'' x) (E.ℛ.evalOrZero (a' x) (q' x) (X'' x)) := E.ℛ.fix (X'' x) (hT x) (hF x).2.2.2.2 hXAtXNondeg
    have hPairAuxRight := (dist_box_and_assoc_of_indep (nondegenerate_pair_iff.1 hP).2.2 hGatherInFixedPolar hGatherFixed hReducedSumFixed hBFixed).2
    have hSumFlat : E.IsFlatAt (reducedSum ⊞₂ B) := by
      let Q : {z // z ≠ x} ⊕ ι → ℕ := Sum.elim (fun z => q' z.1) multiplicity2
      let A : {z // z ≠ x} ⊕ ι → GaloisWeightFamily L := Sum.elim (fun z => a' z.1) (fun _ => s)
      haveI hQ : ∀ i, NeZero (Q i) := fun i => match i with
        | .inl z => (inferInstance : NeZero (q' z.1))
        | .inr i => (inferInstance : NeZero (multiplicity2 i))
      let combinedFamily : ∀ i, SampleDomain → ResidueVector E.w.D (Q i) := fun i =>
        Sum.rec (motive := fun i => SampleDomain → ResidueVector E.w.D (Q i)) (fun z => X'' z.1) (fun i => D i) i
      have hAD : Uniform2 (fun ω => ((fun z : {z // z ≠ x} => X'' z.1 ω), (fun i => D i ω))) := by
        have h1 := Locality.nondegenerate_comp_equiv hReducedPairNondeg (Equiv.prodAssoc _ _ _).symm
        exact Locality.nondegenerate_fst_of_pair (E := fun ω => ((fun z : {z // z ≠ x} => X'' z.1 ω), (fun i => D i ω)))
          (E' := fun ω (i : ι) => H i ω) h1
      have hCombinedFamilyNondeg : Uniform2 (fun o i => combinedFamily i o) := by
        have h := Locality.nondegenerate_comp_equiv hAD (Equiv.sumPiEquivProdPi (fun i => ResidueVector E.w.D (Q i))).symm
        convert h using 1
        funext o i
        cases i <;> rfl
      have hCombinedNondeg : ∀ i, Uniform2 (combinedFamily i) := fun i => ((nondegenerate_family_iff (E := combinedFamily)).1 hCombinedFamilyNondeg).1 i
      have hFs : ∀ i, E.SizeParams m (A i) (Q i) := by
        rintro (z | i)
        · exact hF z.1
        · exact hs i
      have hTs : ∀ i, ShiftChainCondition E.w E.sc E.depth6 E.B m (A i) :=
        fun i => ⟨(hFs i).1, (hFs i).2.1, E.g, E.width_params_exist, E.hAdmit, (hFs i).2.2.2.1⟩
      have hEachGatherInFixedPolar : ∀ i, InFixedPolar (E.ℛ.evalOrZero (A i) (Q i) (combinedFamily i)) :=
        fun i => E.ℛ.outputNode (combinedFamily i) (hTs i) (hFs i).2.2.2.2 (hCombinedNondeg i)
      have hEachGatherFixed : ∀ i, Invariant2 (combinedFamily i) (E.ℛ.evalOrZero (A i) (Q i) (combinedFamily i)) :=
        fun i => E.ℛ.fix (combinedFamily i) (hTs i) (hFs i).2.2.2.2 (hCombinedNondeg i)
      have hsplit := ZetaTheory.RealizationSystem.finset_box_sum_sum_type_of_flat hCombinedFamilyNondeg (fun i => E.ℛ.evalOrZero (A i) (Q i) (combinedFamily i)) hEachGatherInFixedPolar hEachGatherFixed
      have hSumCardLeZPow : (Fintype.card ({z // z ≠ x} ⊕ ι) : ℝ) ≤ E.Z ^ (κ + 1) := by
        rw [Fintype.card_sum, Nat.cast_add, pow_succ]
        have hZ2 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
        have h2 : 2 * E.Z ^ κ ≤ E.Z ^ κ * E.Z := by nlinarith [pow_pos hZPos κ]
        linarith
      have ht := hTS E hEAtCTwo (μ := Empty) m A Q combinedFamily (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0)
        hSumCardLeZPow (by simp; positivity) hFs hCombinedNondeg (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
      have h0 : ∀ u : Empty → E.w.W.M.F, coneSum Finset.univ u = 0 := fun u => by simp [coneSum]
      have ht' : E.IsFlatAt (coneSum Finset.univ fun i => E.ℛ.evalOrZero (A i) (Q i) (combinedFamily i)) := by
        simpa only [one_smul, h0, MetricCone.box_zero] using ht
      rw [hsplit] at ht'
      rw [hRest, hB]
      unfold ZeroDensityData2.combinedOutput
      exact ht'
    have hs1 := hST E hWithinBoundsOne m (q' x) (a' x) (X'' x) T' (reducedSum ⊞₂ B) v (hF x) hP (TowerApproximation.fixed_box hReducedSumFixed hBFixed)
      hVFixed hSumFlat hVFlat
    rw [hAtXAux, ← hPairAuxRight]
    have h1 : ((Fintype.card {z // z ≠ x} : ℝ) + 1) * (E.Z ^ (k + κ))⁻¹ ≤
        (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard.le) hε
    rw [add_mul, one_mul] at h1
    linarith

end Moduli

end ZetaTheory.ZeroDensityData2

end
