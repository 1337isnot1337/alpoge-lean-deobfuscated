/- Reading edition
Splits a gathered sum at one index and bounds its transferred Gram pairing with a
transferred flat stabilizer-fixed element by Z⁻ᵏ. Note `hIndexJ` states
`E.jointlyNondegenerate`, not an index condition.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.F.FlatBoxSumMetricIdentities
public import P.Zeta.F.FlatBoxSumDecomposition
public import P.Zeta.R.ReductionAndDisjointSupportEstimates

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.FlatFixedEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem gather_sum_eq_term_box_complement (E : ZeroDensityData2 L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → GaloisWeightFamily L)
    (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, SampleDomain → ResidueVector E.w.D (q z)) (hIndexJ : E.jointlyNondegenerate X)
    (ha : ∀ z, E.SizeParams m (a z) (q z)) (x : ι) :
    E.combinedOutput a q X = E.ℛ.evalOrZero (a x) (q x) (X x) ⊞₂
      E.combinedOutput (fun z : {z // z ≠ x} => a z.1) (fun z => q z.1) (fun z => X z.1) := by
  have hXUniform : ∀ z, Uniform2 (X z) := fun z => ((nondegenerate_family_iff (E := X)).1 hIndexJ).1 z
  have hT : ∀ z, ShiftChainCondition E.w E.sc E.depth6 E.B m (a z) :=
    fun z => ⟨(ha z).1, (ha z).2.1, E.g, E.width_params_exist, E.hAdmit, (ha z).2.2.2.1⟩
  set y : ι → E.w.W.M.F := fun z => E.ℛ.evalOrZero (a z) (q z) (X z) with hy
  have hN : ∀ z, InFixedPolar (y z) := fun z => E.ℛ.outputNode (X z) (hT z) (ha z).2.2.2.2 (hXUniform z)
  have hF : ∀ z, Invariant2 (X z) (y z) := fun z => E.ℛ.fix (X z) (hT z) (ha z).2.2.2.2 (hXUniform z)
  let e : Option {z // z ≠ x} ≃ ι := Equiv.optionSubtypeNe x
  have hReindexedXUniform : Uniform2 (fun o (i : Option {z // z ≠ x}) => X (e i) o) :=
    Locality.nondegenerate_comp_equiv hIndexJ (Equiv.piCongrLeft (fun z => ResidueVector E.w.D (q z)) e).symm
  have h1 := ZetaTheory.RealizationSystem.finset_box_sum_reindex_of_flat hIndexJ y hN hF e
  have h2 := ZetaTheory.RealizationSystem.finset_box_sum_option_of_flat hReindexedXUniform (y ∘ e) (fun i => hN (e i)) (fun i => hF (e i))
  unfold ZeroDensityData2.combinedOutput
  rw [← h1, h2]
  rfl

theorem gram_transfer_flat_fixed_le : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → GaloisWeightFamily L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) {Γ : Type} [Fintype Γ] (V : SampleDomain → Γ) (z : E.w.W.M.F),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.SizeParams m (a i) (q i)) →
      Uniform2 (fun ω => ((fun i => X i ω), V ω)) → E.IsFlatAt z → Invariant2 V z →
      pairing2 (E.S.reduce2 (E.combinedOutput a q X)) (E.S.reduce2 z) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hST⟩ := ZeroDensityData2.gram_box_gather_le_gram_add_inv_pow (L := L) (k + κ)
  obtain ⟨c₂, hTS⟩ := ZeroDensityData2.isFlatAt_boxSum_gather_partition (L := L) κ
  refine ⟨max c₁ c₂, ?_⟩
  intro E hE ν _ _ m a q _ X Γ _ V z hν hData hAux hz hzV
  have hWithinBoundsOne : E.withinBounds c₁ := hE.mono (le_max_left _ _)
  have hEC2 : E.withinBounds c₂ := hE.mono (le_max_right _ _)
  have hZPos : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.hundred_le
  have hZPowNonneg : (0 : ℝ) ≤ E.Z ^ κ := pow_nonneg hZPos.le κ
  have hε : (0 : ℝ) ≤ (E.Z ^ (k + κ))⁻¹ := by positivity
  suffices H : ∀ n : ℕ, ∀ {ν' : Type} [Fintype ν'] [DecidableEq ν'] (a' : ν' → GaloisWeightFamily L) (q' : ν' → ℕ)
      [∀ i, NeZero (q' i)] (X' : ∀ i, SampleDomain → ResidueVector E.w.D (q' i)), Fintype.card ν' ≤ n →
      (Fintype.card ν' : ℝ) ≤ E.Z ^ κ → (∀ i, E.SizeParams m (a' i) (q' i)) →
      Uniform2 (fun ω => ((fun i => X' i ω), V ω)) →
      pairing2 (E.S.reduce2 (E.combinedOutput a' q' X')) (E.S.reduce2 z) ≤ (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ by
    have h := H _ a q X le_rfl hν hData hAux
    have h2 : (Fintype.card ν : ℝ) * (E.Z ^ (k + κ))⁻¹ ≤ E.Z ^ κ * (E.Z ^ (k + κ))⁻¹ :=
      mul_le_mul_of_nonneg_right hν hε
    have h3 : E.Z ^ κ * (E.Z ^ (k + κ))⁻¹ = (E.Z ^ k)⁻¹ := by
      rw [show k + κ = κ + k by ring, pow_add, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hZPos.ne'), one_mul]
    linarith
  intro n
  induction n with
  | zero =>
    intro ν' _ _ a' q' _ X' hc _ _ _
    have h0 : Fintype.card ν' = 0 := Nat.le_zero.mp hc
    haveI : IsEmpty ν' := Fintype.card_eq_zero_iff.mp h0
    have hs : E.combinedOutput a' q' X' = 0 := by
      unfold ZeroDensityData2.combinedOutput
      simp [coneSum]
    have hr : E.S.reduce2 (0 : E.w.W.M.F) = 0 := by
      have h := ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict (S := E.S) (0 : E.w.W.M.F)
      simp only [norm2, dist_self] at h
      exact dist_eq_zero.mp h
    rw [hs, hr, h0, Nat.cast_zero, zero_mul]
    simp only [pairing2, norm2, dist_self]
    rw [dist_comm]
    norm_num
  | succ n ih =>
    intro ν' _ _ a' q' _ X' hc hν' hF hU
    rcases isEmpty_or_nonempty ν' with hem | hNonzero
    · exact ih a' q' X' (by rw [Fintype.card_eq_zero]; exact Nat.zero_le _) hν' hF hU
    obtain ⟨x⟩ := hNonzero
    have hIndexJ : E.jointlyNondegenerate X' := Locality.nondegenerate_fst_of_pair (E := fun ω i => X' i ω) (E' := V) hU
    have hStep := gather_sum_eq_term_box_complement E m a' q' X' hIndexJ hF x
    let T' : SampleDomain → ∀ z : {z // z ≠ x}, ResidueVector E.w.D (q' z.1) := fun ω z => X' z.1 ω
    have hP : Uniform2 (fun ω => (X' x ω, (T' ω, V ω))) :=
      Locality.nondegenerate_comp_equiv hU ((Equiv.prodCongr (Equiv.piSplitAt x (fun z => ResidueVector E.w.D (q' z)))
        (Equiv.refl Γ)).trans (Equiv.prodAssoc _ _ _))
    have hU' : Uniform2 (fun ω => ((fun z : {z // z ≠ x} => X' z.1 ω), V ω)) :=
      Locality.nondegenerate_snd_of_pair (E := X' x) (E' := fun ω => (T' ω, V ω)) hP
    have hJs : E.jointlyNondegenerate (fun z : {z // z ≠ x} => X' z.1) := Locality.nondegenerate_fst_of_pair (E := T') (E' := V) hU'
    have hXs : ∀ z : {z // z ≠ x}, Uniform2 (X' z.1) :=
      fun z => ((nondegenerate_family_iff (E := fun z : {z // z ≠ x} => X' z.1)).1 hJs).1 z
    have hcard : Fintype.card {z // z ≠ x} + 1 = Fintype.card ν' := by
      rw [← Fintype.card_option]
      exact Fintype.card_congr (Equiv.optionSubtypeNe x)
    have hcs : (Fintype.card {z // z ≠ x} : ℝ) ≤ E.Z ^ κ :=
      le_trans (by exact_mod_cast (by omega : Fintype.card {z // z ≠ x} ≤ Fintype.card ν')) hν'
    have hIH := ih (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1) (fun z => X' z.1) (by omega) hcs
      (fun z => hF z.1) hU'
    have hT : ∀ z, ShiftChainCondition E.w E.sc E.depth6 E.B m (a' z) :=
      fun z => ⟨(hF z).1, (hF z).2.1, E.g, E.width_params_exist, E.hAdmit, (hF z).2.2.2.1⟩
    have hFixedT : Invariant2 (fun ω => (T' ω, V ω))
        (E.combinedOutput (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1) (fun z => X' z.1)) :=
      (ZetaTheory.RealizationSystem.fixed_by_stabilizer_finset_box_sum4 hJs _
        (fun z => E.ℛ.outputNode (X' z.1) (hT z.1) (hF z.1).2.2.2.2 (hXs z))
        (fun z => E.ℛ.fix (X' z.1) (hT z.1) (hF z.1).2.2.2.2 (hXs z))).mono
        (fun o o' h => congrArg Prod.fst h)
    have hFixedZ : Invariant2 (fun ω => (T' ω, V ω)) z := hzV.mono (fun o o' h => congrArg Prod.snd h)
    have htS : E.IsFlatAt (E.combinedOutput (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1) (fun z => X' z.1)) := by
      have ht := hTS E hEC2 (μ := Empty) m (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1)
        (fun z => X' z.1) (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0) hcs
        (by simpa using hZPowNonneg) (fun z => hF z.1) hXs (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl)
        (fun j => j.elim)
      have h0 : ∀ u : Empty → E.w.W.M.F, coneSum Finset.univ u = 0 := fun u => by simp [coneSum]
      simp only [one_smul, h0, MetricCone.box_zero] at ht
      exact ht
    have hs := hST E hWithinBoundsOne m (q' x) (a' x) (X' x) (fun ω => (T' ω, V ω)) _ z (hF x) hP hFixedT hFixedZ htS hz
    rw [hStep]
    have h1 : ((Fintype.card {z // z ≠ x} : ℝ) + 1) * (E.Z ^ (k + κ))⁻¹ ≤
        (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard.le) hε
    rw [add_mul, one_mul] at h1
    linarith

end ZetaTheory.ZeroDensityData2.FlatFixedEstimates

end
