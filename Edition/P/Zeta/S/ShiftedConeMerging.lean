/- Reading edition
Shows that shifting independent residues by functions of Z leaves cone box sums unchanged
modulo the partition element, merging orthogonal profiles over each Galois index.
-/

module

public import P.Zeta.D.DepthTruncatedScalesAndRealizations
public import P.Zeta.D.DisjointProfileTranslatedConeGram
public import P.ZeroEstimates.M.ModularSplitIndependenceAndGramZero
public import P.ZeroEstimates.R.ReductionAtPrimeProperties
public import P.ZeroEstimates.C.CorePushforwardCompatibility
public import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
public import P.ZeroEstimates.L.LayeredDigitSumProjectiveIdentities
public import P.ZeroEstimates.L.LayerDecompositionAndFlatSubconeAlgebra
public import P.PrimeCoordinates.U.UniqueFiltrationFramesByLineExtension
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem.ShiftedConeMerging
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

section Aux
open AuxiliaryTheory.CoordinateModels

theorem finset_box_sum_zero6 {K : Type} [Field K] {W : EquivariantModel K} {σ : Type} (s : Finset σ) :
    coneSum s (fun _ : σ => (0 : W.M.F)) = 0 := by
  unfold coneSum
  induction s.toList with
  | nil => rfl
  | cons b l ih => rw [List.map_cons, List.foldr_cons, ih, MetricCone.box_zero]

theorem nondegenerate_indep_shift {T κ Δ : Type} [Fintype T] [DecidableEq T] {m : ℕ} [NeZero m] {Z : SampleDomain → Δ}
    (E' : Unit × T → SampleDomain → ZMod m) (hRenamed : Uniform2 (fun o i => E' i o)) (hi : Indep (fun o i => E' i o) Z)
    (g : κ × T → Δ → ZMod m) (i : κ × T) :
    Uniform2 (fun o => E' ((), i.2) o + g i (Z o)) ∧ Indep (fun o => E' ((), i.2) o + g i (Z o)) Z := by
  have hc : Uniform2 (E' ((), i.2)) := ((nondegenerate_family_iff (E := E')).1 hRenamed).1 ((), i.2)
  have hECoordIndepZ : Indep (E' ((), i.2)) Z :=
    Indep.mono hi (fun ω ω' h => congrFun h ((), i.2)) (AuxiliaryTheory.PrimeCoordinates.Locality.factors_through_self Z)
  exact Indep.shearMatrix hc hECoordIndepZ fun d => Equiv.addRight (g i d)

theorem decreasing_finset_sum {n : ℕ} {κ : Type} [DecidableEq κ] (b : κ → ℕ → ℝ → ℝ≥0) (hb : ∀ k, IsDecreasingProfile n (b k))
    (s : Finset κ) : IsDecreasingProfile n (∑ k ∈ s, b k) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    obtain ⟨h1, ⟨A, hA⟩, h3, h4⟩ := hb k
    obtain ⟨g1, ⟨B, hB⟩, hgLeft, hgRight⟩ := ih
    refine ⟨fun m => (h1 m).add (g1 m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
      fun m μ => add_le_add (h3 m μ) (hgLeft m μ), fun m hm => ?_⟩
    rw [Pi.add_apply, h4 m hm, hgRight m hm, add_zero]

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n : ℕ}

theorem gram_eq_zero_of_indep2 {Γ Δ : Type} {Z₁ : SampleDomain → Γ} {Z₂ : SampleDomain → Δ} (h : Indep Z₁ Z₂) {x u : W.M.F}
    (hN : InFixedPolar x) (hx : Invariant2 Z₁ x) (hu : Invariant2 Z₂ u) : pairing2 u x = 0 := by
  have h1 := DigitPartitionGeometry.gram_box_of_indep h hN hx hu hu
  have h2 := Top.gram_self_box u x
  rw [MetricCone.box_comm u x, inner_comm u (x ⊞₂ u), h1, inner_self] at h2
  linarith

theorem digitSum_finset_sum_of_flat [NeZero (p ^ n)] {κ : Type} [DecidableEq κ] {ℒ : Set W.M.F} (hFlatSubcone : FlatSubcone ℒ)
    {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) (hmem : ∀ c, IsDecreasingProfile n c → layeredDigitSum S n c E ∈ ℒ)
    (b : κ → ℕ → ℝ → ℝ≥0) (hb : ∀ k, IsDecreasingProfile n (b k)) (s : Finset κ) :
    layeredDigitSum S n (∑ k ∈ s, b k) E = coneSum s fun k => layeredDigitSum S n (b k) E := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, ZeroEstimates.Cone.layered_digit_sum_zero S hE]
    simp [coneSum]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, ZeroEstimates.Cone.weighted_sum_add S (hb k) (decreasing_finset_sum b hb s) hE, ih,
      AuxiliaryTheory.PrimeCoordinates.finset_box_sum_insert_of_flat hFlatSubcone hk fun i _ => hmem _ (hb i)]

theorem boxSum_shift_merge [NeZero (p ^ n)] {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
    (a : κ × T → ℕ → ℝ → ℝ≥0) (ha : ∀ i, IsDecreasingProfile n (a i)) (hOneLeA3 : ∀ i j μ, a i j μ ≤ 1)
    (hUniformExists : ∀ k l τ, k ≠ l → ZeroEstimates.Cone.blockMinGram p n (a (k, τ)) (a (l, τ)) = 0) {Δ : Type} {Z : SampleDomain → Δ}
    (hDataZ : Loc Z) (E' : Unit × T → SampleDomain → ZMod (p ^ n)) (hRenamed : Uniform2 (fun o i => E' i o))
    (hi : Indep (fun o i => E' i o) Z) (g : κ × T → Δ → ZMod (p ^ n))
    (hIndexJ : Uniform2 (fun o (i : κ × T) => E' ((), i.2) o + g i (Z o)))
    (hip : pairing2 (coneSum Finset.univ fun i => layeredDigitSum S n (a i) fun o => E' ((), i.2) o + g i (Z o)) (partitionValue W Z) ≤ 0) :
    (coneSum Finset.univ fun i => layeredDigitSum S n (a i) fun o => E' ((), i.2) o + g i (Z o)) ⊞₂ partitionValue W Z =
      (coneSum Finset.univ fun q : Unit × T => layeredDigitSum S n (∑ k, a (k, q.2)) (E' q)) ⊞₂ partitionValue W Z := by
  classical
  set F : W.M.F := partitionValue W Z with hF
  set y : W.M.F := coneSum Finset.univ fun i => layeredDigitSum S n (a i) fun o => E' ((), i.2) o + g i (Z o) with hy
  set R : W.M.F := coneSum Finset.univ fun q : Unit × T => layeredDigitSum S n (∑ k, a (k, q.2)) (E' q) with hR
  have hs : ∀ q : Unit × T, IsDecreasingProfile n (∑ k, a (k, q.2)) := fun q =>
    decreasing_finset_sum (fun k => a (k, q.2)) (fun k => ha _) _
  have hShiftNondegIndep : ∀ i, Uniform2 (fun o => E' ((), i.2) o + g i (Z o)) ∧ Indep (fun o => E' ((), i.2) o + g i (Z o)) Z :=
    fun i => nondegenerate_indep_shift E' hRenamed hi g i
  have hEPrimeNondeg : ∀ q, Uniform2 (E' q) := fun q => ((nondegenerate_family_iff (E := E')).1 hRenamed).1 q
  obtain ⟨ℒ, hFlatSubcone, hmem, hNF, -⟩ := S.exists_common_flat_orthogonal_cone (E := E') hRenamed
  have hEPrimeMemCone : ∀ q c, IsDecreasingProfile n c → layeredDigitSum S n c (E' q) ∈ ℒ := fun q c hc => hmem q _ (ZeroEstimates.Cone.layered_digit_sum_mem_cone S hc)
  have hFixed : Invariant2 Z F := partitionElement_fixedByStabilizer hDataZ
  have hInFixedPolar : InFixedPolar F := polar_partitionElement hDataZ
  have hGramZeroOnCone : ∀ x ∈ ℒ, pairing2 F x = 0 := fun x hx => gram_eq_zero_of_indep2 hi (hNF x hx).1 (hNF x hx).2 hFixed
  have hRMemCone : R ∈ ℒ := hFlatSubcone.toClosedCone.coneSum fun q _ => hEPrimeMemCone q _ (hs q)
  have hny : norm2 y ^ 2 = ∑ i, ZeroEstimates.Cone.blockMinGram p n (a i) (a i) := by
    rw [← inner_self]
    exact ZeroEstimates.Cone.gram_cone_sum_eq_block_sum S ha ha hIndexJ
  have hgs : ∀ q : Unit × T, ZeroEstimates.Cone.blockMinGram p n (∑ k, a (k, q.2)) (∑ k, a (k, q.2)) =
      ∑ k, ZeroEstimates.Cone.blockMinGram p n (a (k, q.2)) (a (k, q.2)) := by
    intro q
    rw [← ZeroEstimates.Cone.gram_layered_digit_sum S (hs q) (hs q) (hEPrimeNondeg q),
      digitSum_finset_sum_of_flat S hFlatSubcone (hEPrimeNondeg q) (hEPrimeMemCone q) (fun k => a (k, q.2)) (fun k => ha _) Finset.univ,
      hFlatSubcone.inner_cone_sum_cone_sum (fun k _ => hEPrimeMemCone q _ (ha _)) (fun k _ => hEPrimeMemCone q _ (ha _))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k (fun l _ hlk => ?_) (by simp)]
    · exact ZeroEstimates.Cone.gram_layered_digit_sum S (ha _) (ha _) (hEPrimeNondeg q)
    · rw [ZeroEstimates.Cone.gram_layered_digit_sum S (ha _) (ha _) (hEPrimeNondeg q)]
      exact hUniformExists k l q.2 (Ne.symm hlk)
  have hnR : norm2 R ^ 2 = ∑ i, ZeroEstimates.Cone.blockMinGram p n (a i) (a i) := by
    rw [← inner_self, show pairing2 R R = ∑ q : Unit × T, ZeroEstimates.Cone.blockMinGram p n (∑ k, a (k, q.2)) (∑ k, a (k, q.2)) from
      ZeroEstimates.Cone.gram_cone_sum_eq_block_sum S hs hs hRenamed]
    simp only [hgs]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    exact Finset.sum_comm
  have hGramRFZero : pairing2 R F = 0 := by rw [inner_comm]; exact hGramZeroOnCone R hRMemCone
  have hGramSumEqNormSq : pairing2 (R ⊞₂ F) F = norm2 F ^ 2 := by
    rw [DigitPartitionGeometry.gram_box_of_indep hi (hNF R hRMemCone).1 (hNF R hRMemCone).2 hFixed hFixed, inner_self]
  have hci : ∀ i, ZeroEstimates.Cone.blockMinGram p n (a i) (a i) ≤
      pairing2 (layeredDigitSum S n (a i) fun o => E' ((), i.2) o + g i (Z o)) (R ⊞₂ F) := by
    rintro ⟨k, τ⟩
    have hNondegTau := hEPrimeNondeg ((), τ)
    have hIndepCoordZ : Indep (E' ((), τ)) Z :=
      Indep.mono hi (fun ω ω' h => congrFun h ((), τ)) (AuxiliaryTheory.PrimeCoordinates.Locality.factors_through_self Z)
    set c := layeredDigitSum S n (a (k, τ)) fun o => E' ((), τ) o + g (k, τ) (Z o) with hc
    set c' := layeredDigitSum S n (a (k, τ)) (E' ((), τ)) with hc'
    set r1 := coneSum (Finset.univ.erase k) fun l => layeredDigitSum S n (a (l, τ)) (E' ((), τ)) with hr1
    set r2 := coneSum (Finset.univ.erase ((), τ)) fun q : Unit × T => layeredDigitSum S n (∑ l, a (l, q.2)) (E' q) with hRadiusBound8
    have hCPrimeMemCone : c' ∈ ℒ := hEPrimeMemCone _ _ (ha _)
    have hROneMemCone : r1 ∈ ℒ := hFlatSubcone.toClosedCone.coneSum fun l _ => hEPrimeMemCone _ _ (ha _)
    have hRTwoMemCone : r2 ∈ ℒ := hFlatSubcone.toClosedCone.coneSum fun q _ => hEPrimeMemCone q _ (hs q)
    have e1 : R = layeredDigitSum S n (∑ l, a (l, τ)) (E' ((), τ)) ⊞₂ r2 := by
      rw [hR, hRadiusBound8]
      conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ ((), τ))]
      rw [AuxiliaryTheory.PrimeCoordinates.finset_box_sum_insert_of_flat hFlatSubcone (by simp) fun q _ => hEPrimeMemCone q _ (hs q)]
    have e2 : layeredDigitSum S n (∑ l, a (l, τ)) (E' ((), τ)) = c' ⊞₂ r1 := by
      rw [digitSum_finset_sum_of_flat S hFlatSubcone hNondegTau (hEPrimeMemCone _) (fun l => a (l, τ)) (fun l => ha _) Finset.univ, hr1, hc']
      conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ k)]
      rw [AuxiliaryTheory.PrimeCoordinates.finset_box_sum_insert_of_flat hFlatSubcone (by simp) fun l _ => hEPrimeMemCone _ _ (ha _)]
    have hr : r1 ⊞₂ r2 ∈ ℒ := hFlatSubcone.box _ hROneMemCone _ hRTwoMemCone
    have hsplit : R = c' ⊞₂ (r1 ⊞₂ r2) := by
      rw [e1, e2, ZeroEstimates.Cone.ProfileLayerDecomposition.box_assoc3 hFlatSubcone hCPrimeMemCone hROneMemCone hRTwoMemCone]
    set r := r1 ⊞₂ r2 with hrDef2
    have hBoxSumEq : c ⊞₂ F = c' ⊞₂ F := by
      have key := shift_eq_of_le_partition (ZeroEstimates.Cone.equivariant_polar_layered_digit_sum S (ha (k, τ))).eqv
        (ZeroEstimates.Cone.layeredDigitSum_le_const_smul S (ha (k, τ)) (ϱ := 1) fun μ _ => hOneLeA3 _ 0 μ) hNondegTau hIndepCoordZ (g (k, τ))
      rw [one_smul] at key
      exact key
    have hx : pairing2 F (r ⊞₂ c') ≤ pairing2 F r + pairing2 F c' := by
      rw [hGramZeroOnCone _ (hFlatSubcone.box _ hr _ hCPrimeMemCone), hGramZeroOnCone _ hr, hGramZeroOnCone _ hCPrimeMemCone]; norm_num
    have hy' : pairing2 r (F ⊞₂ c') ≤ pairing2 r F + pairing2 r c' := by
      rw [inner_comm r (F ⊞₂ c'), DigitPartitionGeometry.gram_box_of_indep hi.symm hInFixedPolar hFixed (hNF _ hCPrimeMemCone).2 (hNF _ hr).2,
        inner_comm r F, hGramZeroOnCone _ hr, inner_comm c' r]
      linarith
    have hcomm : R ⊞₂ F = r ⊞₂ (c ⊞₂ F) := by
      rw [hsplit, hBoxSumEq]
      calc (c' ⊞₂ r) ⊞₂ F = F ⊞₂ (r ⊞₂ c') := by rw [MetricCone.box_comm, MetricCone.box_comm c' r]
        _ = r ⊞₂ (F ⊞₂ c') := Top.box_left_comm_of_gram_le hx      hy'
        _ = r ⊞₂ (c' ⊞₂ F) := by rw [MetricCone.box_comm F c']
    have hcF : pairing2 c F = 0 := by
      rw [inner_comm]
      exact gram_eq_zero_of_indep2 (hShiftNondegIndep (k, τ)).2 ((ZeroEstimates.Cone.equivariant_polar_layered_digit_sum S (ha _)).outputNode _ (hShiftNondegIndep (k, τ)).1)
        ((ZeroEstimates.Cone.equivariant_polar_layered_digit_sum S (ha _)).eqv.perm_apply_eq_of_fixes_torsion (hShiftNondegIndep (k, τ)).1) hFixed
    have hGramNonneg : 0 ≤ pairing2 c r := ZeroEstimates.Cone.gram_layered_digit_sum_nonneg S (ha _) (hShiftNondegIndep (k, τ)).1 ((hNF _ hr).2.fixed_by_finite_coord_stabilizer hRenamed.1)
    have hcc : pairing2 c c = ZeroEstimates.Cone.blockMinGram p n (a (k, τ)) (a (k, τ)) := ZeroEstimates.Cone.gram_layered_digit_sum S (ha _) (ha _) (hShiftNondegIndep (k, τ)).1
    rw [hcomm]
    have h1 := MetricCone.inner_box_left_of_compatible c r (c ⊞₂ F)
    have h2 := Top.gram_self_box c F
    rw [← inner_self, hcc] at h2
    linarith
  have hGramLower : ∑ i, ZeroEstimates.Cone.blockMinGram p n (a i) (a i) + norm2 F ^ 2 ≤ pairing2 (y ⊞₂ F) (R ⊞₂ F) := by
    rw [inner_comm]
    have h1 := MetricCone.inner_box_left_of_compatible (R ⊞₂ F) y F
    have h2 : ∑ i, pairing2 (R ⊞₂ F) (layeredDigitSum S n (a i) fun o => E' ((), i.2) o + g i (Z o)) ≤ pairing2 (R ⊞₂ F) y :=
      AuxiliaryTheory.PrimeCoordinates.sum_inner_le_inner_finset_box_sum _ _ _
    have h3 : ∑ i, ZeroEstimates.Cone.blockMinGram p n (a i) (a i) ≤
        ∑ i, pairing2 (R ⊞₂ F) (layeredDigitSum S n (a i) fun o => E' ((), i.2) o + g i (Z o)) :=
      Finset.sum_le_sum fun i _ => by rw [inner_comm]; exact hci i
    linarith
  apply Top.eq_of_norm_sq_le_gram2
  · rw [MetricCone.normOf_box_sq, hny]
    linarith
  · rw [MetricCone.normOf_box_sq, hnR, hGramRFZero]
    linarith

end Aux

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_eq2 (w : Setup2 L) {P : Nat.Primes} (hP : P ∈ w.SubFamily) {n : ℕ} [NeZero ((P : ℕ) ^ n)] {κ : Type}
    [Fintype κ] [DecidableEq κ] [DecidableEq (L ≃ₐ[ℚ] L)] (a : κ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (ha : ∀ i, IsDecreasingProfile n (a i)) (hOneLeA3 : ∀ i j μ, a i j μ ≤ 1) (hPairZeroOne : ∀ i j μ, a i j μ = 0 ∨ a i j μ = 1)
    (hUniformExists : ∀ k l τ, k ≠ l → ZeroEstimates.Cone.blockMinGram (P : ℕ) n (a (k, τ)) (a (l, τ)) = 0) {Δ : Type} [Fintype Δ] {Z : SampleDomain → Δ}
    (hDataZ : Uniform2 Z) (E' : Unit × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n)) (hRenamed : Uniform2 (fun o i => E' i o))
    (hi : Indep (fun o i => E' i o) Z) (g : κ × (L ≃ₐ[ℚ] L) → Δ → ZMod ((P : ℕ) ^ n))
    (hIndexJ : Uniform2 (fun o (i : κ × (L ≃ₐ[ℚ] L)) => E' ((), i.2) o + g i (Z o))) :
    (coneSum Finset.univ fun i : κ × (L ≃ₐ[ℚ] L) =>
        w.toBase5.cone2 P n (a i) (fun o => E' ((), i.2) o + g i (Z o))) ⊞₂ w.reduce2 P (partitionValue w.W Z) =
      (coneSum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.toBase5.cone2 P n (∑ k, a (k, p.2)) (E' p)) ⊞₂
        w.reduce2 P (partitionValue w.W Z) := by
  by_cases h7 : 7 ≤ (P : ℕ)
  · have hip := TranslatedConeGram.gram_translated_cone_sum_nonpos w hP a ha hOneLeA3 hPairZeroOne hUniformExists hDataZ E' hRenamed hi g hIndexJ
    rw [w.reduceAt_partitionElement hP hDataZ.1] at hip
    erw [← (w.toBase5.core P).pushforward_partitionElement hDataZ.1] at hip
    simp only [ZeroEstimates.Setup2.cone2, dif_pos h7] at hip
    rw [← ZeroEstimates.shift_finsetBoxSum, ((w.toBase5.core P).gram_norm_pushforward _ _).1] at hip
    have key := boxSum_shift_merge (w.toBase5.sys P h7) a ha hOneLeA3 hUniformExists hDataZ.1 E' hRenamed hi g hIndexJ hip
    have hPushforwardEq := congrArg (w.toBase5.core P).shiftIncrement key
    erw [(w.toBase5.core P).pushforward_add, (w.toBase5.core P).pushforward_add, (w.toBase5.core P).pushforward_partitionElement hDataZ.1] at hPushforwardEq
    simp only [ZeroEstimates.shift_finsetBoxSum] at hPushforwardEq
    rw [w.reduceAt_partitionElement hP hDataZ.1]
    simp only [ZeroEstimates.Setup2.cone2, dif_pos h7]
    exact hPushforwardEq
  · simp only [ZeroEstimates.Setup2.cone2, dif_neg h7, finset_box_sum_zero6]

theorem gram_cone_partition_eq_zero (w : Setup2 L) {P : Nat.Primes} (hP : P ∈ w.SubFamily) {n : ℕ} [NeZero ((P : ℕ) ^ n)] {κ : Type}
    [Fintype κ] [DecidableEq κ] [DecidableEq (L ≃ₐ[ℚ] L)] (a : κ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (ha : ∀ i, IsDecreasingProfile n (a i)) (hOneLeA3 : ∀ i j μ, a i j μ ≤ 1) (hPairZeroOne : ∀ i j μ, a i j μ = 0 ∨ a i j μ = 1)
    (hUniformExists : ∀ k l τ, k ≠ l → ZeroEstimates.Cone.blockMinGram (P : ℕ) n (a (k, τ)) (a (l, τ)) = 0) {Δ : Type} [Fintype Δ] {Z : SampleDomain → Δ}
    (hDataZ : Uniform2 Z) (E' : Unit × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n)) (hRenamed : Uniform2 (fun o i => E' i o))
    (hi : Indep (fun o i => E' i o) Z) (g : κ × (L ≃ₐ[ℚ] L) → Δ → ZMod ((P : ℕ) ^ n))
    (hIndexJ : Uniform2 (fun o (i : κ × (L ≃ₐ[ℚ] L)) => E' ((), i.2) o + g i (Z o))) :
    pairing2 (coneSum Finset.univ fun i : κ × (L ≃ₐ[ℚ] L) =>
             w.toBase5.cone2 P n (a i) (fun o => E' ((), i.2) o + g i (Z o))) (w.reduce2 P (partitionValue w.W Z)) = 0 := by
  refine le_antisymm (TranslatedConeGram.gram_translated_cone_sum_nonpos w hP a ha hOneLeA3 hPairZeroOne hUniformExists hDataZ E' hRenamed hi g hIndexJ) ?_
  have hc := inner_comm (coneSum Finset.univ fun i : κ × (L ≃ₐ[ℚ] L) =>
      w.toBase5.cone2 P n (a i) (fun o => E' ((), i.2) o + g i (Z o))) (w.reduce2 P (partitionValue w.W Z))
  have h := AuxiliaryTheory.PrimeCoordinates.sum_inner_le_inner_finset_box_sum (w.reduce2 P (partitionValue w.W Z)) Finset.univ fun i : κ × (L ≃ₐ[ℚ] L) =>
    w.toBase5.cone2 P n (a i) (fun o => E' ((), i.2) o + g i (Z o))
  have h0 : ∑ i : κ × (L ≃ₐ[ℚ] L), pairing2 (w.reduce2 P (partitionValue w.W Z))
      (w.toBase5.cone2 P n (a i) (fun o => E' ((), i.2) o + g i (Z o))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨hu, hind⟩ := nondegenerate_indep_shift E' hRenamed hi g i
    rw [w.reduceAt_partitionElement hP hDataZ.1]
    exact w.gram_partition_cone_eq_zero P (ha i) hu hind
  exact le_of_le_of_eq ((le_of_eq h0.symm).trans h) hc.symm

end ZetaTheory.RealizationSystem.ShiftedConeMerging
