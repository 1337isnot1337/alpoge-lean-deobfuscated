/- Reading edition
Shows the renaming group acts compatibly with filtrations, fibre limits, midpoints and
scaling, proves paired cones plus partition terms are fixed by suitable renamings, and
assembles a local pairing estimate.
-/

module
public import P.AuxiliaryBounds.A.AveragedPairCombinationPairings

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.PairingAverages
open ZeroEstimates.Cone AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZeroEstimates.Cone.ConjugateBumpPerturbation

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : SampleDomain → ZMod (p ^ n)}


omit [W.IsDense] in
private theorem smul_eq_mapFiltration (g : RenamingGroup) (y : W.M.F) :
    g • y = FiniteRankModel.mapFiltration (W.act.hom g) (fun A => W.hActDim g Unit A) y := by
  show W.modularAction g y = _
  apply Filtration2.ext
  funext a
  rw [FiniteRankModel.isoTransfer_step, EquivariantModel.actOn_step]

omit [W.IsDense] in
private theorem smul_supportFiberLimit2 (g : RenamingGroup) (N' : Finset (OnePoint (PrimeFieldClosure p))) (z : OnePoint (PrimeFieldClosure p) → W.M.F)
    (s : OnePoint (PrimeFieldClosure p)) : g • supportFiberLimit p N' z s = supportFiberLimit p N' (fun v => g • z v) s := by
  simp only [smul_eq_mapFiltration]
  rw [supportFiberLimit_map]

omit [W.IsDense] in
private theorem smul_midpoint (g : RenamingGroup) (x y : W.M.F) : g • (x ⊞₂ y) = g • x ⊞₂ g • y :=
  W.actOn_add g x y

omit [W.IsDense] in
private theorem smul_nnreal_smul_comm (g : RenamingGroup) (c : ℝ≥0) (x : W.M.F) : g • (c • x) = c • (g • x) :=
  W.actOn_smul g c x

omit [W.IsDense] in
private theorem isFrameAtPrime_of_ne (hn : 1 ≤ n) (hE : Uniform2 (pair2 E₁ E₂)) {v w : OnePoint (ZMod p)} (hvw : w ≠ v)
    {L L' : SampleDomain → ZMod (p ^ n)} (hF : IsAdaptedProjectiveBasis E₁ E₂ v L L') : IsAdaptedProjectiveBasis E₁ E₂ w (projectiveForm E₁ E₂ w) L := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨g, -, rfl, -, u, hu⟩ := hF
  obtain ⟨ω₁, h₁⟩ := Uniform2.surjective hE ((1, 0) : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)))
  obtain ⟨ω₂, h₂⟩ := Uniform2.surjective hE ((0, 1) : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)))
  have a₁ : E₁ ω₁ = 1 := congrArg Prod.fst h₁
  have b₁ : E₂ ω₁ = 0 := congrArg Prod.snd h₁
  have a₂ : E₁ ω₂ = 0 := congrArg Prod.fst h₂
  have b₂ : E₂ ω₂ = 1 := congrArg Prod.snd h₂
  have e₁ := hu ω₁
  have e₂ := hu ω₂
  have hc : ∀ x : ZMod p, slotCompression p 0 ((x.val : ℕ) : ZMod (p ^ (n + 1))) = x := by
    intro x
    rw [slot_compression_zero_eq_cast2, map_natCast, ZMod.natCast_zmod_val]
  have hc' : ∀ x : ZMod p, slotCompression p 0 (x.cast : ZMod (p ^ (n + 1))) = x := by
    intro x
    rw [← ZMod.natCast_val, hc]
  have hDigitZeroOne : slotCompression p 0 (1 : ZMod (p ^ (n + 1))) = 1 := by rw [slot_compression_zero_eq_cast2, map_one]
  have hDigitZeroZero : slotCompression p 0 (0 : ZMod (p ^ (n + 1))) = 0 := by rw [slot_compression_zero_eq_cast2, map_zero]
  refine ⟨Matrix.of ![projectiveForm (p := p) (Ω := Fin 2) (fun i => if i = 0 then 1 else 0)
    (fun i => if i = 0 then 0 else 1) w, g 0], ?_, ?_, rfl, 1, fun ω => by simp⟩
  · rw [isUnit_iff_digit_zero_ne_zero, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [ratio_scalar_descends, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, a₁, b₁, a₂, b₂,
      mul_one, mul_zero, add_zero, zero_add] at e₁ e₂
    have hsub : ∀ x y : ZMod (p ^ (n + 1)), slotCompression p 0 (x - y) = slotCompression p 0 x - slotCompression p 0 y := by
      intro x y
      simp only [slot_compression_zero_eq_cast2, map_sub]
    rw [hsub, digit_zero_mul, digit_zero_mul, e₁, e₂]
    induction w using OnePoint.rec with
    | infty =>
      induction v using OnePoint.rec with
      | infty => exact absurd rfl hvw
      | coe s =>
        simp [projectiveForm, a₁, b₁, hDigitZeroOne, hDigitZeroZero]
    | coe s' =>
      induction v using OnePoint.rec with
      | infty =>
        simp [projectiveForm, b₁, b₂, hDigitZeroOne, hDigitZeroZero, hc']
      | coe s =>
        have hs : s' ≠ s := fun h => hvw (by rw [h])
        simp [projectiveForm, a₁, b₁, a₂, b₂, hDigitZeroOne, hc']
        intro h
        have h' : (u : ZMod p) * (s - s') = 0 := by linear_combination h
        rcases mul_eq_zero.1 h' with h'' | h''
        · exact u.ne_zero h''
        · exact hs (sub_eq_zero.1 h'').symm
  · funext ω
    induction w using OnePoint.rec with
    | infty => simp [ratio_scalar_descends, projectiveForm, Fin.sum_univ_two]
    | coe s' => simp [ratio_scalar_descends, projectiveForm, Fin.sum_univ_two]

private theorem pairedCone_add_partition_fixed_of_ne (hn : 1 ≤ n) {b e : ℕ → ℝ → ℝ≥0} (hb : IsDecreasingProfile n b) (he : IsDecreasingProfile n e)
    (hint : ∀ m, ∀ μ ∈ admissibleInterval p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) {ϱ : ℝ≥0} (hBZeroBound2 : ∀ μ ∈ admissibleInterval p, b 0 μ ≤ ϱ)
    (hE : Uniform2 (pair2 E₁ E₂)) {v w : OnePoint (ZMod p)} (hvw : w ≠ v) {L L' : SampleDomain → ZMod (p ^ n)}
    (hF : IsAdaptedProjectiveBasis E₁ E₂ v L L') {M : ℕ} {Z : SampleDomain → Fin M → ZMod (p ^ n)} (hT : Uniform2 (pair2 (pair2 E₁ E₂) Z))
    (σ : RenamingGroup) (hRenameL : rename2 σ L = L) (hRenameZ2 : rename2 σ Z = Z) (κ : (Fin M → ZMod (p ^ n)) → ZMod (p ^ n))
    (hRenameProjectiveForm : rename2 σ (projectiveForm E₁ E₂ w) = fun ω => projectiveForm E₁ E₂ w ω + κ (Z ω)) :
    σ • (pairedCone S n b e E₁ E₂ w ⊞₂ ϱ • partitionValue W Z) = pairedCone S n b e E₁ E₂ w ⊞₂ ϱ • partitionValue W Z := by
  have hFormPairAux := isFrameAtPrime_of_ne hn hE hvw hF
  have hFormLNondeg : Uniform2 (pair2 (projectiveForm E₁ E₂ w) L) := IsAdaptedProjectiveBasis.nondegenerate_pair_linear_forms hE hFormPairAux
  have hX : Uniform2 (projectiveForm E₁ E₂ w) := hFormLNondeg.of_pair_left
  have hL : Uniform2 L := hFormLNondeg.snd
  have hDataZ : Uniform2 Z := hT.snd
  have hIndepPairZ : Indep (pair2 E₁ E₂) Z := hT.linear_independent_of_cover
  have hfX := (determinedBy_of_frame hFormPairAux).1
  have hFactors4 := (determinedBy_of_frame hFormPairAux).2
  have hZIndepLForm : Indep Z (pair2 L (projectiveForm E₁ E₂ w)) :=
    hIndepPairZ.symm.mono (Locality.factors_through_self Z) fun ω ω' h => by
      simp only [pair2, Prod.mk.injEq] at h ⊢
      exact ⟨hFactors4 ω ω' (by simp [pair2, h.1, h.2]), hfX ω ω' (by simp [pair2, h.1, h.2])⟩
  have hLIndepZForm : Indep L (pair2 Z (projectiveForm E₁ E₂ w)) := (hZIndepLForm.box_assoc2 hFormLNondeg.linear_independent_of_cover.symm).2
  have hXZ : Indep (projectiveForm E₁ E₂ w) Z := hIndepPairZ.mono hfX (Locality.factors_through_self Z)
  have hX' : Uniform2 (fun ω => projectiveForm E₁ E₂ w ω + κ (Z ω)) :=
    (Uniform2.pair_add_comp_left (nondegenerate_pair_iff.2 ⟨hX, hDataZ, hXZ⟩) κ).of_pair_left
  have hScaledPartitionFixed2 : Invariant2 (pair2 Z (projectiveForm E₁ E₂ w)) (ϱ • partitionValue W Z) :=
    (fixed_smul_partition2 ϱ hDataZ).mono (Locality.fst_factors_through_pair Z _)
  have hFormFixedByZForm : Invariant2 (pair2 Z (projectiveForm E₁ E₂ w)) (layeredDigitSum S n b (projectiveForm E₁ E₂ w)) :=
    ((equivariant_polar_layered_digit_sum S hb).eqv.perm_apply_eq_of_fixes_torsion hX).mono (Locality.snd_factors_through_pair _ _)
  have hShiftedFormFixedByZForm : Invariant2 (pair2 Z (projectiveForm E₁ E₂ w)) (layeredDigitSum S n b fun ω => projectiveForm E₁ E₂ w ω + κ (Z ω)) :=
    ((equivariant_polar_layered_digit_sum S hb).eqv.perm_apply_eq_of_fixes_torsion hX').mono fun ω ω' h => by
      simp only [pair2, Prod.mk.injEq] at h
      simp only [h.1, h.2]
  have hN : InFixedPolar (layeredDigitSum S n e L) := (equivariant_polar_layered_digit_sum S he).outputNode L hL
  have hFixedL3 : Invariant2 L (layeredDigitSum S n e L) := (equivariant_polar_layered_digit_sum S he).eqv.perm_apply_eq_of_fixes_torsion hL
  rw [projective_eq_digit_sums_of_frame S hb he hint hE hFormPairAux, smul_midpoint, smul_midpoint, smul_nnreal_smul_comm,
    (equivariant_polar_layered_digit_sum S hb).eqv σ _ hX, hRenameProjectiveForm, (equivariant_polar_layered_digit_sum S he).eqv σ L hL, hRenameL, partitionElement_equivariant σ Z hDataZ, hRenameZ2,
    box_comm (layeredDigitSum S n b _) (layeredDigitSum S n e L), ← (dist_box_and_assoc_of_indep hLIndepZForm hN hFixedL3 hShiftedFormFixedByZForm hScaledPartitionFixed2).2,
    layeredDigitSum_shift_absorbed S κ hb hBZeroBound2 hX hXZ, (dist_box_and_assoc_of_indep hLIndepZForm hN hFixedL3 hFormFixedByZForm hScaledPartitionFixed2).2, box_comm (layeredDigitSum S n e L)]

private theorem pairedCone_add_partition_fixed {b e : ℕ → ℝ → ℝ≥0} (hb : IsDecreasingProfile n b) (he : IsDecreasingProfile n e)
    (hint : ∀ m, ∀ μ ∈ admissibleInterval p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) {ϱ : ℝ≥0} (hEZeroBound2 : ∀ μ ∈ admissibleInterval p, e 0 μ ≤ ϱ)
    (hE : Uniform2 (pair2 E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : SampleDomain → ZMod (p ^ n)}
    (hF : IsAdaptedProjectiveBasis E₁ E₂ v L L') {M : ℕ} {Z : SampleDomain → Fin M → ZMod (p ^ n)} (hT : Uniform2 (pair2 (pair2 E₁ E₂) Z))
    (σ : RenamingGroup) (hRenameL : rename2 σ L = L) (hRenameZ2 : rename2 σ Z = Z) (κ : (Fin M → ZMod (p ^ n)) → ZMod (p ^ n))
    (hRenameLPrime : rename2 σ L' = fun ω => L' ω + κ (Z ω)) :
    σ • (pairedCone S n b e E₁ E₂ v ⊞₂ ϱ • partitionValue W Z) = pairedCone S n b e E₁ E₂ v ⊞₂ ϱ • partitionValue W Z := by
  have hLLPrimeNondeg : Uniform2 (pair2 L L') := IsAdaptedProjectiveBasis.nondegenerate_pair_linear_forms hE hF
  have hL : Uniform2 L := hLLPrimeNondeg.of_pair_left
  have hL' : Uniform2 L' := hLLPrimeNondeg.snd
  have hDataZ : Uniform2 Z := hT.snd
  have hIndepPairZ : Indep (pair2 E₁ E₂) Z := hT.linear_independent_of_cover
  have hFactors4 := (determinedBy_of_frame hF).1
  have hPrimeFactors := (determinedBy_of_frame hF).2
  have hIndepZPair : Indep Z (pair2 L L') :=
    hIndepPairZ.symm.mono (Locality.factors_through_self Z) fun ω ω' h => by
      simp only [pair2, Prod.mk.injEq] at h ⊢
      exact ⟨hFactors4 ω ω' (by simp [pair2, h.1, h.2]), hPrimeFactors ω ω' (by simp [pair2, h.1, h.2])⟩
  have hLIndepZLPrime : Indep L (pair2 Z L') := (hIndepZPair.box_assoc2 hLLPrimeNondeg.linear_independent_of_cover).2
  have hLPrimeIndepZ2 : Indep L' Z := hIndepPairZ.mono hPrimeFactors (Locality.factors_through_self Z)
  have hY' : Uniform2 (fun ω => L' ω + κ (Z ω)) := (Uniform2.pair_add_comp_left (nondegenerate_pair_iff.2 ⟨hL', hDataZ, hLPrimeIndepZ2⟩) κ).of_pair_left
  have hScaledPartitionFixed2 : Invariant2 (pair2 Z L') (ϱ • partitionValue W Z) := (fixed_smul_partition2 ϱ hDataZ).mono (Locality.fst_factors_through_pair Z _)
  have hLPrimeFixedByZLPrime : Invariant2 (pair2 Z L') (layeredDigitSum S n e L') := ((equivariant_polar_layered_digit_sum S he).eqv.perm_apply_eq_of_fixes_torsion hL').mono (Locality.snd_factors_through_pair _ _)
  have hShiftedLPrimeFixed : Invariant2 (pair2 Z L') (layeredDigitSum S n e fun ω => L' ω + κ (Z ω)) :=
    ((equivariant_polar_layered_digit_sum S he).eqv.perm_apply_eq_of_fixes_torsion hY').mono fun ω ω' h => by
      simp only [pair2, Prod.mk.injEq] at h
      simp only [h.1, h.2]
  have hN : InFixedPolar (layeredDigitSum S n b L) := (equivariant_polar_layered_digit_sum S hb).outputNode L hL
  have hFixedL3 : Invariant2 L (layeredDigitSum S n b L) := (equivariant_polar_layered_digit_sum S hb).eqv.perm_apply_eq_of_fixes_torsion hL
  rw [projective_eq_digit_sums_of_frame S hb he hint hE hF, smul_midpoint, smul_midpoint, smul_nnreal_smul_comm,
    (equivariant_polar_layered_digit_sum S hb).eqv σ L hL, hRenameL, (equivariant_polar_layered_digit_sum S he).eqv σ L' hL', hRenameLPrime, partitionElement_equivariant σ Z hDataZ, hRenameZ2,
    ← (dist_box_and_assoc_of_indep hLIndepZLPrime hN hFixedL3 hShiftedLPrimeFixed hScaledPartitionFixed2).2, layeredDigitSum_shift_absorbed S κ he hEZeroBound2 hL' hLPrimeIndepZ2, (dist_box_and_assoc_of_indep hLIndepZLPrime hN hFixedL3 hLPrimeFixedByZLPrime hScaledPartitionFixed2).2]

theorem localPairing_pairedCone_estimate (hW : StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) {lo hi : ℝ}
    (hlo : 0 < lo) (hUSubsetIcc : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : Uniform2 (pair2 E₁ E₂))
    {v : OnePoint (ZMod p)} {L L' : SampleDomain → ZMod (p ^ n)} (hF : IsAdaptedProjectiveBasis E₁ E₂ v L L') (t θ : ℝ≥0)
    {I J : Finset CoordSlot} {M : ℕ} (hM : 1 ≤ M) {Z : SampleDomain → Fin M → ZMod (p ^ n)} (hNondeg34 : Uniform2 Z)
    (hZCopySupport : (SignedDigitExpansion.copySupport J).Is Z) (hI : DependsOn (pair2 E₁ E₂) (I : Set CoordSlot)) (hIJ : Disjoint I J) :
    ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) (t • layeredDigitSum S n (prefixProfile n (U.indicator 1)) L ⊞₂
        θ • layeredDigitSum S n (partialLayerProfile U m (N.card : ℝ≥0)⁻¹) L') (averagedCombination S n N U m E₁ E₂ hi.toNNReal Z) -
      hi.toNNReal * pairing2 (partitionValue W L') (θ • layeredDigitSum S n (partialLayerProfile U m (N.card : ℝ≥0)⁻¹) L') -
      norm2 (θ • layeredDigitSum S n (partialLayerProfile U m (N.card : ℝ≥0)⁻¹) L') *
        dist (averagedCombination S n N U m E₁ E₂ hi.toNNReal Z) (ProjectiveFiltration.constantLift _ (hi.toNNReal • partitionValue W Z)) / √(M : ℝ) ≤
      ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) (t • layeredDigitSum S n (prefixProfile n (U.indicator 1)) L)
        (averagedCombination S n N U m E₁ E₂ hi.toNNReal Z) := by
  classical
  have hn : 1 ≤ n := by omega
  have hF₀ := hF
  have hLLPrimeNondeg : Uniform2 (pair2 L L') := IsAdaptedProjectiveBasis.nondegenerate_pair_linear_forms hE hF
  have hL : Uniform2 L := hLLPrimeNondeg.of_pair_left
  have hL' : Uniform2 L' := hLLPrimeNondeg.snd
  have hIndepPairZ : Indep (pair2 E₁ E₂) Z :=
    indep_of_disjoint_supports hI (Locality.dependsOn_of_copySupport_is hZCopySupport) hIJ
  have hT : Uniform2 (pair2 (pair2 E₁ E₂) Z) := nondegenerate_pair_iff.2 ⟨hE, hNondeg34, hIndepPairZ⟩
  obtain ⟨g, hg, hGFirstCondition, hGSecondCondition, -⟩ := hF₀
  have hgh : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hg
  have hInvColFirstEntry : g 0 0 * g⁻¹ 0 1 + g 0 1 * g⁻¹ 1 1 = 0 := by
    have := congrFun (congrFun hgh 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hInvColSecondEntry : g 1 0 * g⁻¹ 0 1 + g 1 1 * g⁻¹ 1 1 = 1 := by
    have := congrFun (congrFun hgh 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hEZDependsOnUnion : DependsOn (pair2 (pair2 E₁ E₂) Z) ((I ∪ J : Finset CoordSlot) : Set CoordSlot) := by
    have h1 := hI.mono (show ((I : Set CoordSlot)) ⊆ ((I ∪ J : Finset CoordSlot) : Set CoordSlot) by simp)
    have h2 := (Locality.dependsOn_of_copySupport_is hZCopySupport).mono
      (show ((J : Set CoordSlot)) ⊆ ((I ∪ J : Finset CoordSlot) : Set CoordSlot) by simp)
    intro x y hxy
    exact Prod.ext (h1 hxy) (h2 hxy)
  have hex : ∀ j : Fin M, ∃ σ : RenamingGroup, rename2 σ (pair2 (pair2 E₁ E₂) Z) =
      pair2 (fun ω => pair2 E₁ E₂ ω + (g⁻¹ 0 1 * Z ω j, g⁻¹ 1 1 * Z ω j)) Z := by
    intro j
    have hT' := Uniform2.pair_add_comp_left hT fun z => (g⁻¹ 0 1 * z j, g⁻¹ 1 1 * z j)
    have hShiftedEZDependsOn : DependsOn (pair2 (fun ω => pair2 E₁ E₂ ω + (g⁻¹ 0 1 * Z ω j, g⁻¹ 1 1 * Z ω j)) Z)
        ((I ∪ J : Finset CoordSlot) : Set CoordSlot) := by
      intro x y hxy
      have h := hEZDependsOnUnion hxy
      simp only [pair2, Prod.mk.injEq] at h ⊢
      rw [h.1.1, h.1.2, h.2]
      simp
    obtain ⟨σ, -, hσ⟩ := conj hEZDependsOnUnion hShiftedEZDependsOn (Locality.same_law_of_nondegenerate hT hT')
    exact ⟨σ, hσ⟩
  choose σ hσ using hex
  have hRenameEOne : ∀ j, rename2 (σ j) E₁ = fun ω => E₁ ω + g⁻¹ 0 1 * Z ω j := fun j =>
    funext fun ω => congrArg (fun f => (f ω).1.1) (hσ j)
  have hRenameETwo : ∀ j, rename2 (σ j) E₂ = fun ω => E₂ ω + g⁻¹ 1 1 * Z ω j := fun j =>
    funext fun ω => congrArg (fun f => (f ω).1.2) (hσ j)
  have hRenameZ2 : ∀ j, rename2 (σ j) Z = Z := fun j => funext fun ω => congrArg (fun f => (f ω).2) (hσ j)
  have hRenameL : ∀ j, rename2 (σ j) L = L := by
    intro j
    funext ω
    have e1 := congrFun (hRenameEOne j) ω
    have e2 := congrFun (hRenameETwo j) ω
    simp only [rename2, Function.comp_apply] at e1 e2 ⊢
    rw [hGFirstCondition]
    simp only [ratio_scalar_descends, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, e1, e2]
    linear_combination Z ω j * hInvColFirstEntry
  have hRenameLPrime : ∀ j, rename2 (σ j) L' = fun ω => L' ω + Z ω j := by
    intro j
    funext ω
    have e1 := congrFun (hRenameEOne j) ω
    have e2 := congrFun (hRenameETwo j) ω
    simp only [rename2, Function.comp_apply] at e1 e2 ⊢
    rw [hGSecondCondition]
    simp only [ratio_scalar_descends, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, e1, e2]
    linear_combination Z ω j * hInvColSecondEntry
  have hRenameProjectiveForm : ∀ j w, rename2 (σ j) (projectiveForm E₁ E₂ w) = fun ω => projectiveForm E₁ E₂ w ω +
      projectiveForm (p := p) (Ω := Unit) (fun _ => g⁻¹ 0 1) (fun _ => g⁻¹ 1 1) w () * Z ω j := by
    intro j w
    funext ω
    have e1 := congrFun (hRenameEOne j) ω
    have e2 := congrFun (hRenameETwo j) ω
    simp only [rename2, Function.comp_apply] at e1 e2
    induction w using OnePoint.rec with
    | infty => simpa [rename2, projectiveForm] using e2
    | coe s =>
      simp only [rename2, Function.comp_apply, projectiveForm, e1, e2]
      ring
  have hb := decreasing_truncated_conj (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := decreasing_truncated_conj (n := n) hW hU hUI (j := m) (by omega)
  have hint : ∀ i, ∀ μ ∈ admissibleInterval p, prefixProfile m (indicatorWeight U) i μ ≤ prefixProfile (m + 1) (indicatorWeight U) i μ ∧
      prefixProfile (m + 1) (indicatorWeight U) (i + 1) μ ≤ prefixProfile m (indicatorWeight U) i μ := by
    intro i μ _
    simp only [prefixProfile]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have hTorusConjugateLeHi : ∀ μ, indicatorWeight U μ ≤ hi.toNNReal := fun μ => by
    by_cases hμ : μ ∈ U
    · simp only [indicatorWeight, Set.indicator_of_mem hμ]
      exact Real.toNNReal_le_toNNReal (hUSubsetIcc hμ).2
    · simp [indicatorWeight, Set.indicator_of_notMem hμ]
  have hWindowValueLeHi : ∀ μ ∈ admissibleInterval p, prefixProfile (m + 1) (indicatorWeight U) 0 μ ≤ hi.toNNReal := fun μ _ => by
    simp only [prefixProfile, Nat.succ_pos m, ite_true]
    exact hTorusConjugateLeHi μ
  have he0 : ∀ μ ∈ admissibleInterval p, prefixProfile m (indicatorWeight U) 0 μ ≤ hi.toNNReal := fun μ _ => by
    simp only [prefixProfile]
    split_ifs
    · exact hTorusConjugateLeHi μ
    · exact zero_le
  have hSigmaAction : ∀ j s', σ j • (averagedCombination S n N U m E₁ E₂ hi.toNNReal Z).eval2 s' =
      (averagedCombination S n N U m E₁ E₂ hi.toNNReal Z).eval2 s' := by
    intro j s'
    unfold averagedCombination hEval6
    have hSigmaBoxAction : ∀ w : OnePoint (ZMod p), σ j • (pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ w ⊞₂
        hi.toNNReal • partitionValue W Z) = pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ w ⊞₂
        hi.toNNReal • partitionValue W Z := by
      intro w
      by_cases hwv : w = v
      · rw [hwv]
        exact pairedCone_add_partition_fixed S hb he hint he0 hE hF hT (σ j) (hRenameL j) (hRenameZ2 j) (fun z => z j) (hRenameLPrime j)
      · exact pairedCone_add_partition_fixed_of_ne S hn hb he hint hWindowValueLeHi hE hwv hF hT (σ j) (hRenameL j) (hRenameZ2 j)
          (fun z => projectiveForm (p := p) (Ω := Unit) (fun _ => g⁻¹ 0 1) (fun _ => g⁻¹ 1 1) w () * z j) (hRenameProjectiveForm j w)
    rw [ProjectiveFiltration.eval_smul_of_ne_zero, generic_fiber_projective_limit, smul_nnreal_smul_comm, smul_supportFiberLimit2, supportFiberLimit_congr p _ _ _ _ fun x _ => hSigmaBoxAction _]
  have hε : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N.card by omega))
  have hpe := decreasing_lowerBump hW hU hUI hm hε
  have hThetaAux := isDecreasingProfile_smul4 θ hpe
  have hIndicatorMeasurable : Measurable (U.indicator (1 : ℝ → ℝ≥0)) := measurable_const.indicator hU
  have h1b : ∃ B : ℝ≥0, ∀ μ, U.indicator (1 : ℝ → ℝ≥0) μ ≤ B := ⟨1, fun μ => by
    by_cases hμ : μ ∈ U <;> simp [hμ]⟩
  have hx := isDecreasingProfile_tower (n := n) hIndicatorMeasurable h1b
  have hxt := isDecreasingProfile_smul4 t hx
  have hPrimeFactors := (determinedBy_of_frame hF).2
  have hFactors4 := (determinedBy_of_frame hF).1
  have hLPrimeIndepZ : Indep L' Z := hIndepPairZ.mono hPrimeFactors (Locality.factors_through_self Z)
  have hYW : Uniform2 (pair2 L' Z) := nondegenerate_pair_iff.2 ⟨hL', hNondeg34, hLPrimeIndepZ⟩
  have hIndepZPair : Indep Z (pair2 L L') :=
    hIndepPairZ.symm.mono (Locality.factors_through_self Z) fun ω ω' h => by
      simp only [pair2, Prod.mk.injEq] at h ⊢
      exact ⟨hFactors4 ω ω' (by simp [pair2, h.1, h.2]), hPrimeFactors ω ω' (by simp [pair2, h.1, h.2])⟩
  have hLIndepLPrimeZ : Indep L (pair2 L' Z) :=
    ((hIndepZPair.box_assoc2 hLLPrimeNondeg.linear_independent_of_cover).2).mono (Locality.factors_through_self L) fun ω ω' h => by
      simp only [pair2, Prod.mk.injEq] at h ⊢
      exact ⟨h.2, h.1⟩
  have key := localPairing_shift_average_bound (averagedCombination S n N U m E₁ E₂ hi.toNNReal Z) (embed2 (K := PrimeFieldClosure p) p v) hM hYW hLIndepLPrimeZ
    ((equivariant_polar_layered_digit_sum S hxt).outputNode L hL) ((equivariant_polar_layered_digit_sum S hxt).eqv.perm_apply_eq_of_fixes_torsion hL) (equivariant_polar_layered_digit_sum S hThetaAux) hi.toNNReal σ hRenameL hRenameLPrime hSigmaAction
  rw [layeredDigitSum_smul S hx t hL, layeredDigitSum_smul S hpe θ hL'] at key
  exact key

end ZeroEstimates.PairingAverages
