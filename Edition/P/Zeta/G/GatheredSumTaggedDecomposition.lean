/- Reading edition
Derives suffix flatness and orthogonality for jointly nondegenerate gathered terms,
approximates their reflected sum by summed tagged consistency rows, and proves a
superadditive lower bound for the boundary functional.
-/

module

public import P.Zeta.L.LocalSequenceCoverStructure
public import P.Zeta.G.GatheredPartitionSumFlatness
public import P.Zeta.S.StabilizerFixedSetPairRelation
public import P.Zeta.R.ReductionAndDisjointSupportEstimates
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.GatheredSumEstimates.SequenceBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field ZetaTheory.ZeroDensityData2

theorem foldr_indicator_smul_eq_filter {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {ν : Type} (D : ν → Prop)
    [DecidablePred D] (y : ν → X) (l : List ν) :
    (l.map fun i => (if D i then (1 : ℝ≥0) else 0) • y i).foldr (· ⊞₂ ·) 0 =
      ((l.filter fun i => decide (D i)).map y).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases hi : D i
    · rw [List.map_cons, List.foldr_cons, List.filter_cons_of_pos (by simpa using hi), List.map_cons,
        List.foldr_cons, if_pos hi, one_smul, ih]
    · rw [List.map_cons, List.foldr_cons, List.filter_cons_of_neg (by simpa using hi), if_neg hi,
        MetricCone.zero_smul2, MetricCone.zero_box, ih]

theorem filter_mem_of_nodup_suffix {ν : Type} [DecidableEq ν] {l m : List ν} (hl : l.Nodup) (hm : m <:+ l) :
    (l.filter fun i => decide (i ∈ m)) = m := by
  obtain ⟨pre, rfl⟩ := hm
  have hd := List.disjoint_of_nodup_append hl
  rw [List.filter_append, List.filter_eq_nil_iff.2 (fun a ha => by simpa using fun h' => hd ha h'),
    List.filter_eq_self.2 (fun a ha => by simpa using ha), List.nil_append]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem gatherAt_suffix_flat_and_orth : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → GaloisWeightFamily L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.SizeParams m (a i) (q i)) →
      E.jointlyNondegenerate X → ∀ (i : ν) (l : List ν), (i :: l) <:+ (Finset.univ : Finset ν).toList →
      (E.ℛ.evalOrZero (a i) (q i) (X i), E.ℛ.evalOrZero (a i) (q i) (X i)) ∈ gatheredPairSet E.ℛ E.g ∧
      E.IsFlatAt ((l.map fun j => E.ℛ.evalOrZero (a j) (q j) (X j)).foldr (· ⊞₂ ·) 0) ∧
      IsSeparatedSupport E.w.toExt {E.ℛ.evalOrZero (a i) (q i) (X i)} {(l.map fun j => E.ℛ.evalOrZero (a j) (q j) (X j)).foldr (· ⊞₂ ·) 0} ∧
      pairing2 (E.ℛ.evalOrZero (a i) (q i) (X i)) ((l.map fun j => E.ℛ.evalOrZero (a j) (q j) (X j)).foldr (· ⊞₂ ·) 0) = 0 := by
  intro κ
  obtain ⟨c, hc⟩ := isFlatAt_boxSum_gather_partition (L := L) κ
  refine ⟨c, fun E hE ν _ _ m a q _ X hcard hConstantCase2 hIndexJ i l hConsSuffix => ?_⟩
  set y : ν → E.w.W.M.F := fun j => E.ℛ.evalOrZero (a j) (q j) (X j) with hy
  have hU : ∀ j, Uniform2 (X j) := (nondegenerate_family_iff (E := X)).1 hIndexJ |>.1
  have hAllA : ∀ j, ShiftChainCondition E.w E.sc E.depth6 E.B m (a j) := fun j =>
    ⟨(hConstantCase2 j).1, (hConstantCase2 j).2.1, E.g, E.width_params_exist, E.hAdmit, (hConstantCase2 j).2.2.2.1⟩
  have hfix : ∀ j, Invariant2 (X j) (y j) := fun j => E.ℛ.fix (X j) (hAllA j) (hConstantCase2 j).2.2.2.2 (hU j)
  have hConsNodup : (i :: l).Nodup := (Finset.nodup_toList _).sublist hConsSuffix.sublist
  have hINotMem : i ∉ l := (List.nodup_cons.1 hConsNodup).1
  have hl : l <:+ (Finset.univ : Finset ν).toList := (List.suffix_cons i l).trans hConsSuffix
  have hFoldrEqBoxSum : (l.map y).foldr (· ⊞₂ ·) 0 = coneSum Finset.univ fun j => (if j ∈ l then (1 : ℝ≥0) else 0) • y j := by
    unfold coneSum
    refine Eq.symm ((foldr_indicator_smul_eq_filter (fun j => j ∈ l) y _).trans ?_)
    beta_reduce
    rw [filter_mem_of_nodup_suffix (Finset.nodup_toList _) hl]
  have hEmptyBoxSum : ∀ f : Empty → E.w.W.M.F, coneSum Finset.univ f = 0 := fun f => by
    simp [coneSum]
  have ht := hc E hE (μ := Empty) m a q X (fun _ => Unit) (fun j => j.elim)
    (fun j => if j ∈ l then 1 else 0) (fun _ => 0) hcard
    (by simpa using pow_nonneg (by linarith [E.hundred_le] : (0 : ℝ) ≤ E.Z) κ) hConstantCase2 hU (fun j => j.elim)
    (fun j => j.elim) (fun j => by split_ifs <;> simp) (fun j => j.elim)
  rw [hEmptyBoxSum, box_zero, ← hFoldrEqBoxSum] at ht
  let T' : SampleDomain → ∀ z : {z // z ≠ i}, ResidueVector E.w.D (q z.1) := fun ω z => X z.1 ω
  have hXiTPairNondeg : Uniform2 (pair2 (X i) T') :=
    Locality.nondegenerate_comp_equiv hIndexJ (Equiv.piSplitAt i (fun z => ResidueVector E.w.D (q z)))
  have hFoldFixed : ∀ l' : List ν, (∀ j ∈ l', j ≠ i) → Invariant2 T' ((l'.map y).foldr (· ⊞₂ ·) 0) := by
    intro l' hl'
    induction l' with
    | nil => exact (stabilizer_fixed_closed_subcone T').1.zero
    | cons j l' ih =>
      have hj : j ≠ i := hl' j (by simp)
      exact (stabilizer_fixed_closed_subcone T').1.box _ (Invariant2.mono (hfix j) (fun ω ω' h => congrFun h ⟨j, hj⟩)) _
        (ih fun k hk => hl' k (by simp [hk]))
  have hap : IsSeparatedSupport E.w.toExt {y i} {(l.map y).foldr (· ⊞₂ ·) 0} :=
    ImportedHeightTransferSite.fixedByStabilizer_pair_relation hXiTPairNondeg (fun z hz => by rw [Set.mem_singleton_iff.1 hz]; exact hfix i)
      (fun z hz => by
        rw [Set.mem_singleton_iff.1 hz]
        exact hFoldFixed l fun j hj hji => hINotMem (hji ▸ hj))
  refine ⟨⟨m, q i, inferInstance, a i, a i, X i, (hConstantCase2 i).1, (hConstantCase2 i).2.1, (hConstantCase2 i).2.2.2.1, (hConstantCase2 i).2.2.2.1,
    (hConstantCase2 i).2.2.2.2, hU i, rfl⟩, ht, hap, ?_⟩
  obtain ⟨g, I, I', hd, hA, hB⟩ := hap
  have h1 := ImportedHeightTransferSite.DisjointCopyAveraging.gram_eq_zero_of_disjoint_support2 (h := E.w.toExt) hd (g • y i)
    ⟨(E.ℛ.outputNode (X i) (hAllA i) (hConstantCase2 i).2.2.2.2 (hU i)).g g, hA _ (Set.mem_singleton _)⟩
    (g • (l.map y).foldr (· ⊞₂ ·) 0) (hB _ (Set.mem_singleton _))
  rwa [inner_smul_smul2] at h1

end ZetaTheory.GatheredSumEstimates.SequenceBounds

namespace ZetaTheory.GatheredSumEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field ZetaTheory.ZeroDensityData2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_mapRefl_gatheredSum_tagged_le : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → GaloisWeightFamily L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.SizeParams m (a i) (q i)) →
      E.jointlyNondegenerate X →
      dist (E.S.reduce2 (E.combinedOutput a q X)) (coneSum Finset.univ fun i => E.restrictedGather (a i) (q i) (X i)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hc₁⟩ := SequenceBounds.gatherAt_suffix_flat_and_orth (L := L) κ
  refine ⟨max c₁ (2 * (κ + k + 1)), fun E hE ν _ _ m a q _ X hcard hConstantCase2 hIndexJ => ?_⟩
  have hDepth6 : E.withinBounds c₁ := hE.mono (le_max_left _ _)
  obtain ⟨-, hZT, hGammaBound18⟩ := hE
  set y : ν → E.w.W.M.F := fun j => E.ℛ.evalOrZero (a j) (q j) (X j) with hy
  set e : ℝ := 2 * (E.Z ^ (κ + k + 1))⁻¹ with he
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hZPos : (0 : ℝ) < E.Z := by linarith
  have hOneLeT5 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hTPos : (0 : ℝ) < E.sc.T := by linarith
  have he0 : 0 ≤ e := by positivity
  have hTwiceErrorLeSq : 2 * (E.γ + E.sc.T * (E.sc.T ^ 2)⁻¹) ≤ e ^ 2 := by
    have hc0 : max c₁ (2 * (κ + k + 1)) ≠ 0 := by
      have := le_max_right c₁ (2 * (κ + k + 1)); omega
    have hγ : E.γ ≤ E.sc.T⁻¹ := hGammaBound18.trans (inv_anti₀ hTPos (le_self_pow₀ hOneLeT5 hc0))
    have hZPowLeT : E.Z ^ ((κ + k + 1) * 2) ≤ E.sc.T := by
      refine le_trans (pow_le_pow_right₀ hOneLeZ ?_) hZT
      have := le_max_right c₁ (2 * (κ + k + 1)); omega
    have hTMulInvSq : E.sc.T * (E.sc.T ^ 2)⁻¹ = E.sc.T⁻¹ := by
      rw [pow_two, mul_inv, ← mul_assoc, mul_inv_cancel₀ hTPos.ne', one_mul]
    have hTi : E.sc.T⁻¹ ≤ (E.Z ^ ((κ + k + 1) * 2))⁻¹ := inv_anti₀ (by positivity) hZPowLeT
    rw [hTMulInvSq, he, mul_pow, inv_pow, ← pow_mul]
    linarith
  have key : ∀ l : List ν, l <:+ (Finset.univ : Finset ν).toList →
      dist (E.S.reduce2 ((l.map y).foldr (· ⊞₂ ·) 0)) ((l.map fun j => E.S.reduce2 (y j)).foldr (· ⊞₂ ·) 0) ≤
        l.length * e := by
    intro l hl
    induction l with
    | nil =>
      have h0 := ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict E.S 0
      simp only [List.map_nil, List.foldr_nil, List.length_nil, CharP.cast_eq_zero, zero_mul]
      unfold norm2 at h0
      rw [h0, dist_self]
    | cons i l ih =>
      obtain ⟨hNondegPair12, hEquidistrib, hap, hip⟩ := hc₁ E hDepth6 m a q X hcard hConstantCase2 hIndexJ i l hl
      have ih' := ih ((List.suffix_cons i l).trans hl)
      set S := (l.map y).foldr (· ⊞₂ ·) 0 with hS
      set R := (l.map fun j => E.S.reduce2 (y j)).foldr (· ⊞₂ ·) 0 with hR
      have hPairErrorLe : pairing2 (E.S.reduce2 (y i)) (E.S.reduce2 S) ≤ E.γ + E.sc.T * (E.sc.T ^ 2)⁻¹ :=
        E.indep.trace_zero_on_real_span (y i) (y i) hNondegPair12 S hEquidistrib.1 hap ((E.sc.T ^ 2)⁻¹) (by positivity) hEquidistrib.2
      have hsq := ImportedHeightTransferSite.ReductionIndependence.dist_sq_reduce_box_le_gram_gap E.S (y i) S
      rw [hip, sub_zero] at hsq
      have hBoxAddDistLe : dist (E.S.reduce2 (y i ⊞₂ S)) (E.S.reduce2 (y i) ⊞₂ E.S.reduce2 S) ≤ e :=
        (pow_le_pow_iff_left₀ dist_nonneg he0 two_ne_zero).1 (by linarith)
      have hBoxAddEstimate := dist_box_eq_of_compatible (E.S.reduce2 (y i)) (E.S.reduce2 S) (E.S.reduce2 (y i)) R
      rw [dist_self, zero_add] at hBoxAddEstimate
      show dist (E.S.reduce2 (y i ⊞₂ S)) (E.S.reduce2 (y i) ⊞₂ R) ≤ ((i :: l).length : ℝ) * e
      calc dist (E.S.reduce2 (y i ⊞₂ S)) (E.S.reduce2 (y i) ⊞₂ R)
          ≤ dist (E.S.reduce2 (y i ⊞₂ S)) (E.S.reduce2 (y i) ⊞₂ E.S.reduce2 S) +
            dist (E.S.reduce2 (y i) ⊞₂ E.S.reduce2 S) (E.S.reduce2 (y i) ⊞₂ R) := dist_triangle _ _ _
        _ ≤ e + l.length * e := by linarith
        _ = ((i :: l).length : ℝ) * e := by rw [List.length_cons]; push_cast; ring
  have hfin := key _ List.suffix_rfl
  have hlen : ((Finset.univ : Finset ν).toList.length : ℝ) = Fintype.card ν := by
    rw [Finset.length_toList, Finset.card_univ]
  rw [hlen] at hfin
  refine hfin.trans ?_
  have hInvZPowNonneg : (0 : ℝ) ≤ (E.Z ^ k)⁻¹ := by positivity
  have h2 : 2 * E.Z⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hZPos]; linarith [E.hundred_le]
  calc (Fintype.card ν : ℝ) * e ≤ E.Z ^ κ * e := mul_le_mul_of_nonneg_right hcard he0
    _ = (E.Z ^ k)⁻¹ * (2 * E.Z⁻¹) := by
        rw [he, show κ + k + 1 = κ + k + 1 from rfl, pow_succ, pow_add]
        field_simp
    _ ≤ (E.Z ^ k)⁻¹ := by nlinarith

theorem gatheredSum_b_lower_bound : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → GaloisWeightFamily L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.SizeParams m (a i) (q i)) →
      E.jointlyNondegenerate X → ∀ n : E.S.X, E.S.volume3 n = 0 → dist n ImportedChain.o ≤ E.A * E.sc.T →
        ∑ i, E.S.b (E.ℛ.evalOrZero (a i) (q i) (X i)) n - E.A * (E.Z ^ k)⁻¹ ≤ E.S.b (E.combinedOutput a q X) n := by
  intro κ k
  obtain ⟨c₁, hc₁⟩ := SequenceBounds.gatherAt_suffix_flat_and_orth (L := L) κ
  refine ⟨max c₁ (κ + k + 1), fun E hE ν _ _ m a q _ X hcard hConstantCase2 hIndexJ n hn hno => ?_⟩
  have hDepth6 : E.withinBounds c₁ := hE.mono (le_max_left _ _)
  obtain ⟨-, hZT, hGammaBound18⟩ := hE
  set y : ν → E.w.W.M.F := fun j => E.ℛ.evalOrZero (a j) (q j) (X j) with hy
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hZPos : (0 : ℝ) < E.Z := by linarith
  have hOneLeT5 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have key : ∀ l : List ν, l <:+ (Finset.univ : Finset ν).toList →
      (l.map fun j => E.S.b (y j) n).sum - l.length * ((E.A : ℝ) * E.γ) ≤
        E.S.b ((l.map y).foldr (· ⊞₂ ·) 0) n := by
    intro l hl
    induction l with
    | nil =>
      have h0 := E.S.stageFactor.busemann_smul_shift 0 0 (0 : E.w.W.M.F) n
      rw [MetricCone.smul_zero2, Filtration2.translate_zero, NNReal.coe_zero, zero_mul] at h0
      simp only [List.map_nil, List.sum_nil, List.length_nil, CharP.cast_eq_zero, zero_mul, sub_zero,
        List.foldr_nil]
      exact h0.ge
    | cons i l ih =>
      obtain ⟨hNondegPair12, hEquidistrib, hap, -⟩ := hc₁ E hDepth6 m a q X hcard hConstantCase2 hIndexJ i l hl
      have ih' := ih ((List.suffix_cons i l).trans hl)
      have hsup : E.S.b (y i) n + E.S.b ((l.map y).foldr (· ⊞₂ ·) 0) n - (E.A : ℝ) * E.γ ≤
          E.S.b (y i ⊞₂ (l.map y).foldr (· ⊞₂ ·) 0) n :=
        E.indep.sup (y i) (y i) hNondegPair12 _ hEquidistrib.1 hap n hn hno
      simp only [List.map_cons, List.sum_cons, List.foldr_cons, List.length_cons]
      push_cast
      linarith
  have hfin := key _ List.suffix_rfl
  have hlen : ((Finset.univ : Finset ν).toList.length : ℝ) = Fintype.card ν := by
    rw [Finset.length_toList, Finset.card_univ]
  have hsum : ((Finset.univ : Finset ν).toList.map fun j => E.S.b (y j) n).sum = ∑ i, E.S.b (y i) n :=
    Finset.sum_map_toList _ _
  rw [hlen, hsum] at hfin
  have hγ : E.γ ≤ (E.Z ^ (κ + k))⁻¹ := by
    refine hGammaBound18.trans (inv_anti₀ (by positivity) ?_)
    calc E.Z ^ (κ + k) ≤ E.Z ^ max c₁ (κ + k + 1) :=
          pow_le_pow_right₀ hOneLeZ (by have := le_max_right c₁ (κ + k + 1); omega)
      _ ≤ E.sc.T := hZT
      _ ≤ E.sc.T ^ max c₁ (κ + k + 1) :=
          le_self_pow₀ hOneLeT5 (by have := le_max_right c₁ (κ + k + 1); omega)
  have hcg : (Fintype.card ν : ℝ) * E.γ ≤ (E.Z ^ k)⁻¹ := by
    calc (Fintype.card ν : ℝ) * E.γ ≤ E.Z ^ κ * (E.Z ^ (κ + k))⁻¹ :=
          mul_le_mul hcard hγ E.hRadiusPos5.le (by positivity)
      _ = (E.Z ^ k)⁻¹ := by rw [pow_add]; field_simp
  have hANonneg : (0 : ℝ) ≤ E.A := NNReal.coe_nonneg _
  have hCardAGammaLe : (Fintype.card ν : ℝ) * ((E.A : ℝ) * E.γ) ≤ E.A * (E.Z ^ k)⁻¹ := by
    calc (Fintype.card ν : ℝ) * ((E.A : ℝ) * E.γ) = E.A * ((Fintype.card ν : ℝ) * E.γ) := by ring
      _ ≤ E.A * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left hcg hANonneg
  refine le_trans ?_ hfin
  linarith

end ZetaTheory.GatheredSumEstimates

end
