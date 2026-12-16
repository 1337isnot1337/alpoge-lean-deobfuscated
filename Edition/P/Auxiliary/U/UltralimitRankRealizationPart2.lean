/- Reading edition
Defines truncation to admissible paths and evaluates block systems along the hyperfilter,
proving existence of limit realizations with exponential tag behaviour and assembling them
into a global limit relation.
-/

module

public import P.Auxiliary.S.StaircaseComparisonBoundsPart2
public import P.Auxiliary.D.DisjointUnionSplitTransferPart2

@[expose] public section

open Finset Filter Topology
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.Transfer2

variable {I I' J : Finset BinaryIndex} {ι κ : Type} [Fintype ι] [Fintype κ] {F : Flat}

def val (F : Flat) (I : Finset BinaryIndex) (b : κ → Tag (PartitionPath BinaryIndex)) (a : ι → Tag (PartitionPath BinaryIndex))
    (m : Matrix κ ι ℚ) (j : ℕ) : ℝ :=
  (matrixPair 1 (fun k => (canonicalConfig I j (b k).c).up (-(b k).h)) (fun i => (canonicalConfig I j (a i).c).up (a i).h)
    m).ex F 1

theorem hyperfilter_le_atTop2 : (hyperUltrafilter : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop

private theorem mul_up_eq_up_mul {A B : Type} (e : Compatibility A) (f : Compatibility B) (c : ℝ) :
    (e.mul f).up c = (e.up c).mul f := by
  simp only [Compatibility.mul, Compatibility.up]; congr 1; ring

private theorem le_of_forall_one_lt_le_mul {u v : ℝ} (h : ∀ η > (1 : ℝ), u ≤ η * v) : u ≤ v := by
  have ht : Tendsto (fun η : ℝ => η * v) (𝓝[>] 1) (𝓝 v) := by
    simpa using ((tendsto_id (x := 𝓝 (1 : ℝ))).mul_const v).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall h)

private theorem tendsto_val_mul_top_path (I' : Finset BinaryIndex) {b : κ → Tag (PartitionPath BinaryIndex)}
    {a : ι → Tag (PartitionPath BinaryIndex)} {m : Matrix κ ι ℚ} {v : ℝ} (h : Tendsto (val F I b a m) hyperUltrafilter (𝓝 v)) :
    Tendsto (fun j => (matrixPair 1
      (fun k : κ × Unit => ((canonicalConfig I j (b k.1).c).mul (canonicalConfig I' j .zeroPath)).up (-(b k.1).h))
      (fun i : ι × Unit => ((canonicalConfig I j (a i.1).c).mul (canonicalConfig I' j .zeroPath)).up (a i.1).h)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))).ex F 1) hyperUltrafilter (𝓝 v) := by
  have hSupNormNonneg : ∀ {A : Type} (e : Compatibility A), 0 ≤ e.radius2 := fun e => Real.iSup_nonneg fun _ => norm_nonneg _
  have s0 : ∀ j, 0 ≤ ∑ k, (canonicalConfig I j (b k).c).radius2 := fun j => sum_nonneg fun _ _ => hSupNormNonneg _
  have s1 : ∀ j, 0 ≤ ∑ i, (canonicalConfig I j (a i).c).radius2 := fun j => sum_nonneg fun _ _ => hSupNormNonneg _
  have hR := ((tendsto_finsetSum univ fun k _ => tendsto_radius_bound_zero I (b k).c).add
    (tendsto_finsetSum univ fun i _ => tendsto_radius_bound_zero I (a i).c)).mono_left hyperfilter_le_atTop2
  have hWeightedValTendsto : Tendsto (fun j => val F I b a m j * Real.exp (7 * (∑ k, (canonicalConfig I j (b k).c).radius2 +
      ∑ i, (canonicalConfig I j (a i).c).radius2) * (Real.log (Fintype.card (ι × Unit)) +
      Real.log (Fintype.card (κ × Unit))) / 1)) hyperUltrafilter (𝓝 v) := by
    simpa using h.mul ((Real.continuous_exp.tendsto _).comp (((hR.const_mul 7).mul_const
      (Real.log (Fintype.card (ι × Unit)) + Real.log (Fintype.card (κ × Unit)))).div_const 1))
  simp only [mul_up_eq_up_mul]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h hWeightedValTendsto ?_ ?_
  all_goals
    filter_upwards [(eventually_ge_atTop (max #I #I')).filter_mono hyperfilter_le_atTop2] with j hj
    have := CMFieldProperties2.nonempty_of_card_le2 (le_of_max_le_left hj)
    have := CMFieldProperties2.nonempty_of_card_le2 (le_of_max_le_right hj)
    obtain ⟨h1, h2⟩ := matrix_pair_kronecker_estimate F one_pos (fun k => (canonicalConfig I j (b k).c).up (-(b k).h))
      (fun i => (canonicalConfig I j (a i).c).up (a i).h) m (fun _ : Unit => Compatibility.basis2 (CMFieldProperties2 I' j))
      (fun _ => Compatibility.basis2 _) (1 : Matrix Unit Unit ℚ) (add_nonneg (s0 j) (s1 j))
      (fun k => (single_le_sum (f := fun k => (canonicalConfig I j (b k).c).radius2) (fun k _ => hSupNormNonneg _)
        (mem_univ k)).trans (le_add_of_nonneg_right (s1 j)))
      (fun i => (single_le_sum (f := fun i => (canonicalConfig I j (a i).c).radius2) (fun i _ => hSupNormNonneg _)
        (mem_univ i)).trans (le_add_of_nonneg_left (s0 j)))
      (fun _ => (basis_radius2 _).trans_le (add_nonneg (s0 j) (s1 j)))
      (fun _ => (basis_radius2 _).trans_le (add_nonneg (s0 j) (s1 j)))
    rw [ex_unit_matrix_eq_pair, ex_identity_pair_eq_one F zero_le_one, mul_one] at h1 h2
    first
    | exact h1.trans (WeightedTensor.Reaches.ex_le F (matrix_pair_mono (fun k => (Compatibility.Reaches.refl2 _).mul top_path_approximation_trivial.2)
        (fun i => (Compatibility.Reaches.refl2 _).mul top_path_approximation_trivial.2) _) one_pos)
    | exact (WeightedTensor.Reaches.ex_le F (matrix_pair_mono (fun k => (Compatibility.Reaches.refl2 _).mul top_path_approximation_trivial.1)
        (fun i => (Compatibility.Reaches.refl2 _).mul top_path_approximation_trivial.1) _) one_pos).trans h2

private theorem limit_val_union_eq (hd : Disjoint I I') {b : κ → Tag (PartitionPath BinaryIndex)} {a : ι → Tag (PartitionPath BinaryIndex)}
    {m : Matrix κ ι ℚ} (hb : ∀ k, IsAdmissible I (b k).c) (ha : ∀ i, IsAdmissible I (a i).c) {v v' : ℝ}
    (h : Tendsto (val F I b a m) hyperUltrafilter (𝓝 v))
    (h' : Tendsto (val F (I ∪ I') (fun k : κ × Unit => b k.1) (fun i : ι × Unit => a i.1)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))) hyperUltrafilter (𝓝 v')) : v' = v := by
  have hc := fun {η : ℝ} (hη : 1 < η) => eventual_disjoint_path_estimate F hd
    (fun k : κ × Unit => ⟨((b k.1).c, .zeroPath), (b k.1).h⟩)
    (fun i : ι × Unit => ⟨((a i.1).c, .zeroPath), (a i.1).h⟩) (Matrix.kroneckerMap (· * ·) m 1)
    (fun k => ⟨hb k.1, adapted_chain_top_path I'⟩) (fun i => ⟨ha i.1, adapted_chain_top_path I'⟩) hη
  simp only [(add_zero2 _).1] at hc
  have hq := tendsto_val_mul_top_path I' h
  refine le_antisymm (le_of_forall_one_lt_le_mul fun η hη => ?_) (le_of_forall_one_lt_le_mul fun η hη => ?_)
  · exact le_of_tendsto_of_tendsto h' (hq.const_mul η)
      (((hc hη).filter_mono hyperfilter_le_atTop2).mono fun j hj => hj.1)
  · exact le_of_tendsto_of_tendsto hq (h'.const_mul η)
      (((hc hη).filter_mono hyperfilter_le_atTop2).mono fun j hj => hj.2)

set_option warn.classDefReducibility false in
open Classical in
def truncatePath (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) : PartitionPath BinaryIndex := if IsAdmissible I x then x else .zeroPath

theorem truncate_path_admissible (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) : IsAdmissible I (truncatePath I x) := by
  unfold truncatePath; split_ifs with h
  exacts [h, adapted_chain_top_path I]

theorem truncate_path_eq_of_admissible {x : PartitionPath BinaryIndex} (h : IsAdmissible I x) : truncatePath I x = x := by
  simp [truncatePath, h]

structure LimitRealization (F : Flat) (I : Finset BinaryIndex) (r : TaggedMatrixRank (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)) : Prop where
  lim : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (PartitionPath BinaryIndex)) (a : ι → Tag (PartitionPath BinaryIndex))
    (m : Matrix κ ι ℚ),
    Tendsto (val F I (Tag.map (truncatePath I) ∘ b) (Tag.map (truncatePath I) ∘ a) m) hyperUltrafilter (𝓝 (r.N b a m))

theorem exists_limit_realization (F : Flat) (I : Finset BinaryIndex) : ∃ r, LimitRealization F I r ∧ r.IsEigen := by
  obtain ⟨r, hr, hs⟩ := exists_eigen_rank_ultralimit F (hyperUltrafilter : Ultrafilter ℕ) one_pos (fun c j => canonicalConfig I j (truncatePath I c))
    (fun c j => canonicalConfig I j (truncatePath I c)) (fun c => (tendsto_radius_bound_zero I _).mono_left hyperfilter_le_atTop2)
    (fun c => (tendsto_radius_bound_zero I _).mono_left hyperfilter_le_atTop2)
    fun c r => (eventually_pair_ex_bounded F (truncate_path_admissible I c) (truncate_path_admissible I r) one_pos).imp fun B hB => hyperfilter_le_atTop2 hB
  exact ⟨r, ⟨fun b a m => (hr b a m).congr fun j => by simp [val, Tag.map]⟩, hs⟩

omit [Fintype ι] in
private theorem map_truncate_eq_of_admissible {a : ι → Tag (PartitionPath BinaryIndex)} (ha : ∀ i, IsAdmissible I (a i).c) :
    Tag.map (truncatePath I) ∘ a = a :=
  funext fun i => Tag.ext (truncate_path_eq_of_admissible (ha i)) rfl

theorem LimitRealization.tendsto_val {r} (h : LimitRealization F I r) {b : κ → Tag (PartitionPath BinaryIndex)} {a : ι → Tag (PartitionPath BinaryIndex)}
    (hb : ∀ k, IsAdmissible I (b k).c) (ha : ∀ i, IsAdmissible I (a i).c) (m : Matrix κ ι ℚ) :
    Tendsto (val F I b a m) hyperUltrafilter (𝓝 (r.N b a m)) := by
  simpa only [map_truncate_eq_of_admissible hb, map_truncate_eq_of_admissible ha] using h.lim b a m

theorem LimitRealization.tendsto_of_subset {r} (h : LimitRealization F J r) (hIndexJ : I ⊆ J) {b : κ → Tag (PartitionPath BinaryIndex)}
    {a : ι → Tag (PartitionPath BinaryIndex)} (hb : ∀ k, IsAdmissible I (b k).c) (ha : ∀ i, IsAdmissible I (a i).c)
    (m : Matrix κ ι ℚ) : Tendsto (val F I b a m) hyperUltrafilter (𝓝 (r.N b a m)) := by
  obtain ⟨r', h', -⟩ := exists_limit_realization F I
  have hu := h.tendsto_val (b := fun k : κ × Unit => b k.1) (a := fun i : ι × Unit => a i.1)
    (fun k => IsAdmissible.mono (hb k.1) hIndexJ) (fun i => IsAdmissible.mono (ha i.1) hIndexJ)
    (Matrix.kroneckerMap (· * ·) m 1)
  rw [← union_sdiff_of_subset hIndexJ] at hu
  have hk : Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ) =
      m.submatrix (Equiv.prodPUnit κ) (Equiv.prodPUnit ι) := by
    ext ⟨k, ⟨⟩⟩ ⟨i, ⟨⟩⟩; simp
  have e : r.N (fun k : κ × Unit => b k.1) (fun i : ι × Unit => a i.1)
      (Matrix.kroneckerMap (· * ·) m 1) = r.N b a m := by
    rw [hk]; exact OrderedMatrixRank.reindex3 r b a m (Equiv.prodPUnit ι) (Equiv.prodPUnit κ)
  rw [← e, limit_val_union_eq disjoint_sdiff hb ha (h'.tendsto_val hb ha m) hu]
  exact h'.tendsto_val hb ha m

private theorem exists_stable_truncation (x : PartitionPath BinaryIndex) :
    ∃ I x', IsAdmissible I x' ∧ ∀ J, I ⊆ J → truncatePath J x = x' := by
  by_cases h : ∃ I, IsAdmissible I x
  · obtain ⟨I, hI⟩ := h
    exact ⟨I, x, hI, fun J hIndexJ => truncate_path_eq_of_admissible (IsAdmissible.mono hI hIndexJ)⟩
  · exact ⟨∅, .zeroPath, adapted_chain_top_path ∅, fun J _ => by simp [truncatePath, show ¬IsAdmissible J x from fun hIndexJ => h ⟨J, hIndexJ⟩]⟩

private theorem eventually_const_rank_limit {r : Finset BinaryIndex → TaggedMatrixRank (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)}
    (h : ∀ J, LimitRealization F J (r J)) (b : κ → Tag (PartitionPath BinaryIndex)) (a : ι → Tag (PartitionPath BinaryIndex))
    (m : Matrix κ ι ℚ) : ∃ v, ∀ᶠ J in atTop, (r J).N b a m = v := by
  choose supportB2 stageCost hb hTruncBStable using fun k => exists_stable_truncation (b k).c
  choose Ia xa ha hTruncAStable using fun i => exists_stable_truncation (a i).c
  let I₀ := univ.biUnion supportB2 ∪ univ.biUnion Ia
  have hFamilySubsetIZero : ∀ k, supportB2 k ⊆ I₀ := fun k =>
    (subset_biUnion_of_mem supportB2 (mem_univ k)).trans subset_union_left
  have hIaSubsetIZero : ∀ i, Ia i ⊆ I₀ := fun i =>
    (subset_biUnion_of_mem Ia (mem_univ i)).trans subset_union_right
  let b' : κ → Tag (PartitionPath BinaryIndex) := fun k => ⟨stageCost k, (b k).h⟩
  let a' : ι → Tag (PartitionPath BinaryIndex) := fun i => ⟨xa i, (a i).h⟩
  have hb' : ∀ k, IsAdmissible I₀ (b' k).c := fun k => IsAdmissible.mono (hb k) (hFamilySubsetIZero k)
  have ha' : ∀ i, IsAdmissible I₀ (a' i).c := fun i => IsAdmissible.mono (ha i) (hIaSubsetIZero i)
  refine ⟨(r I₀).N b' a' m, eventually_atTop.2 ⟨I₀, fun J hIndexJ => ?_⟩⟩
  have l1 := (h J).lim b a m
  rw [show Tag.map (truncatePath J) ∘ b = b' from funext fun k => Tag.ext (hTruncBStable k J ((hFamilySubsetIZero k).trans hIndexJ)) rfl,
    show Tag.map (truncatePath J) ∘ a = a' from
      funext fun i => Tag.ext (hTruncAStable i J ((hIaSubsetIZero i).trans hIndexJ)) rfl] at l1
  have hRestrictionJ := (h J).tendsto_val (fun k => IsAdmissible.mono (hb' k) hIndexJ)
    (fun i => IsAdmissible.mono (ha' i) hIndexJ) m
  exact NNReal.coe_injective ((tendsto_nhds_unique l1 hRestrictionJ).trans
    (tendsto_nhds_unique ((h J).tendsto_of_subset hIndexJ hb' ha' m) ((h I₀).tendsto_val hb' ha' m)))

theorem exists_eigen_rank_limit (F : Flat) : ∃ r, IsLimitRelation F r ∧ r.IsEigen := by
  choose r hr hs using exists_limit_realization F
  let U := Ultrafilter.of (atTop : Filter (Finset BinaryIndex))
  have hU : (U : Filter (Finset BinaryIndex)) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨r', hr'⟩ := OrderedMatrixRank.exists_ultralimit U r fun b a => by
    obtain ⟨v, hWitness⟩ := eventually_const_rank_limit hr (fun _ : Unit => b) (fun _ : Unit => a) 1
    exact ⟨v, (hWitness.filter_mono hU).mono fun J hIndexJ => by simp [OrderedMatrixRank.one2, hIndexJ]⟩
  have key : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (PartitionPath BinaryIndex))
      (a : ι → Tag (PartitionPath BinaryIndex)) (m : Matrix κ ι ℚ),
      ∀ᶠ J in (U : Filter _), (r J).N b a m = r'.N b a m := by
    intro ι κ _ _ b a m
    obtain ⟨v, hWitness⟩ := eventually_const_rank_limit hr b a m
    have e := tendsto_nhds_unique (hr' b a m)
      (tendsto_const_nhds.congr' ((hWitness.filter_mono hU).mono fun J hIndexJ => hIndexJ.symm))
    exact (hWitness.filter_mono hU).mono fun J hIndexJ => hIndexJ.trans e.symm
  refine ⟨r', ?_, ⟨?_, ?_⟩⟩
  · intro I ι κ _ _ b a m hb ha
    obtain ⟨J, hIndexJ, e⟩ := (((eventually_ge_atTop I).filter_mono hU).and (key b a m)).exists
    rw [← e]; exact (hr J).tendsto_of_subset hIndexJ hb ha m
  all_goals
    intro ι κ _ _ b a m c
    obtain ⟨J, e1, e2⟩ := ((key _ _ m).and (key b a m)).exists
    rw [← e1, ← e2]
    first | exact (hs J).col b a m c | exact (hs J).row b a m c

theorem dual_limit_relation_of_reflection {F F' : Flat} (hm : IsVerticalReflection F F') {r} (h : IsLimitRelation F r) :
    IsLimitRelation F' r.reflect2 := by
  intro I ι κ _ _ b a m hb ha
  rw [OrderedMatrixRank.dual_rank_apply]
  refine (h I (Tag.neg2 ∘ a) (Tag.neg2 ∘ b) m.transpose ha hb).congr fun j => ?_
  rw [ex_matrix_pair_reflect_transpose hm]
  have hUpCommutes : ∀ (e : Compatibility (CMFieldProperties2 I j)) c, (e.up c).reflect2 = e.reflect2.up c := fun _ _ => rfl
  simp only [Function.comp, Tag.neg2, neg_neg, hUpCommutes]
  exact le_antisymm
    (WeightedTensor.Reaches.ex_le F (matrix_pair_mono (fun i => approx_dual_eqv.2.up le_rfl) (fun k => approx_dual_eqv.2.up le_rfl) _)
      one_pos)
    (WeightedTensor.Reaches.ex_le F (matrix_pair_mono (fun i => approx_dual_eqv.1.up le_rfl) (fun k => approx_dual_eqv.1.up le_rfl) _)
      one_pos)

end AuxiliaryTheory.PlanarValuation.Transfer2
