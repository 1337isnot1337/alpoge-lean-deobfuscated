/- Reading edition
Replaces inadmissible paths by zeroPath to build ultrafilter limit ranks on each finite
I. Compatibility under inclusions gives a global rank satisfying IsLimitRelation and
exponential tag scaling. Reflection of the rank realizes vertical reflection.
-/

module

public import P.Auxiliary.C.CanonicalPairBoundedness
public import P.Auxiliary.D.DisjointUnionProductComparison

@[expose] public section

open Finset Filter Topology
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.Transfer2

variable {I I' J : Finset BinaryIndex} {ι κ : Type} [Fintype ι] [Fintype κ] {F : Flat}

def val (F : Flat) (I : Finset BinaryIndex) (b : κ → Tag (PartitionPath BinaryIndex)) (a : ι → Tag (PartitionPath BinaryIndex)) (m : Matrix κ ι ℚ)
    (j : ℕ) : ℝ :=
  (matrixPair 1 (fun k => (canonicalConfig I j (b k).c).up (-(b k).h)) (fun i => (canonicalConfig I j (a i).c).up (a i).h) m).ex F 1

theorem hyperfilter_le_atTop2 : (hyperUltrafilter : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop

private theorem mul_up_eq_up_mul {A B : Type} (e : WeightedTensorFamily A) (f : WeightedTensorFamily B) (c : ℝ) : (e.mul f).up c = (e.up c).mul f := by
  simp only [WeightedTensorFamily.mul, WeightedTensorFamily.up]
  congr 1
  ring

private theorem le_of_forall_one_lt_le_mul {u v : ℝ} (h : ∀ η > (1 : ℝ), u ≤ η * v) : u ≤ v := by
  have : Tendsto (fun η : ℝ => η * v) (𝓝[>] 1) (𝓝 (1 * v)) :=
    (tendsto_id.mul_const v).mono_left nhdsWithin_le_nhds
  rw [one_mul] at this
  exact ge_of_tendsto this (eventually_nhdsWithin_of_forall h)

private theorem tendsto_val_mul_zero_path (I' : Finset BinaryIndex) {b : κ → Tag (PartitionPath BinaryIndex)} {a : ι → Tag (PartitionPath BinaryIndex)}
    {m : Matrix κ ι ℚ} {v : ℝ} (h : Tendsto (val F I b a m) hyperUltrafilter (𝓝 v)) :
    Tendsto (fun j => (matrixPair 1 (fun k : κ × Unit => ((canonicalConfig I j (b k.1).c).mul (canonicalConfig I' j .zeroPath)).up (-(b k.1).h))
      (fun i : ι × Unit => ((canonicalConfig I j (a i.1).c).mul (canonicalConfig I' j .zeroPath)).up (a i.1).h)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))).ex F 1) hyperUltrafilter (𝓝 v) := by
  let R : ℕ → ℝ := fun j => ∑ k, (canonicalConfig I j (b k).c).radius2 + ∑ i, (canonicalConfig I j (a i).c).radius2
  have hR : Tendsto R atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum univ fun k _ => tendsto_radius_bound_zero I (b k).c).add
      (tendsto_finsetSum univ fun i _ => tendsto_radius_bound_zero I (a i).c)
  have hProdBound := h.mul ((((hR.mono_left hyperfilter_le_atTop2).const_mul 7).mul_const
    (Real.log (Fintype.card (ι × Unit)) + Real.log (Fintype.card (κ × Unit)))).div_const 1).rexp
  simp only [mul_zero, zero_mul, zero_div, Real.exp_zero, mul_one v] at hProdBound
  have key : ∀ᶠ j in (hyperUltrafilter : Filter ℕ), max #I #I' ≤ j := (eventually_ge_atTop _).filter_mono hyperfilter_le_atTop2
  have both : ∀ᶠ j in (hyperUltrafilter : Filter ℕ), _ := key.mono fun j hj => by
    have := BalancedWord.nonempty_of_card_le2 (max_le_iff.1 hj).1
    have := BalancedWord.nonempty_of_card_le2 (max_le_iff.1 hj).2
    have hb : 0 ≤ ∑ k, (canonicalConfig I j (b k).c).radius2 := sum_nonneg fun _ _ => WeightedTensorFamily.radius_nonneg _
    have ha : 0 ≤ ∑ i, (canonicalConfig I j (a i).c).radius2 := sum_nonneg fun _ _ => WeightedTensorFamily.radius_nonneg _
    have hp : (WeightedTensorFamily.basis2 (BalancedWord I' j)).radius2 ≤ R j := (basis_radius2 _).trans_le (add_nonneg hb ha)
    have H := matrix_pair_kronecker_estimate F (s := 1) (R := R j) one_pos (fun k => (canonicalConfig I j (b k).c).up (-(b k).h))
      (fun i => (canonicalConfig I j (a i).c).up (a i).h) m (fun _ : Unit => WeightedTensorFamily.basis2 (BalancedWord I' j))
      (fun _ : Unit => WeightedTensorFamily.basis2 _) 1 (add_nonneg hb ha)
      (fun k => (single_le_sum (f := fun k => (canonicalConfig I j (b k).c).radius2) (fun _ _ => WeightedTensorFamily.radius_nonneg _)
        (mem_univ k)).trans (le_add_of_nonneg_right ha))
      (fun i => (single_le_sum (f := fun i => (canonicalConfig I j (a i).c).radius2) (fun _ _ => WeightedTensorFamily.radius_nonneg _)
        (mem_univ i)).trans (le_add_of_nonneg_left hb)) (fun _ => hp) fun _ => hp
    simp only [ex_unit_matrix_eq_pair, ex_identity_pair_eq_one F zero_le_one, mul_one] at H
    exact H
  simp only [mul_up_eq_up_mul]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h hProdBound (both.mono fun j hj => hj.1.trans ?_)
    (both.mono fun j hj => le_trans ?_ (hj.2.trans_eq (by simp only [val, Fintype.card_prod])))
  · exact WeightedTensor.Reaches.ex_le F (matrix_pair_mono (fun _ => (WeightedTensorFamily.Reaches.refl2 _).mul zero_path_approximation_trivial.2)
      (fun _ => (WeightedTensorFamily.Reaches.refl2 _).mul zero_path_approximation_trivial.2) _) one_pos
  · exact WeightedTensor.Reaches.ex_le F (matrix_pair_mono (fun _ => (WeightedTensorFamily.Reaches.refl2 _).mul zero_path_approximation_trivial.1)
      (fun _ => (WeightedTensorFamily.Reaches.refl2 _).mul zero_path_approximation_trivial.1) _) one_pos

private theorem limit_val_union_eq (hd : Disjoint I I') {b : κ → Tag (PartitionPath BinaryIndex)} {a : ι → Tag (PartitionPath BinaryIndex)}
    {m : Matrix κ ι ℚ} (hb : ∀ k, IsAdmissible I (b k).c) (ha : ∀ i, IsAdmissible I (a i).c) {v v' : ℝ}
    (h : Tendsto (val F I b a m) hyperUltrafilter (𝓝 v))
    (h' : Tendsto (val F (I ∪ I') (fun k : κ × Unit => b k.1) (fun i : ι × Unit => a i.1)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))) hyperUltrafilter (𝓝 v')) : v' = v := by
  have hQ := tendsto_val_mul_zero_path I' h
  have cover := fun η (hη : 1 < η) => (eventual_disjoint_path_estimate F hd (fun k : κ × Unit => ⟨((b k.1).c, .zeroPath), (b k.1).h⟩)
    (fun i : ι × Unit => ⟨((a i.1).c, .zeroPath), (a i.1).h⟩) (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))
    (fun k => ⟨hb k.1, admissible_zeroPath I'⟩) (fun i => ⟨ha i.1, admissible_zeroPath I'⟩) hη).filter_mono hyperfilter_le_atTop2
  simp only [(add_zero2 _).1] at cover
  exact le_antisymm
    (le_of_forall_one_lt_le_mul fun η hη => le_of_tendsto_of_tendsto h' (hQ.const_mul η) ((cover η hη).mono fun _ H => H.1))
    (le_of_forall_one_lt_le_mul fun η hη => le_of_tendsto_of_tendsto hQ (h'.const_mul η) ((cover η hη).mono fun _ H => H.2))

set_option warn.classDefReducibility false in
open Classical in
def truncatePath (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) : PartitionPath BinaryIndex := if IsAdmissible I x then x else .zeroPath

theorem truncate_path_admissible (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) : IsAdmissible I (truncatePath I x) := by
  unfold truncatePath
  split_ifs with h
  exacts [h, admissible_zeroPath I]

theorem truncate_path_eq_of_admissible {x : PartitionPath BinaryIndex} (h : IsAdmissible I x) : truncatePath I x = x := by classical exact ite_eq_left h

structure LimitRealization (F : Flat) (I : Finset BinaryIndex) (r : TaggedMatrixRank (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)) : Prop where
  lim : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (PartitionPath BinaryIndex)) (a : ι → Tag (PartitionPath BinaryIndex))
    (m : Matrix κ ι ℚ), Tendsto (val F I (Tag.map (truncatePath I) ∘ b) (Tag.map (truncatePath I) ∘ a) m) hyperUltrafilter (𝓝 (r.N b a m))

theorem exists_limit_realization (F : Flat) (I : Finset BinaryIndex) : ∃ r, LimitRealization F I r ∧ r.IsTagHomogeneous := by
  have hs : VanishingRadius (hyperUltrafilter : Filter ℕ) fun c j => canonicalConfig I j (truncatePath I c) := fun c =>
    (tendsto_radius_bound_zero I _).mono_left hyperfilter_le_atTop2
  obtain ⟨r, hr, hr'⟩ := exists_eigen_rank_ultralimit F hyperUltrafilter one_pos _ _ hs hs fun c k =>
    (eventually_pair_ex_bounded F (truncate_path_admissible I c) (truncate_path_admissible I k) one_pos).imp fun _ h => h.filter_mono hyperfilter_le_atTop2
  refine ⟨r, ⟨fun b a m => ?_⟩, hr'⟩
  have := hr b a m
  simp only [one_mul] at this
  exact this

omit [Fintype ι] in
private theorem map_truncate_eq_of_admissible {a : ι → Tag (PartitionPath BinaryIndex)} (ha : ∀ i, IsAdmissible I (a i).c) : Tag.map (truncatePath I) ∘ a = a :=
  funext fun i => Tag.ext (truncate_path_eq_of_admissible (ha i)) rfl

theorem LimitRealization.tendsto_val {r} (h : LimitRealization F I r) {b : κ → Tag (PartitionPath BinaryIndex)} {a : ι → Tag (PartitionPath BinaryIndex)}
    (hb : ∀ k, IsAdmissible I (b k).c) (ha : ∀ i, IsAdmissible I (a i).c) (m : Matrix κ ι ℚ) :
    Tendsto (val F I b a m) hyperUltrafilter (𝓝 (r.N b a m)) := by
  have := h.lim b a m
  rwa [map_truncate_eq_of_admissible hb, map_truncate_eq_of_admissible ha] at this

theorem LimitRealization.tendsto_of_subset {r} (h : LimitRealization F J r) (hIndexJ : I ⊆ J) {b : κ → Tag (PartitionPath BinaryIndex)}
    {a : ι → Tag (PartitionPath BinaryIndex)} (hb : ∀ k, IsAdmissible I (b k).c) (ha : ∀ i, IsAdmissible I (a i).c) (m : Matrix κ ι ℚ) :
    Tendsto (val F I b a m) hyperUltrafilter (𝓝 (r.N b a m)) := by
  obtain ⟨r', hr', -⟩ := exists_limit_realization F I
  obtain ⟨I', hd, rfl⟩ : ∃ I', Disjoint I I' ∧ I ∪ I' = J := ⟨J \ I, disjoint_sdiff, union_sdiff_of_subset hIndexJ⟩
  have hm : Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ) =
      m.submatrix (Equiv.prodPUnit κ) (Equiv.prodPUnit ι) := by
    ext k i
    simp
  have H := h.tendsto_val (b := fun k : κ × Unit => b k.1) (a := fun i : ι × Unit => a i.1)
    (fun k => (hb k.1).mono hIndexJ) (fun i => (ha i.1).mono hIndexJ) (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))
  have H' : r.N (fun k : κ × Unit => b k.1) (fun i : ι × Unit => a i.1)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ)) = r.N b a m :=
    hm ▸ r.reindex3 b a m (Equiv.prodPUnit ι) (Equiv.prodPUnit κ)
  rw [← H', limit_val_union_eq hd hb ha (hr'.tendsto_val hb ha m) H]
  exact hr'.tendsto_val hb ha m

private theorem exists_stable_truncation (x : PartitionPath BinaryIndex) : ∃ I x', IsAdmissible I x' ∧ ∀ J, I ⊆ J → truncatePath J x = x' := by
  by_cases h : ∃ I, IsAdmissible I x
  · obtain ⟨I, h⟩ := h
    exact ⟨I, x, h, fun J hIndexJ => truncate_path_eq_of_admissible (h.mono hIndexJ)⟩
  · classical
    exact ⟨∅, .zeroPath, admissible_zeroPath _, fun J _ => ite_eq_right fun H => h ⟨J, H⟩⟩

private theorem eventually_const_rank_limit {r : Finset BinaryIndex → TaggedMatrixRank (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (h : ∀ J, LimitRealization F J (r J))
    (b : κ → Tag (PartitionPath BinaryIndex)) (a : ι → Tag (PartitionPath BinaryIndex)) (m : Matrix κ ι ℚ) :
    ∃ v, ∀ᶠ J in atTop, (r J).N b a m = v := by
  choose supportB truncatedB hb hb' using fun k => exists_stable_truncation (b k).c
  choose Ia xa ha ha' using fun i => exists_stable_truncation (a i).c
  let I := univ.biUnion supportB ∪ univ.biUnion Ia
  have hSupportBSubset : ∀ k, supportB k ⊆ I := fun k => (subset_biUnion_of_mem supportB (mem_univ k)).trans subset_union_left
  have hIaSubset : ∀ i, Ia i ⊆ I := fun i => (subset_biUnion_of_mem Ia (mem_univ i)).trans subset_union_right
  let b' : κ → Tag (PartitionPath BinaryIndex) := fun k => ⟨truncatedB k, (b k).h⟩
  let a' : ι → Tag (PartitionPath BinaryIndex) := fun i => ⟨xa i, (a i).h⟩
  have pb : ∀ k, IsAdmissible I (b' k).c := fun k => (hb k).mono (hSupportBSubset k)
  have pa : ∀ i, IsAdmissible I (a' i).c := fun i => (ha i).mono (hIaSubset i)
  refine ⟨(r I).N b' a' m, (eventually_ge_atTop I).mono fun J hSubset => NNReal.coe_injective ?_⟩
  have hTruncB : Tag.map (truncatePath J) ∘ b = b' := funext fun k => Tag.ext (hb' k J ((hSupportBSubset k).trans hSubset)) rfl
  have hTruncA : Tag.map (truncatePath J) ∘ a = a' := funext fun i => Tag.ext (ha' i J ((hIaSubset i).trans hSubset)) rfl
  have h₁ := (h J).lim b a m
  rw [hTruncB, hTruncA] at h₁
  exact (tendsto_nhds_unique h₁ ((h J).tendsto_val (fun k => (pb k).mono hSubset) (fun i => (pa i).mono hSubset) m)).trans
    (tendsto_nhds_unique ((h J).tendsto_of_subset hSubset pb pa m) ((h I).tendsto_val pb pa m))

theorem exists_eigen_rank_limit (F : Flat) : ∃ r, IsLimitRelation F r ∧ r.IsTagHomogeneous := by
  choose r hr hs using exists_limit_realization F
  have h𝒰 := Ultrafilter.of_le (atTop : Filter (Finset BinaryIndex))
  obtain ⟨r', hr'⟩ := OrderedMatrixRank.exists_ultralimit (Ultrafilter.of atTop) r fun b a => by
    obtain ⟨v, hWitness⟩ := eventually_const_rank_limit hr (fun _ : Unit => b) (fun _ : Unit => a) 1
    exact ⟨v, (hWitness.filter_mono h𝒰).mono fun J hRankEq => (congrArg NNReal.toReal hRankEq).le⟩
  have key : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (PartitionPath BinaryIndex)) (a : ι → Tag (PartitionPath BinaryIndex))
      (m : Matrix κ ι ℚ), ∀ᶠ J in atTop, r'.N b a m = (r J).N b a m := fun b a m => by
    obtain ⟨v, hWitness⟩ := eventually_const_rank_limit hr b a m
    rw [tendsto_nhds_unique (hr' b a m) (tendsto_const_nhds.congr' ((hWitness.filter_mono h𝒰).mono fun _ h => h.symm))]
    exact hWitness.mono fun _ h => h.symm
  refine ⟨r', fun I ι κ _ _ b a m hb ha => ?_, fun b a m c => ?_, fun b a m c => ?_⟩
  · obtain ⟨J, h₁, h₂⟩ := ((key b a m).and (eventually_ge_atTop I)).exists
    exact h₁ ▸ (hr J).tendsto_of_subset h₂ hb ha m
  · obtain ⟨J, h₁, h₂⟩ := ((key b a m).and (key b (Tag.up c ∘ a) m)).exists
    rw [h₁, h₂, (hs J).col]
  · obtain ⟨J, h₁, h₂⟩ := ((key b a m).and (key (Tag.up c ∘ b) a m)).exists
    rw [h₁, h₂, (hs J).row]

theorem dual_limit_relation_of_reflection {F F' : Flat} (hm : IsVerticalReflection F F') {r} (h : IsLimitRelation F r) : IsLimitRelation F' r.reflect2 := by
  intro I ι κ _ _ b a m hb ha
  rw [OrderedMatrixRank.dual_rank_apply]
  refine (h I (Tag.neg2 ∘ a) (Tag.neg2 ∘ b) m.transpose ha hb).congr fun j => ?_
  rw [ex_matrix_pair_reflect_transpose hm]
  simp only [Function.comp, Tag.neg2, neg_neg]
  exact le_antisymm
    (WeightedTensor.Reaches.ex_le F (matrix_pair_mono (fun _ => approx_dual_eqv.2.up le_rfl) (fun _ => approx_dual_eqv.2.up le_rfl) _) one_pos)
    (WeightedTensor.Reaches.ex_le F (matrix_pair_mono (fun _ => approx_dual_eqv.1.up le_rfl) (fun _ => approx_dual_eqv.1.up le_rfl) _) one_pos)

end AuxiliaryTheory.PlanarValuation.Transfer2
