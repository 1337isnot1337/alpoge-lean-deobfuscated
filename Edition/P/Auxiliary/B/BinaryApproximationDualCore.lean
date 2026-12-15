/- Reading edition
Encodes natural pairs by binary digit indices, approximates configurations by truncated
binary expansions, and shows the induced probabilities converge to uniform ones while
disagreements decay like 2^{-k}.
-/

module
public import P.Auxiliary.U.UniformProbabilityAndEntropyLemmas
public import P.Analytic.S.SingleModuleReexportH
public import P.Auxiliary.A.AgreementSetoidsAndRenamings

@[expose] public section

open Filter Topology Finset
noncomputable section
namespace AuxiliaryTheory
set_option warn.classDefReducibility false

def CoordSlot.auxiliaryIndex2 (n : CoordSlot) (j : ℕ) : BinaryIndex := Nat.pair (Nat.pair n.1 n.2) j
def CoordSlot.dual_core_variant (k : ℕ) (ω : Config BinaryIndex) (n : CoordSlot) : ℕ :=
  ∑ j ∈ Finset.range k, (ω (n.auxiliaryIndex2 j) : ℕ) * 2 ^ (k - 1 - j)

namespace BinaryEncoding
def bitsEquivFin (k : ℕ) : (Fin k → Fin 2) ≃ Fin (2 ^ k) :=
  (Equiv.arrowCongr Fin.revPerm (Equiv.refl _)).trans finFunctionFinEquiv

theorem dualCore_eq_bitsEquiv (k : ℕ) (ω : Config BinaryIndex) (n : CoordSlot) :
    CoordSlot.dual_core_variant k ω n = bitsEquivFin k fun j => ω (n.auxiliaryIndex2 j) := by
  rw [CoordSlot.dual_core_variant, Finset.sum_range fun j => (ω (n.auxiliaryIndex2 j) : ℕ) * 2 ^ (k - 1 - j), bitsEquivFin,
      Equiv.trans_apply,
    finFunctionFinEquiv_apply]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun j => ?_
  show _ = (ω (n.auxiliaryIndex2 (Fin.rev (Fin.rev j) : ℕ)) : ℕ) * 2 ^ (Fin.rev j : ℕ)
  rw [Fin.rev_rev, Fin.val_rev]
  congr 2
  omega

theorem dualCore_lt_two_pow (k : ℕ) (ω : Config BinaryIndex) (n : CoordSlot) : CoordSlot.dual_core_variant k ω n < 2 ^ k :=
  dualCore_eq_bitsEquiv k ω n ▸ Fin.isLt _
end BinaryEncoding

theorem CoordSlot.scaled_dualCore_lt_size (k : ℕ) (ω : Config BinaryIndex) (n : CoordSlot) :
    SizedIndex.size n * CoordSlot.dual_core_variant k ω n / 2 ^ k < SizedIndex.size n := by
  have h2 := SizedIndex.two_le n
  have hd := BinaryEncoding.dualCore_lt_two_pow k ω n
  exact (Nat.div_lt_iff_lt_mul (by positivity)).2 (by nlinarith)

def CoordSlot.approx (k : ℕ) (ω : Config BinaryIndex) : Config CoordSlot := fun n => ⟨_, CoordSlot.scaled_dualCore_lt_size k ω n⟩
def CoordSlot.bitIndices (k : ℕ) (I : Finset CoordSlot) : Finset BinaryIndex := I.biUnion fun n =>
    (Finset.range k).image n.auxiliaryIndex2
def PartitionPath.pull (k : ℕ) (x : PartitionPath CoordSlot) : PartitionPath BinaryIndex :=
  fun t => if t ≤ 0 then ⊥ else Setoid.comap (CoordSlot.approx k) (x t)

namespace BinaryEncoding
open FiniteEntropy
variable {I I' : Finset CoordSlot} {J : Finset BinaryIndex} {k k' : ℕ}

theorem bitIndex_injective {n n' : CoordSlot} {j j' : ℕ} (h : n.auxiliaryIndex2 j = n'.auxiliaryIndex2 j') : n = n' ∧ j = j' := by
  obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.1 h
  obtain ⟨h3, h4⟩ := Nat.pair_eq_pair.1 h1
  exact ⟨Prod.ext h3 h4, h2⟩

theorem mem_bitIndices {b : BinaryIndex} : b ∈ CoordSlot.bitIndices k I ↔ ∃ n ∈ I, ∃ j < k, n.auxiliaryIndex2 j = b := by
  simp only [CoordSlot.bitIndices, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]

theorem bitIndices_mono (hk : k ≤ k') (hI : I ⊆ I') : CoordSlot.bitIndices k I ⊆ CoordSlot.bitIndices k' I' := by
  intro b hb
  obtain ⟨n, hn, j, hj, rfl⟩ := mem_bitIndices.1 hb
  exact mem_bitIndices.2 ⟨n, hI hn, j, hj.trans_le hk, rfl⟩

theorem agreeOn_le_comap_approx (hIndexJ : CoordSlot.bitIndices k I ⊆ J) : agreeOn J ≤
    Setoid.comap (CoordSlot.approx k) (agreeOn I) := by
  intro ω ω' h
  rw [Setoid.comap_rel, PartitionPathRenaming.agree_on_iff]
  intro n hn
  have hd : CoordSlot.dual_core_variant k ω n = CoordSlot.dual_core_variant k ω' n :=
    Finset.sum_congr rfl fun j hj => by
      rw [PartitionPathRenaming.agree_on_iff.1 h _ (hIndexJ (mem_bitIndices.2 ⟨n, hn, j, Finset.mem_range.1 hj, rfl⟩))]
  exact Fin.ext (by simp only [CoordSlot.approx, hd])

def finiteProb {N : Type} [SizedIndex N] [DecidableEq N] (J : Finset N) (p : Config N → Prop) : ℝ :=
  prob fun a : (n : J) → Fin (SizedIndex.size (n : N)) => p (extend2 J a)

private def bitsRestrict (hIndexJ : CoordSlot.bitIndices k I ⊆ J) : (J → Fin 2) →+ (I → Fin k → Fin 2) where
  toFun a i j := a ⟨i.1.auxiliaryIndex2 j, hIndexJ (mem_bitIndices.2 ⟨i.1, i.2, j, j.2, rfl⟩)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem coords_surjective (hIndexJ : CoordSlot.bitIndices k I ⊆ J) : Function.Surjective (bitsRestrict hIndexJ) := by
  intro c
  have hinj : Function.Injective fun p : I × Fin k =>
      (⟨p.1.1.auxiliaryIndex2 p.2, hIndexJ (mem_bitIndices.2 ⟨p.1.1, p.1.2, p.2, p.2.2, rfl⟩)⟩ : J) := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    obtain ⟨h1, h2⟩ := bitIndex_injective (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext h1) (Fin.ext h2)
  obtain ⟨a, ha⟩ := hinj.surjective_comp_right fun p => c p.1 p.2
  exact ⟨a, funext fun i => funext fun j => congrFun ha (i, j)⟩

private theorem dualCore_extend_eq_bitsEquiv (hIndexJ : CoordSlot.bitIndices k I ⊆ J) (a : J → Fin 2) (i : I) :
    CoordSlot.dual_core_variant k (extend2 J a) i = bitsEquivFin k (bitsRestrict hIndexJ a i) := by
  rw [dualCore_eq_bitsEquiv]
  congr 2
  funext j
  have hb : (i : CoordSlot).auxiliaryIndex2 j ∈ J := hIndexJ (mem_bitIndices.2 ⟨i.1, i.2, j, j.2, rfl⟩)
  simp [extend2, bitsRestrict, hb]

private theorem card_filter_univ_fin_eq_range (m : ℕ) (g : ℕ → Prop) [DecidablePred g] :
    #(univ.filter fun d : Fin m => g d) = #((range m).filter g) := by
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, filter_map, card_map]
  rfl

theorem finiteProb_product_eq (hIndexJ : CoordSlot.bitIndices k I ⊆ J) (p : CoordSlot → ℕ → Prop) :
    finiteProb J (fun ω => ∀ n ∈ I, p n (CoordSlot.dual_core_variant k ω n)) = ∏ n ∈ I, prob fun d : Fin (2 ^ k) =>
        p n d := by
  show prob (fun a : J → Fin 2 => ∀ n ∈ I, p n (CoordSlot.dual_core_variant k (extend2 J a) n)) = _
  have key : ∀ a : J → Fin 2, (∀ n ∈ I, p n (CoordSlot.dual_core_variant k (extend2 J a) n)) ↔
      ∀ i : I, p i (bitsEquivFin k (bitsRestrict hIndexJ a i)) := fun a =>
    ⟨fun h i => dualCore_extend_eq_bitsEquiv hIndexJ a i ▸ h i i.2, fun h n hn =>
        dualCore_extend_eq_bitsEquiv hIndexJ a ⟨n, hn⟩ ▸ h ⟨n, hn⟩⟩
  rw [prob_congr key]
  refine (prob_comp_surjective_add_hom (bitsRestrict hIndexJ) (coords_surjective hIndexJ) fun c => ∀ i : I,
      p i (bitsEquivFin k (c i))).trans ?_
  refine (prob_comp_equiv (Equiv.piCongrRight fun _ : I => bitsEquivFin k) fun d => ∀ i : I,
      p i (d i)).trans ?_
  exact (prob_forall_eq_prod fun (i : I) (d : Fin (2 ^ k)) => p i d).trans
    (Finset.prod_coe_sort I fun n => prob fun d : Fin (2 ^ k) => p n d)

private theorem mul_div_eq_iff_ceil_bounds {q m c d : ℕ} (hm : 0 < m) (hq : 0 < q) :
    q * d / m = c ↔ ⌈(c / q : ℝ) * m⌉₊ ≤ d ∧ d < ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have e1 : (c : ℝ) * m ≤ d * q ↔ c * m ≤ q * d := by
    norm_cast
    rw [mul_comm d]
  have e2 : (d : ℝ) * q < ((c + 1 : ℕ) : ℝ) * m ↔ q * d < (c + 1) * m := by
    norm_cast
    rw [mul_comm d]
  rw [Nat.ceil_le, Nat.lt_ceil, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hq',
      lt_div_iff₀ hq', e1, e2,
    ← Nat.le_div_iff_mul_le hm, ← Nat.div_lt_iff_lt_mul hm]
  generalize q * d / m = x
  omega

theorem uniformProb_quotient_eq {q m c : ℕ} (hm : 0 < m) (hc : c < q) : prob (fun d : Fin m => q * d / m = c) =
    ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ / m - ⌈(c / q : ℝ) * m⌉₊ / m := by
  have hq : 0 < q := by omega
  have hB : ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ ≤ m :=
      Nat.ceil_le.2 <| mul_le_of_le_one_left (Nat.cast_nonneg _)
    (div_le_one_of_le₀ (by exact_mod_cast hc) (Nat.cast_nonneg _))
  have hAB : ⌈(c / q : ℝ) * m⌉₊ ≤ ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ :=
      Nat.ceil_mono (by gcongr; exact_mod_cast c.le_succ)
  have hcard : #(univ.filter fun d : Fin m => q * (d : ℕ) / m = c) =
      ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ - ⌈(c / q : ℝ) * m⌉₊ := by
    rw [card_filter_univ_fin_eq_range m fun d => q * d / m = c, ← Nat.card_Ico]
    congr 1
    ext d
    simp only [mem_filter, mem_range, mem_Ico, mul_div_eq_iff_ceil_bounds hm hq]
    omega
  rw [pairing_indicator_eq, hcard, Fintype.card_fin, Nat.cast_sub hAB, sub_div]

theorem tendsto_uniformProb_quotient {q c : ℕ} (hc : c < q) :
    Tendsto (fun k : ℕ => prob fun d : Fin (2 ^ k) => q * d / 2 ^ k = c) atTop (𝓝 (1 / q)) := by
  have h2 : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have key := ((tendsto_nat_ceil_mul_div_atTop (a := ((c + 1 : ℕ) / q : ℝ))
      (by positivity)).comp h2).sub
    ((tendsto_nat_ceil_mul_div_atTop (a := (c / q : ℝ)) (by positivity)).comp h2)
  have e : ((c + 1 : ℕ) / q : ℝ) - c / q = 1 / q := by
    push_cast
    ring
  rw [e] at key
  refine key.congr fun k => ?_
  simp [uniformProb_quotient_eq (by positivity : 0 < 2 ^ k) hc]

theorem tendsto_prob_agreeOn (I : Finset CoordSlot) (sample : Config CoordSlot) :
    Tendsto (fun k => finiteProb (CoordSlot.bitIndices k I) fun ω => agreeOn I (CoordSlot.approx k ω) sample) atTop
      (𝓝 (1 / Fintype.card ((n : I) → Fin (SizedIndex.size (n : CoordSlot))))) := by
  have h : ∀ k, finiteProb (CoordSlot.bitIndices k I) (fun ω => agreeOn I (CoordSlot.approx k ω) sample) =
      ∏ n ∈ I, prob fun d : Fin (2 ^ k) => SizedIndex.size n * (d : ℕ) / 2 ^ k = sample n := fun k =>
    (prob_congr fun a => by simp only [PartitionPathRenaming.agree_on_iff, Fin.ext_iff, CoordSlot.approx]).trans
      (finiteProb_product_eq subset_rfl fun n d => SizedIndex.size n * d / 2 ^ k = sample n)
  have hc : (1 / Fintype.card ((n : I) → Fin (SizedIndex.size (n : CoordSlot))) : ℝ) =
      ∏ n ∈ I, 1 / (SizedIndex.size n : ℝ) := by
    simp only [Fintype.card_pi, Fintype.card_fin, Nat.cast_prod, one_div, Finset.prod_inv_distrib]
    rw [Finset.prod_coe_sort I fun n => (SizedIndex.size n : ℝ)]
  rw [hc]
  exact (tendsto_finsetProd I fun n _ => tendsto_uniformProb_quotient (sample n).isLt).congr fun k => (h k).symm

theorem dualCore_succ (k : ℕ) (ω : Config BinaryIndex) (n : CoordSlot) :
    CoordSlot.dual_core_variant (k + 1) ω n = 2 * CoordSlot.dual_core_variant k ω n + ω (n.auxiliaryIndex2 k) := by
  simp only [CoordSlot.dual_core_variant, Finset.sum_range_succ, Finset.mul_sum, Nat.add_sub_cancel,
      Nat.sub_self, pow_zero,
    mul_one]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [show k - j = k - 1 - j + 1 by have := Finset.mem_range.1 hj; omega, pow_succ]
  ring

theorem dualCore_add_bounds (k i : ℕ) (ω : Config BinaryIndex) (n : CoordSlot) : CoordSlot.dual_core_variant k ω n * 2 ^ i ≤
    CoordSlot.dual_core_variant (k + i) ω n ∧
    CoordSlot.dual_core_variant (k + i) ω n < (CoordSlot.dual_core_variant k ω n + 1) * 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← add_assoc, dualCore_succ, pow_succ]
    have hb : (ω (n.auxiliaryIndex2 (k + i)) : ℕ) < 2 := (ω _).isLt
    constructor <;> nlinarith [ih.1, ih.2]

theorem card_jumps_le_of_monotone {f : ℕ → ℕ} (hf : Monotone f) (m : ℕ) :
    #((Finset.range m).filter fun d => f d ≠ f (d + 1)) ≤ f m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have hm := hf (Nat.le_add_right m 1)
    split_ifs with h
    · have := lt_of_le_of_ne hm h
      exact (Finset.card_insert_le _ _).trans (by omega)
    · exact ih.trans hm

theorem prob_approx_ne_le (hk : k ≤ k') {n : CoordSlot} (hIndexJ : CoordSlot.bitIndices k {n} ⊆ J) :
    finiteProb J (fun ω => CoordSlot.approx k ω n ≠ CoordSlot.approx k' ω n) ≤ SizedIndex.size n / 2 ^ k := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hf : Monotone fun d => SizedIndex.size n * d / 2 ^ k :=
    fun a b h => Nat.div_le_div_right (Nat.mul_le_mul_left _ h)
  have key : ∀ ω : Config BinaryIndex, CoordSlot.approx k ω n ≠ CoordSlot.approx (k + i) ω n →
      SizedIndex.size n * CoordSlot.dual_core_variant k ω n / 2 ^ k ≠
          SizedIndex.size n * (CoordSlot.dual_core_variant k ω n + 1) / 2 ^ k := by
    intro ω hOmega heq
    obtain ⟨h1, h2⟩ := dualCore_add_bounds k i ω n
    refine hOmega (Fin.ext (le_antisymm ?_ ?_))
    all_goals
      simp only [CoordSlot.approx]
      rw [show 2 ^ (k + i) = 2 ^ i * 2 ^ k by rw [pow_add, mul_comm], ← Nat.div_div_eq_div_mul]
    · refine Nat.div_le_div_right ((Nat.le_div_iff_mul_le (by positivity)).2 ?_)
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ h1
    · refine (Nat.div_le_div_right (Nat.div_le_of_le_mul ?_)).trans heq.ge
      have := Nat.mul_le_mul_left (SizedIndex.size n) h2.le
      linarith
  calc finiteProb J (fun ω => CoordSlot.approx k ω n ≠ CoordSlot.approx (k + i) ω n)
      ≤ finiteProb J (fun ω => ∀ m ∈ ({n} : Finset CoordSlot), SizedIndex.size n * CoordSlot.dual_core_variant k ω m / 2 ^ k ≠
          SizedIndex.size n * (CoordSlot.dual_core_variant k ω m + 1) / 2 ^ k) :=
        prob_mono fun a h => by simpa only [Finset.mem_singleton, forall_eq] using key _ h
    _ = prob fun d : Fin (2 ^ k) => SizedIndex.size n * (d : ℕ) / 2 ^ k ≠
        SizedIndex.size n * (d + 1) / 2 ^ k :=
        (finiteProb_product_eq hIndexJ fun _ d => SizedIndex.size n * d / 2 ^ k ≠
            SizedIndex.size n * (d + 1) / 2 ^ k).trans
          (Finset.prod_singleton _ _)
    _ ≤ SizedIndex.size n / 2 ^ k := by
        rw [pairing_indicator_eq, card_filter_univ_fin_eq_range (2 ^ k) fun d => SizedIndex.size n * d / 2 ^ k ≠
            SizedIndex.size n * (d + 1) / 2 ^ k,
          Fintype.card_fin]
        have h := card_jumps_le_of_monotone hf (2 ^ k)
        rw [Nat.mul_div_cancel _ (by positivity)] at h
        push_cast
        exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem prob_not_agreeOn_le (hk : k ≤ k') (hIndexJ : CoordSlot.bitIndices k I ⊆ J) :
    finiteProb J (fun ω => ¬ agreeOn I (CoordSlot.approx k ω) (CoordSlot.approx k' ω)) ≤
        (∑ n ∈ I, SizedIndex.size n : ℝ) / 2 ^ k := by
  calc finiteProb J (fun ω => ¬ agreeOn I (CoordSlot.approx k ω) (CoordSlot.approx k' ω))
      ≤ ∑ n ∈ I, finiteProb J fun ω => CoordSlot.approx k ω n ≠ CoordSlot.approx k' ω n := by
        refine (prob_mono fun a h => ?_).trans
          (prob_exists_finset_le_sum I fun n a => CoordSlot.approx k (extend2 J a) n ≠ CoordSlot.approx k' (extend2 J a) n)
        simpa [PartitionPathRenaming.agree_on_iff] using h
    _ ≤ ∑ n ∈ I, (SizedIndex.size n : ℝ) / 2 ^ k := Finset.sum_le_sum fun n hn =>
        prob_approx_ne_le hk ((bitIndices_mono le_rfl (Finset.singleton_subset_iff.2 hn)).trans hIndexJ)
    _ = _ := by simp [Finset.sum_div]

end BinaryEncoding
end AuxiliaryTheory
