/- Reading edition
Approximates configurations by reading finitely many random binary digits, bounding the
digit value, and showing probabilities of agreement converge to uniform values while
disagreement between approximation levels decays like 2⁻ᵏ.
-/

module

public import P.Auxiliary.F.FiniteProbabilityAndEntropyContinuity
public import P.AdditionalResults.S.SingleModuleReexportH
public import P.Auxiliary.P.PartitionPathRenamingInvariance

@[expose] public section

open Filter Topology Finset
noncomputable section
namespace AuxiliaryTheory
set_option warn.classDefReducibility false

def CoordSlot.bitIndex (n : CoordSlot) (j : ℕ) : BinaryIndex := Nat.pair (Nat.pair n.1 n.2) j
def CoordSlot.dual_core_variant (k : ℕ) (ω : Config BinaryIndex) (n : CoordSlot) : ℕ :=
  ∑ j ∈ Finset.range k, (ω (n.bitIndex j) : ℕ) * 2 ^ (k - 1 - j)

namespace DyadicApproximation
def bitsEquivFin (k : ℕ) : (Fin k → Fin 2) ≃ Fin (2 ^ k) :=
  (Equiv.arrowCongr Fin.revPerm (Equiv.refl _)).trans finFunctionFinEquiv

theorem dualCore_eq_bitsEquiv (k : ℕ) (ω : Config BinaryIndex) (n : CoordSlot) :
    CoordSlot.dual_core_variant k ω n = bitsEquivFin k fun j => ω (n.bitIndex j) := by
  rw [CoordSlot.dual_core_variant, bitsEquivFin, Equiv.trans_apply, finFunctionFinEquiv_apply, ← Finset.sum_range_reflect,
    Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e₁ : k - 1 - (k - 1 - j) = j := by omega
  have e₂ : k - 1 - j = j.rev := by rw [Fin.val_rev]; omega
  rw [e₁, e₂]
  rfl

theorem dualCore_lt_two_pow (k : ℕ) (ω : Config BinaryIndex) (n : CoordSlot) : CoordSlot.dual_core_variant k ω n < 2 ^ k := by
  rw [dualCore_eq_bitsEquiv]; exact Fin.is_lt _
end DyadicApproximation

theorem CoordSlot.scaled_dualCore_lt_size (k : ℕ) (ω : Config BinaryIndex) (n : CoordSlot) :
    SizedIndex.size n * CoordSlot.dual_core_variant k ω n / 2 ^ k < SizedIndex.size n :=
  Nat.div_lt_of_lt_mul (by
    rw [mul_comm (2 ^ k)]
    exact Nat.mul_lt_mul_of_pos_left (DyadicApproximation.dualCore_lt_two_pow k ω n) (Nat.pos_of_ne_zero (NeZero.ne _)))
def CoordSlot.approx (k : ℕ) (ω : Config BinaryIndex) : Config CoordSlot := fun n => ⟨_, CoordSlot.scaled_dualCore_lt_size k ω n⟩
def CoordSlot.bitIndices (k : ℕ) (I : Finset CoordSlot) : Finset BinaryIndex := I.biUnion fun n => (Finset.range k).image n.bitIndex
def PartitionPath.pull (k : ℕ) (x : PartitionPath CoordSlot) : PartitionPath BinaryIndex :=
  fun t => if t ≤ 0 then ⊥ else Setoid.comap (CoordSlot.approx k) (x t)

namespace DyadicApproximation
open FiniteEntropy
variable {I I' : Finset CoordSlot} {J : Finset BinaryIndex} {k k' : ℕ}

theorem bitIndex_injective {n n' : CoordSlot} {j j' : ℕ} (h : n.bitIndex j = n'.bitIndex j') : n = n' ∧ j = j' := by
  obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.1 h
  obtain ⟨h₃, h₄⟩ := Nat.pair_eq_pair.1 h₁
  exact ⟨Prod.ext h₃ h₄, h₂⟩

theorem mem_bitIndices {b : BinaryIndex} : b ∈ CoordSlot.bitIndices k I ↔ ∃ n ∈ I, ∃ j < k, n.bitIndex j = b := by
  simp [CoordSlot.bitIndices]

theorem bitIndices_mono (hk : k ≤ k') (hI : I ⊆ I') : CoordSlot.bitIndices k I ⊆ CoordSlot.bitIndices k' I' := fun _ hb =>
  let ⟨n, hn, j, hj, e⟩ := mem_bitIndices.1 hb
  mem_bitIndices.2 ⟨n, hI hn, j, hj.trans_le hk, e⟩

theorem agreeOn_le_comap_approx (hIndexJ : CoordSlot.bitIndices k I ⊆ J) : agreeOn J ≤ Setoid.comap (CoordSlot.approx k) (agreeOn I) := by
  intro ω ω' e
  refine PartitionPathRenaming.agree_on_iff.2 fun n hn => Fin.ext ?_
  have : CoordSlot.dual_core_variant k ω n = CoordSlot.dual_core_variant k ω' n := Finset.sum_congr rfl fun j hj => by
    rw [PartitionPathRenaming.agree_on_iff.1 e _ (hIndexJ (mem_bitIndices.2 ⟨n, hn, j, Finset.mem_range.1 hj, rfl⟩))]
  simp only [CoordSlot.approx, this]

def finiteProb {N : Type} [SizedIndex N] [DecidableEq N] (J : Finset N) (p : Config N → Prop) : ℝ :=
  prob fun a : (n : J) → Fin (SizedIndex.size (n : N)) => p (extend2 J a)

theorem finiteProb_product_eq (hIndexJ : CoordSlot.bitIndices k I ⊆ J) (p : CoordSlot → ℕ → Prop) :
    finiteProb J (fun ω => ∀ n ∈ I, p n (CoordSlot.dual_core_variant k ω n)) = ∏ n ∈ I, prob fun d : Fin (2 ^ k) => p n d := by
  have mem : ∀ (n : I) (j : Fin k), (n : CoordSlot).bitIndex j ∈ J := fun n j => hIndexJ (mem_bitIndices.2 ⟨n, n.2, j, j.2, rfl⟩)
  let e : I × Fin k → J := fun q => ⟨_, mem q.1 q.2⟩
  have inj : Function.Injective e := fun q q' h =>
    have := bitIndex_injective (congrArg Subtype.val h)
    Prod.ext (Subtype.ext this.1) (Fin.ext this.2)
  let f : (J → Fin 2) →+ (I → Fin k → Fin 2) := ⟨⟨fun a n j => a (e (n, j)), rfl⟩, fun _ _ => rfl⟩
  have surj : Function.Surjective f := fun u =>
    ⟨Function.extend e (fun q => u q.1 q.2) 0, funext₂ fun n j => inj.extend_apply (fun q => u q.1 q.2) 0 (n, j)⟩
  rw [← Finset.prod_coe_sort I]
  simp only [fun n : I => (prob_comp_equiv (bitsEquivFin k) fun d => p n d).symm]
  rw [← prob_forall_eq_prod, ← prob_comp_surjective_add_hom f surj]
  refine prob_congr fun a => ?_
  refine Subtype.forall'.trans (forall_congr' fun n => ?_)
  rw [dualCore_eq_bitsEquiv]
  have : (fun j : Fin k => extend2 J a ((n : CoordSlot).bitIndex j)) = f a n := funext fun j => dite_eq_left (mem n j)
  rw [this]

theorem uniformProb_quotient_eq {q m c : ℕ} (hm : 0 < m) (hc : c < q) : prob (fun d : Fin m => q * d / m = c) =
    ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ / m - ⌈(c / q : ℝ) * m⌉₊ / m := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (Nat.zero_le c).trans_lt hc
  have key : ∀ a d : ℕ, ⌈(a / q : ℝ) * m⌉₊ ≤ d ↔ a ≤ q * d / m := fun a d => by
    rw [Nat.ceil_le, Nat.le_div_iff_mul_le hm, div_mul_eq_mul_div, div_le_iff₀ hq, mul_comm q]
    norm_cast
  have le : ⌈(c / q : ℝ) * m⌉₊ ≤ ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ := Nat.ceil_mono (by gcongr; omega)
  have top : ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ ≤ m := (key _ _).2 (by rw [Nat.mul_div_cancel _ hm]; omega)
  rw [pairing_indicator_eq, Fintype.card_fin, ← sub_div, ← Nat.cast_sub le, ← Nat.card_Ico]
  congr 2
  refine Finset.card_bij (fun d _ => (d : ℕ)) (fun d hd => ?_) (fun _ _ _ _ e => Fin.ext e) fun d hd => ?_
  · rw [Finset.mem_Ico, ← not_le, key, key, (Finset.mem_filter.1 hd).2]
    omega
  · have hd' := Finset.mem_Ico.1 hd
    refine ⟨⟨d, hd'.2.trans_le top⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [← not_le, key, key] at hd'
    change q * d / m = c
    omega

theorem tendsto_uniformProb_quotient {q c : ℕ} (hc : c < q) :
    Tendsto (fun k : ℕ => prob fun d : Fin (2 ^ k) => q * d / 2 ^ k = c) atTop (𝓝 (1 / q)) := by
  have pow : Tendsto (fun k : ℕ => ((2 ^ k : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have lim : ∀ a : ℕ, Tendsto (fun k : ℕ => (⌈(a / q : ℝ) * (2 ^ k : ℕ)⌉₊ : ℝ) / (2 ^ k : ℕ)) atTop
      (𝓝 (a / q)) := fun a => (tendsto_nat_ceil_mul_div_atTop (by positivity)).comp pow
  simp only [fun k => uniformProb_quotient_eq (Nat.two_pow_pos k) hc]
  convert (lim (c + 1)).sub (lim c) using 2
  push_cast
  ring

theorem tendsto_prob_agreeOn (I : Finset CoordSlot) (sample : Config CoordSlot) :
    Tendsto (fun k => finiteProb (CoordSlot.bitIndices k I) fun ω => agreeOn I (CoordSlot.approx k ω) sample) atTop
      (𝓝 (1 / Fintype.card ((n : I) → Fin (SizedIndex.size (n : CoordSlot))))) := by
  have : ∀ k, (finiteProb (CoordSlot.bitIndices k I) fun ω => agreeOn I (CoordSlot.approx k ω) sample) =
      ∏ n ∈ I, prob fun d : Fin (2 ^ k) => SizedIndex.size n * d / 2 ^ k = sample n := fun k => by
    rw [← finiteProb_product_eq subset_rfl fun n d => SizedIndex.size n * d / 2 ^ k = sample n]
    exact prob_congr fun a => PartitionPathRenaming.agree_on_iff.trans (forall₂_congr fun n _ => Fin.ext_iff)
  simp only [this]
  convert tendsto_finsetProd I fun n _ => tendsto_uniformProb_quotient (sample n).2 using 2
  rw [← Finset.prod_coe_sort I]
  simp

theorem dualCore_succ (k : ℕ) (ω : Config BinaryIndex) (n : CoordSlot) :
    CoordSlot.dual_core_variant (k + 1) ω n = 2 * CoordSlot.dual_core_variant k ω n + ω (n.bitIndex k) := by
  rw [CoordSlot.dual_core_variant, Finset.sum_range_succ, CoordSlot.dual_core_variant, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have : k + 1 - 1 - j = k - 1 - j + 1 := by have := Finset.mem_range.1 hj; omega
    rw [this]
    ring
  · simp

theorem dualCore_add_bounds (k i : ℕ) (ω : Config BinaryIndex) (n : CoordSlot) : CoordSlot.dual_core_variant k ω n * 2 ^ i ≤ CoordSlot.dual_core_variant (k + i) ω n ∧
    CoordSlot.dual_core_variant (k + i) ω n < (CoordSlot.dual_core_variant k ω n + 1) * 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have : (ω (n.bitIndex (k + i)) : ℕ) < 2 := Fin.is_lt _
    rw [← add_assoc, dualCore_succ, pow_succ, ← mul_assoc, ← mul_assoc]
    omega

theorem card_jumps_le_of_monotone {f : ℕ → ℕ} (hf : Monotone f) (m : ℕ) :
    #((Finset.range m).filter fun d => f d ≠ f (d + 1)) ≤ f m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have := hf (Nat.le_succ m)
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · exact (Finset.card_insert_le _ _).trans (by simp only [Nat.succ_eq_add_one] at this; omega)
    · exact ih.trans this

theorem prob_approx_ne_le (hk : k ≤ k') {n : CoordSlot} (hIndexJ : CoordSlot.bitIndices k {n} ⊆ J) :
    finiteProb J (fun ω => CoordSlot.approx k ω n ≠ CoordSlot.approx k' ω n) ≤ SizedIndex.size n / 2 ^ k := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  set f : ℕ → ℕ := fun d => SizedIndex.size n * d / 2 ^ k with hf
  have mono : Monotone f := fun a b h => Nat.div_le_div_right (Nat.mul_le_mul_left _ h)
  have scale : ∀ d, f d = SizedIndex.size n * (d * 2 ^ i) / 2 ^ (k + i) := fun d => by
    rw [pow_add, ← mul_assoc, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos i)]
  calc finiteProb J (fun ω => CoordSlot.approx k ω n ≠ CoordSlot.approx (k + i) ω n)
      ≤ finiteProb J fun ω => ∀ n' ∈ ({n} : Finset CoordSlot), f (CoordSlot.dual_core_variant k ω n') ≠ f (CoordSlot.dual_core_variant k ω n' + 1) := by
        refine prob_mono fun a ne n' hn' e => ne (Fin.ext ?_)
        obtain rfl := Finset.mem_singleton.1 hn'
        obtain ⟨h₁, h₂⟩ := dualCore_add_bounds k i (extend2 J a) n'
        refine le_antisymm ((scale _).trans_le ?_) (le_trans ?_ ((scale _).symm.trans e.symm).le)
        · exact Nat.div_le_div_right (Nat.mul_le_mul_left _ h₁)
        · exact Nat.div_le_div_right (Nat.mul_le_mul_left _ h₂.le)
    _ = prob fun d : Fin (2 ^ k) => f d ≠ f (d + 1) := by
        rw [finiteProb_product_eq hIndexJ fun _ d => f d ≠ f (d + 1), Finset.prod_singleton]
    _ ≤ SizedIndex.size n / 2 ^ k := by
        have := card_jumps_le_of_monotone mono (2 ^ k)
        rw [show f (2 ^ k) = SizedIndex.size n from Nat.mul_div_cancel _ (Nat.two_pow_pos k),
          Finset.card_filter, Finset.sum_range, ← Finset.card_filter] at this
        rw [pairing_indicator_eq, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
        gcongr

theorem prob_not_agreeOn_le (hk : k ≤ k') (hIndexJ : CoordSlot.bitIndices k I ⊆ J) :
    finiteProb J (fun ω => ¬ agreeOn I (CoordSlot.approx k ω) (CoordSlot.approx k' ω)) ≤ (∑ n ∈ I, SizedIndex.size n : ℝ) / 2 ^ k := by
  rw [Finset.sum_div]
  refine le_trans (prob_mono fun a h => ?_) ((prob_exists_finset_le_sum I fun n a =>
    CoordSlot.approx k (extend2 J a) n ≠ CoordSlot.approx k' (extend2 J a) n).trans (Finset.sum_le_sum fun n hn =>
      prob_approx_ne_le hk ((bitIndices_mono le_rfl (Finset.singleton_subset_iff.2 hn)).trans hIndexJ)))
  simpa [PartitionPathRenaming.agree_on_iff] using h

end DyadicApproximation
end AuxiliaryTheory
