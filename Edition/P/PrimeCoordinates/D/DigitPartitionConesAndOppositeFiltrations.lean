/- Reading edition
For dense W and uniform E, builds DigitFlatSubcone, expands familyPrefixPartitionSum
over lowResidues with SameResiduePartitions invariance, and uses independent highDigits
to get an opposite filtration cancelling adapted and digit-invariant elements.
-/

module

public import P.PrimeCoordinates.D.DigitPartitionsAndUniformity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {σ : Type} [Fintype σ] {n : ℕ}

abbrev lowResidues (i : ℕ) (E : σ → SampleDomain → ZMod (p ^ n)) : SampleDomain → σ → ZMod (p ^ i) := fun ω α => reduce2 p i (E α ω)
abbrev highDigits (i : ℕ) (E : σ → SampleDomain → ZMod (p ^ n)) : SampleDomain → {a : σ × Fin n // i ≤ a.2} → ZMod p :=
  fun ω a => basePDigit p a.1.2 (E a.1.1 ω)

structure DigitFlatSubcone (D : WeightedSupportSystem W) (E : σ → SampleDomain → ZMod (p ^ n)) (𝒦 : Set W.M.F) : Prop where
  flat : FlatSubcone 𝒦
  weightedSupport_mem : ∀ {γ}, isAdmissibleWeight p γ → ∀ α, ∀ i < n, D.weightedSupport γ (basePDigit p i ∘ E α) ∈ 𝒦
  inFixedPolar : ∀ x ∈ 𝒦, InFixedPolar x
  fix : ∀ x ∈ 𝒦, Invariant2 (fun ω α => E α ω) x
  digitPartition_mem : ∀ {Δ : Type} (Z : SampleDomain → Δ) (P : σ → ℕ → Prop),
    (∀ ω ω', Z ω = Z ω' ↔ ∀ α, ∀ i < n, P α i → basePDigit p i (E α ω) = basePDigit p i (E α ω')) → partitionValue W Z ∈ 𝒦

namespace DigitFlatSubcone
variable {D : WeightedSupportSystem W} {E : σ → SampleDomain → ZMod (p ^ n)} {𝒦 : Set W.M.F} (h : DigitFlatSubcone D E 𝒦)
include h
omit [Fintype σ] in
theorem reduce2 (α : σ) {i : ℕ} (hi : i ≤ n) : partitionValue W (reduce2 p i ∘ E α) ∈ 𝒦 :=
  h.digitPartition_mem _ (fun β k => β = α ∧ k < i) fun _ _ => (residue_eq_iff_digits_eq hi _ _).trans
    ⟨fun e _ k _ hk => hk.1 ▸ e k hk.2, fun e k hk => e α k (hk.trans_le hi) ⟨rfl, hk⟩⟩
omit [Fintype σ] in
theorem low {i : ℕ} (hi : i ≤ n) : partitionValue W (lowResidues i E) ∈ 𝒦 :=
  h.digitPartition_mem _ (fun _ k => k < i) fun _ _ => funext_iff.trans (forall_congr' fun _ => (residue_eq_iff_digits_eq hi _ _).trans
    ⟨fun e k _ hk => e k hk, fun e k hk => e k (hk.trans_le hi) hk⟩)
omit [Fintype σ] in
theorem high (i : ℕ) : partitionValue W (highDigits i E) ∈ 𝒦 :=
  h.digitPartition_mem _ (fun _ k => i ≤ k) fun _ _ => funext_iff.trans
    ⟨fun e α k hk hi => e ⟨(α, ⟨k, hk⟩), hi⟩, fun e a => e _ _ a.1.2.2 a.2⟩
omit [Fintype σ] in
theorem residue_partition_sum_mem (α : σ) : prefixPartitionSum W n (E α) ∈ 𝒦 := h.flat.finsetBoxSum_mem fun _ hi => h.reduce2 α (Finset.mem_range.1 hi).le
theorem family_residue_sum_mem : familyPrefixPartitionSum W n E ∈ 𝒦 := h.flat.finsetBoxSum_mem fun α _ => h.residue_partition_sum_mem α
omit [Fintype σ] in
theorem weightedDigitConeSum {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, isAdmissibleWeight p (γ i)) (α : σ) : weightedDigitConeSum D n γ (E α) ∈ 𝒦 :=
  h.flat.finsetBoxSum_mem fun i hi => h.weightedSupport_mem (hγ i) α i (Finset.mem_range.1 hi)
end DigitFlatSubcone

variable [W.IsDense] [DecidableEq σ] {E L : σ → SampleDomain → ZMod (p ^ n)}
theorem exists_digit_flat_subcone (D : WeightedSupportSystem W) (hE : Uniform2 fun ω α => E α ω) : ∃ 𝒦, DigitFlatSubcone D E 𝒦 := by
  classical
  have hd := nondegenerate_digit_family hE
  obtain ⟨𝒦, flat, hWeightedSupport, mem, -⟩ := D.flat (E := fun a : σ × Fin n => basePDigit p a.2 ∘ E a.1) hd
  refine ⟨𝒦, flat, fun hγ α i hi => hWeightedSupport _ (α, ⟨i, hi⟩) hγ, fun x hx => (mem x hx).1,
    fun x hx => (mem x hx).2.mono fun ω ω' e => funext fun a => congrArg (basePDigit p a.2) (congrFun e a.1), fun Z P hZAux => ?_⟩
  rw [partitionElement_eq_boxSum hd (Finset.univ.filter fun a => P a.1 a.2) fun ω ω' => (hZAux ω ω').trans
    ⟨fun e a ha => e _ _ a.2.2 (Finset.mem_filter.1 ha).2, fun e α i hi hP => e (α, ⟨i, hi⟩) (by simpa using hP)⟩]
  refine flat.finsetBoxSum_mem fun a _ => ?_
  rw [← D.one _ ((uniform_family_iff.1 hd).1 a)]
  exact hWeightedSupport _ a (isAdmissibleWeight.const 1)

omit [W.IsDense] in
theorem nondegenerate_lowResidues (hE : Uniform2 fun ω α => E α ω) {i : ℕ} (hi : i ≤ n) : Uniform2 (lowResidues i E) := by
  have := hE.comp (uniform_fibers_surjective_add_hom ((ZMod.castHom (pow_dvd_pow p hi) (ZMod (p ^ i))).toAddMonoidHom.compLeft σ)
    (ZMod.castHom_surjective (pow_dvd_pow p hi)).comp_left)
  convert this using 1
  funext ω α
  exact reduce_eq_castHom hi _

theorem family_sum_eq_low_partition_sum (hE : Uniform2 fun ω α => E α ω) : familyPrefixPartitionSum W n E = coneSum (Finset.range n) fun i => partitionValue W (lowResidues i E) := by
  obtain ⟨D⟩ := nonempty_weightedSupportSystem (W := W)
  obtain ⟨𝒦, h⟩ := exists_digit_flat_subcone D hE
  refine (h.flat.cone_sum_comm fun α _ i hi => h.reduce2 α (Finset.mem_range.1 hi).le).trans (finsetBoxSum_congr fun i hi => ?_)
  exact (partitionElement_eq_boxSum (e := fun α => reduce2 p i ∘ E α) (nondegenerate_lowResidues hE (Finset.mem_range.1 hi).le) Finset.univ
    fun _ _ => by simp [funext_iff]).symm

omit [W.IsDense] [Fintype σ] [DecidableEq σ] in
theorem SameResiduePartitions.low_partition_eq (h : SameResiduePartitions E L) {i : ℕ} (hi : i ≤ n) : partitionValue W (lowResidues i L) = partitionValue W (lowResidues i E) :=
  partitionElement_eq_of_refines (fun ω ω' e => funext ((h i hi ω ω').1 (congrFun e))) fun ω ω' e => funext ((h i hi ω ω').2 (congrFun e))

theorem SameResiduePartitions.family_residue_sum_eq (h : SameResiduePartitions E L) (hE : Uniform2 fun ω α => E α ω) : familyPrefixPartitionSum W n L = familyPrefixPartitionSum W n E := by
  rw [family_sum_eq_low_partition_sum hE, family_sum_eq_low_partition_sum (h.uniform_of_same_partition hE)]
  exact finsetBoxSum_congr fun i hi => h.low_partition_eq (Finset.mem_range.1 hi).le

omit [W.IsDense] in
theorem indep_lowResidues_highDigits (hE : Uniform2 fun ω α => E α ω) {i : ℕ} (hi : i ≤ n) : Indep (lowResidues i E) (highDigits i E) :=
  indep_of_complementary_coordinates (nondegenerate_digit_family hE) (fun a => a.2 < i)
    (fun _ _ e => funext fun α => (residue_eq_iff_digits_eq hi _ _).2 fun k hk => e (α, ⟨k, hk.trans_le hi⟩) hk)
    fun _ _ e => funext fun a => e a.1 a.2.not_gt

omit [W.IsDense] [Fintype σ] [DecidableEq σ] in
theorem partition_low_high_eq_full {i : ℕ} (hi : i ≤ n) : partitionValue W (pair2 (lowResidues i E) (highDigits i E)) = partitionValue W fun ω α => E α ω := by
  refine partitionElement_eq_of_refines (fun ω ω' e => Prod.ext (funext fun α => congrArg (reduce2 p i) (congrFun e α))
    (funext fun a => congrArg (basePDigit p a.1.2) (congrFun e a.1.1))) fun ω ω' e => funext fun α => (digits_bijective n).1 ?_
  funext k
  rcases lt_or_ge k.1 i with hk | hk
  · exact (residue_eq_iff_digits_eq hi _ _).1 (congrFun (congrArg Prod.fst e) α) k hk
  · exact congrFun (congrArg Prod.snd e) ⟨(α, k), hk⟩

theorem opposite_of_add_eq_smul_top {B : CoordBlock} {x complementaryVector : W.M.F} (hxc : InFixedPolar complementaryVector ∧ B.On2 complementaryVector) (hx : B.On2 x) {ϱ : ℝ≥0}
    (h : x ⊞₂ complementaryVector = ϱ • B.top W) : Filtration2.IsOpposite x (complementaryVector ⊞₂ ϱ • B.neg2 W) ∧ InFixedPolar (complementaryVector ⊞₂ ϱ • B.neg2 W) ∧
      B.On2 (complementaryVector ⊞₂ ϱ • B.neg2 W) ∧
      ∀ u, B.On2 u → ϱ * pairing2 u (B.top W) ≤ pairing2 u x + pairing2 u complementaryVector → Filtration2.CancelsOnSteps x (complementaryVector ⊞₂ ϱ • B.neg2 W) u := by
  have hScaledOpp : ϱ • B.neg2 W ⊞₂ ϱ • B.top W = 0 := smul_box_eq_zero ((box_comm _ _).trans B.isOpposite_top_neg) ϱ
  have par : ∀ u : W.M.F, B.On2 u → MetricCone.PairingSumZero (ϱ • B.neg2 W) (ϱ • B.top W) u := fun u hu =>
    (MetricCone.PairingSumZero.symm ((B.isOpposite_top_neg.compatible_iff_inner_add_eq_zero u).1 (CoordBlock.cancelsOnSteps_of_on hu))).smul_left2 ϱ
  have hFiltrationAux : Filtration2.IsOpposite x (complementaryVector ⊞₂ ϱ • B.neg2 W) := by
    rw [Filtration2.IsOpposite, ← MetricCone.PairingSumZero.box_assoc2 hScaledOpp (par x hx) (par complementaryVector hxc.2), h, box_comm]
    exact hScaledOpp
  refine ⟨hFiltrationAux, (polar_box_smul_opposites B.isOpposite_top_neg ⟨B.inFixedPolar.1, B.on_top.1.finitely_supported⟩ ⟨B.inFixedPolar.2, B.on_top.2.finitely_supported⟩ hxc.1
    (CoordBlock.cancelsOnSteps_of_on hxc.2) ϱ).2, (on_closed_subcone B).1.box _ hxc.2 _ ((on_closed_subcone B).1.smul _ _ B.on_top.2), fun u hu e => ?_⟩
  have h₁ := inner_add_le_inner_box u x complementaryVector
  have h₂ : pairing2 u (ϱ • B.neg2 W) + pairing2 u (ϱ • B.top W) = 0 := par u hu
  rw [h] at h₁
  rw [hFiltrationAux.compatible_iff_inner_add_eq_zero, MetricCone.PairingSumZero.inner_box_right_of_pairingSumZero hScaledOpp (par complementaryVector hxc.2) (par u hu)]
  rw [inner_smul_right2 _ u (B.top W)] at h₁ h₂
  linarith

theorem exists_opposite_family_residue_sum (hE : Uniform2 fun ω α => E α ω) {B : CoordBlock} (hB : B.Is fun ω α => E α ω) :
    ∃ targetFiltration, Filtration2.IsOpposite (familyPrefixPartitionSum W n E) targetFiltration ∧ (InFixedPolar (familyPrefixPartitionSum W n E) ∧ B.On2 (familyPrefixPartitionSum W n E)) ∧
      (InFixedPolar targetFiltration ∧ B.On2 targetFiltration) ∧ (∀ y, B.IsAdapted W y → Filtration2.CancelsOnSteps (familyPrefixPartitionSum W n E) targetFiltration y) ∧
      ∀ i < n, ∀ y, Invariant2 (fun ω α => basePDigit p i (E α ω)) y → Filtration2.CancelsOnSteps (familyPrefixPartitionSum W n E) targetFiltration y := by
  obtain ⟨D⟩ := nonempty_weightedSupportSystem (W := W)
  obtain ⟨𝒦, h⟩ := exists_digit_flat_subcone D hE
  have le : ∀ i ∈ Finset.range n, i ≤ n := fun i hi => (Finset.mem_range.1 hi).le
  have on : ∀ x ∈ 𝒦, InFixedPolar x ∧ B.On2 x := fun x hx => ⟨h.inFixedPolar x hx, (h.fix x hx).on hB.ge⟩
  have high : (coneSum (Finset.range n) fun i => partitionValue W (highDigits i E)) ∈ 𝒦 := h.flat.finsetBoxSum_mem fun i _ => h.high i
  have sum : familyPrefixPartitionSum W n E ⊞₂ (coneSum (Finset.range n) fun i => partitionValue W (highDigits i E)) = (n : ℝ≥0) • B.top W := by
    rw [family_sum_eq_low_partition_sum hE, ← h.flat.finsetBoxSum_box (fun i hi => h.low (le i hi)) fun i _ => h.high i,
      finsetBoxSum_congr fun i hi => (partitionElement_pair_of_indep (indep_lowResidues_highDigits hE (le i hi))).1.symm.trans (partition_low_high_eq_full (le i hi)),
      cone_sum_const, Finset.card_range, hB.top]
  obtain ⟨hOppositePair, inFixedPolar, hSumAux, hSumSpec⟩ := opposite_of_add_eq_smul_top (on _ high) (on _ h.family_residue_sum_mem).2 sum
  refine ⟨_, hOppositePair, on _ h.family_residue_sum_mem, ⟨inFixedPolar, hSumAux⟩, fun y hy => (cancellation_and_gram_of_adapted hOppositePair (on _ h.family_residue_sum_mem) ⟨inFixedPolar, hSumAux⟩ hy).1, fun i hi y hy => ?_⟩
  refine hSumSpec y ((hy.mono fun ω ω' e => funext fun α => congrArg _ (congrFun e α)).on hB.ge) ?_
  have hGramSplit : ∀ k ∈ Finset.range n, pairing2 y (B.top W) = pairing2 y (partitionValue W (lowResidues k E)) + pairing2 y (partitionValue W (highDigits k E)) := by
    intro k hk
    have ind := indep_lowResidues_highDigits hE (le k hk)
    rw [hB.top, ← partition_low_high_eq_full (le k hk)]
    rcases lt_or_ge i k with hik | hik
    · obtain ⟨e₁, e₂⟩ := gram_pair_of_indep_fixed ind (hy.mono fun ω ω' e => funext fun α =>
        (residue_eq_iff_digits_eq (le k hk) _ _).1 (congrFun e α) i hik)
      rw [e₁, e₂, add_zero]
    · obtain ⟨e₁, e₂⟩ := gram_pair_of_indep_fixed ind.symm (hy.mono fun ω ω' e => funext fun α => congrFun e ⟨(α, ⟨i, hi⟩), hik⟩)
      rw [e₂, zero_add, ← e₁]
      exact congrArg _ (partitionElement_eq_of_refines (fun _ _ e => congrArg Prod.swap e) fun _ _ e => congrArg Prod.swap e)
  rw [family_sum_eq_low_partition_sum hE]
  refine le_trans (le_of_eq ?_) (add_le_add (sum_inner_le_inner_finset_box_sum y _ _) (sum_inner_le_inner_finset_box_sum y _ _))
  rw [← Finset.sum_add_distrib, ← Finset.sum_congr rfl hGramSplit]
  simp

end AuxiliaryTheory.PrimeCoordinates
