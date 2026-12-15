/- Reading edition
Builds a flat subcone containing the weighted supports, low-residue and high-digit
partition elements of a nondegenerate digit family, then derives residue-sum membership,
independence of low and high parts, and an opposite companion element.
-/

module

public import P.AuxiliaryBounds.N.NondegenerateDigitsAndResiduePartitions

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion
export _root_.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion (outputNode)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (gram_eq_zero_of_on_adapted uniform_fibers_surjective_add_hom finsetBoxSum_congr cone_sum_const)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {σ : Type} [Fintype σ] {n : ℕ}

abbrev reduceCoords (i : ℕ) (E : σ → SampleDomain → ZMod (p ^ n)) : SampleDomain → σ → ZMod (p ^ i) := fun ω α => reduce2 p i (E α ω)

abbrev highDigits (i : ℕ) (E : σ → SampleDomain → ZMod (p ^ n)) : SampleDomain → {a : σ × Fin n // i ≤ a.2} → ZMod p :=
  fun ω a => slotCompression p a.1.2 (E a.1.1 ω)

structure IsDigitSupportFlat (D : WeightedSupportData W) (E : σ → SampleDomain → ZMod (p ^ n)) (𝒦 : Set W.M.F) : Prop where
  flat : FlatSubcone 𝒦
  digitCone : ∀ {γ}, isAdmissibleWeight p γ → ∀ α, ∀ i < n, D.digitCone γ (slotCompression p i ∘ E α) ∈ 𝒦
  outputNode : ∀ x ∈ 𝒦, InFixedPolar x
  fix : ∀ x ∈ 𝒦, Invariant2 (fun ω α => E α ω) x
  scaledPartitionFamily : ∀ {Δ : Type} (Z : SampleDomain → Δ) (P : σ → ℕ → Prop),
    (∀ ω ω', Z ω = Z ω' ↔ ∀ α, ∀ i < n, P α i → slotCompression p i (E α ω) = slotCompression p i (E α ω')) → partitionValue W Z ∈ 𝒦

namespace IsDigitSupportFlat

variable {D : WeightedSupportData W} {E : σ → SampleDomain → ZMod (p ^ n)} {𝒦 : Set W.M.F} (h : IsDigitSupportFlat D E 𝒦)

include h

omit [Fintype σ] in
theorem reduce2 (α : σ) {i : ℕ} (hi : i ≤ n) : partitionValue W (reduce2 p i ∘ E α) ∈ 𝒦 := by
  refine h.scaledPartitionFamily _ (fun β k => β = α ∧ k < i) fun ω ω' => ?_
  rw [Function.comp_apply, Function.comp_apply, prefix_eq_iff_slot_compression_eq hi]
  exact ⟨fun hd => by rintro β k - ⟨rfl, hk⟩; exact hd k hk, fun hd k hk => hd α k (hk.trans_le hi) ⟨rfl, hk⟩⟩

omit [Fintype σ] in
theorem low {i : ℕ} (hi : i ≤ n) : partitionValue W (reduceCoords i E) ∈ 𝒦 := by
  refine h.scaledPartitionFamily _ (fun _ k => k < i) fun ω ω' => ?_
  simp only [reduceCoords, funext_iff, prefix_eq_iff_slot_compression_eq hi]
  exact ⟨fun hd β k _ hk => hd β k hk, fun hd β k hk => hd β k (hk.trans_le hi) hk⟩

omit [Fintype σ] in
theorem high (i : ℕ) : partitionValue W (highDigits i E) ∈ 𝒦 := by
  refine h.scaledPartitionFamily _ (fun _ k => i ≤ k) fun ω ω' => ?_
  simp only [highDigits, funext_iff, Subtype.forall, Prod.forall, Fin.forall_iff]

omit [Fintype σ] in
theorem prefixPartitionSum_mem_cone (α : σ) : prefixPartitionSum W n (E α) ∈ 𝒦 := by
  exact h.flat.finsetBoxSum_mem fun i hi => h.reduce2 α (Finset.mem_range.1 hi).le

theorem familyPrefixPartitionSum_flat : familyResidueSum W n E ∈ 𝒦 := by
  exact h.flat.finsetBoxSum_mem fun α _ => h.prefixPartitionSum_mem_cone α

omit [Fintype σ] in
theorem digitWeightedSum {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, isAdmissibleWeight p (γ i)) (α : σ) : digitWeightedSum D n γ (E α) ∈ 𝒦 := by
  exact h.flat.finsetBoxSum_mem fun i hi => h.digitCone (hγ i) α i (Finset.mem_range.1 hi)

end IsDigitSupportFlat

variable [W.IsDense] [DecidableEq σ] {E L : σ → SampleDomain → ZMod (p ^ n)}

theorem exists_digit_support_flat (D : WeightedSupportData W) (hE : Uniform2 fun ω α => E α ω) : ∃ 𝒦, IsDigitSupportFlat D E 𝒦 := by
  classical
  have hF := nondegenerate_digit_family hE
  obtain ⟨𝒦, hKMem, hKSpec, hfix, -⟩ := WeightedSupportData.flat D hF
  refine ⟨𝒦, hKMem, fun hγ α i hi => hKSpec _ (α, ⟨i, hi⟩) hγ, fun x hx => (hfix x hx).1,
    fun x hx => (hfix x hx).2.mono fun ω ω' hw => funext fun q => congrArg (slotCompression p q.2) (congrFun hw q.1),
    fun Z P hP => ?_⟩
  rw [partition_element_eq_box_sum_of_fibres hF (Finset.univ.filter fun q : σ × Fin n => P q.1 q.2) fun ω ω' => by
    rw [hP]; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.forall, Fin.forall_iff, Function.comp_apply]]
  refine hKMem.finsetBoxSum_mem fun q _ => ?_
  rw [← D.one (slotCompression p q.2 ∘ E q.1) ((nondegenerate_family_iff.1 hF).1 q)]
  exact hKSpec 1 q Admissibility.admissible_one

omit [W.IsDense] in
theorem nondegenerate_low_residues (hE : Uniform2 fun ω α => E α ω) {i : ℕ} (hi : i ≤ n) : Uniform2 (reduceCoords i E) := by
  let c := ZMod.castHom (pow_dvd_pow p hi) (ZMod (p ^ i))
  have hf : Function.Surjective (AddMonoidHom.compLeft c.toAddMonoidHom σ) := fun v =>
    ⟨fun α => (ZMod.ringHom_surjective c (v α)).choose,
      funext fun α => (ZMod.ringHom_surjective c (v α)).choose_spec⟩
  convert hE.comp (uniform_fibers_surjective_add_hom _ hf) using 1
  funext ω α
  exact reduce_eq_castHom hi (E α ω)

theorem family_residue_sum_eq_sum_low_residues (hE : Uniform2 fun ω α => E α ω) : familyResidueSum W n E = coneSum (Finset.range n) fun i => partitionValue W (reduceCoords i E) := by
  obtain ⟨D⟩ := exists_pow_two_decay_bound (W := W)
  obtain ⟨𝒦, h⟩ := exists_digit_support_flat D hE
  unfold familyResidueSum prefixPartitionSum
  rw [h.flat.cone_sum_comm (u := fun α i => partitionValue W (reduce2 p i ∘ E α)) fun α _ i hi => h.reduce2 α (Finset.mem_range.1 hi).le]
  exact finsetBoxSum_congr fun i hi => (partition_element_eq_box_sum_of_fibres (e := fun α => reduce2 p i ∘ E α) (nondegenerate_low_residues hE (Finset.mem_range.1 hi).le)
    Finset.univ fun ω ω' => by simp [funext_iff]).symm

omit [W.IsDense] [Fintype σ] [DecidableEq σ] in
theorem SamePrefixFibres.partition_element_low_residues_eq (h : SamePrefixFibres E L) {i : ℕ} (hi : i ≤ n) : partitionValue W (reduceCoords i L) = partitionValue W (reduceCoords i E) := by
  exact partitionElement_eq_of_refines (fun ω ω' hw => funext ((h i hi ω ω').1 (congrFun hw)))
    fun ω ω' hw => funext ((h i hi ω ω').2 (congrFun hw))

theorem SamePrefixFibres.familyPrefixPartitionSum_flat (h : SamePrefixFibres E L) (hE : Uniform2 fun ω α => E α ω) : familyResidueSum W n L = familyResidueSum W n E := by
  rw [family_residue_sum_eq_sum_low_residues (h.exists_uniform_multiplier_of_lifts hE), family_residue_sum_eq_sum_low_residues hE]
  exact finsetBoxSum_congr fun i hi => h.partition_element_low_residues_eq (Finset.mem_range.1 hi).le

omit [W.IsDense] in
theorem indep_low_residues_high_digits (hE : Uniform2 fun ω α => E α ω) {i : ℕ} (hi : i ≤ n) : Indep (reduceCoords i E) (highDigits i E) := by
  exact indep_of_complementary_coordinates (nondegenerate_digit_family hE) (fun q : σ × Fin n => (q.2 : ℕ) < i)
    (fun ω ω' hd => funext fun α => (prefix_eq_iff_slot_compression_eq hi _ _).2 fun k hk => hd (α, ⟨k, hk.trans_le hi⟩) hk)
    fun ω ω' hd => funext fun a => hd a.1 (not_lt.2 a.2)

omit [W.IsDense] [Fintype σ] [DecidableEq σ] in
theorem partition_element_pair_low_high_residues {i : ℕ} (hi : i ≤ n) : partitionValue W (pair2 (reduceCoords i E) (highDigits i E)) = partitionValue W fun ω α => E α ω := by
  refine partitionElement_eq_of_refines (fun ω ω' hw => Prod.ext (funext fun α => congrArg (reduce2 p i) (congrFun hw α))
    (funext fun a => congrArg (slotCompression p a.1.2) (congrFun hw a.1.1))) fun ω ω' hw => funext fun α => ?_
  have h2 := (prefix_eq_iff_slot_compression_eq le_rfl (E α ω) (E α ω')).2 fun k hk => by
    by_cases hki : k < i
    · exact (prefix_eq_iff_slot_compression_eq hi _ _).1 (congrFun (congrArg Prod.fst hw) α) k hki
    · exact congrFun (congrArg Prod.snd hw) ⟨(α, ⟨k, hk⟩), not_lt.1 hki⟩
  rwa [reduce_self, reduce_self] at h2

private theorem is_adapted_of_globally_fixed (B : SignedDigitExpansion) {q : W.M.F} (hq : GloballyFixed q) : B.IsAdapted W q :=
  SupportedOn.agreeOff (I := ∅) (fun g _ _ _ => by rw [hq B.g⁻¹, hq g]) (Finset.disjoint_empty_right _)

omit [W.IsDense] in
private theorem on_smul2 {B : SignedDigitExpansion} {y : W.M.F} (hy : B.On2 y) (c : ℝ≥0) : B.On2 (c • y) := by
  show SupportedOn B.I (B.g⁻¹ • c • y)
  rw [smul_comm]
  exact fun g I' hr hd => by rw [smul_comm, hy g I' hr hd]

omit [W.IsDense] in
private theorem sum_gram_le_gram_finset_box_sum (y : W.M.F) {τ : Type} (s : Finset τ) (u : τ → W.M.F) :
    ∑ j ∈ s, pairing2 y (u j) ≤ pairing2 y (coneSum s u) := by
  rw [coneSum, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, List.sum_cons]; linarith [inner_box_left_of_compatible y (u a) (l.map u |>.foldr (· ⊞₂ ·) 0)]

theorem opposite_and_cancels_of_add_eq_smul_top {B : SignedDigitExpansion} {x indexedWittVariables : W.M.F} (hxc : InFixedPolar indexedWittVariables ∧ B.On2 indexedWittVariables) (hx : B.On2 x) {ϱ : ℝ≥0}
    (h : x ⊞₂ indexedWittVariables = ϱ • B.top W) : Filtration2.IsOpposite x (indexedWittVariables ⊞₂ ϱ • B.neg2 W) ∧ InFixedPolar (indexedWittVariables ⊞₂ ϱ • B.neg2 W) ∧
      B.On2 (indexedWittVariables ⊞₂ ϱ • B.neg2 W) ∧
      ∀ u, B.On2 u → ϱ * pairing2 u (B.top W) ≤ pairing2 u x + pairing2 u indexedWittVariables → Filtration2.CancelsOnSteps x (indexedWittVariables ⊞₂ ϱ • B.neg2 W) u := by
  have hX : InFixedPolar x := fun q hq => by
    have h1 := inner_box_left_of_compatible q x indexedWittVariables
    rw [h, inner_smul_right2, inner_comm q x, inner_comm q indexedWittVariables, gram_eq_zero_of_on_adapted hxc.1 hxc.2 (is_adapted_of_globally_fixed B hq), inner_comm q] at h1
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ϱ.coe_nonneg ((SignedDigitExpansion.outputNode B).1 q hq)]
  rcases eq_or_ne ϱ 0 with rfl | hGammaLe10
  · rw [MetricCone.zero_smul2] at h
    rw [MetricCone.zero_smul2, box_zero]
    refine ⟨h, hxc.1, hxc.2, fun u _ hu => (Filtration2.IsOpposite.compatible_iff_params_ok h).2 ?_⟩
    have h1 := inner_box_left_of_compatible u x indexedWittVariables
    rw [h, inner_zero_right2] at h1
    show pairing2 u x + pairing2 u indexedWittVariables = 0
    simp only [NNReal.coe_zero, zero_mul] at hu
    linarith
  have hSmulInv : ∀ y : W.M.F, ϱ • ϱ⁻¹ • y = y := fun y => by rw [smul_smul, mul_inv_cancel₀ hGammaLe10, one_smul]
  have h1 : ϱ⁻¹ • x ⊞₂ ϱ⁻¹ • indexedWittVariables = B.top W := by rw [← smul_box, h, smul_smul, inv_mul_cancel₀ hGammaLe10, one_smul]
  obtain ⟨hTopNegCompatible, hN, hon, hk⟩ := composeLeft ⟨hX.smul _, on_smul2 hx _⟩ ⟨hxc.1.smul _, on_smul2 hxc.2 _⟩ h1
  have hSmulAdd : ϱ • (ϱ⁻¹ • indexedWittVariables ⊞₂ B.neg2 W) = indexedWittVariables ⊞₂ ϱ • B.neg2 W := by rw [smul_box, hSmulInv]
  refine ⟨by simpa only [hSmulInv, hSmulAdd] using hTopNegCompatible.smul ϱ, hSmulAdd ▸ hN.smul ϱ, hSmulAdd ▸ on_smul2 hon ϱ, fun u hu hle => ?_⟩
  have hk := (hk u hu).2 (by
    rw [inner_smul_right2, inner_smul_right2, ← mul_add]
    calc pairing2 u (B.top W) = ((ϱ⁻¹ : ℝ≥0) : ℝ) * (ϱ * pairing2 u (B.top W)) := by
          rw [← mul_assoc, ← NNReal.coe_mul, inv_mul_cancel₀ hGammaLe10, NNReal.coe_one, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hle (ϱ⁻¹).coe_nonneg)
  simpa only [hSmulInv, hSmulAdd] using hTopNegCompatible.compatible_smul_pair hk ϱ

theorem exists_cancelling_family_residue_opposite (hE : Uniform2 fun ω α => E α ω) {B : SignedDigitExpansion} (hB : B.Is fun ω α => E α ω) :
    ∃ targetElement, Filtration2.IsOpposite (familyResidueSum W n E) targetElement ∧ (InFixedPolar (familyResidueSum W n E) ∧ B.On2 (familyResidueSum W n E)) ∧
      (InFixedPolar targetElement ∧ B.On2 targetElement) ∧ (∀ y, B.IsAdapted W y → Filtration2.CancelsOnSteps (familyResidueSum W n E) targetElement y) ∧
      ∀ i < n, ∀ y, Invariant2 (fun ω α => slotCompression p i (E α ω)) y → Filtration2.CancelsOnSteps (familyResidueSum W n E) targetElement y := by
  obtain ⟨D⟩ := exists_pow_two_decay_bound (W := W)
  obtain ⟨𝒦, h⟩ := exists_digit_support_flat D hE
  have hon : ∀ x ∈ 𝒦, InFixedPolar x ∧ B.On2 x := fun x hx => ⟨h.outputNode x hx, (h.fix x hx).on hB.ge⟩
  have hm : ∀ i ∈ Finset.range n, partitionValue W (reduceCoords i E) ∈ 𝒦 := fun i hi => h.low (Finset.mem_range.1 hi).le
  have hm' : ∀ i ∈ Finset.range n, partitionValue W (highDigits i E) ∈ 𝒦 := fun i _ => h.high i
  have hmm : ∀ i ∈ Finset.range n, partitionValue W (reduceCoords i E) ⊞₂ partitionValue W (highDigits i E) ∈ 𝒦 :=
    fun i hi => h.flat.box _ (hm i hi) _ (hm' i hi)
  have hT : ∀ i ≤ n, B.top W = partitionValue W (pair2 (reduceCoords i E) (highDigits i E)) := fun i hi => by rw [hB.top, partition_element_pair_low_high_residues hi]
  have hsum : familyResidueSum W n E ⊞₂ coneSum (Finset.range n) (fun i => partitionValue W (highDigits i E)) = (n : ℝ≥0) • B.top W := by
    rw [family_residue_sum_eq_sum_low_residues hE, show (n : ℝ≥0) = ((Finset.range n).card : ℝ≥0) by simp, ← cone_sum_const,
      finsetBoxSum_congr fun i hi => (hT i (Finset.mem_range.1 hi).le).trans (partitionElement_pair_of_indep (indep_low_residues_high_digits hE (Finset.mem_range.1 hi).le)).1]
    refine h.flat.ext (h.flat.box _ (h.flat.finsetBoxSum_mem hm) _ (h.flat.finsetBoxSum_mem hm')) (h.flat.finsetBoxSum_mem hmm) fun z hz => ?_
    rw [h.flat.add _ (h.flat.finsetBoxSum_mem hm) _ (h.flat.finsetBoxSum_mem hm') _ hz, h.flat.sum_inner_le_inner_finset_box_sum hz hm, h.flat.sum_inner_le_inner_finset_box_sum hz hm',
      h.flat.sum_inner_le_inner_finset_box_sum hz hmm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => (h.flat.add _ (hm i hi) _ (hm' i hi) _ hz).symm
  have hx := hon _ h.familyPrefixPartitionSum_flat
  obtain ⟨hTopNegCompatible, hN, hBoundN, hk⟩ := opposite_and_cancels_of_add_eq_smul_top (hon _ (h.flat.finsetBoxSum_mem hm')) hx.2 hsum
  refine ⟨_, hTopNegCompatible, hx, ⟨hN, hBoundN⟩, fun y hy => (hTopNegCompatible.compatible_iff_inner_add_eq_zero y).2 ?_, fun i hi y hy => ?_⟩
  · rw [inner_comm y, inner_comm y, gram_eq_zero_of_on_adapted hx.1 hx.2 hy, gram_eq_zero_of_on_adapted hN hBoundN hy, add_zero]
  have hFixed : Invariant2 (fun ω α => E α ω) y := hy.mono fun ω ω' hw => funext fun α => congrArg (slotCompression p i) (congrFun hw α)
  refine hk y (hFixed.on hB.ge) ?_
  have key : ∀ j ∈ Finset.range n, pairing2 y (B.top W) = pairing2 y (partitionValue W (reduceCoords j E)) + pairing2 y (partitionValue W (highDigits j E)) := by
    intro j hj
    have hjn := (Finset.mem_range.1 hj).le
    rcases lt_or_ge i j with hij | hji
    · have hl : Invariant2 (reduceCoords j E) y := hy.mono fun ω ω' hw => funext fun α =>
        (prefix_eq_iff_slot_compression_eq hjn _ _).1 (congrFun hw α) i hij
      obtain ⟨e1, e2⟩ := gram_partition_pair_of_indep (indep_low_residues_high_digits hE hjn) hl
      rw [hT j hjn, e1, e2, add_zero]
    · have hh : Invariant2 (highDigits j E) y := hy.mono fun ω ω' hw => funext fun α => congrFun hw ⟨(α, ⟨i, hi⟩), hji⟩
      obtain ⟨e1, e2⟩ := gram_partition_pair_of_indep (indep_low_residues_high_digits hE hjn).symm hh
      rw [hT j hjn, partitionElement_eq_of_refines (Z' := pair2 (highDigits j E) (reduceCoords j E)) (fun ω ω' hw => Prod.ext (congrArg Prod.snd hw)
        (congrArg Prod.fst hw)) (fun ω ω' hw => Prod.ext (congrArg Prod.snd hw) (congrArg Prod.fst hw)), e1, e2, zero_add]
  have hs := Finset.sum_congr rfl key
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  rw [family_residue_sum_eq_sum_low_residues hE, NNReal.coe_natCast, hs]
  linarith [sum_gram_le_gram_finset_box_sum y (Finset.range n) fun j => partitionValue W (reduceCoords j E), sum_gram_le_gram_finset_box_sum y (Finset.range n) fun j => partitionValue W (highDigits j E)]

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
