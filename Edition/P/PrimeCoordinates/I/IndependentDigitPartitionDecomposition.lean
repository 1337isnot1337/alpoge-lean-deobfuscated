/- Reading edition
Proves independence of disjoint digit families for nondegenerate variables, decomposes
their partitions into box sums, and establishes shift invariance for suitable equivariant
functions.
-/

module

public import P.PrimeCoordinates.F.FlatSubconeSumsAndIndependentRays
public import P.PrimeCoordinates.P.PrimePowerDigitsAndFinitaryLinearActions
public import P.PrimeCoordinates.A.ApproximateShiftOrderAndStabilizerProjection

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.DigitPartitionGeometry
open MetricCone CompleteCATZeroSpace

section Var
variable {Γ Δ Γ' Δ' : Type}
theorem determined_comp (f : Γ → Δ) (Z : SampleDomain → Γ) : determinedBy (f ∘ Z) Z := fun _ _ e => congrArg f e
theorem fst_factors_through_pair (Z : SampleDomain → Γ) (Z' : SampleDomain → Δ) : determinedBy Z (pair2 Z Z') := fun _ _ e => congrArg Prod.fst e
theorem snd_factors_through_pair (Z : SampleDomain → Γ) (Z' : SampleDomain → Δ) : determinedBy Z' (pair2 Z Z') := fun _ _ e => congrArg Prod.snd e
variable [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
theorem nondegenerate_comp_bijective {E : SampleDomain → Γ} (h : Uniform2 E) {f : Γ → Δ} (hf : Function.Bijective f) : Uniform2 (f ∘ E) :=
  h.comp (uniform_fibers_equiv (Equiv.ofBijective f hf))
theorem nondegenerate_pair_comp_balanced {E : SampleDomain → Γ} {E' : SampleDomain → Δ} (h : Uniform2 (pair2 E E')) {f : Γ → Γ'} {f' : Δ → Δ'}
    (hf : isBalancedMap f) (hf' : isBalancedMap f') : Uniform2 (pair2 (f ∘ E) (f' ∘ E')) :=
  let ⟨u, u', ind⟩ := nondegenerate_pair_iff.1 h
  nondegenerate_pair_iff.2 ⟨u.comp hf, u'.comp hf', ind.mono (determined_comp f E) (determined_comp f' E')⟩
theorem nondegenerate_pair_add_left [AddCommGroup Γ] {E E' : SampleDomain → Γ} (h : Uniform2 (pair2 E E')) :
    Uniform2 (pair2 (fun ω => E ω + E' ω) E') :=
  let ⟨u, u', ind⟩ := nondegenerate_pair_iff.1 h
  let ⟨v, hIndep13⟩ := ind.shearMatrix u fun c => Equiv.addRight c
  nondegenerate_pair_iff.2 ⟨v, u', hIndep13⟩
theorem exists_representing_block {E : SampleDomain → Γ} (h : Uniform2 E) : ∃ B : SignedDigitExpansion, B.Is E :=
  let ⟨_, _, ind⟩ := exists_nondegenerate_indep Unit h.1
  (h.exists_representative_of_blocks ind.symm).imp fun _ hB => hB.1
end Var

variable {p : ℕ} [Fact p.Prime] {j : ℕ}
variable (p) in
def digitsEquiv (s : Finset ℕ) {q : ℕ} (E : SampleDomain → ZMod q) : SampleDomain → s → ZMod p := fun ω i => slotCompression p i (E ω)

theorem eq_of_digits_eq {x y : ZMod (p ^ j)} (h : ∀ i < j, slotCompression p i x = slotCompression p i y) : x = y :=
  (digits_bijective j).1 (funext fun i => h i i.2)
theorem reduce_eq_iff_low_digits_eq {i : ℕ} (hi : i ≤ j) {x y : ZMod (p ^ j)} :
    reduce2 p i x = reduce2 p i y ↔ ∀ l < i, slotCompression p l x = slotCompression p l y :=
  ⟨fun e l hl => by rw [← digit_reduce hl hi, e, digit_reduce hl hi],
    fun e => eq_of_digits_eq fun l hl => by rw [digit_reduce hl hi, digit_reduce hl hi, e l hl]⟩
theorem div_pow_eq_iff_high_digits_eq {i : ℕ} (hi : i ≤ j) {x y : ZMod (p ^ j)} :
    x.val / p ^ i = y.val / p ^ i ↔ ∀ l, i ≤ l → l < j → slotCompression p l x = slotCompression p l y := by
  have pos : ∀ n, 0 < p ^ n := fun n => pow_pos (Fact.out : p.Prime).pos n
  have high : ∀ (l : ℕ) (z : ZMod (p ^ j)), slotCompression p (i + l) z = ((z.val / p ^ i / p ^ l : ℕ) : ZMod p) := fun l z => by
    rw [slotCompression, Nat.div_div_eq_div_mul, pow_add]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  have val : ∀ z : ZMod (p ^ (i + k)), ((z.val / p ^ i : ℕ) : ZMod (p ^ k)).val = z.val / p ^ i := fun z =>
    ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul (pow_add p i k ▸ z.val_lt))
  refine ⟨fun e l hl _ => ?_, fun e => ?_⟩
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [high, high, e]
  · rw [← val x, ← val y]
    refine congrArg ZMod.val (eq_of_digits_eq fun l hl => ?_)
    rw [slotCompression, slotCompression, val, val, ← high, ← high, e _ (Nat.le_add_right i l) (by omega)]
theorem reduce_down {n : ℕ} (h : j ≤ n) (x : ZMod (p ^ (n + 1))) :
    reduce2 p j (down3 p n x) = down3 p j (reduce2 p (j + 1) x) := eq_of_digits_eq fun i hi => by
  rw [digit_reduce hi h, digit_down, digit_down, digit_reduce (by omega) (by omega)]

variable {E : SampleDomain → ZMod (p ^ j)} {s t : Finset ℕ}
omit [Fact p.Prime] in
theorem digits_determinedBy_iff {Γ : Type} {Z : SampleDomain → Γ} : determinedBy (digitsEquiv p s E) Z ↔
    ∀ ω ω', Z ω = Z ω' → ∀ i ∈ s, slotCompression p i (E ω) = slotCompression p i (E ω') :=
  forall₃_congr fun _ _ _ => funext_iff.trans Subtype.forall
omit [Fact p.Prime] in
theorem determinedBy_digits_of_eq {Γ : Type} {Z : SampleDomain → Γ}
    (h : ∀ ω ω', (∀ i ∈ s, slotCompression p i (E ω) = slotCompression p i (E ω')) → Z ω = Z ω') : determinedBy Z (digitsEquiv p s E) :=
  fun ω ω' e => h ω ω' fun i hi => congrFun e ⟨i, hi⟩
omit [Fact p.Prime] in
theorem digits_determinedBy_of_subset (h : s ⊆ t) : determinedBy (digitsEquiv p s E) (digitsEquiv p t E) :=
  determinedBy_digits_of_eq fun _ _ e => funext fun i => e i (h i.2)
omit [Fact p.Prime] in
theorem digit_determinedBy_of_mem {i : ℕ} (h : i ∈ s) : determinedBy (slotCompression p i ∘ E) (digitsEquiv p s E) := determinedBy_digits_of_eq fun _ _ e => e i h

theorem nondegenerate_digit_family (hE : Uniform2 E) : Uniform2 fun ω (i : Fin j) => (slotCompression p i ∘ E) ω := nondegenerate_comp_bijective hE (digits_bijective j)
theorem nondegenerate_slot_pair (hE : Uniform2 E) {i : ℕ} (hi : i < j) : Uniform2 (slotCompression p i ∘ E) := hE.comp (balanced_digit hi)
theorem nondegenerate_complementary_digits (hE : Uniform2 E) (hs : s ⊆ Finset.range j) :
    Uniform2 (pair2 (digitsEquiv p s E) (digitsEquiv p (Finset.range j \ s) E)) := by
  refine nondegenerate_comp_bijective hE (f := fun x => (fun i : s => slotCompression p i x, fun i : ↥(Finset.range j \ s) => slotCompression p i x)) ?_
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y e => eq_of_digits_eq fun i hi => ?_, ?_⟩
  · by_cases h : i ∈ s
    exacts [congrFun (congrArg Prod.fst e) ⟨i, h⟩, congrFun (congrArg Prod.snd e) ⟨i, by simp [h, hi]⟩]
  · simp only [ZMod.card, Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    rw [← pow_add, add_comm, Finset.card_sdiff_add_card_eq_card hs, Finset.card_range]
theorem indep_digits_of_disjoint (hE : Uniform2 E) (hs : s ⊆ Finset.range j) (ht : t ⊆ Finset.range j) (hd : Disjoint s t) :
    Indep (digitsEquiv p s E) (digitsEquiv p t E) :=
  (nondegenerate_pair_iff.1 (nondegenerate_complementary_digits hE hs)).2.2.mono (fun _ _ e => e) (digits_determinedBy_of_subset (Finset.subset_sdiff.2 ⟨ht, hd.symm⟩))
theorem indep_digits_of_ne (hE : Uniform2 E) {i l : ℕ} (hi : i < j) (hl : l < j) (h : i ≠ l) : Indep (slotCompression p i ∘ E) (slotCompression p l ∘ E) :=
  (indep_digits_of_disjoint hE (s := {i}) (t := {l}) (by simpa) (by simpa) (by simpa)).mono (digit_determinedBy_of_mem (by simp))
    (digit_determinedBy_of_mem (by simp))

variable {K : Type} [Field K] {W : EquivariantModel K}
theorem partition_reduce_eq_low_digits {i : ℕ} (hi : i ≤ j) : partitionValue W (reduce2 p i ∘ E) = partitionValue W (digitsEquiv p (Finset.range i) E) :=
  partitionElement_eq_of_refines (determinedBy_digits_of_eq fun _ _ e => (reduce_eq_iff_low_digits_eq hi).2 (by simpa using e))
    (digits_determinedBy_iff.2 fun _ _ e => by simpa using (reduce_eq_iff_low_digits_eq hi).1 e)
theorem partition_div_pow_eq_high_digits {i : ℕ} (hi : i ≤ j) :
    partitionValue W (fun ω => (E ω).val / p ^ i) = partitionValue W (digitsEquiv p (Finset.range j \ Finset.range i) E) :=
  partitionElement_eq_of_refines (determinedBy_digits_of_eq fun _ _ e => (div_pow_eq_iff_high_digits_eq hi).2 fun l h h' => e l (by simp [h, h']))
    (digits_determinedBy_iff.2 fun _ _ e l hl => (div_pow_eq_iff_high_digits_eq hi).1 e l (by simpa using (Finset.mem_sdiff.1 hl).2)
      (by simpa using (Finset.mem_sdiff.1 hl).1))
theorem partition_digits_insert (hE : Uniform2 E) {a : ℕ} (ha : a ∉ s) (hs : insert a s ⊆ Finset.range j) :
    partitionValue W (digitsEquiv p (insert a s) E) = partitionValue W (slotCompression p a ∘ E) ⊞₂ partitionValue W (digitsEquiv p s E) := by
  obtain ⟨ha', hs'⟩ := Finset.insert_subset_iff.1 hs
  have ind := (indep_digits_of_disjoint hE (s := {a}) (by simpa using ha') hs' (by simpa)).mono (digit_determinedBy_of_mem (i := a) (by simp))
    fun _ _ e => e
  rw [← (partitionElement_pair_of_indep ind).1]
  refine partitionElement_eq_of_refines (digits_determinedBy_iff.2 fun _ _ e i hi => ?_) (determinedBy_digits_of_eq fun _ _ e =>
    Prod.ext (e a (by simp)) (funext fun i => e i (by simp)))
  rcases Finset.mem_insert.1 hi with rfl | hi
  exacts [congrArg Prod.fst e, congrFun (congrArg Prod.snd e) ⟨i, hi⟩]
omit [Fact p.Prime] in
theorem partition_digits_empty : partitionValue W (digitsEquiv p ∅ E) = 0 := by
  rw [← partitionElement_const (W := W) ()]
  exact partitionElement_eq_of_refines (digits_determinedBy_iff.2 (by simp)) fun _ _ _ => rfl
theorem partition_digits_mem_subcone (hE : Uniform2 E) {𝒦 : Set W.M.F} (h : IsBoxCone 𝒦) (hd : ∀ i < j, partitionValue W (slotCompression p i ∘ E) ∈ 𝒦)
    (hs : s ⊆ Finset.range j) : partitionValue W (digitsEquiv p s E) ∈ 𝒦 := by
  induction s using Finset.induction_on with
  | empty => exact partition_digits_empty (W := W) (E := E) ▸ h.zero
  | insert a s ha ih =>
    obtain ⟨ha', hs'⟩ := Finset.insert_subset_iff.1 hs
    rw [partition_digits_insert hE ha hs]
    exact h.box _ (hd a (by simpa using ha')) _ (ih hs')
theorem partition_digits_eq_box_sum (hE : Uniform2 E) {𝒦 : Set W.M.F} (h : FlatSubcone 𝒦) (hd : ∀ i < j, partitionValue W (slotCompression p i ∘ E) ∈ 𝒦)
    (hs : s ⊆ Finset.range j) : partitionValue W (digitsEquiv p s E) = coneSum s fun i => partitionValue W (slotCompression p i ∘ E) := by
  induction s using Finset.induction_on with
  | empty => exact partition_digits_empty.trans (finsetBoxSum_empty _).symm
  | insert a s ha ih =>
    rw [partition_digits_insert hE ha hs, ih (Finset.insert_subset_iff.1 hs).2,
      finset_box_sum_insert_of_flat h ha fun i hi => hd i (by simpa using hs hi)]
theorem partition_eq_all_digits : partitionValue W E = partitionValue W (digitsEquiv p (Finset.range j) E) := by
  rw [← partition_reduce_eq_low_digits le_rfl]
  exact congrArg _ (funext fun ω => (reduce_self _).symm)
theorem exists_block_split_digits (hE : Uniform2 E) {B : SignedDigitExpansion} (hB : B.Is E) (hs : s ⊆ Finset.range j) :
    ∃ B₁ B₂, B.Split2 B₁ B₂ ∧ B₁.Is (digitsEquiv p s E) ∧ B₂.Is (digitsEquiv p (Finset.range j \ s) E) := by
  refine SignedDigitExpansion.exists_splitting_of_ker_le_range ?_ (nondegenerate_complementary_digits hE hs)
  rw [SignedDigitExpansion.Is, ← hB]
  refine le_antisymm (ker_le_of_refines fun _ _ e => eq_of_digits_eq fun i hi => ?_) (ker_le_of_refines fun _ _ e =>
    Prod.ext (funext fun i => congrArg (slotCompression p i) e) (funext fun i => congrArg (slotCompression p i) e))
  by_cases h : i ∈ s
  exacts [congrFun (congrArg Prod.fst e) ⟨i, h⟩, congrFun (congrArg Prod.snd e) ⟨i, by simp [h, hi]⟩]

variable [W.IsDense]
theorem exists_flat_subcone_digits (hE : Uniform2 E) : ∃ 𝒦 : Set W.M.F, FlatSubcone 𝒦 ∧ ∀ i < j, partitionValue W (slotCompression p i ∘ E) ∈ 𝒦 :=
  let ⟨𝒦, flat, mem, _⟩ := exists_flatSubcone_of_indep (nondegenerate_family_iff.1 (nondegenerate_digit_family hE)).2 (x := fun i : Fin j => partitionValue W (slotCompression p i ∘ E))
    fun i => ⟨polar_partitionElement (nondegenerate_slot_pair hE i.2).1, partitionElement_fixedByStabilizer (nondegenerate_slot_pair hE i.2).1⟩
  ⟨𝒦, flat, fun i hi => mem ⟨i, hi⟩⟩
theorem complementary_digit_opposites (hE : Uniform2 E) {B : SignedDigitExpansion} (hB : B.Is E) (hs : s ⊆ Finset.range j) {n n' : W.M.F}
    (hn : n = partitionValue W (digitsEquiv p s E)) (hn' : n' = partitionValue W (digitsEquiv p (Finset.range j \ s) E) ⊞₂ B.neg2 W) :
    n ⊞₂ n' = 0 ∧ (InFixedPolar n ∧ FinitelySupported n) ∧ (InFixedPolar n' ∧ FinitelySupported n') ∧ (∀ i < j, ∀ y, Invariant2 (slotCompression p i ∘ E) y → Orthogonal2 n n' y) ∧
      Orthogonal2 n n' (B.neg2 W) ∧ ∀ y, B.IsAdapted W y → Orthogonal2 n n' y := by
  obtain ⟨B₁, B₂, split, h₁, h₂⟩ := exists_block_split_digits hE hB hs
  obtain ⟨-, neg, hSplitNeg⟩ := split.top_and_neg_decomposition (W := W)
  rw [← h₁.top] at hn
  rw [← h₂.top, ← hSplitNeg] at hn'
  subst hn hn'
  have hOrthogonalOfFirst : ∀ y : W.M.F, B₁.On2 y → Orthogonal2 (B₁.top W) (B₁.neg2 W) y := fun y hy =>
    (B₁.of_equiv2.compatible_iff_inner_add_eq_zero y).1 (SignedDigitExpansion.cancelsOnSteps_of_on hy)
  have hOrthogonalOfSecond : ∀ y : W.M.F, B₁.IsAdapted W y → Orthogonal2 (B₁.top W) (B₁.neg2 W) y := fun y hy =>
    (B₁.of_equiv2.compatible_iff_inner_add_eq_zero y).1 (SignedDigitExpansion.cancelsOnSteps_of_adapted hy)
  refine ⟨B₁.of_equiv2, ⟨B₁.outputNode.1, B₁.on_top.1.finitely_supported⟩, ⟨B₁.outputNode.2, B₁.on_top.2.finitely_supported⟩, fun i hi y hy => ?_, ?_,
    fun y hy => hOrthogonalOfSecond y (split.agreeOff hy)⟩
  · by_cases h : i ∈ s
    · exact hOrthogonalOfFirst y ((hy.mono (digit_determinedBy_of_mem h)).on h₁.ge)
    · exact hOrthogonalOfSecond y (split.adapted_left_of_on_right ((hy.mono (digit_determinedBy_of_mem (by simp [h, hi]))).on h₂.ge))
  · rw [neg]
    exact Orthogonal2.box B₁.of_equiv2 (hOrthogonalOfFirst _ B₁.on_top.2) (hOrthogonalOfSecond _ (split.adapted_left_of_on_right B₂.on_top.2))

section Order
variable {Γ Δ Θ : Type} [Fintype Γ] [AddCommGroup Γ] [Fintype Δ] [AddCommGroup Δ] {x y x' y' : (SampleDomain → Γ) → W.M.F}
omit [W.IsDense] in
theorem le_congr_nondegenerate (h : Le x y) (hx : ∀ E, Uniform2 E → x E = x' E) (hy : ∀ E, Uniform2 E → y E = y' E) : Le x' y' :=
  fun E E' hE => by
    obtain ⟨u, u', -⟩ := nondegenerate_pair_iff.1 hE
    rw [← hx _ (nondegenerate_pair_iff.1 (nondegenerate_pair_add_left hE)).1, ← hx _ u, ← hy _ u', h E E' hE]
omit [W.IsDense] in
theorem le_comp_balanced_additive (h : Le x y) {f : Δ → Γ} (hf : isBalancedMap f) (add : ∀ a b, f (a + b) = f a + f b) :
    Le (fun E => x (f ∘ E)) fun E => y (f ∘ E) := fun E E' hE => by
  have := h _ _ (nondegenerate_pair_comp_balanced hE hf hf)
  simpa only [Function.comp_def, add] using this
omit [W.IsDense] [AddCommGroup Γ] [AddCommGroup Δ] in
theorem symmetric_comp_balanced (h : EquivariantPolarFamily x) {f : Δ → Γ} (hf : isBalancedMap f) : EquivariantPolarFamily fun E => x (f ∘ E) :=
  ⟨h.eqv.comp hf, fun _ hE => h.outputNode _ (hE.comp hf)⟩
omit [W.IsDense] in
theorem approx_shift_invariant_of_le (h : Le x y) {E : SampleDomain → Γ} (hE : Uniform2 E) : ApproxShiftInvariant 0 x E id (y E) :=
  approx_le_iff_shift_invariant.1 (app_le_app_iff.1 h) E hE
theorem le_box_right (hx : EquivariantPolarFamily x) (hy : Eqv y) (hy' : Eqv y') (h : Le x y) : Le x fun E => y E ⊞₂ y' E :=
  app_le_app_iff.2 (approx_le_iff_shift_invariant.2 fun _ hE => (approx_shift_invariant_of_le h hE).box hx (hy.perm_apply_eq_of_fixes_torsion hE) (hy'.perm_apply_eq_of_fixes_torsion hE))
theorem box_partition_indep_shift (hx : Eqv x) (h : Le x (partitionValue W)) {E : SampleDomain → Γ} {Z : SampleDomain → Θ} (hE : Uniform2 E) (hi : Indep E Z) (κ : Θ → Γ) :
    partitionValue W Z ⊞₂ x (fun ω => E ω + κ (Z ω)) = partitionValue W Z ⊞₂ x E := by
  have := shift_eq_of_le_partition hx (ϱ := 1) (by simpa only [one_smul] using h) hE hi κ
  rwa [one_smul, box_comm, box_comm (x E)] at this
end Order

end AuxiliaryTheory.PrimeCoordinates.DigitPartitionGeometry
