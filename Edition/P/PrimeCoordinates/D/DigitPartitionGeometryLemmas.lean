/- Reading edition
Proves basic determinedness and nondegeneracy facts for p-adic digit families, shows
digits determine residues, and decomposes partition elements of digit subfamilies into box
sums with orthogonal splittings.
-/

module

public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3
public import P.PrimeCoordinates.P.PAdicDigitsAndFinitaryLinearActions
public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.DigitPartitionGeometry
open MetricCone CompleteCATZeroSpace

section Var
variable {Γ Δ Γ' Δ' : Type}
theorem determined_comp (f : Γ → Δ) (Z : SampleDomain → Γ) : determinedBy (f ∘ Z) Z := fun _ _ e => congrArg f e
theorem fst_factors_through_pair (Z : SampleDomain → Γ) (Z' : SampleDomain → Δ) : determinedBy Z (pair2 Z Z') :=
  fun _ _ e => congrArg Prod.fst e
theorem snd_factors_through_pair (Z : SampleDomain → Γ) (Z' : SampleDomain → Δ) : determinedBy Z' (pair2 Z Z') :=
  fun _ _ e => congrArg Prod.snd e
variable [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
theorem nondegenerate_comp_bijective {E : SampleDomain → Γ} (h : Uniform2 E) {f : Γ → Δ} (hf : Function.Bijective f) : Uniform2 (f ∘ E) :=
  h.comp (uniform_fibers_equiv (Equiv.ofBijective f hf))
theorem nondegenerate_pair_comp_balanced {E : SampleDomain → Γ} {E' : SampleDomain → Δ} (h : Uniform2 (pair2 E E')) {f : Γ → Γ'} {f' : Δ → Δ'}
    (hf : isBalancedMap f) (hf' : isBalancedMap f') : Uniform2 (pair2 (f ∘ E) (f' ∘ E')) := by
  obtain ⟨u, u', i⟩ := nondegenerate_pair_iff.1 h
  exact nondegenerate_pair_iff.2 ⟨u.comp hf, u'.comp hf', i.mono (determined_comp f E) (determined_comp f' E')⟩
theorem nondegenerate_pair_add_left [AddCommGroup Γ] {E E' : SampleDomain → Γ} (h : Uniform2 (pair2 E E')) :
    Uniform2 (pair2 (fun ω => E ω + E' ω) E') := nondegenerate_comp_bijective h (f := fun x => (x.1 + x.2, x.2))
    (Function.bijective_iff_has_inverse.2
      ⟨fun x => (x.1 - x.2, x.2), fun x => by simp, fun x => by simp⟩)
theorem exists_signed_digit_expansion2 {E : SampleDomain → Γ} (h : Uniform2 E) : ∃ B : SignedDigitExpansion, B.Is E :=
  (Uniform2.exists_representative_of_blocks h (exists_nondegenerate_indep Unit h.1).choose_spec.2.symm).imp fun _ hB => hB.1
end Var

variable {p : ℕ} [Fact p.Prime] {j : ℕ}
variable (p) in
def digitsEquiv (s : Finset ℕ) {q : ℕ} (E : SampleDomain → ZMod q) : SampleDomain → s → ZMod p := fun ω i => slotCompression p i (E ω)
theorem eq_of_digits_eq {x y : ZMod (p ^ j)} (h : ∀ i < j, slotCompression p i x = slotCompression p i y) : x = y :=
  (digits_bijective _).1 (funext fun i => h i i.2)
theorem reduce_eq_iff_low_digits_eq {i : ℕ} (hi : i ≤ j) {x y : ZMod (p ^ j)} :
    reduce2 p i x = reduce2 p i y ↔ ∀ l < i, slotCompression p l x = slotCompression p l y := by
  refine ⟨fun e l hl => ?_, fun h => eq_of_digits_eq fun l hl => ?_⟩
  · rw [← digit_reduce hl hi x, e, digit_reduce hl hi y]
  · rw [digit_reduce hl hi, digit_reduce hl hi]; exact h l hl
theorem div_pow_eq_iff_high_digits_eq {i : ℕ} (hi : i ≤ j) {x y : ZMod (p ^ j)} :
    x.val / p ^ i = y.val / p ^ i ↔ ∀ l, i ≤ l → l < j → slotCompression p l x = slotCompression p l y := by
  have hp := (Fact.out : p.Prime).pos
  refine ⟨fun h l hl _ => by
    rw [← Nat.add_sub_cancel' hl]
    simp only [slotCompression, pow_add, ← Nat.div_div_eq_div_mul, h], fun h => ?_⟩
  have val : ∀ z : ZMod (p ^ j), ((z.val / p ^ i : ℕ) : ZMod (p ^ (j - i))).val = z.val / p ^ i :=
    fun z => by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (pow_pos hp _)).2
      (by rw [← pow_add, Nat.sub_add_cancel hi]; exact z.val_lt))]
  rw [← val x, ← val y]
  refine congrArg ZMod.val (eq_of_digits_eq fun m hm => ?_)
  simpa only [slotCompression, val, Nat.div_div_eq_div_mul, ← pow_add] using h (i + m) (by omega) (by omega)
theorem reduce_down {n : ℕ} (h : j ≤ n) (x : ZMod (p ^ (n + 1))) :
    reduce2 p j (down3 p n x) = down3 p j (reduce2 p (j + 1) x) := eq_of_digits_eq fun l hl => by
  rw [digit_reduce hl h, digit_down, digit_down, digit_reduce (by omega : l + 1 < j + 1) (by omega)]
variable {E : SampleDomain → ZMod (p ^ j)} {s t : Finset ℕ}
omit [Fact p.Prime] in
theorem digits_determinedBy_iff {Γ : Type} {Z : SampleDomain → Γ} : determinedBy (digitsEquiv p s E) Z ↔
    ∀ ω ω', Z ω = Z ω' → ∀ i ∈ s, slotCompression p i (E ω) = slotCompression p i (E ω') :=
      ⟨fun h ω ω' e i hi => congrFun (h ω ω' e) ⟨i, hi⟩,
        fun h ω ω' e => funext fun i => h ω ω' e i i.2⟩
omit [Fact p.Prime] in
theorem determinedBy_digits_of_eq {Γ : Type} {Z : SampleDomain → Γ}
    (h : ∀ ω ω', (∀ i ∈ s, slotCompression p i (E ω) = slotCompression p i (E ω')) → Z ω = Z ω') : determinedBy Z (digitsEquiv p s E) :=
      fun ω ω' e => h ω ω' fun i hi => congrFun e ⟨i, hi⟩
omit [Fact p.Prime] in
theorem digits_determinedBy_of_subset (h : s ⊆ t) : determinedBy (digitsEquiv p s E) (digitsEquiv p t E) :=
  digits_determinedBy_iff.2 fun _ _ e i hi => congrFun e ⟨i, h hi⟩
omit [Fact p.Prime] in
theorem digit_determinedBy_of_mem {i : ℕ} (h : i ∈ s) : determinedBy (slotCompression p i ∘ E) (digitsEquiv p s E) :=
  fun _ _ e => congrFun e ⟨i, h⟩
private theorem eq_of_digits_eq_on_split {x y : ZMod (p ^ j)} (h : ∀ i ∈ s, slotCompression p i x = slotCompression p i y)
    (h' : ∀ i ∈ Finset.range j \ s, slotCompression p i x = slotCompression p i y) : x = y :=
  eq_of_digits_eq fun i hi => if m : i ∈ s then h i m else h' i (by simp [m, hi])
theorem nondegenerate_digit_family (hE : Uniform2 E) : Uniform2 fun ω (i : Fin j) => (slotCompression p i ∘ E) ω :=
  nondegenerate_comp_bijective hE (digits_bijective _)
theorem nondegenerate_slot_pair (hE : Uniform2 E) {i : ℕ} (hi : i < j) : Uniform2 (slotCompression p i ∘ E) :=
  hE.comp (balanced_digit hi)
theorem nondegenerate_complementary_digits (hE : Uniform2 E) (hs : s ⊆ Finset.range j) :
    Uniform2 (pair2 (digitsEquiv p s E) (digitsEquiv p (Finset.range j \ s) E)) := by
  refine nondegenerate_comp_bijective hE (f :=
    fun x => (fun i : s => slotCompression p i x, fun i : ↥(Finset.range j \ s) => slotCompression p i x))
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun x y e => eq_of_digits_eq_on_split (fun i hi => congrFun (congrArg Prod.fst e) ⟨i, hi⟩)
    fun i hi => congrFun (congrArg Prod.snd e) ⟨i, hi⟩, ?_⟩)
  have := Finset.card_le_card hs
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, ZMod.card,
    Finset.card_sdiff_of_subset hs, Finset.card_range, ← pow_add] at this ⊢
  rw [Nat.add_sub_cancel' this]
theorem indep_digits_of_disjoint (hE : Uniform2 E) (hs : s ⊆ Finset.range j) (ht : t ⊆ Finset.range j)
    (hd : Disjoint s t) :
    Indep (digitsEquiv p s E) (digitsEquiv p t E) :=
      ((nondegenerate_pair_iff.1 (nondegenerate_complementary_digits hE hs)).2.2).mono (fun _ _ e => e)
    (digits_determinedBy_of_subset fun _ hl => Finset.mem_sdiff.2 ⟨ht hl, Finset.disjoint_right.1 hd hl⟩)
theorem indep_digits_of_ne (hE : Uniform2 E) {i l : ℕ} (hi : i < j) (hl : l < j) (h : i ≠ l) :
    Indep (slotCompression p i ∘ E) (slotCompression p l ∘ E) :=
  (indep_digits_of_disjoint hE (s := {i}) (t := {l}) (by simpa using hi) (by simpa using hl)
    (Finset.disjoint_singleton.2 h)).mono (digit_determinedBy_of_mem (Finset.mem_singleton_self i))
    (digit_determinedBy_of_mem (Finset.mem_singleton_self l))
variable {K : Type} [Field K] {W : EquivariantModel K}
theorem partition_reduce_eq_low_digits {i : ℕ} (hi : i ≤ j) : partitionValue W (reduce2 p i ∘ E) = partitionValue W (digitsEquiv p (Finset.range i) E) :=
  partitionElement_eq_of_refines (determinedBy_digits_of_eq fun _ _ e => (reduce_eq_iff_low_digits_eq hi).2 fun l hl => e l (Finset.mem_range.2 hl))
    (digits_determinedBy_iff.2 fun _ _ e l hl => (reduce_eq_iff_low_digits_eq hi).1 e l (Finset.mem_range.1 hl))
theorem partition_div_pow_eq_high_digits {i : ℕ} (hi : i ≤ j) :
    partitionValue W (fun ω => (E ω).val / p ^ i) = partitionValue W (digitsEquiv p (Finset.range j \ Finset.range i) E) :=
      partitionElement_eq_of_refines (determinedBy_digits_of_eq fun _ _ e => (div_pow_eq_iff_high_digits_eq hi).2 fun l h h' => e l (by simp; omega))
    (digits_determinedBy_iff.2 fun _ _ e l hl => by
      simp at hl; exact (div_pow_eq_iff_high_digits_eq hi).1 e l (by omega) (by omega))
theorem partition_digits_insert (hE : Uniform2 E) {a : ℕ} (ha : a ∉ s) (hs : insert a s ⊆ Finset.range j) :
    partitionValue W (digitsEquiv p (insert a s) E) = partitionValue W (slotCompression p a ∘ E) ⊞₂ partitionValue W (digitsEquiv p s E) := by
  have ind : Indep (slotCompression p a ∘ E) (digitsEquiv p s E) :=
    (indep_digits_of_disjoint hE (s := {a}) (Finset.singleton_subset_iff.2 (hs (Finset.mem_insert_self a s)))
      ((Finset.subset_insert a s).trans hs) (Finset.disjoint_singleton_left.2 ha)).mono
      (digit_determinedBy_of_mem (Finset.mem_singleton_self a)) (fun _ _ e => e)
  rw [← (partitionElement_pair_of_indep ind).1]
  exact partitionElement_eq_of_refines (digits_determinedBy_iff.2 fun _ _ e => Finset.forall_mem_insert _ _ _ |>.2
    ⟨congrArg Prod.fst e, fun l hl => congrFun (congrArg Prod.snd e) ⟨l, hl⟩⟩) fun _ _ e =>
    Prod.ext (digit_determinedBy_of_mem (Finset.mem_insert_self a s) _ _ e)
      (digits_determinedBy_of_subset (Finset.subset_insert a s) _ _ e)
omit [Fact p.Prime] in
theorem partition_digits_empty : partitionValue W (digitsEquiv p ∅ E) = 0 := by
  rw [show digitsEquiv p ∅ E = fun _ => digitsEquiv p ∅ E 0 from funext fun _ => Subsingleton.elim _ _, partitionElement_const]
theorem partition_digits_mem_subcone (hE : Uniform2 E) {𝒦 : Set W.M.F} (h : IsBoxCone 𝒦)
    (hd : ∀ i < j, partitionValue W (slotCompression p i ∘ E) ∈ 𝒦)
    (hs : s ⊆ Finset.range j) : partitionValue W (digitsEquiv p s E) ∈ 𝒦 := by
  induction s using Finset.induction_on with
  | empty => exact partition_digits_empty (W := W) ▸ h.zero
  | insert a s ha ih =>
    rw [partition_digits_insert hE ha hs]
    exact h.box _ (hd a (Finset.mem_range.1 (hs (Finset.mem_insert_self a s))))
      _ (ih ((Finset.subset_insert a s).trans hs))
theorem partition_digits_eq_box_sum (hE : Uniform2 E) {𝒦 : Set W.M.F} (h : FlatSubcone 𝒦)
    (hd : ∀ i < j, partitionValue W (slotCompression p i ∘ E) ∈ 𝒦)
    (hs : s ⊆ Finset.range j) : partitionValue W (digitsEquiv p s E) = coneSum s fun i => partitionValue W (slotCompression p i ∘ E) := by
  induction s using Finset.induction_on with
  | empty => rw [partition_digits_empty]; simp [coneSum]
  | insert a s ha ih =>
    have mem : ∀ l ∈ insert a s, partitionValue W (slotCompression p l ∘ E) ∈ 𝒦 := fun l hl =>
      hd l (Finset.mem_range.1 (hs hl))
    rw [partition_digits_insert hE ha hs, finset_box_sum_insert_of_flat h ha mem, ih ((Finset.subset_insert a s).trans hs)]
theorem partition_eq_all_digits : partitionValue W E = partitionValue W (digitsEquiv p (Finset.range j) E) :=
  partitionElement_eq_of_refines (determinedBy_digits_of_eq fun _ _ e => eq_of_digits_eq fun l hl => e l (Finset.mem_range.2 hl))
    (digits_determinedBy_iff.2 fun _ _ e _ _ => congrArg _ e)
theorem exists_block_split_digits (hE : Uniform2 E) {B : SignedDigitExpansion} (hB : B.Is E) (hs : s ⊆ Finset.range j) :
    ∃ B₁ B₂, B.Split2 B₁ B₂ ∧ B₁.Is (digitsEquiv p s E) ∧ B₂.Is (digitsEquiv p (Finset.range j \ s) E) := by
  refine SignedDigitExpansion.exists_splitting_of_ker_le_range ((Setoid.ext fun ω ω' => ?_).trans hB) (nondegenerate_complementary_digits hE hs)
  exact ⟨fun e => eq_of_digits_eq_on_split (fun i hi => congrFun (congrArg Prod.fst e) ⟨i, hi⟩)
    fun i hi => congrFun (congrArg Prod.snd e) ⟨i, hi⟩,
    fun e => Prod.ext (funext fun i => congrArg (slotCompression p (i : ℕ)) e)
    (funext fun i => congrArg (slotCompression p (i : ℕ)) e)⟩
variable [W.IsDense]
theorem exists_flat_subcone_digits (hE : Uniform2 E) :
    ∃ 𝒦 : Set W.M.F, FlatSubcone 𝒦 ∧ ∀ i < j, partitionValue W (slotCompression p i ∘ E) ∈ 𝒦 := by
  obtain ⟨𝒦, hFamilySpec, hx, -⟩ := exists_flatSubcone_of_indep (W := W) (nondegenerate_family_iff.1 (nondegenerate_digit_family hE)).2
    fun _ => ⟨polar_partitionElement (hE.1.comp _), partitionElement_fixedByStabilizer (hE.1.comp _)⟩
  exact ⟨𝒦, hFamilySpec, fun i hi => hx ⟨i, hi⟩⟩
theorem complementary_digit_opposites (hE : Uniform2 E) {B : SignedDigitExpansion} (hB : B.Is E) (hs : s ⊆ Finset.range j) {n n' : W.M.F}
    (hn : n = partitionValue W (digitsEquiv p s E)) (hn' : n' = partitionValue W (digitsEquiv p (Finset.range j \ s) E) ⊞₂ B.neg2 W) :
    n ⊞₂ n' = 0 ∧ (InFixedPolar n ∧ FinitelySupported n) ∧ (InFixedPolar n' ∧ FinitelySupported n') ∧
      (∀ i < j, ∀ y, Invariant2 (slotCompression p i ∘ E) y → Orthogonal2 n n' y) ∧
      Orthogonal2 n n' (B.neg2 W) ∧ ∀ y, B.IsAdapted W y → Orthogonal2 n n' y := by
  obtain ⟨B₁, B₂, sp, h₁, h₂⟩ := exists_block_split_digits hE hB hs
  obtain ⟨-, hSpaceSpec, hSplitConclusion⟩ := sp.top_and_neg_decomposition (W := W)
  subst hn hn'
  rw [← h₁.top, ← h₂.top, ← hSplitConclusion]
  have par : ∀ y, B₁.On2 y ∨ B₁.IsAdapted W y → Orthogonal2 (B₁.top W) (B₁.neg2 W) y := fun y hy =>
    (B₁.of_equiv2.compatible_iff_inner_add_eq_zero y).1 (hy.elim SignedDigitExpansion.cancelsOnSteps_of_on SignedDigitExpansion.cancelsOnSteps_of_adapted)
  refine ⟨B₁.of_equiv2, ⟨B₁.outputNode.1, B₁.on_top.1.finitely_supported⟩, ⟨B₁.outputNode.2, B₁.on_top.2.finitely_supported⟩,
    fun i hi y hy => par y ?_, ?_,
    fun y hy => par y (.inr (sp.agreeOff hy))⟩
  · by_cases h : i ∈ s
    · exact .inl ((hy.mono (digit_determinedBy_of_mem h)).on h₁.ge)
    · exact .inr (sp.adapted_left_of_on_right ((hy.mono (digit_determinedBy_of_mem (by simp [h, hi]))).on h₂.ge))
  · rw [hSpaceSpec]
    exact Orthogonal2.box B₁.of_equiv2 (par _ (.inl B₁.on_top.2)) (par _ (.inr (sp.adapted_left_of_on_right B₂.on_top.2)))

section Order
variable {Γ Δ Θ : Type} [Fintype Γ] [AddCommGroup Γ] [Fintype Δ] [AddCommGroup Δ]
  {x y x' y' : (SampleDomain → Γ) → W.M.F}
omit [W.IsDense] in
theorem le_congr_nondegenerate (h : Le x y) (hx : ∀ E, Uniform2 E → x E = x' E) (hy : ∀ E, Uniform2 E → y E = y' E) :
    Le x' y' :=
  fun E E' hu => by
  rw [← hx _ (Locality.nondegenerate_fst_of_pair (nondegenerate_pair_add_left hu)), ← hy _ (Locality.nondegenerate_snd_of_pair hu),
    ← hx _ (Locality.nondegenerate_fst_of_pair hu)]
  exact h E E' hu
omit [W.IsDense] in
theorem le_comp (h : Le x y) {f : Δ → Γ} (hf : isBalancedMap f) (add : ∀ a b, f (a + b) = f a + f b) :
    Le (fun E => x (f ∘ E)) fun E => y (f ∘ E) := fun _ _ hu => by
  simpa only [Function.comp_def, add] using h _ _ (nondegenerate_pair_comp_balanced hu hf hf)
omit [W.IsDense] [AddCommGroup Γ] [AddCommGroup Δ] in
theorem symmetric_comp_balanced (h : EquivariantPolarFamily x) {f : Δ → Γ} (hf : isBalancedMap f) : EquivariantPolarFamily fun E => x (f ∘ E) :=
  ⟨h.eqv.comp hf, fun _ hE => h.outputNode _ (hE.comp hf)⟩
omit [W.IsDense] in
theorem approx_shift_invariant_of_le (h : Le x y) {E : SampleDomain → Γ} (hE : Uniform2 E) : ApproxShiftInvariant 0 x E id (y E) :=
  fun E' hRenamed hi => (dist_eq_zero.2 (h E' E (nondegenerate_pair_iff.2 ⟨hRenamed, hE, hi⟩))).le
theorem le_box_right (hx : EquivariantPolarFamily x) (hy : Eqv y) (hy' : Eqv y') (h : Le x y) : Le x fun E => y E ⊞₂ y' E :=
  app_le_app_iff.2 (approx_le_iff_shift_invariant.2 fun E' hRenamed =>
    (approx_le_iff_shift_invariant.1 (app_le_app_iff.1 h) E' hRenamed).box hx (hy.perm_apply_eq_of_fixes_torsion hRenamed) (hy'.perm_apply_eq_of_fixes_torsion hRenamed))
theorem box_partition_indep_shift (hx : Eqv x) (h : Le x (partitionValue W)) {E : SampleDomain → Γ} {Z : SampleDomain → Θ} (hE : Uniform2 E)
    (hi : Indep E Z) (κ : Θ → Γ) :
    partitionValue W Z ⊞₂ x (fun ω => E ω + κ (Z ω)) = partitionValue W Z ⊞₂ x E := by
  have loc := hi.2.1
  have hPartitionCondition : ApproxShiftInvariant 0 (partitionValue W) Z κ (partitionValue W Z) := fun E' hRenamed hi' => by
    have ind : Indep (fun ω => E' ω + κ (Z ω)) Z :=
      (Indep.shearMatrix hRenamed hi' fun z => Equiv.addRight (κ z)).2
    refine (dist_eq_zero.2 ?_).le
    rw [← (partitionElement_pair_of_indep ind).1, ← (partitionElement_pair_of_indep hi').1]
    refine partitionElement_eq_of_refines (determined_comp (fun v => (v.1 + κ v.2, v.2)) (pair2 E' Z)) fun _ _ e => ?_
    simp only [Prod.mk.injEq] at e ⊢
    simpa [e.2] using e
  have := dist_le_zero.1 (shift_invariant_of_le hx partition_equivariant_polar h loc (partitionElement_fixedByStabilizer loc) hPartitionCondition E hE hi)
  rw [box_comm, this, box_comm]
end Order

end AuxiliaryTheory.PrimeCoordinates.DigitPartitionGeometry
