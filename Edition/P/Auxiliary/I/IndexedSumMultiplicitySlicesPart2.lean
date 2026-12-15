/- Reading edition
Analyzes sums of tensors indexed by tags shared on a vertex set, using multiplicity-type
slices and a type-counting bound to prove a log-sum-exp lower bound for the combined
weighted value.
-/

module

public import P.Auxiliary.M.MultiplicityTypeWeightedValuesPart2
public import P.Auxiliary.T.TaggedTensorTransformsPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.MultiplicitySlices
variable {V M P : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype M]
  [DecidableEq M] {T : M → (∀ v, X v) → ℚ} {S : Finset V} {m₀ : M}

omit [∀ v, Fintype (X v)] in
theorem indexed_sum_apply_of_mem {u₀ : V} (hBaseMem10 : u₀ ∈ S) (z : ∀ v, X v × M) : subsetTaggedSum S m₀ T z =
    if (∀ u ∈ S, (z u).2 = (z u₀).2) ∧ (∀ u ∉ S, (z u).2 = m₀) then T (z u₀).2 fun v => (z v).1
    else 0 := by
  rw [subsetTaggedSum, Finset.sum_eq_single (z u₀).2 (fun m _ hm => if_neg fun h => hm (h.1 u₀ hBaseMem10).symm)
    (by simp)]

omit [∀ v, Fintype (X v)] in
theorem indexed_sum_ne_zero (hS : S.Nonempty) (hT : T m₀ ≠ 0) : subsetTaggedSum S m₀ T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨fun v => (x v, m₀), by
    rw [indexed_sum_apply_of_mem hS.choose_spec]; simpa using hx⟩

omit [Fintype V] in
theorem nonempty_of_g_pos (F : TensorValuation P) (y : V → P) (hg : 0 < F.g fun v : S => y v) :
    S.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  rw [TensorValuation.g, F.preservesRelation2 _ _ fun u => by simpa using u.2] at hg
  simp at hg

def slice (T : M → (∀ v, X v) → ℚ) (w : M → ∀ v, X v → ℝ) (c : V → ℝ) {n : ℕ} (ω : Fin n → M)
    (x : ∀ v, Fin n → X v) : ℚ :=
  open Classical in
  if ∀ v, ∑ i, w (ω i) v (x v i) = c v then ∏ i, T (ω i) fun v => x v i else 0

omit [Fintype M] in
theorem exists_equiv_of_multiplicities {n : ℕ} (ω : Fin n → M) {τ : M → ℕ} (h : ∀ m, #{i | ω i = m} = τ m) :
    ∃ e : (Σ m, Fin (τ m)) ≃ Fin n, ∀ p, ω (e p) = p.1 := by
  let f : ∀ m, Fin (τ m) ≃ {i // ω i = m} := fun m =>
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype, h])).symm
  exact ⟨(Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv ω), fun p => (f p.1 p.2).2⟩

theorem big_tensor_restricts_slice (w : M → ∀ v, X v → ℝ) {n : ℕ} (ω : Fin n → M) {τ : M → ℕ}
    (h : ∀ m, #{i | ω i = m} = τ m) (σ : M → ∀ v, X v → ℕ) :
    RatRestricts (bigTensor fun m => coordinateSubmodule (fun _ a => a) (T m) (τ m) (σ m))
      (slice T w (fun v => ∑ m, ∑ l, w m v l * σ m v l) ω) := by
  obtain ⟨e, he⟩ := exists_equiv_of_multiplicities ω h
  refine rat_restricts_of_masked_comap (fun v z => ∀ m, HasMultiplicity (z m) (σ m v))
    (fun v z i => z (e.symm i).1 (e.symm i).2)
    (fun x hx => ?_) fun x hx v m => (of_multiplicity_slice_ne_zero (prod_ne_zero_iff.1 hx m (mem_univ _))).1 v
  have hω : ∀ i, ω i = (e.symm i).1 := fun i => by rw [← he, e.apply_symm_apply]
  have key : ∀ v, ∑ i, w (ω i) v (x v (e.symm i).1 (e.symm i).2) = ∑ m, ∑ l, w m v l * σ m v l :=
    fun v => by
      simp only [hω]
      exact (e.symm.sum_comp fun p => w p.1 v (x v p.1 p.2)).trans
        ((Fintype.sum_sigma _).trans (sum_congr rfl fun m _ => (hx v m).sum_weights_eq (w m v)))
  simp only [slice]
  rw [if_pos key]
  simp only [hω, bigTensor]
  refine Eq.trans ?_ (e.symm.prod_comp fun p : Σ m, Fin (τ m) => T p.1 fun v => x v p.1 p.2).symm
  rw [Fintype.prod_sigma]
  exact prod_congr rfl fun m _ => by rw [multiplicity_slice_apply, if_pos fun v => hx v m]; rfl

theorem val_indexed_slices_add_weight_le (φ : WeightedValuationBounds V) (hS : S.Nonempty) (hT : T m₀ ≠ 0) (wt : ∀ v, X v × M → ℝ)
    (c : V → ℝ) {n : ℕ} {W : Type} [Fintype W] [DecidableEq W] (word : W → Fin n → M)
    (hWordInj : Function.Injective word) (wordInput : W)
    (h0 : slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c (word wordInput) ≠ 0) :
    φ.val (subsetTaggedSum S wordInput fun ω =>
        slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c (word ω)) + ∑ v, c v ≤
      n * φ.weightedValue (subsetTaggedSum S m₀ T) wt := by
  obtain ⟨u₀, hBaseMem10⟩ := hS
  have supp : ∀ z : ∀ v, (Fin n → X v) × W,
      subsetTaggedSum S wordInput (fun ω => slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c (word ω)) z
        ≠ 0 →
      ∀ v, (v ∉ S → (z v).2 = wordInput) ∧
        ∑ i, wt v ((z v).1 i, if v ∈ S then word (z v).2 i else m₀) = c v := by
    intro z hz
    rw [indexed_sum_apply_of_mem hBaseMem10] at hz
    split_ifs at hz with hc
    · simp only [slice] at hz
      split_ifs at hz with hs
      · refine fun v => ⟨hc.2 v, ?_⟩
        rw [← hs v]
        by_cases hWitness : v ∈ S <;> simp [hWitness, hc.1 v]
      · exact absurd rfl hz
    · exact absurd rfl hz
  refine φ.val_add_weight_le_tensor_pow (indexed_sum_ne_zero ⟨u₀, hBaseMem10⟩ hT) wt (indexed_sum_ne_zero (m₀ := wordInput)
    (T := fun ω => slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c (word ω))
    ⟨u₀, hBaseMem10⟩ h0)
    (fun v a => (v ∉ S → a.2 = wordInput) ∧ ∑ i, wt v (a.1 i, if v ∈ S then word a.2 i else m₀) = c v)
    (fun v a i => (a.1 i, if v ∈ S then word a.2 i else m₀)) (fun z hp => ?_) supp
    fun z hz => le_of_eq (sum_congr rfl fun v _ => (supp z hz v).2.symm)
  simp only [scale2, indexed_sum_apply_of_mem hBaseMem10, slice]
  by_cases hAllAgree : ∀ u ∈ S, (z u).2 = (z u₀).2
  · rw [if_pos ⟨hAllAgree, fun v hWitness => (hp v).1 hWitness⟩, if_pos fun v => ?_]
    · refine prod_congr rfl fun i _ => ?_
      rw [if_pos ⟨fun u hu => by simp [hu, hBaseMem10, hAllAgree u hu], fun u hu => by simp [hu]⟩]
      simp [hBaseMem10]
    · rw [← (hp v).2]
      by_cases hWitness : v ∈ S <;> simp [hWitness, hAllAgree v]
  · rw [if_neg fun h => hAllAgree h.1]
    push_neg at hAllAgree
    obtain ⟨u, hu, hNonzero⟩ := hAllAgree
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (hWordInj.ne hNonzero)
    exact (prod_eq_zero (mem_univ i) (if_neg fun h => hi (by simpa [hu, hBaseMem10] using h.1 u hu))).symm

theorem sum_pow_le_of_type_class_bound (E : M → ℝ) (n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ wordInput : Fin n → M,
      #{ω : Fin n → M | ∀ m, #{i | ω i = m} = #{i | wordInput i = m}} * ∏ i, E (wordInput i) ≤ B) :
    (∑ m, E m) ^ n ≤ (n + 1) ^ Fintype.card M * B := by
  let t : (Fin n → M) → M → Fin (n + 1) := fun ω m =>
    ⟨#{i | ω i = m}, Nat.lt_succ_of_le ((card_filter_le _ _).trans_eq (card_fin n))⟩
  have hp : ∀ ω : Fin n → M, ∏ i, E (ω i) = ∏ m, E m ^ #{i | ω i = m} := fun ω => by
    rw [← prod_fiberwise univ ω]
    exact prod_congr rfl fun m _ => prod_eq_pow_card fun i hi => by rw [(mem_filter.1 hi).2]
  rw [Fintype.sum_pow, ← sum_fiberwise univ t]
  calc _ ≤ ∑ coloring2 : M → Fin (n + 1), B := sum_le_sum fun τ _ => ?_
    _ = _ := by simp
  by_cases hNonzero : (univ.filter fun ω => t ω = τ).Nonempty
  · obtain ⟨wordInput, hFiberSpec⟩ := hNonzero
    have hf : (univ.filter fun ω => t ω = τ) =
        univ.filter fun ω : Fin n → M => ∀ m, #{i | ω i = m} = #{i | wordInput i = m} := by
      ext ω
      simp only [mem_filter, mem_univ, true_and, ← (mem_filter.1 hFiberSpec).2, t, funext_iff, Fin.ext_iff]
    have hc : ∀ ω ∈ ({ω : Fin n → M | ∀ m, #{i | ω i = m} = #{i | wordInput i = m}} : Finset _),
        ∏ i, E (ω i) = ∏ i, E (wordInput i) := fun ω hω => by
      rw [hp, hp wordInput]
      exact prod_congr rfl fun m _ => by rw [(mem_filter.1 hω).2 m]
    rw [hf, sum_congr rfl hc, sum_const, nsmul_eq_mul]
    exact h wordInput
  · rw [not_nonempty_iff_eq_empty.1 hNonzero, sum_empty]
    exact hB

variable (F : TensorValuation P)

theorem sum_weighted_value_add_log_card_le (y : V → P) (hS : S.Nonempty) (hT : ∀ m, T m ≠ 0) (wt : ∀ v, X v × M → ℝ) {n : ℕ}
    (wordInput : Fin n → M) :
    ∑ i, (ofFlat F y).weightedValue (T (wordInput i)) (fun v a => wt v (a, if v ∈ S then wordInput i else m₀)) +
      (F.g fun v : S => y v) * Real.log #{ω : Fin n → M | ∀ m, #{i | ω i = m} = #{i | wordInput i = m}} ≤
      n * (ofFlat F y).weightedValue (subsetTaggedSum S m₀ T) wt +
        F.g y * (∑ v, (Fintype.card (X v) : ℝ)) * Fintype.card M * Real.log (n + 1) := by
  choose σ hSigmaNe4 hσ using fun m => (ofFlat F y).exists_typeClass_lower_bound (fun _ a => a)
    (fun v a => wt v (a, if v ∈ S then m else m₀)) (hT m) #{i | wordInput i = m}
  let W := {ω : Fin n → M // ∀ m, #{i | ω i = m} = #{i | wordInput i = m}}
  let c : V → ℝ := fun v => ∑ m, ∑ l, wt v (l, if v ∈ S then m else m₀) * σ m v l
  have hR := fun ω : W =>
    big_tensor_restricts_slice (T := T) (fun m v a => wt v (a, if v ∈ S then m else m₀)) ω.1 ω.2 σ
  have hU : ∀ ω : W, slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c ω.1 ≠ 0 :=
    fun ω hω => by
    simp only [c] at hω
    choose x hx using fun m => Function.ne_iff.1 (hSigmaNe4 m)
    obtain ⟨A, hA⟩ := hR ω
    exact prod_ne_zero_iff.2 (fun m _ => hx m) ((hA fun v m => x m v).trans (by simp [hω, localApply]))
  have hchain := F.chain_of_normal _ y S hS (fun ω => ⟨hU ω, F.upper_companion (hR ω) y⟩) ⟨wordInput, fun _ => rfl⟩
  have hSubtypeEstimate := val_indexed_slices_add_weight_le (ofFlat F y) hS (hT m₀) wt c Subtype.val Subtype.val_injective
    ⟨wordInput, fun _ => rfl⟩ (hU _)
  have hc : ∑ v, c v = ∑ m, frequencyWeight (fun v a => wt v (a, if v ∈ S then m else m₀)) (σ m) := sum_comm
  have hsum := sum_le_sum fun m (_ : m ∈ univ) => (hσ m).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.log_le_log (y := n + 1)
      (by positivity) (by gcongr; exact_mod_cast (card_filter_le _ _).trans_eq (card_fin n))) (by
        positivity))
      (F.g_nonneg2 y)))
  rw [F.bigTensor _ hSigmaNe4] at hchain
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hsum
  unfold subsetTaggedSum at hSubtypeEstimate ⊢
  rw [sum_eq_sum_mul_fiber_card (fun m => (ofFlat F y).weightedValue (T m) fun v a => wt v (a, if v ∈ S then m else m₀)) wordInput,
    Fintype.card_subtype] at *
  simp only [ofFlat_val, ofFlat_G, mul_comm (Nat.cast _)] at *
  linarith

theorem log_sum_exp_le_weighted_val_tagged (y : V → P) (hT : ∀ m, T m ≠ 0) (hg : 0 < F.g fun v : S => y v)
    (wt : ∀ v, X v × M → ℝ) :
    (F.g fun v : S => y v) * Real.log (∑ m, Real.exp
      ((ofFlat F y).weightedValue (T m) (fun v a => wt v (a, if v ∈ S then m else m₀)) /
        F.g fun v : S => y v)) ≤
      (ofFlat F y).weightedValue (subsetTaggedSum S m₀ T) wt := by
  have hS := nonempty_of_g_pos F y hg
  set g := F.g fun v : S => y v
  set C := F.g y * (∑ v, (Fintype.card (X v) : ℝ)) * Fintype.card M
  refine le_of_mul_le_add_log (C := C + g * Fintype.card M) fun n => ?_
  have : Nonempty M := ⟨m₀⟩
  have key := sum_pow_le_of_type_class_bound (fun m => Real.exp ((ofFlat F y).weightedValue (T m)
    (fun v a => wt v (a, if v ∈ S then m else m₀)) / g)) n (Real.exp_pos _).le
    (B := Real.exp ((n * (ofFlat F y).weightedValue (subsetTaggedSum S m₀ T) wt + C * Real.log (n + 1)) / g))
    fun wordInput => by
      have hc := sum_weighted_value_add_log_card_le (m₀ := m₀) F y hS hT wt wordInput
      have hpos : (0 : ℝ) < #{ω : Fin n → M | ∀ m, #{i | ω i = m} = #{i | wordInput i = m}} := by
        exact_mod_cast card_pos.2 ⟨wordInput, mem_filter.2 ⟨mem_univ _, fun _ => rfl⟩⟩
      rw [← Real.exp_sum, ← Real.exp_log hpos, ← Real.exp_add, Real.exp_le_exp, ← sum_div,
        le_div_iff₀ hg,
        add_mul, div_mul_cancel₀ _ hg.ne']
      linarith
  have h1 := Real.log_le_log (by positivity) key
  rw [Real.log_pow, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow,
    Real.log_exp] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hg.le
  rw [mul_add, mul_div_cancel₀ _ hg.ne'] at h2
  nlinarith

end AuxiliaryTheory.PlanarValuation.MultiplicitySlices
