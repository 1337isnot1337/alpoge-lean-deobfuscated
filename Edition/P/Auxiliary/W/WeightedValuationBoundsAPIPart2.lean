/- Reading edition
Constructs weighted valuation bounds from a flat planar valuation and develops properties
of the weighted value under coordinate restrictions, linear and polynomial maps, tensor
powers, and finite sums.
-/

module

public import P.Auxiliary.W.WeightedValuationStructurePart2
import P.Auxiliary.W.WeightedValueSliceBoundsPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v,
    Fintype (Y v)]

set_option linter.unusedSectionVars false

section ofFlat
variable (F : TensorValuation P) (y : V → P)

theorem val_unit_tensor {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] {T : (∀ v, X v) → ℚ} (S :
    Finset V)
    (h0 : T ≠ 0) : F.val (mkLabeled (tensor2 T (diagonalIndicator (A := M) S)) y) =
      F.val (mkLabeled T y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) := by
  rw [F.mul _ _ _ h0 (diagonal_ne_zero _), F.val_uniform]

def ofFlat : WeightedValuationBounds V where
  val T := F.val (mkLabeled T y)
  G := F.g y
  g S := F.g fun v : S => y v
  g_nonneg _ := F.g_nonneg2 _
  leGlobalBound _ := F.g_mono_of_range_subset (by rintro _ ⟨v, rfl⟩; exact ⟨v, rfl⟩)
  mono h h0 := F.mono _ _ y h.upper_companion h0
  comparison5 hS hT := (F.mul _ _ y hS hT).le
  pow n _ := F.pow _ y n
  sum_le T _ h h0 := F.val_sum_le_log_card T y h h0
  val_le_of_degenerates_with h _ := F.val_le_of_degenerates_with h y
  unit := val_unit_tensor F y

@[simp] theorem ofFlat_val (T : (∀ v, X v) → ℚ) : (ofFlat F y).val T = F.val (mkLabeled T y) := rfl
@[simp] theorem ofFlat_G : (ofFlat F y).G = F.g y := rfl
@[simp] theorem ofFlat_g (S : Finset V) : (ofFlat F y).g S = F.g fun v : S => y v := rfl
end ofFlat

namespace WeightedValuationBounds
variable (φ : WeightedValuationBounds V) {Λ : V → Type} [∀ v, Fintype (Λ v)]

theorem val_typeClass_add_le (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v,
    Λ v → ℕ)
    (h : coordinateSubmodule c T n τ ≠ 0) :
    φ.val (coordinateSubmodule c T n τ) + frequencyWeight β τ ≤ n * φ.weightedValue T fun v a => β v (c v a) :=
  φ.val_add_le_mul_weighted_value (WeightedDegeneration.coordinateSubmodule c β (WeightedDegeneration.refl2 _ _)) h

theorem weighted_zero_eq_val {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) : φ.weightedValue T 0 = φ.val T := by
  refine le_antisymm (φ.weighted_value_le h0 fun n τ hp => by simpa [frequencyWeight] using φ.val_slice_le_mul_val hp) ?_
  simpa using φ.masked_pullback_le_weighted_value (n := 1) (w := 0) (wt := 0) (fun v a _ => a) (fun _ _ => True)
    (fun x _ => by simp [scale2]) (fun x h => absurd (fun _ => trivial) h) (fun _ _ => by simp) h0

theorem weighted_le_add_of_le {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) {wt weightFn2 : ∀ v, X v → ℝ} {c : ℝ}
    (h : ∀ x, T x ≠ 0 → ∑ v, wt v (x v) ≤ ∑ v, weightFn2 v (x v) + c) : φ.weightedValue T wt ≤ φ.weightedValue T weightFn2 + c :=
        by
  refine φ.weighted_value_le h0 fun n τ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have ht := counts_eq_of_slice_ne_zero hz
  have hT : ∀ i, T (fun v => z v i) ≠ 0 := fun i =>
    prod_ne_zero_iff.1 (pow_ne_zero_of_slice_ne_zero hz) i (mem_univ _)
  have e1 : frequencyWeight wt τ = ∑ v, ∑ i, wt v (z v i) := frequency_weight_eq_sum wt ht
  have e2 : frequencyWeight weightFn2 τ = ∑ v, ∑ i, weightFn2 v (z v i) := frequency_weight_eq_sum weightFn2 ht
  have := φ.val_typeClass_add_le (fun _ a => a) weightFn2 T n τ hp
  have key : ∑ v, ∑ i, wt v (z v i) ≤ ∑ v, ∑ i, weightFn2 v (z v i) + n * c :=
    calc _ = ∑ i, ∑ v, wt v (z v i) := sum_comm
      _ ≤ ∑ i : Fin n, (∑ v, weightFn2 v (z v i) + c) := sum_le_sum fun i _ => h _ (hT i)
      _ = _ := by rw [sum_add_distrib, sum_comm]; simp
  rw [mul_add]; linarith

private theorem weighted_le_of_dominates {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {ws : ∀ v, X v → ℝ} {wt : ∀
    v, Y v → ℝ}
    (h : WeightedDegeneration S (fun x => ∑ v, ws v (x v)) T fun z => ∑ v, wt v (z v)) (h0 : S ≠ 0) : φ.weightedValue S ws ≤
        φ.weightedValue T wt := by
  refine φ.weighted_value_le h0 fun n τ hp => ?_
  obtain ⟨A, e, hl, hw⟩ := h.scale2 n
  have h' : WeightedDegeneration (scale2 n S) (fun z => ∑ v, ∑ i, ws v (z v i)) (scale2 n T) fun z => ∑ v, ∑ i, wt v (z v i)
      :=
    ⟨A, e, hl, fun x z hz hA => (sum_comm.trans_le (hw x z hz hA)).trans_eq sum_comm⟩
  exact φ.val_add_le_mul_weighted_value (WeightedDegeneration.coordinateSubmodule (fun _ a => a) ws h') hp

theorem weighted_le_of_int_map {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (A : ∀ v, X v → Y v → ℤ)
    (h : ∀ x, S x = localApply (fun v a b => (A v a b : ℚ)) T x) (h0 : S ≠ 0)
    {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤
        ∑ v, wt v (z v)) :
    φ.weightedValue S ws ≤ φ.weightedValue T wt :=
  φ.weighted_le_of_dominates (WeightedDegeneration.of_local_vertex_factors A h hw) h0

theorem weighted_le_of_poly_map {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {A : ∀ v, X v → Y v → Polynomial ℤ} {e
    : ℕ}
    (h : IntDegeneratesWith A e S T) (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤
        ∑ v, wt v (z v)) :
    φ.weightedValue S ws ≤ φ.weightedValue T wt :=
  φ.weighted_le_of_dominates ⟨A, e, h, hw⟩ h0

theorem weighted_le_of_pullback {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v) (h : ∀ x, S x = T
    fun v => f v (x v))
    (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ} (hw : ∀ v a, ws v a ≤ wt v (f v a)) :
    φ.weightedValue S ws ≤ φ.weightedValue T wt :=
  φ.weighted_le_of_dominates ((WeightedDegeneration.refl2 T _).comap2 f (fun _ _ => True) (fun x _ => h x) (fun _ hx => absurd
      (fun _ => trivial) hx)
    fun x _ => sum_le_sum fun v _ => hw v (x v)) h0

theorem weighted_tensor_le {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) (ws : ∀ v, X
    v → ℝ)
    (wt : ∀ v, Y v → ℝ) : φ.weightedValue (tensor2 S T) (fun v a => ws v a.1 + wt v a.2) ≤ φ.weightedValue S ws + φ.weightedValue T
        wt := by
  refine φ.weighted_value_le (tensor_ne_zero hS hT) fun n σ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hσ := counts_eq_of_slice_ne_zero hz
  set τ := fun v => left_independent_input_proof Prod.fst (z v)
  set τ' := fun v => left_independent_input_proof Prod.snd (z v)
  have heq : ∀ x : ∀ v, Fin n → X v × Y v, (∀ v, left_independent_input_proof (fun a => a) (x v) = σ v) →
      coordinateSubmodule (fun _ a => a) (tensor2 S T) n σ x =
        coordinateSubmodule (fun _ a => a) S n τ (fun v i => (x v i).1) * coordinateSubmodule (fun _ a => a) T n τ' (fun v i => (x
            v i).2) := by
    intro x hx
    have h1 : ∀ v, left_independent_input_proof (fun a => a) (fun i => (x v i).1) = τ v := fun v =>
      count_eq_of_identity_count_eq Prod.fst ((hx v).trans (hσ v).symm)
    have h2 : ∀ v, left_independent_input_proof (fun a => a) (fun i => (x v i).2) = τ' v := fun v =>
      count_eq_of_identity_count_eq Prod.snd ((hx v).trans (hσ v).symm)
    rw [slice_eq_pow_of_counts_eq _ _ hx, slice_eq_pow_of_counts_eq _ _ h1, slice_eq_pow_of_counts_eq _ _ h2]
    simp only [scale2, tensor2, prod_mul_distrib]
  have hR : IntRestricts (coordinateSubmodule (fun _ a => a) (tensor2 S T) n σ)
      (tensor2 (coordinateSubmodule (fun _ a => a) S n τ) (coordinateSubmodule (fun _ a => a) T n τ')) :=
    int_restricts_of_masked_pullback (fun v a => (fun i => (a i).1, fun i => (a i).2)) (fun v a => left_independent_input_proof (fun a => a) a =
        σ v)
      heq fun x hx => slice_eq_zero_of_counts_ne _ _ hx
  have hS' : coordinateSubmodule (fun _ a => a) S n τ ≠ 0 := fun h => hz (by rw [heq z hσ, h]; simp)
  have hT' : coordinateSubmodule (fun _ a => a) T n τ' ≠ 0 := fun h => hz (by rw [heq z hσ, h]; simp)
  have t1 : frequencyWeight ws τ = ∑ v, ∑ i, ws v (z v i).1 := frequency_weight_eq_sum (c := fun _ a => a) (z := fun v i =>
      (z v i).1) ws
    fun v => rfl
  have t2 : frequencyWeight wt τ' = ∑ v, ∑ i, wt v (z v i).2 := frequency_weight_eq_sum (c := fun _ a => a) (z := fun v i
      => (z v i).2) wt
    fun v => rfl
  have hWeightAdd : frequencyWeight (fun v a => ws v a.1 + wt v a.2) σ = frequencyWeight ws τ + frequencyWeight wt τ' := by
    rw [frequency_weight_eq_sum _ hσ, t1, t2]; simp [sum_add_distrib]
  rw [hWeightAdd, mul_add]
  linarith [φ.mono hR hp, φ.comparison5 hS' hT', φ.val_typeClass_add_le (fun _ a => a) ws S n τ hS',
    φ.val_typeClass_add_le (fun _ a => a) wt T n τ' hT']

private theorem weighted_bigTensor_le {M : Type} (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {n : ℕ} (u :
    Fin n → M)
    (hu : ∀ i, T (u i) ≠ 0) : φ.weightedValue (bigTensor fun i => T (u i)) (fun v a => ∑ i, wt v (a i)) ≤
      ∑ i, φ.weightedValue (T (u i)) wt := by
  induction n with
  | zero =>
    have e1 : (bigTensor fun i : Fin 0 => T (u i)) = scale2 0 (0 : (∀ v, X v) → ℚ) := by funext z; simp
        [bigTensor, scale2]
    have e2 : (fun v (a : Fin 0 → X v) => ∑ i, wt v (a i)) = 0 := by funext v a; simp
    rw [e2, φ.weighted_zero_eq_val (bigTensor_ne_zero hu), e1, φ.val_tensor_pow_zero]; simp
  | succ n ih =>
    have h1 : φ.weightedValue (bigTensor fun i => T (u i)) (fun v a => ∑ i, wt v (a i)) ≤
        φ.weightedValue (tensor2 (T (u 0)) (bigTensor fun i : Fin n => T (u i.succ))) (fun v a => wt v a.1 + ∑ i, wt v
            (a.2 i)) :=
      φ.weighted_le_of_pullback (fun v a => (a 0, fun i => a i.succ)) (fun x => by simp only [bigTensor, tensor2,
          Fin.prod_univ_succ])
        (bigTensor_ne_zero hu) fun v a => (Fin.sum_univ_succ _).le
    have h2 := φ.weighted_tensor_le (hu 0) (bigTensor_ne_zero fun i : Fin n => hu i.succ) wt fun v a => ∑ i, wt v
        (a i)
    have h3 := ih (fun i : Fin n => u i.succ) fun i : Fin n => hu i.succ
    rw [Fin.sum_univ_succ]; linarith

theorem weighted_tensorPow {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ) (n : ℕ) :
    φ.weightedValue (scale2 n T) (fun v a => ∑ i, wt v (a i)) = n * φ.weightedValue T wt := by
  refine le_antisymm ?_ ?_
  · rw [tensorPow_eq_bigTensor]; exact (φ.weighted_bigTensor_le (fun _ : Unit => T) wt (fun _ => ()) fun _ =>
      h0).trans_eq (by simp)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : (fun v (a : Fin 0 → X v) => ∑ i, wt v (a i)) = 0 := by funext v a; simp
    rw [this, φ.weighted_zero_eq_val (tensorPow_ne_zero h0 0), φ.val_tensor_pow_zero]; simp
  rw [← le_div_iff₀' (by exact_mod_cast hn : (0 : ℝ) < n)]
  refine φ.weighted_value_le h0 fun m τ hp => ?_
  have := φ.masked_pullback_le_weighted_value (n := m) (T := scale2 n T) (wt := fun v a => ∑ i, wt v (a i)) (w := n *
      frequencyWeight wt τ)
    (R := scale2 n (coordinateSubmodule (fun _ a => a) T m τ)) (fun v a j i => a i j) (fun v a => ∀ i, left_independent_input_proof (fun x => x)
        (a i) = τ v)
    (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (tensorPow_ne_zero hp n)
  · rw [φ.pow n hp] at this
    rw [mul_div_assoc', le_div_iff₀ (by exact_mod_cast hn)]; linarith
  · simp only [scale2, slice_eq_pow_of_counts_eq _ _ (fun v => hx v _)]; exact prod_comm
  · push Not at hx; obtain ⟨v, i, hi⟩ := hx
    exact prod_eq_zero (mem_univ i) (slice_eq_zero_of_counts_ne _ _ fun h => hi (h v))
  · have e : ∀ i, frequencyWeight wt τ = ∑ v, ∑ j, wt v (x v i j) := fun i =>
      frequency_weight_eq_sum (c := fun _ a => a) (z := fun v => x v i) wt fun v => hx v i
    refine le_of_eq ?_
    calc (n : ℝ) * frequencyWeight wt τ = ∑ i : Fin n, ∑ v, ∑ j, wt v (x v i j) := by simp [← e]
      _ = _ := sum_comm.trans (sum_congr rfl fun v _ => sum_comm)

theorem weighted_mono_of_typeClass (ψ : WeightedValuationBounds V) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ)
    (h : ∀ n τ, coordinateSubmodule (fun _ a => a) T n τ ≠ 0 →
      φ.val (coordinateSubmodule (fun _ a => a) T n τ) ≤ ψ.val (coordinateSubmodule (fun _ a => a) T n τ)) :
    φ.weightedValue T wt ≤ ψ.weightedValue T wt :=
  φ.weighted_value_le h0 fun n τ hp => by linarith [h n τ hp, ψ.val_typeClass_add_le (fun _ a => a) wt T n τ hp]

private theorem exists_typeClass_decomposition {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (n
    : ℕ)
    (τ : ∀ v, X v → ℕ) : ∃ W : (Fin n → M) → (∀ v, Fin n → X v) → ℚ,
      coordinateSubmodule (fun _ a => a) (∑ m, T m) n τ = ∑ u, W u ∧
      ∀ u, W u ≠ 0 → (∀ i, T (u i) ≠ 0) ∧ φ.val (W u) + frequencyWeight wt τ ≤ ∑ i, φ.weightedValue (T (u i)) wt := by
  classical
  refine ⟨fun u z => if ∀ v, left_independent_input_proof (fun a => a) (z v) = τ v then bigTensor (fun i => T (u i)) z else 0, ?_,
      fun u hu => ?_⟩
  · funext z
    by_cases hz : ∀ v, left_independent_input_proof (fun a => a) (z v) = τ v
    · simp [slice_eq_pow_of_counts_eq _ _ hz, Finset.sum_apply, hz, scale2, bigTensor, Fintype.prod_sum]
    · simp only [slice_eq_zero_of_counts_ne _ _ hz, Finset.sum_apply, hz, ↓reduceIte, sum_const_zero]
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hu
  have hz' : ∀ v, left_independent_input_proof (fun a => a) (z v) = τ v := by by_contra h; exact hz (by simp only [h,
      ↓reduceIte, Pi.zero_apply])
  have hT : ∀ i, T (u i) ≠ 0 := fun i h => hz (by
    simp only [hz', implies_true, ↓reduceIte, bigTensor]; exact prod_eq_zero (mem_univ i) (congrFun h _))
  refine ⟨hT, le_trans ?_ (φ.weighted_bigTensor_le T wt u hT)⟩
  simpa using φ.masked_pullback_le_weighted_value (n := 1) (T := bigTensor fun i => T (u i)) (wt := fun v a => ∑ i, wt v
      (a i))
    (fun v a _ => a) (fun v a => left_independent_input_proof (fun a => a) a = τ v) (fun x hx => by simp [scale2, hx])
    (fun x hx => by simp only [hx, ↓reduceIte]) (fun x hx => by rw [frequency_weight_eq_sum wt hx]; simp) hu

theorem weighted_sum_le_add_log_card {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {s : ℝ}
    (h : ∀ m, T m ≠ 0 → φ.weightedValue (T m) wt ≤ s) (hs : ∑ m, T m ≠ 0) :
    φ.weightedValue (∑ m, T m) wt ≤ s + φ.G * Real.log (Fintype.card M) := by
  refine φ.weighted_value_le hs fun n τ hp => ?_
  obtain ⟨W, hW, hb⟩ := φ.exists_typeClass_decomposition T wt n τ
  rw [hW] at hp ⊢
  have := φ.sum_le W (s := n * s - frequencyWeight wt τ) (fun u hu => by
    obtain ⟨hT, hle⟩ := hb u hu
    have : ∑ i, φ.weightedValue (T (u i)) wt ≤ ∑ _i : Fin n, s := sum_le_sum fun i _ => h _ (hT i)
    simp at this; linarith) hp
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at this
  nlinarith

private theorem val_sum_le_logSumExp_classes {U K : Type} [Fintype U] [Fintype K] (W : U → (∀ v, X v) → ℚ) (cl : U
    → K)
    {s : U → ℝ} {w G : ℝ} (hG : φ.G ≤ G) (h0 : 0 < G) (hs : ∀ u u', cl u = cl u' → s u = s u')
    (h : ∀ u, W u ≠ 0 → φ.val (W u) + w ≤ s u) (hW : ∑ u, W u ≠ 0) :
    φ.val (∑ u, W u) + w ≤ G * Real.log (∑ u, Real.exp (s u / G)) + φ.G * Real.log (Fintype.card K)
        := by
  classical
  rw [← Fintype.sum_fiberwise cl W] at hW ⊢
  have := φ.sum_le (fun k => ∑ u : {u // cl u = k}, W u) (s := G * Real.log (∑ u, Real.exp (s u /
      G)) - w)
    (fun k hk => ?_) hW
  · linarith
  obtain ⟨⟨u₀, hClEq⟩, -, hTermNeZero⟩ := exists_ne_zero_of_sum_ne_zero hk
  have hSumLe := φ.sum_le (fun u : {u // cl u = k} => W u) (s := s u₀ - w) (fun u hu => by
    have := h u hu; rw [hs u u₀ (u.2.trans hClEq.symm)] at this; linarith) hk
  have hc : (1 : ℝ) ≤ Fintype.card {u // cl u = k} := Nat.one_le_cast.2 (Fintype.card_pos_iff.2
      ⟨⟨u₀, hClEq⟩⟩)
  have e1 : (Fintype.card {u // cl u = k} : ℝ) * Real.exp (s u₀ / G) ≤ ∑ u, Real.exp (s u / G) :=
    calc _ = ∑ u ∈ univ.filter (cl · = k), Real.exp (s u / G) := by
          rw [Fintype.card_subtype, ← nsmul_eq_mul, ← sum_const]
          exact sum_congr rfl fun u hu => by rw [hs u u₀ ((mem_filter.1 hu).2.trans hClEq.symm)]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le
  have e2 := Real.log_le_log (by positivity) e1
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at e2
  have hMulLe := mul_le_mul_of_nonneg_left e2 h0.le
  rw [mul_add, mul_div_cancel₀ _ h0.ne'] at hMulLe
  have hGMulLog := mul_le_mul_of_nonneg_right hG (Real.log_nonneg hc)
  linarith

private theorem weighted_sum_le_logSumExp {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ)
    {G : ℝ}
    (hG : φ.G ≤ G) (h0 : 0 < G) (hs : ∑ m, T m ≠ 0) :
    φ.weightedValue (∑ m, T m) wt ≤ G * Real.log (∑ m, Real.exp (φ.weightedValue (T m) wt / G)) := by
  classical
  refine HasLogSliceBound.weighted_value_le (C := G * Fintype.card M) (fun n τ hp => ?_) hs
  obtain ⟨W, hW, hb⟩ := φ.exists_typeClass_decomposition T wt n τ
  rw [hW] at hp ⊢
  have := φ.val_sum_le_logSumExp_classes W (fun u m => (⟨left_independent_input_proof (fun a => a) u m, count_lt_length_succ _ _ _⟩ : Fin (n + 1))) hG h0
    (s := fun u => ∑ i, φ.weightedValue (T (u i)) wt) (w := frequencyWeight wt τ) (fun u u' he => ?_) (fun u hu => (hb
        u hu).2) hp
  · have e : ∑ u : Fin n → M, Real.exp ((∑ i, φ.weightedValue (T (u i)) wt) / G) =
        (∑ m, Real.exp (φ.weightedValue (T m) wt / G)) ^ n := by
      rw [Fintype.sum_pow]; simp [sum_div, Real.exp_sum]
    rw [e, Real.log_pow, Fintype.card_fun, Fintype.card_fin] at this
    push_cast at this
    rw [Real.log_pow] at this
    have := mul_le_mul_of_nonneg_right hG
      (mul_nonneg (Nat.cast_nonneg (Fintype.card M)) (Real.log_nonneg (le_add_of_nonneg_left
          n.cast_nonneg)))
    linarith
  · have hc : left_independent_input_proof (fun a => a) u = left_independent_input_proof (fun a => a) u' := funext fun m => congrArg Fin.val (congrFun
      he m)
    exact (sum_eq_sum_mul_count (fun a => a) u fun m => φ.weightedValue (T m) wt).trans
      (by rw [hc]; exact (sum_eq_sum_mul_count (fun a => a) u' fun m => φ.weightedValue (T m) wt).symm)

theorem exp_weighted_sum_le {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {G : ℝ} (hG
    : φ.G ≤ G)
    (h0 : 0 < G) (hs : ∑ m, T m ≠ 0) :
    Real.exp (φ.weightedValue (∑ m, T m) wt / G) ≤
      open Classical in ∑ m with T m ≠ 0, Real.exp (φ.weightedValue (T m) wt / G) := by
  classical
  have e : ∑ m, T m = ∑ m : {m // T m ≠ 0}, T m :=
    (sum_filter_ne_zero _).symm.trans (sum_subtype _ (p := fun m => T m ≠ 0) (fun _ => by simp) _)
  have := φ.weighted_sum_le_logSumExp (fun m : {m // T m ≠ 0} => T m) wt hG h0 (e ▸ hs)
  rw [← e] at this
  obtain ⟨m, -, hm⟩ := exists_ne_zero_of_sum_ne_zero hs
  have hpos : 0 < ∑ m : {m // T m ≠ 0}, Real.exp (φ.weightedValue (T m) wt / G) :=
    sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨m, hm⟩, mem_univ _⟩
  calc _ ≤ ∑ m : {m // T m ≠ 0}, Real.exp (φ.weightedValue (T m) wt / G) := by
        rw [← Real.le_log_iff_exp_le hpos, div_le_iff₀' h0]; exact this
    _ = _ := by convert (sum_subtype (univ.filter fun m => T m ≠ 0) (p := fun m => T m ≠ 0) (fun _
        => by simp) _).symm; rfl

theorem exists_typeClass_lower_bound (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (n : ℕ)
    :
    ∃ τ, coordinateSubmodule c T n τ ≠ 0 ∧ n * (φ.weightedValue T fun v a => β v (c v a)) ≤ φ.val (coordinateSubmodule c T n τ) + frequencyWeight β
        τ +
      φ.G * ((∑ v, (Fintype.card (Λ v) : ℝ)) * Real.log (n + 1)) := by
  classical
  have hs : ∑ τ : ∀ v, Λ v → Fin (n + 1), coordinateSubmodule c T n (fun v l => τ v l) ≠ 0 := by
    rw [sum_slices_eq_tensor_pow]; exact tensorPow_ne_zero h0 n
  obtain ⟨τ, hτ, hmax⟩ := exists_max_image (univ.filter fun τ : ∀ v, Λ v → Fin (n + 1) =>
    coordinateSubmodule c T n (fun v l => τ v l) ≠ 0) (fun τ => φ.val (coordinateSubmodule c T n (fun v l => τ v l)) + frequencyWeight β
        (fun v l => τ v l))
    (by obtain ⟨τ, -, h⟩ := exists_ne_zero_of_sum_ne_zero hs; exact ⟨τ, by simpa⟩)
  refine ⟨fun v l => τ v l, (mem_filter.1 hτ).2, ?_⟩
  have hB := φ.weighted_sum_le_add_log_card (s := φ.val (coordinateSubmodule c T n fun v l => τ v l) + frequencyWeight β fun v l => τ v l) _
    (fun v a => ∑ i, β v (c v (a i))) (fun τ' hτ' => ?_) hs
  · rw [sum_slices_eq_tensor_pow, log_card_frequency_profiles, φ.weighted_tensorPow h0 (fun v a => β v (c v a))] at hB
    linarith
  refine (φ.weighted_le_add_of_le hτ' (weightFn2 := 0) (c := frequencyWeight β fun v l => τ' v l) fun x hx => ?_).trans
      ?_
  · simp [frequency_weight_eq_sum β (counts_eq_of_slice_ne_zero hx)]
  · rw [φ.weighted_zero_eq_val hτ']; exact hmax τ' (mem_filter.2 ⟨mem_univ _, hτ'⟩)

end WeightedValuationBounds
end AuxiliaryTheory.PlanarValuation
