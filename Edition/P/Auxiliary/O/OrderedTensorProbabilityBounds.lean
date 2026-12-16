/- Reading edition
Defines HasSequentialBound, closed under pairedTensor (h + h') and pairedTensorPow
n (n * h). For injective ord with minimum t and subsingleton Input2 t and Wo v (v ≠
t), fiber absolute mass ≤ exp h yields HasSequentialBound via prefix-mass ratios.
-/

module

public import Mathlib

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {V : Type} {Input2 Wo OtherInput OtherOutput : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (Input2 v)]
  [∀ v, Fintype (Wo v)] [∀ v, Fintype (OtherInput v)] [∀ v, Fintype (OtherOutput v)]

def HasSequentialBound (T : (∀ v, Input2 v × Wo v) → ℚ) (ord : V → ℕ) (h : ℝ) : Prop :=
  ∃ p : V → (∀ v, Input2 v × Wo v) → ℝ, (∀ v x, 0 ≤ p v x) ∧
    (∀ v x x', (x v).1 = (x' v).1 → (∀ u, ord u < ord v → x u = x' u) → p v x = p v x') ∧
    (∀ v x, ∑ a : Input2 v, p v (Function.update x v (a, (x v).2)) ≤ 1) ∧
    ∀ x, |(T x : ℝ)| ≤ Real.exp h * ∏ v, p v x

def pairedTensor (S : (∀ v, Input2 v × Wo v) → ℚ) (T : (∀ v, OtherInput v × OtherOutput v) → ℚ)
    (x : ∀ v, (Input2 v × OtherInput v) × (Wo v × OtherOutput v)) : ℚ :=
  S (fun v => ((x v).1.1, (x v).2.1)) * T fun v => ((x v).1.2, (x v).2.2)

def pairedTensorPow (n : ℕ) (T : (∀ v, Input2 v × Wo v) → ℚ) (x : ∀ v, (Fin n → Input2 v) × (Fin n → Wo v)) : ℚ :=
  ∏ i, T fun v => ((x v).1 i, (x v).2 i)

namespace PrefixMass
set_option linter.unusedSectionVars false

private theorem map_update_eq_update_map {X Y : V → Type} (g : ∀ v, X v → Y v) (x : ∀ v, X v) (v : V) (a : X v) :
    (fun w => g w (Function.update x v a w)) = Function.update (fun w => g w (x w)) v (g v a) :=
  funext fun w => Function.apply_update g x v a w

theorem sequential_bound_tensor {S : (∀ v, Input2 v × Wo v) → ℚ} {T : (∀ v, OtherInput v × OtherOutput v) → ℚ} {ord : V → ℕ} {h h' : ℝ}
    (hS : HasSequentialBound S ord h) (hT : HasSequentialBound T ord h') : HasSequentialBound (pairedTensor S T) ord (h + h') := by
  obtain ⟨p, p0, hPDep, psum, pS⟩ := hS
  obtain ⟨q, q0, hQDep, hQSumLe, hQBoundT⟩ := hT
  refine ⟨fun v x => p v (fun w => ((x w).1.1, (x w).2.1)) * q v fun w => ((x w).1.2, (x w).2.2),
    fun v x => mul_nonneg (p0 ..) (q0 ..), fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · exact congrArg₂ _ (hPDep v _ _ (by simp only [h1]) fun u hu => by simp only [h2 u hu])
      (hQDep v _ _ (by simp only [h1]) fun u hu => by simp only [h2 u hu])
  · simp only [map_update_eq_update_map (X := fun w => (Input2 w × OtherInput w) × (Wo w × OtherOutput w)) fun w a => (a.1.1, a.2.1),
      map_update_eq_update_map (X := fun w => (Input2 w × OtherInput w) × (Wo w × OtherOutput w)) fun w a => (a.1.2, a.2.2)]
    simp only [Fintype.sum_prod_type, ← sum_mul_sum]
    exact (mul_le_of_le_one_left (sum_nonneg fun _ _ => q0 ..) (psum v _)).trans (hQSumLe v _)
  · rw [pairedTensor, Rat.cast_mul, abs_mul, Real.exp_add, prod_mul_distrib, mul_mul_mul_comm]
    exact mul_le_mul (pS _) (hQBoundT _) (abs_nonneg _) ((abs_nonneg _).trans (pS _))

theorem sequential_bound_tensor_pow {T : (∀ v, Input2 v × Wo v) → ℚ} {ord : V → ℕ} {h : ℝ} (hT : HasSequentialBound T ord h) (n : ℕ) :
    HasSequentialBound (pairedTensorPow n T) ord (n * h) := by
  obtain ⟨p, p0, hPDep, psum, hPBoundT⟩ := hT
  refine ⟨fun v x => ∏ i, p v fun w => ((x w).1 i, (x w).2 i), fun v x => prod_nonneg fun _ _ => p0 ..,
    fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · exact prod_congr rfl fun i _ => hPDep v _ _ (congrFun h1 i) fun u hu => by simp only [h2 u hu]
  · have e (i : Fin n) := map_update_eq_update_map (X := fun w => (Fin n → Input2 w) × (Fin n → Wo w)) fun w a => (a.1 i, a.2 i)
    simp only [e]
    rw [← Fintype.prod_sum fun i a => p v (Function.update (fun w => ((x w).1 i, (x w).2 i)) v (a, (x v).2 i))]
    exact prod_le_one₀ (fun i _ => sum_nonneg fun _ _ => p0 ..) fun i _ => psum v _
  · rw [pairedTensorPow, Rat.cast_prod, abs_prod, Real.exp_nat_mul, prod_comm, ← Fin.prod_const, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hPBoundT _

section FiberMassBound
variable (T : (∀ v, Input2 v × Wo v) → ℚ) (ord : V → ℕ)

open Classical in
private def mass2 (k : ℕ) (x : ∀ v, Input2 v × Wo v) : ℝ := ∑ x' with ∀ u, ord u < k → x' u = x u, |(T x' : ℝ)|

private theorem prefix_mass_nonneg (k : ℕ) (x : ∀ v, Input2 v × Wo v) : 0 ≤ mass2 T ord k x :=
  sum_nonneg fun _ _ => abs_nonneg _

private theorem mass_eq_of_prefix_eq {k k' : ℕ} {x y : ∀ v, Input2 v × Wo v} (hk : ∀ u, ord u < k ↔ ord u < k')
    (h : ∀ u, ord u < k → x u = y u) : mass2 T ord k x = mass2 T ord k' y := by
  classical
  unfold mass2
  refine sum_congr (filter_congr fun x' _ => forall_congr' fun u => ?_) fun _ _ => rfl
  rw [← hk]
  exact forall_congr' fun hu => by rw [h u hu]

private theorem mass_succ_le (k : ℕ) (x : ∀ v, Input2 v × Wo v) : mass2 T ord (k + 1) x ≤ mass2 T ord k x := by
  refine sum_le_sum_of_subset_of_nonneg (fun x' hx' => ?_) fun _ _ _ => abs_nonneg _
  simp only [mem_filter, mem_univ, true_and] at hx' ⊢
  exact fun u hu => hx' u (Nat.lt_succ_of_lt hu)

private theorem sum_updated_mass_le (v : V) (x : ∀ v, Input2 v × Wo v) :
    ∑ a : Input2 v, mass2 T ord (ord v + 1) (Function.update x v (a, (x v).2)) ≤ mass2 T ord (ord v) x := by
  classical
  rw [mass2, ← sum_fiberwise _ fun x' : ∀ v, Input2 v × Wo v => (x' v).1]
  refine sum_le_sum fun a _ => sum_le_sum_of_subset_of_nonneg (fun x' hx' => ?_) fun _ _ _ => abs_nonneg _
  simp only [mem_filter, mem_univ, true_and] at hx' ⊢
  refine ⟨fun u hu => ?_, by simp [hx' v (Nat.lt_succ_self _)]⟩
  rw [hx' u (Nat.lt_succ_of_lt hu), Function.update_of_ne (ne_of_apply_ne ord hu.ne)]

private theorem abs_le_mass (k : ℕ) (x : ∀ v, Input2 v × Wo v) : |(T x : ℝ)| ≤ mass2 T ord k x :=
  single_le_sum (f := fun x' => |(T x' : ℝ)|) (fun _ _ => abs_nonneg _) (by simp)

variable {T ord}

theorem sequential_bound_of_fiber_mass (hOrdInjective : Function.Injective ord) (t : V)
    (ht : ∀ v ≠ t, ord t < ord v) [Subsingleton (Input2 t)] (hW : ∀ v ≠ t, Subsingleton (Wo v)) {h : ℝ}
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h) : HasSequentialBound T ord h := by
  let p : V → (∀ v, Input2 v × Wo v) → ℝ := fun v x =>
    if v = t then 1 else mass2 T ord (ord v + 1) x / mass2 T ord (ord v) x
  have p0 (v x) : 0 ≤ p v x := by
    simp only [p]
    split_ifs
    exacts [zero_le_one, div_nonneg (prefix_mass_nonneg ..) (prefix_mass_nonneg ..)]
  refine ⟨p, p0, fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · by_cases hWitness : v = t
    · simp only [p, hWitness, ite_true]
    have := hW v hWitness
    have h3 : ∀ u, ord u < ord v + 1 → x u = x' u := fun u hu => by
      rcases (Nat.le_of_lt_succ hu).eq_or_lt with e | e
      · obtain rfl := hOrdInjective e
        exact Prod.ext h1 (Subsingleton.elim ..)
      · exact h2 u e
    simp only [p, mass_eq_of_prefix_eq T ord (fun _ => Iff.rfl) h2, mass_eq_of_prefix_eq T ord (fun _ => Iff.rfl) h3]
  · by_cases hWitness : v = t
    · subst hWitness
      simpa [p] using Fintype.card_le_one_iff_subsingleton.2 ‹_›
    have e (a : Input2 v) : mass2 T ord (ord v) (Function.update x v (a, (x v).2)) = mass2 T ord (ord v) x :=
      mass_eq_of_prefix_eq T ord (fun _ => Iff.rfl) fun u hu => Function.update_of_ne (ne_of_apply_ne ord hu.ne) ..
    simp only [p, hWitness, ite_false, e, ← sum_div]
    exact div_le_one_of_le₀ (sum_updated_mass_le T ord v x) (prefix_mass_nonneg ..)
  have hPartialProductBound : ∀ k, ord t + 1 ≤ k → mass2 T ord k x ≤ Real.exp h * ∏ v with ord v < k, p v x := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base =>
      have only (v : V) : ord v < ord t + 1 ↔ v = t :=
        ⟨fun hWitness => by_contra fun hVNeT => (ht v hVNeT).not_ge (Nat.le_of_lt_succ hWitness), fun e => e ▸ Nat.lt_succ_self _⟩
      rw [prod_eq_one fun v hWitness => ite_eq_left ((only v).1 (mem_filter.1 hWitness).2), mul_one]
      refine le_trans (le_of_eq ?_) (hh (x t))
      exact sum_congr (by ext x'; simp [only]) fun _ _ => rfl
    | succ k hk ih =>
      by_cases hWitness : ∃ v, ord v = k
      · obtain ⟨v, rfl⟩ := hWitness
        have hvt : v ≠ t := fun e => by simp [e] at hk
        have hs : (univ.filter fun u => ord u < ord v + 1) = insert v (univ.filter fun u => ord u < ord v) := by
          ext u
          simp [le_iff_eq_or_lt, hOrdInjective.eq_iff]
        rw [hs, prod_insert (by simp), mul_left_comm]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (p0 v x))
        simp only [p, hvt, ite_false]
        rcases (prefix_mass_nonneg T ord (ord v) x).eq_or_lt with e | e
        · rw [← e, mul_zero]
          exact e ▸ mass_succ_le T ord (ord v) x
        · rw [div_mul_cancel₀ _ e.ne']
      · have hOrdLtSuccIff (u : V) : ord u < k + 1 ↔ ord u < k := by
          have := not_exists.1 hWitness u
          omega
        simp only [hOrdLtSuccIff]
        exact (mass_succ_le T ord k x).trans ih
  obtain ⟨k, hk⟩ := Finite.exists_le ord
  have := (abs_le_mass T ord _ x).trans (hPartialProductBound (k + 1) (Nat.succ_le_succ (hk t)))
  rwa [filter_true_of_mem fun v _ => Nat.lt_succ_of_le (hk v)] at this

end FiberMassBound
end PrefixMass
end AuxiliaryTheory.PlanarValuation
