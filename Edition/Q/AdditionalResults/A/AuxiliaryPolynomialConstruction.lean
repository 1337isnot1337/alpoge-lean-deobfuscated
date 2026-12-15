/- Reading edition
Encodes polynomials by exponent tables, indexes linear constraints for low, high and pole
weight bounds, and combines a counting estimate with coefficient vanishing to produce a
nonzero auxiliary polynomial meeting all bounds.
-/

module
public import Q.AdditionalResults.W.WittChartFiltrationBounds
public import Q.AdditionalResults.P.ParameterChoiceForMassInequality
public import Q.AdditionalResults.N.NonzeroSolutionByMassComparison

@[expose] public section

noncomputable section
namespace WittAuxiliary
open MvPolynomial
open scoped Polynomial ENNReal

namespace AuxPolyConstruction

def grading_rep (n m : ℕ) : Fin n × Fin (m + 1) ↪ V n :=
  ⟨fun v => (v.1, v.2.val), fun x y h => by
    simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Fin.ext h.2)⟩

def copyIndex {n m : ℕ} (a : WittMultiIndex n m) : V n →₀ ℕ :=
  Finsupp.embDomain (grading_rep n m) (Finsupp.equivFunOnFinite.symm a)

variable {n m : ℕ}

theorem copy_index_injective : Function.Injective (copyIndex (n := n) (m := m)) := fun _ _ h =>
  Finsupp.equivFunOnFinite.symm.injective (Finsupp.embDomain_injective _ h)

theorem copy_index_apply (a : WittMultiIndex n m) (v : Fin n × Fin (m + 1)) : copyIndex a (v.1, v.2.val) = a v :=
  (Finsupp.embDomain_apply_self (grading_rep n m) _ v).trans (by simp)

theorem weight_copyIndex (w : V n → ℕ) (a : WittMultiIndex n m) : Finsupp.weight w (copyIndex a) = a.wt w := by
  rw [Finsupp.weight_apply, copyIndex, Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ (by simp)]
  simp [WittMultiIndex.wt, smul_eq_mul]
  rfl

theorem exists_copy_index_of_support_le {d : V n →₀ ℕ} (hd : ∀ v ∈ d.support, v.2 ≤ m) : ∃ a : WittMultiIndex n m, copyIndex a = d := by
  refine ⟨fun v => d (v.1, v.2.val), ?_⟩
  ext ⟨i, j⟩
  by_cases hj : j ≤ m
  · exact copy_index_apply (fun v => d (v.1, v.2.val)) (i, ⟨j, Nat.lt_succ_of_le hj⟩)
  · rw [copyIndex, Finsupp.embDomain_of_notMem_range]
    · by_contra h
      exact hj (hd _ (Finsupp.mem_support_iff.2 (Ne.symm h)))
    · rintro ⟨v, hWitness⟩
      apply hj
      have h2 : (v.2 : ℕ) = j := congrArg Prod.snd hWitness
      rw [← h2]; exact Nat.le_of_lt_succ v.2.2

theorem exists_copyIndex_of_supported {k : Type*} [CommRing k] {Q : MvPolynomial (V n) k}
    (hQ : Q ∈ supported k {v : V n | v.2 ≤ m}) {d : V n →₀ ℕ} (hd : d ∈ Q.support) :
    ∃ a : WittMultiIndex n m, copyIndex a = d :=
  exists_copy_index_of_support_le fun v hWitness => by
    rw [mem_supported] at hQ
    exact hQ (Finset.mem_coe.2 ((mem_vars_iff_mem_support v).2 ⟨d, hd, hWitness⟩))

theorem wt_baseIndicator (a : WittMultiIndex n m) (i : Fin n) : a.wt (w0 i) = a (i, 0) := by
  rw [WittMultiIndex.wt, Fintype.sum_eq_single (i, 0)]
  · simp [w0]
  · intro v hWitness
    have : ((v.1, v.2.val) : V n) ≠ (i, 0) := by
      intro h; apply hWitness; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Fin.ext h.2)
    simp [w0, this]

theorem wt_slotVectorWeight_eq_sum (p : ℕ) (a : WittMultiIndex n m) : a.wt (slotVectorWeight p) = ∑ i, a.wt (copyWeight p i) := by
  simp only [WittMultiIndex.wt, slotVectorWeight, copyWeight]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp

theorem weighted_degree_monomial_copyIndex {k : Type*} [CommRing k] (w : V n → ℕ) (a : WittMultiIndex n m) :
    WeightedDegeneration w (a.wt w) (monomial (copyIndex a) (1 : k)) := by
  intro d hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd), weight_copyIndex]

section Poly
variable {k : Type*} [CommRing k]

def doubleCoverPoly (u : WittMultiIndex n m →₀ k) : MvPolynomial (V n) k :=
  ∑ a ∈ u.support, monomial (copyIndex a) (u a)

theorem coeff_doubleCoverPoly (u : WittMultiIndex n m →₀ k) (a : WittMultiIndex n m) : AddMonoidAlgebra.coeff (doubleCoverPoly u) (copyIndex a) = u a := by
  classical
  rw [doubleCoverPoly, coeff_sum, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    rw [coeff_monomial, if_neg]
    exact fun h => hb (copy_index_injective h)
  · intro h
    simp [Finsupp.notMem_support_iff.1 h]

theorem doubleCoverPoly_ne_zero {u : WittMultiIndex n m →₀ k} (hu : u ≠ 0) : doubleCoverPoly u ≠ 0 := by
  obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 hu
  intro h
  apply ha
  rw [← coeff_doubleCoverPoly u a, h]
  simp

theorem doubleCoverPoly_supported (u : WittMultiIndex n m →₀ k) : doubleCoverPoly u ∈ supported k {v : V n | v.2 ≤ m} := by
  refine Subalgebra.sum_mem _ fun a _ => ?_
  rw [mem_supported]
  intro v hWitness
  obtain ⟨d, hd, hWitness⟩ := (mem_vars_iff_mem_support v).1 (Finset.mem_coe.1 hWitness)
  rw [Finset.mem_singleton.1 (support_monomial_subset hd), copyIndex, Finsupp.support_embDomain,
    Finset.mem_map] at hWitness
  obtain ⟨w, _, rfl⟩ := hWitness
  exact Nat.le_of_lt_succ w.2.2

theorem coeff_algHom_doubleCoverPoly (φ : MvPolynomial (V n) k →ₐ[k] MvPolynomial (V n) k) (u : WittMultiIndex n m →₀ k)
    (d : V n →₀ ℕ) :
    AddMonoidAlgebra.coeff (φ (doubleCoverPoly u)) d = u.sum fun a t => t * AddMonoidAlgebra.coeff (φ (monomial (copyIndex a) 1)) d := by
  rw [doubleCoverPoly, map_sum, coeff_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : monomial (copyIndex a) (u a) = u a • monomial (copyIndex a) (1 : k) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul, coeff_smul, smul_eq_mul]

end Poly

section Constraint2
variable (p n m l c T : ℕ)

abbrev LowConstraint := Σ i : Fin n, {a : WittMultiIndex n m // a.wt (copyWeight p i) < l * T}
abbrev HighConstraint := Σ i : Fin n, {a : WittMultiIndex n m // (l + c) * T < a.wt (copyWeight p i)}
abbrev PoleConstraint := Σ (e : Fin n → ℕ) (i0 : Fin n),
  {a : WittMultiIndex n m // (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i, e i < a.wt (copyTailWeight p i0)}
abbrev Constraint2 := LowConstraint p n m l T ⊕ HighConstraint p n m l c T ⊕ PoleConstraint p n m l c T

def level2 : Constraint2 p n m l c T → ℕ
  | .inl x => x.2.1.wt (linearSlotWeight p)
  | .inr (.inl x) => x.2.1.wt (linearSlotWeight p)
  | .inr (.inr x) => x.2.2.1.wt (tailSlotWeight p)

def constraintMatrix [Fact p.Prime] {k : Type*} [CommRing k] (wittMatrix : Matrix (Fin n) (Fin n) (WittVector p k)) :
    Constraint2 p n m l c T → WittMultiIndex n m → k
  | .inl x, a' => AddMonoidAlgebra.coeff (ev k (act2 wittMatrix (wittVariables p k)) (monomial (copyIndex a') 1)) (copyIndex x.2.1)
  | .inr (.inl x), a' => AddMonoidAlgebra.coeff (ev k (act2 wittMatrix (wittVariables p k)) (monomial (copyIndex a') 1)) (copyIndex x.2.1)
  | .inr (.inr x), a' => AddMonoidAlgebra.coeff (ev k (act2 wittMatrix (chart2 p x.1 x.2.1 (X : V n → MvPolynomial (V n) k))) (monomial (copyIndex a') 1)) (copyIndex x.2.2.1)

theorem tsum_subtype_eq_mass (x : ℝ≥0∞) (w : V n → ℕ) (P : WittMultiIndex n m → Prop) :
    ∑' a : {a : WittMultiIndex n m // P a}, x ^ a.1.wt w = mass2 x w P := by
  rw [mass2]
  exact (tsum_subtype {a | P a} (fun a => x ^ a.wt w)).trans
    (tsum_congr fun _ => rfl)

theorem tsum_constraint_weights (q : ℕ) (x : ℝ≥0∞) :
    ∑' cc : Option (Fin q) × Constraint2 p n m l c T, x ^ level2 p n m l c T cc.2 =
      ((q + 1 : ℕ) : ℝ≥0∞) *
        (∑ i : Fin n, mass2 (m := m) x (linearSlotWeight p) (fun a => a.wt (copyWeight p i) < l * T)
        + ∑ i : Fin n, mass2 (m := m) x (linearSlotWeight p) (fun a => (l + c) * T < a.wt (copyWeight p i))
        + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, mass2 (m := m) x (tailSlotWeight p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i, e i < a.wt (copyTailWeight p i0))) := by
  rw [ENNReal.tsum_prod', tsum_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  rw [ENNReal.summable.tsum_sum ENNReal.summable, ENNReal.summable.tsum_sum ENNReal.summable,
    ← add_assoc]
  congr 1
  · congr 1
    · rw [ENNReal.tsum_sigma', tsum_fintype]
      exact Finset.sum_congr rfl fun i _ => tsum_subtype_eq_mass n m x (linearSlotWeight p) _
    · rw [ENNReal.tsum_sigma', tsum_fintype]
      exact Finset.sum_congr rfl fun i _ => tsum_subtype_eq_mass n m x (linearSlotWeight p) _
  · rw [ENNReal.tsum_sigma']
    refine tsum_congr fun e => ?_
    rw [ENNReal.tsum_sigma', tsum_fintype]
    exact Finset.sum_congr rfl fun i _ => tsum_subtype_eq_mass n m x (tailSlotWeight p) _

end Constraint2

section Main
variable {p : ℕ} [Fact p.Prime] {n m l c T : ℕ} {k : Type*} [Field k] [CharP k p]

theorem constraint_weight_le_of_ne_zero (wittMatrix : Matrix (Fin n) (Fin n) (WittVector p k)) (cc : Constraint2 p n m l c T)
    (a' : WittMultiIndex n m) (h : constraintMatrix p n m l c T wittMatrix cc a' ≠ 0) : level2 p n m l c T cc ≤ a'.wt (linearSlotWeight p) := by
  rcases cc with x | x | x
  · have := arithmeticAction_weighted_degree_le wittMatrix (weighted_degree_monomial_copyIndex (k := k) (linearSlotWeight p) a') _ (mem_support_iff.2 h)
    rwa [weight_copyIndex] at this
  · have := arithmeticAction_weighted_degree_le wittMatrix (weighted_degree_monomial_copyIndex (k := k) (linearSlotWeight p) a') _ (mem_support_iff.2 h)
    rwa [weight_copyIndex] at this
  · have := chart_eval_weighted_degree_le wittMatrix x.1 x.2.1 (weighted_degree_monomial_copyIndex (k := k) (linearSlotWeight p) a') _ (mem_support_iff.2 h)
    rwa [weight_copyIndex] at this

variable {wittMatrix : Matrix (Fin n) (Fin n) (WittVector p k)} {u : WittMultiIndex n m →₀ k}

theorem upper_bound_of_constraints (hu : ∀ cc, (u.sum fun a t => t * constraintMatrix p n m l c T wittMatrix cc a) = 0) (i : Fin n) :
    WeightedDegeneration (copyWeight p i) ((l + c) * T) (ev k (act2 wittMatrix (wittVariables p k)) (doubleCoverPoly u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ := exists_copyIndex_of_supported (arithmeticAction_eval_supported (wittVariables_coeff_supported m) wittMatrix (doubleCoverPoly_supported u)) hd
  rw [weight_copyIndex]
  by_contra h
  push Not at h
  apply mem_support_iff.1 hd
  rw [coeff_algHom_doubleCoverPoly]
  exact hu (.inr (.inl ⟨i, a, h⟩))

theorem weighted_order_of_constraints_eq_zero (hu : ∀ cc, (u.sum fun a t => t * constraintMatrix p n m l c T wittMatrix cc a) = 0) (i : Fin n) :
    WeightedOrderAtLeast (copyWeight p i) (l * T) (ev k (act2 wittMatrix (wittVariables p k)) (doubleCoverPoly u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ := exists_copyIndex_of_supported (arithmeticAction_eval_supported (wittVariables_coeff_supported m) wittMatrix (doubleCoverPoly_supported u)) hd
  rw [weight_copyIndex]
  by_contra h
  push Not at h
  apply mem_support_iff.1 hd
  rw [coeff_algHom_doubleCoverPoly]
  exact hu (.inl ⟨i, a, h⟩)

theorem pole_bound_of_constraints (hu : ∀ cc, (u.sum fun a t => t * constraintMatrix p n m l c T wittMatrix cc a) = 0)
    (e : Fin n → ℕ) (i0 : Fin n) :
    WeightedDegeneration (copyTailWeight p i0) ((l + c) * T + 2 * T * ∑ i, e i)
      (ev k (act2 wittMatrix (chart2 p e i0 (X : V n → MvPolynomial (V n) k))) (doubleCoverPoly u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ :=
    exists_copyIndex_of_supported (arithmeticAction_eval_supported (chart_coeff_supported m e i0) wittMatrix (doubleCoverPoly_supported u)) hd
  have hlo : ∀ i, l * T ≤ a (i, 0) := fun i => by
    have := chart_eval_slot_weight_ge wittMatrix e i0 i (weighted_order_of_constraints_eq_zero hu i) _ hd
    rwa [weight_copyIndex, wt_baseIndicator] at this
  rw [weight_copyIndex]
  by_contra h
  push Not at h
  apply mem_support_iff.1 hd
  rw [coeff_algHom_doubleCoverPoly]
  exact hu (.inr (.inr ⟨e, i0, a, hlo, h⟩))

end Main

end AuxPolyConstruction

open AuxPolyConstruction in
theorem exists_nonzero_auxiliary_poly (n q : ℕ) : ∃ c : ℕ, ∀ l : ℕ, ∃ m : ℕ, ∀ (p : ℕ) [Fact p.Prime] (T : ℕ),
    (m + 1) * (m + 2) * p ^ m ≤ T → ∀ (k : Type) [Field k] [CharP k p]
      (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)),
      ∃ P, AuxVar B' m (l * T) ((l + c) * T) T P := by
  classical
  obtain ⟨c, hc⟩ := count2 n (q + 1)
  refine ⟨c, fun l => ?_⟩
  obtain ⟨m, hm⟩ := hc l
  refine ⟨m, fun p _ T hT k _ _ B' => ?_⟩
  obtain ⟨x, hx0, hx1, hx⟩ := hm p (Fact.out : p.Prime).pos T hT
  obtain ⟨u, hu0, hu⟩ := exists_nonzero_solution_of_mass_lt (A := WittMultiIndex n m) (C := Option (Fin q) × Constraint2 p n m l c T)
    (k := k) (fun a => a.wt (linearSlotWeight p)) (fun cc => level2 p n m l c T cc.2) hx0 hx1
    (by rw [tsum_constraint_weights]; simpa [mass2] using hx)
    (fun cc a' => constraintMatrix p n m l c T (cc.1.elim 1 B') cc.2 a')
    (fun cc a' h => constraint_weight_le_of_ne_zero _ cc.2 a' h)
  have hnone : ∀ cc, (u.sum fun a t => t * constraintMatrix p n m l c T (1 : Matrix (Fin n) (Fin n)
      (WittVector p k)) cc a) = 0 := fun cc => hu (none, cc)
  have hsome : ∀ b cc, (u.sum fun a t => t * constraintMatrix p n m l c T (B' b) cc a) = 0 :=
    fun b cc => hu (some b, cc)
  refine ⟨doubleCoverPoly u, doubleCoverPoly_ne_zero hu0, doubleCoverPoly_supported u, ?_, fun b i => upper_bound_of_constraints (hsome b) i,
    fun b e i0 i => chart_eval_slot_weight_ge (B' b) e i0 i (weighted_order_of_constraints_eq_zero (hsome b) i),
    fun b e i0 => pole_bound_of_constraints (hsome b) e i0⟩
  intro d hd
  obtain ⟨a, rfl⟩ := exists_copyIndex_of_supported (doubleCoverPoly_supported u) hd
  have hWtBound : ∀ i, a.wt (copyWeight p i) ≤ (l + c) * T := fun i => by
    have := upper_bound_of_constraints hnone i (copyIndex a) (by rwa [arithmeticAction_one_apply, ev_witt_variables])
    rwa [weight_copyIndex] at this
  rw [weight_copyIndex, wt_slotVectorWeight_eq_sum]
  calc ∑ i, a.wt (copyWeight p i) ≤ ∑ _i : Fin n, (l + c) * T := Finset.sum_le_sum fun i _ => hWtBound i
    _ = n * ((l + c) * T) := by simp

end WittAuxiliary
