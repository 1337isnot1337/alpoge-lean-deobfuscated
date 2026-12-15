/- Reading edition
Embeds bounded multi indices into Witt variable monomials, builds polynomials from
coefficient families, and defines weighted low, high and pole constraint systems whose
vanishing yields weighted degeneration bounds.
-/

module
public import Q.SpecialSubvarieties.T.TruncatedSupportFiltrationAndChartBounds
public import Q.SpecialSubvarieties.M.MassCountingAndParameterChoice
public import Q.SpecialSubvarieties.G.GeometricTailAndSiegelCountingLemma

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

theorem copy_index_injective : Function.Injective (copyIndex (n := n) (m := m)) := by
  exact (Finsupp.embDomain_injective _).comp Finsupp.equivFunOnFinite.symm.injective
theorem copy_index_apply (a : WittMultiIndex n m) (v : Fin n × Fin (m + 1)) : copyIndex a (v.1, v.2.val) = a v := by
  change Finsupp.embDomain (grading_rep n m) (Finsupp.equivFunOnFinite.symm a) (grading_rep n m v) = a v
  rw [Finsupp.embDomain_apply_self]
  simp
theorem weight_copyIndex (w : V n → ℕ) (a : WittMultiIndex n m) : Finsupp.weight w (copyIndex a) = a.wt w := by
  rw [Finsupp.weight_apply, copyIndex, Finsupp.sum_embDomain,
    Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp [WittMultiIndex.wt, grading_rep, smul_eq_mul]
  rfl
theorem exists_copy_index_of_support_le {d : V n →₀ ℕ} (hd : ∀ v ∈ d.support, v.2 ≤ m) : ∃ a : WittMultiIndex n m, copyIndex a = d := by
  refine ⟨fun v => d (v.1, v.2.val), ?_⟩
  ext ⟨i, j⟩
  by_cases hj : j ≤ m
  · exact copy_index_apply _ (i, ⟨j, Nat.lt_succ_of_le hj⟩)
  · have hr : ((i, j) : V n) ∉ Set.range (grading_rep n m) := by
      rintro ⟨v, hWitness⟩
      have h2 : (v.2 : ℕ) = j := congrArg Prod.snd hWitness
      have := v.2.isLt
      omega
    rw [copyIndex, Finsupp.embDomain_of_notMem_range _ _ _ hr]
    by_contra h
    exact hj (hd _ (Finsupp.mem_support_iff.2 (Ne.symm h)))
theorem exists_copyIndex_of_supported {k : Type*} [CommRing k] {Q : MvPolynomial (V n) k}
    (hQ : Q ∈ supported k {v : V n | v.2 ≤ m}) {d : V n →₀ ℕ} (hd : d ∈ Q.support) :
    ∃ a : WittMultiIndex n m, copyIndex a = d := by
  refine exists_copy_index_of_support_le fun v hWitness => ?_
  exact (mem_supported.1 hQ) (Finset.mem_coe.2 ((mem_vars_iff_mem_support v).2 ⟨d, hd, hWitness⟩))
theorem wt_baseIndicator (a : WittMultiIndex n m) (i : Fin n) : a.wt (w0 i) = a (i, 0) := by
  unfold WittMultiIndex.wt
  rw [Finset.sum_eq_single (i, 0)]
  · simp [w0]
  · intro v _ hWitness
    have hvNe : ((v.1, v.2.val) : V n) ≠ (i, 0) := fun h => hWitness (by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Fin.ext (by simpa using h.2)))
    simp only [w0, if_neg hvNe, mul_zero]
  · simp
theorem wt_slotVectorWeight_eq_sum (p : ℕ) (a : WittMultiIndex n m) : a.wt (slotVectorWeight p) = ∑ i, a.wt (copyWeight p i) := by
  simp only [WittMultiIndex.wt, slotVectorWeight, copyWeight]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [mul_ite]
theorem weighted_degree_monomial_copyIndex {k : Type*} [CommRing k] (w : V n → ℕ) (a : WittMultiIndex n m) :
    WeightedDegeneration w (a.wt w) (monomial (copyIndex a) (1 : k)) := by
  intro d hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd), weight_copyIndex]

private theorem le_of_mem_support_copyIndex (a : WittMultiIndex n m) {v : V n} (hWitness : v ∈ (copyIndex a).support) : v.2 ≤ m := by
  by_contra h
  have hr : v ∉ Set.range (grading_rep n m) := by
    rintro ⟨w, rfl⟩
    exact h (Nat.le_of_lt_succ w.2.isLt)
  exact Finsupp.mem_support_iff.1 hWitness (Finsupp.embDomain_of_notMem_range _ _ _ hr)
section Poly
variable {k : Type*} [CommRing k]

def doubleCoverPoly (u : WittMultiIndex n m →₀ k) : MvPolynomial (V n) k :=
  ∑ a ∈ u.support, monomial (copyIndex a) (u a)

theorem coeff_doubleCoverPoly (u : WittMultiIndex n m →₀ k) (a : WittMultiIndex n m) :
    AddMonoidAlgebra.coeff (doubleCoverPoly u) (copyIndex a) = u a := by
  classical
  simp [doubleCoverPoly, coeff_sum, coeff_monomial, copy_index_injective.eq_iff]
  exact fun h => h.symm
theorem doubleCoverPoly_ne_zero {u : WittMultiIndex n m →₀ k} (hu : u ≠ 0) : doubleCoverPoly u ≠ 0 := by
  obtain ⟨a, ha⟩ := Finsupp.ne_iff.1 hu
  intro h
  apply ha
  rw [← coeff_doubleCoverPoly u a, h]
  simp
theorem doubleCoverPoly_supported (u : WittMultiIndex n m →₀ k) : doubleCoverPoly u ∈ supported k {v : V n | v.2 ≤ m} := by
  refine Subalgebra.sum_mem _ fun a _ => ?_
  rw [mem_supported]
  intro v hWitness
  obtain ⟨d, hd, hvInSupport⟩ := (mem_vars_iff_mem_support v).1 (Finset.mem_coe.1 hWitness)
  rw [Finset.mem_singleton.1 (support_monomial_subset hd)] at hvInSupport
  exact le_of_mem_support_copyIndex a hvInSupport
theorem coeff_algHom_doubleCoverPoly (φ : MvPolynomial (V n) k →ₐ[k] MvPolynomial (V n) k) (u : WittMultiIndex n m →₀ k)
    (d : V n →₀ ℕ) :
    AddMonoidAlgebra.coeff (φ (doubleCoverPoly u)) d =
      u.sum fun a t => t * AddMonoidAlgebra.coeff (φ (monomial (copyIndex a) 1)) d := by
  simp only [doubleCoverPoly, map_sum, coeff_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : monomial (copyIndex a) (u a) = u a • monomial (copyIndex a) (1 : k) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, coeff_smul, smul_eq_mul]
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

def constraintMatrix [Fact p.Prime] {k : Type*} [CommRing k] (wittMatrix2 : Matrix (Fin n) (Fin n) (WittVector p k)) :
    Constraint2 p n m l c T → WittMultiIndex n m → k
  | .inl x, a' => AddMonoidAlgebra.coeff (ev k (act2 wittMatrix2 (wittVariables p k)) (monomial (copyIndex a') 1)) (copyIndex x.2.1)
  | .inr (.inl x), a' =>
    AddMonoidAlgebra.coeff (ev k (act2 wittMatrix2 (wittVariables p k)) (monomial (copyIndex a') 1)) (copyIndex x.2.1)
  | .inr (.inr x), a' =>
    AddMonoidAlgebra.coeff
      (ev k (act2 wittMatrix2 (chart2 p x.1 x.2.1 (X : V n → MvPolynomial (V n) k))) (monomial (copyIndex a') 1))
      (copyIndex x.2.2.1)

theorem tsum_subtype_eq_mass (x : ℝ≥0∞) (w : V n → ℕ) (P : WittMultiIndex n m → Prop) :
    ∑' a : {a : WittMultiIndex n m // P a}, x ^ a.1.wt w = mass2 x w P := by
  unfold mass2
  refine (tsum_subtype {a : WittMultiIndex n m | P a} fun a => x ^ a.wt w).trans (tsum_congr fun a => ?_)
  by_cases h : P a <;> simp [Set.indicator_apply, h]
theorem tsum_constraint_weights (q : ℕ) (x : ℝ≥0∞) :
    ∑' cc : Option (Fin q) × Constraint2 p n m l c T, x ^ level2 p n m l c T cc.2 =
      ((q + 1 : ℕ) : ℝ≥0∞) *
        (∑ i : Fin n, mass2 (m := m) x (linearSlotWeight p) (fun a => a.wt (copyWeight p i) < l * T)
        + ∑ i : Fin n, mass2 (m := m) x (linearSlotWeight p) (fun a => (l + c) * T < a.wt (copyWeight p i))
        + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, mass2 (m := m) x (tailSlotWeight p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
              (l + c) * T + 2 * T * ∑ i, e i < a.wt (copyTailWeight p i0))) := by
  rw [ENNReal.tsum_prod']
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_option,
    Fintype.card_fin, nsmul_eq_mul]
  congr 1
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable,
    Summable.tsum_sum ENNReal.summable ENNReal.summable, ← add_assoc]
  simp only [level2, ENNReal.tsum_sigma', tsum_fintype, tsum_subtype_eq_mass]
end Constraint2

section Main
variable {p : ℕ} [Fact p.Prime] {n m l c T : ℕ} {k : Type*} [Field k] [CharP k p]

theorem constraint_weight_le_of_ne_zero (wittMatrix2 : Matrix (Fin n) (Fin n) (WittVector p k)) (cc : Constraint2 p n m l c T)
    (a' : WittMultiIndex n m) (h : constraintMatrix p n m l c T wittMatrix2 cc a' ≠ 0) : level2 p n m l c T cc ≤ a'.wt (linearSlotWeight p) := by
  have hw := weighted_degree_monomial_copyIndex (k := k) (linearSlotWeight p) a'
  rcases cc with x | x | x
  · have := arithmeticAction_weighted_degree_le wittMatrix2 hw (copyIndex x.2.1) (mem_support_iff.2 h)
    rwa [weight_copyIndex] at this
  · have := arithmeticAction_weighted_degree_le wittMatrix2 hw (copyIndex x.2.1) (mem_support_iff.2 h)
    rwa [weight_copyIndex] at this
  · have := chart_eval_weighted_degree_le wittMatrix2 x.1 x.2.1 hw (copyIndex x.2.2.1) (mem_support_iff.2 h)
    rwa [weight_copyIndex] at this
variable {wittMatrix2 : Matrix (Fin n) (Fin n) (WittVector p k)} {u : WittMultiIndex n m →₀ k}

theorem upper_bound_of_constraints (hu : ∀ cc, (u.sum fun a t => t * constraintMatrix p n m l c T wittMatrix2 cc a) = 0) (i : Fin n) :
    WeightedDegeneration (copyWeight p i) ((l + c) * T) (ev k (act2 wittMatrix2 (wittVariables p k)) (doubleCoverPoly u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ := exists_copyIndex_of_supported (arithmeticAction_eval_supported (wittVariables_coeff_supported m) wittMatrix2 (doubleCoverPoly_supported u)) hd
  rw [weight_copyIndex]
  by_contra hlt
  refine mem_support_iff.1 hd ?_
  rw [coeff_algHom_doubleCoverPoly]
  exact hu (.inr (.inl ⟨i, a, not_le.1 hlt⟩))
theorem weighted_order_of_constraints_eq_zero (hu : ∀ cc, (u.sum fun a t => t * constraintMatrix p n m l c T wittMatrix2 cc a) = 0) (i : Fin n) :
    WeightedOrderAtLeast (copyWeight p i) (l * T) (ev k (act2 wittMatrix2 (wittVariables p k)) (doubleCoverPoly u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ := exists_copyIndex_of_supported (arithmeticAction_eval_supported (wittVariables_coeff_supported m) wittMatrix2 (doubleCoverPoly_supported u)) hd
  rw [weight_copyIndex]
  by_contra hlt
  refine mem_support_iff.1 hd ?_
  rw [coeff_algHom_doubleCoverPoly]
  exact hu (.inl ⟨i, a, not_le.1 hlt⟩)
theorem pole_bound_of_constraints (hu : ∀ cc, (u.sum fun a t => t * constraintMatrix p n m l c T wittMatrix2 cc a) = 0)
    (e : Fin n → ℕ) (i0 : Fin n) :
    WeightedDegeneration (copyTailWeight p i0) ((l + c) * T + 2 * T * ∑ i, e i)
      (ev k (act2 wittMatrix2 (chart2 p e i0 (X : V n → MvPolynomial (V n) k))) (doubleCoverPoly u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ :=
    exists_copyIndex_of_supported (arithmeticAction_eval_supported (chart_coeff_supported m e i0) wittMatrix2 (doubleCoverPoly_supported u)) hd
  rw [weight_copyIndex]
  by_contra hlt
  have hlo : ∀ i, l * T ≤ a (i, 0) := fun i => by
    have := chart_eval_slot_weight_ge wittMatrix2 e i0 i (weighted_order_of_constraints_eq_zero hu i) (copyIndex a) hd
    rwa [weight_copyIndex, wt_baseIndicator] at this
  refine mem_support_iff.1 hd ?_
  rw [coeff_algHom_doubleCoverPoly]
  exact hu (.inr (.inr ⟨e, i0, a, hlo, not_le.1 hlt⟩))
end Main

end AuxPolyConstruction

open AuxPolyConstruction in
theorem exists_nonzero_auxiliary_poly (n q : ℕ) : ∃ c : ℕ, ∀ l : ℕ, ∃ m : ℕ, ∀ (p : ℕ) [Fact p.Prime] (T : ℕ),
    (m + 1) * (m + 2) * p ^ m ≤ T → ∀ (k : Type) [Field k] [CharP k p]
      (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)),
      ∃ P, AuxVar B' m (l * T) ((l + c) * T) T P := by
  obtain ⟨c, hc⟩ := count2 n (q + 1)
  refine ⟨c, fun l => ?_⟩
  obtain ⟨m, hm⟩ := hc l
  refine ⟨m, fun p _ T hT k _ _ B' => ?_⟩
  obtain ⟨x, hx0, hx1, hx⟩ := hm p (Fact.out : Nat.Prime p).pos T hT
  let M : Option (Fin q) × Constraint2 p n m l c T → WittMultiIndex n m → k :=
    fun cc a => constraintMatrix p n m l c T (cc.1.elim 1 B') cc.2 a
  obtain ⟨u, hu0, hu⟩ := exists_nonzero_solution_of_mass_lt (fun a : WittMultiIndex n m => a.wt (linearSlotWeight p))
    (fun cc : Option (Fin q) × Constraint2 p n m l c T => level2 p n m l c T cc.2) hx0 hx1
    (by rw [tsum_constraint_weights]; convert hx using 1; simp [mass2]) M
    (fun cc a h => constraint_weight_le_of_ne_zero _ cc.2 a h)
  have hB : ∀ (o : Option (Fin q)) (cc : Constraint2 p n m l c T),
      (u.sum fun a t => t * constraintMatrix p n m l c T (o.elim 1 B') cc a) = 0 :=
    fun o cc => hu (o, cc)
  refine ⟨doubleCoverPoly u, doubleCoverPoly_ne_zero hu0, doubleCoverPoly_supported u, ?_, fun b i => upper_bound_of_constraints (hB (some b)) i,
    fun b e i0 i => chart_eval_slot_weight_ge _ e i0 i (weighted_order_of_constraints_eq_zero (hB (some b)) i),
    fun b e i0 => pole_bound_of_constraints (hB (some b)) e i0⟩
  have hSlotGood : ∀ i, WeightedDegeneration (copyWeight p i) ((l + c) * T) (doubleCoverPoly u) := fun i => by
    have := upper_bound_of_constraints (wittMatrix2 := 1) (hB none) i
    rwa [arithmeticAction_one_apply, ev_witt_variables] at this
  intro d hd
  obtain ⟨a, rfl⟩ := exists_copyIndex_of_supported (doubleCoverPoly_supported u) hd
  rw [weight_copyIndex, wt_slotVectorWeight_eq_sum]
  calc ∑ i, a.wt (copyWeight p i) ≤ ∑ _i : Fin n, (l + c) * T :=
        Finset.sum_le_sum fun i _ => by
          have := hSlotGood i (copyIndex a) hd
          rwa [weight_copyIndex] at this
    _ = n * ((l + c) * T) := by simp
end WittAuxiliary
