/- Reading edition
Develops basic facts about size, logarithmic size, spaces of functions with valuations
bounded by exp φ, their submodule structure, effective forms, and linear dimension bounds.
-/

import P.Arithmetic.D.DependencyChainOfStatements

noncomputable section

namespace ArithmeticCore.CurveModuli.ResidueCriterionForApproximation

open ValuedFunctionFields IntermediateField Module Set
open scoped NNReal

section
variable {ι M : Type}

theorem one_le_size (u : ι → ℝ≥0) (s : Finset ι) : 1 ≤ size u s := le_sup_left

theorem le_size_of_mem (u : ι → ℝ≥0) {s : Finset ι} {i : ι} (h : i ∈ s) : u i ≤ size u s :=
  (Finset.le_sup h).trans le_sup_right

theorem size_le_iff {u : ι → ℝ≥0} {s : Finset ι} {c : ℝ≥0} : size u s ≤ c ↔ 1 ≤ c ∧ ∀ i ∈ s, u i ≤ c := by
  simp [size]

theorem coe_size_pos (u : ι → ℝ≥0) (s : Finset ι) : 0 < (size u s : ℝ) :=
  NNReal.coe_pos.2 (one_pos.trans_le (one_le_size u s))

variable [Field M]

theorem exp_logSize_eq_size (a : ι → M) (s : Finset ι) (v : Valuation M ℝ≥0) :
    Real.exp (logSize a s v) = size (fun i => v (a i)) s := Real.exp_log (coe_size_pos _ _)

theorem logSize_nonneg (a : ι → M) (s : Finset ι) : 0 ≤ logSize a s := fun _ =>
  Real.log_nonneg (by exact_mod_cast one_le_size _ _)

end

section
variable {F M : Type} [Field F] [Field M] [Algebra F M] {φ ψ : Valuation M ℝ≥0 → ℝ} {f g : M}

theorem IsTrivialOnConstants.valuation_algebra_map_le_one3 {v : Valuation M ℝ≥0} (h : IsTrivialOnConstants F v) (c : F) : v (algebraMap F M c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (h c hc).le

theorem boundedSections.mono (h : φ ≤ ψ) : boundedSections F φ ⊆ boundedSections F ψ := fun _ hf v hWitness => (hf v hWitness).trans (Real.exp_le_exp.2 (h v))

theorem boundedSections.mul (hf : f ∈ boundedSections F φ) (hg : g ∈ boundedSections F ψ) : f * g ∈ boundedSections F (φ + ψ) := fun v hWitness => by
  rw [map_mul, NNReal.coe_mul, Pi.add_apply, Real.exp_add]
  exact mul_le_mul (hf v hWitness) (hg v hWitness) (by positivity) (by positivity)

theorem boundedSections.const (c : F) : algebraMap F M c ∈ boundedSections F (0 : Valuation M ℝ≥0 → ℝ) := fun v hWitness => by
  simpa using hWitness.valuation_algebra_map_le_one3 c

theorem boundedSections.one_mem4 : (1 : M) ∈ boundedSections F (0 : Valuation M ℝ≥0 → ℝ) := by simpa using boundedSections.const (M := M) (1 : F)

theorem boundedSections.pow (hf : f ∈ boundedSections F φ) (n : ℕ) : f ^ n ∈ boundedSections F (n • φ) := by
  induction n with
  | zero => simpa using boundedSections.one_mem4
  | succ n ih => rw [pow_succ, succ_nsmul]; exact boundedSections.mul ih hf

theorem boundedSections.prod_mem_sum {ι : Type} (s : Finset ι) {f : ι → M} {φ : ι → Valuation M ℝ≥0 → ℝ} (h : ∀ i ∈ s, f i ∈ boundedSections F (φ i)) :
    ∏ i ∈ s, f i ∈ boundedSections F (∑ i ∈ s, φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using boundedSections.one_mem4
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact boundedSections.mul (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem boundedSections.logSize {ι : Type} (a : ι → M) {s : Finset ι} {i : ι} (h : i ∈ s) : a i ∈ boundedSections F (logSize a s) := fun v _ => by
  rw [exp_logSize_eq_size]; exact_mod_cast le_size_of_mem (fun i => v (a i)) h

variable (F φ) in
def boundedSubmodule : Submodule F M where
  carrier := boundedSections F φ
  zero_mem' v _ := by simpa using (Real.exp_pos _).le
  add_mem' {a b} ha hb v hWitness := by
    refine le_trans (NNReal.coe_le_coe.2 (v.map_add a b)) ?_
    rw [NNReal.coe_max]; exact max_le (ha v hWitness) (hb v hWitness)
  smul_mem' c a ha := by
    rw [Algebra.smul_def]; simpa using boundedSections.mul (boundedSections.const c) ha

theorem boundedSections.mem_of_mem_span {S : Set M} (h : S ⊆ boundedSections F φ) (hf : f ∈ Submodule.span F S) : f ∈ boundedSections F φ :=
  Submodule.span_le (p := boundedSubmodule F φ) |>.2 h hf

theorem boundedSections.mem_sub_logSize_iff {ι : Type} (a : ι → M) (s : Finset ι) :
    f ∈ boundedSections F (φ - ResidueCriterionForApproximation.logSize a s) ↔ f ∈ boundedSections F φ ∧ ∀ i ∈ s, f * a i ∈ boundedSections F φ := by
  refine ⟨fun h => ⟨boundedSections.mono (sub_le_self _ (logSize_nonneg a s)) h, fun i hi => ?_⟩, fun h v hWitness => ?_⟩
  · simpa using boundedSections.mul h (boundedSections.logSize a hi)
  · rw [Pi.sub_apply, Real.exp_sub, exp_logSize_eq_size, le_div_iff₀ (coe_size_pos _ _)]
    have : v f * size (fun i => v (a i)) s ≤ NNReal.mk (Real.exp (φ v)) (Real.exp_pos _).le := by
      rw [size, NNReal.mul_sup, NNReal.mul_finset_sup, mul_one, sup_le_iff, Finset.sup_le_iff]
      exact ⟨h.1 v hWitness, fun i hi => by rw [← map_mul]; exact h.2 i hi v hWitness⟩
    exact_mod_cast this

theorem Vojta.of_nonneg2 (h : 0 ≤ φ) : φ ∈ Vojta F := ⟨1, one_ne_zero, boundedSections.mono h boundedSections.one_mem4⟩

theorem Vojta.add (h : φ ∈ Vojta F) (h' : ψ ∈ Vojta F) : φ + ψ ∈ Vojta F :=
  let ⟨f, hfNe9, hf⟩ := h
  let ⟨g, hgNe12, hg⟩ := h'
  ⟨f * g, mul_ne_zero hfNe9 hgNe12, boundedSections.mul hf hg⟩

theorem Vojta.nsmul_mem2 (h : φ ∈ Vojta F) (n : ℕ) : n • φ ∈ Vojta F :=
  let ⟨f, hfNe9, hf⟩ := h
  ⟨f ^ n, pow_ne_zero n hfNe9, boundedSections.pow hf n⟩

theorem IsAlgebraicGeneratingSet.mono {A B : Finset M} (h : IsAlgebraicGeneratingSet F A) (hAB : A ⊆ B) : IsAlgebraicGeneratingSet F B :=
  ⟨fun z => (h.1 z).tower_top_of_subalgebra_le (A := (adjoin F (A : Set M)).toSubalgebra)
    (B := (adjoin F (B : Set M)).toSubalgebra) (adjoin.mono F _ _ hAB)⟩

variable {S T : Set M} {d e : ℕ}

theorem HasIndependentFamily.zero16 : HasIndependentFamily F S 0 := ⟨Fin.elim0, fun i => i.elim0, linearIndependent_empty_type⟩

theorem HasIndependentFamily.mono (h : HasIndependentFamily F S d) (hS : S ⊆ T) : HasIndependentFamily F T d :=
  let ⟨f, hf, hl⟩ := h
  ⟨f, fun i => hS (hf i), hl⟩

theorem HasIndependentFamily.of_card_le {ι : Type} [Fintype ι] (f : ι → M) (hf : ∀ i, f i ∈ S) (hl : LinearIndependent F f)
    (h : d ≤ Fintype.card ι) : HasIndependentFamily F S d :=
  ⟨fun i => f ((Fintype.equivFin ι).symm (i.castLE h)), fun _ => hf _,
    hl.comp _ ((Fintype.equivFin ι).symm.injective.comp (Fin.castLE_injective h))⟩

theorem HasDimAtMost.mono (h : HasDimAtMost F T d) (hS : S ⊆ T) (hd : d ≤ e) : HasDimAtMost F S e := fun n hn => (h n (hn.mono hS)).trans hd

theorem HasDimAtMost.exists_exact_dimension (h : HasDimAtMost F S d) : ∃ e, HasIndependentFamily F S e ∧ HasDimAtMost F S e := by
  classical
  exact ⟨Nat.findGreatest (HasIndependentFamily F S) d, Nat.findGreatest_spec d.zero_le HasIndependentFamily.zero16,
    fun n hn => Nat.le_findGreatest (h n hn) hn⟩

theorem HasDimAtMost.exists_independent_spanning_family2 (h : HasDimAtMost F S d) : ∃ (e : ℕ) (g : Fin e → M), e ≤ d ∧ (∀ i, g i ∈ S) ∧
    LinearIndependent F g ∧ S ⊆ Submodule.span F (range g) := by
  obtain ⟨e, ⟨g, hg, hl⟩, he⟩ := h.exists_exact_dimension
  refine ⟨e, g, h e ⟨g, hg, hl⟩, hg, hl, fun z hz => by_contra fun hn => ?_⟩
  exact absurd (he (e + 1) ⟨Fin.cons z g, Fin.cases hz hg, hl.finCons hn⟩) (by omega)

end

section
variable {G : Type} [AddCommGroup G] {C shiftSet : Set G} {A : G}

theorem AdditiveConePair.nsmul_mem_of_pos (h : AdditiveConePair C shiftSet) (hA : A ∈ C) {n : ℕ} (hn : 0 < n) : n • A ∈ C := by
  induction n, hn using Nat.le_induction with
  | base => simpa using hA
  | succ n _ ih => rw [succ_nsmul]; exact h.add_closed _ ih _ hA

theorem AdditiveConePair.nsmul_mem_ordering (h : AdditiveConePair C shiftSet) (hA : A ∈ shiftSet) (n : ℕ) : n • A ∈ shiftSet := by
  induction n with
  | zero => simpa using h.zero
  | succ n ih => rw [succ_nsmul]; exact h.add_mem5 _ ih _ hA

end

end ArithmeticCore.CurveModuli.ResidueCriterionForApproximation
