/- Reading edition
Develops compatibility between option-valued patterns and the ordered embedding of a
finite index set, proving uniqueness, existence and sum reindexing, then identifies
embedded branch products with stacked tensor powers.
-/

module

public import P.Auxiliary.S.StackAndPowerEvaluationPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.StackedPowers
open WeightedTensor

section embedBranch
variable {ι : Type} {L : ι → Type} {X : ∀ i, L i → Type} [∀ i, Fintype (L i)]
  [∀ i, DecidableEq (L i)] [∀ i l, Fintype (X i l)] {i : ι} {T : (∀ l, X i l) → ℚ}
  {z : ∀ p : Σ i, L i, Option (X p.1 p.2)}

theorem single_eq {x : ∀ l, X i l} (h0 : ∀ j l, j ≠ i → z ⟨j, l⟩ = none)
    (h : ∀ l, z ⟨i, l⟩ = some (x l)) : embedBranch i T z = T x := by
  rw [embedBranch, ite_eq_left h0, sum_eq_single x (fun y _ hy => ite_eq_right fun hy' => hy <|
    funext fun l => Option.some_injective _ ((hy' l).symm.trans (h l))) (by simp), ite_eq_left h]

theorem single_ne_none_iff (h : embedBranch i T z ≠ 0) (p : Σ i, L i) : z p ≠ none ↔ i = p.1 := by
  classical
  unfold embedBranch at h
  obtain ⟨h0, hs⟩ := ite_ne_right_iff.1 h
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero hs
  obtain ⟨j, l⟩ := p
  refine ⟨fun hz => of_not_not fun hj => hz (h0 j l (Ne.symm hj)), ?_⟩
  rintro rfl
  simp [(ite_ne_right_iff.1 hx).1]
end embedBranch

section compress
variable {A : Type} {n k : ℕ}

def IsPaddedEmbedding (P : Finset (Fin n)) (h : #P = k) (η : Fin n → Option A) (ξ : Fin k → A) : Prop :=
  (∀ i ∉ P, η i = none) ∧ ∀ j, η (P.orderEmbOfFin h j) = some (ξ j)

variable {P : Finset (Fin n)} {h : #P = k} {η η' : Fin n → Option A} {ξ compositeMap : Fin k → A}

theorem exists_orderEmb_eq (h : #P = k) {i : Fin n} (hi : i ∈ P) : ∃ j, P.orderEmbOfFin h j = i := by
  rwa [← Set.mem_range, range_orderEmbOfFin]

theorem IsPaddedEmbedding.ne_none_iff_mem (hc : IsPaddedEmbedding P h η ξ) (i : Fin n) : η i ≠ none ↔ i ∈ P := by
  refine ⟨fun hi => of_not_not (mt (hc.1 i) hi), fun hi => ?_⟩
  obtain ⟨j, rfl⟩ := exists_orderEmb_eq h hi
  simp [hc.2 j]

theorem IsPaddedEmbedding.eq_of_compatible (hc : IsPaddedEmbedding P h η ξ) (hc' : IsPaddedEmbedding P h η' ξ) : η = η' := by
  funext i
  by_cases hi : i ∈ P
  · obtain ⟨j, rfl⟩ := exists_orderEmb_eq h hi
    rw [hc.2, hc'.2]
  · rw [hc.1 i hi, hc'.1 i hi]

theorem IsPaddedEmbedding.values_unique (hc : IsPaddedEmbedding P h η ξ) (hc' : IsPaddedEmbedding P h η compositeMap) : ξ = compositeMap :=
  funext fun j => Option.some_injective _ ((hc.2 j).symm.trans (hc'.2 j))

theorem exists_compatible_extension (h : #P = k) (ξ : Fin k → A) : ∃ η, IsPaddedEmbedding P h η ξ := by
  refine ⟨Function.extend (P.orderEmbOfFin h) (some ∘ ξ) fun _ => none, fun i hi => ?_,
    fun j => (P.orderEmbOfFin h).injective.extend_apply _ _ j⟩
  exact Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => hi (hj ▸ orderEmbOfFin_mem P h j)

theorem exists_compatible_values (h : #P = k) (hη : ∀ i, η i ≠ none ↔ i ∈ P) : ∃ ξ, IsPaddedEmbedding P h η ξ := by
  choose ξ hξ using fun j => Option.ne_none_iff_exists'.mp ((hη _).2 (orderEmbOfFin_mem P h j))
  exact ⟨ξ, fun i hi => of_not_not (mt (hη i).1 hi), hξ⟩

@[to_additive] theorem prod_orderEmb {R : Type} [CommMonoid R] (h : #P = k) (g : Fin n → R) :
    ∏ i ∈ P, g i = ∏ j, g (P.orderEmbOfFin h j) := by
  conv_lhs => rw [← map_orderEmbOfFin_univ P h, prod_map]
  rfl

theorem IsPaddedEmbedding.sum_weights_eq (hc : IsPaddedEmbedding P h η ξ) (w : A → ℝ) : ∑ i, (η i).elim 0 w = ∑ j, w (ξ j) := by
  rw [← sum_subset (subset_univ P), sum_orderEmb h]
  · simp [hc.2]
  · exact fun i _ hi => by simp [hc.1 i hi]
end compress

variable {M : Type} [Fintype M] {n : ℕ} (Y : M → WeightedTensor)

open Classical in
def eval2 (ω : Fin n → M) (m : M) : Finset (Fin n) := {i | ω i = m}

omit [Fintype M] in
theorem mem_fiber_iff {ω : Fin n → M} {m : M} {i : Fin n} : i ∈ eval2 ω m ↔ ω i = m := by
  simp [eval2]

variable {ω : Fin n → M} {k : M → ℕ} (h : ∀ m, #(eval2 ω m) = k m)
  {η : ∀ p : Σ m, (Y m).V, Fin n → Option ((Y p.1).X p.2)}
  {ξ : ∀ p : Σ m, (Y m).V, Fin (k p.1) → (Y p.1).X p.2}
  (hc : ∀ p, IsPaddedEmbedding (eval2 ω p.1) (h p.1) (η p) (ξ p))
include hc

theorem prod_single_eq_stack_T : ∏ i, embedBranch (X := fun m => (Y m).X) (ω i) (Y (ω i)).T (fun p => η p i) =
    (stack fun m => pow (Y m) (k m)).T ξ := by
  classical
  rw [← prod_fiberwise univ ω]
  refine prod_congr rfl fun m _ => ?_
  change ∏ i ∈ eval2 ω m, _ = _
  rw [prod_congr rfl fun i hi => by rw [mem_fiber_iff.1 hi], prod_orderEmb (h m)]
  refine prod_congr rfl fun j _ =>
    single_eq (fun m' l hm => (hc ⟨m', l⟩).1 _ ?_) fun l => (hc ⟨m, l⟩).2 j
  rw [mem_fiber_iff, mem_fiber_iff.1 (orderEmbOfFin_mem _ (h m) j)]
  exact fun e => hm e.symm

theorem sum_weights_eq_stack_weight : ∑ i, ((Y (ω i)).w0 + ∑ p : Σ m, (Y m).V, (η p i).elim 0 ((Y p.1).wt p.2)) =
    (stack fun m => pow (Y m) (k m)).UpperStack ξ := by
  rw [sum_add_distrib, add_comm]
  refine congrArg₂ (· + ·) (sum_comm.trans (sum_congr rfl fun p _ => (hc p).sum_weights_eq _)) ?_
  refine (sum_eq_sum_mul_count id ω fun m => (Y m).w0).trans (sum_congr rfl fun m _ => ?_)
  rw [mul_comm, show left_independent_input_proof id ω m = k m from h m]

end AuxiliaryTheory.PlanarValuation.StackedPowers
