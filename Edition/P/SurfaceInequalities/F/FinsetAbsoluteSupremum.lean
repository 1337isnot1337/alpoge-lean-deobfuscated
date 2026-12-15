/- Reading edition
Studies the supremum of absolute values of images of a finite set under a valued point.
Proves nonnegativity, empty, singleton and union rules, and multiplicativity for generic
points.
-/

import P.SurfaceInequalities.H.HeightTheoryStatementsBundle

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph.FinsetSup

open Filter
open scoped Pointwise

variable {K : Type} (τ : ValuedPoint K)

theorem sup_nonneg (S : Finset K) : 0 ≤ τ.max3 S := by
  unfold ValuedPoint.max3
  exact Real.iSup_nonneg fun _ => τ.v.nonneg _

theorem le_sup_value_of_mem {S : Finset K} {a : K} (ha : a ∈ S) : τ.v (τ.φ a) ≤ τ.max3 S := by
  unfold ValuedPoint.max3
  exact le_ciSup (f := fun b : S => τ.v (τ.φ b)) (Set.finite_range _).bddAbove ⟨a, ha⟩

theorem sup_value_le {S : Finset K} {c : ℝ} (hc : 0 ≤ c) (h : ∀ a ∈ S, τ.v (τ.φ a) ≤ c) : τ.max3 S ≤ c := by
  unfold ValuedPoint.max3
  exact Real.iSup_le (fun a => h a a.2) hc

theorem sup_empty2 : τ.max3 ∅ = 0 :=
  le_antisymm (sup_value_le τ le_rfl fun a ha => absurd ha (Finset.notMem_empty a)) (sup_nonneg τ _)

theorem exists_mem_eq_sup_value {S : Finset K} (hS : S.Nonempty) : ∃ a ∈ S, τ.max3 S = τ.v (τ.φ a) := by
  have : Nonempty S := hS.coe_sort
  obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite (f := fun b : S => τ.v (τ.φ b))
  exact ⟨a, a.2, ha.symm⟩

theorem sup_union2 [DecidableEq K] (S T : Finset K) : τ.max3 (S ∪ T) = max (τ.max3 S) (τ.max3 T) := by
  apply le_antisymm
  · refine sup_value_le τ ((sup_nonneg τ S).trans (le_max_left _ _)) fun a ha => ?_
    rcases Finset.mem_union.mp ha with h | h
    · exact (le_sup_value_of_mem τ h).trans (le_max_left _ _)
    · exact (le_sup_value_of_mem τ h).trans (le_max_right _ _)
  · exact max_le (sup_value_le τ (sup_nonneg τ _) fun a ha => le_sup_value_of_mem τ (Finset.mem_union_left T ha))
      (sup_value_le τ (sup_nonneg τ _) fun a ha => le_sup_value_of_mem τ (Finset.mem_union_right S ha))

theorem sup_singleton2 (a : K) : τ.max3 {a} = τ.v (τ.φ a) :=
  le_antisymm (sup_value_le τ (τ.v.nonneg _) fun b hb => by rw [Finset.mem_singleton.mp hb])
    (le_sup_value_of_mem τ (Finset.mem_singleton_self a))

theorem sup_value_mul [Field K] [DecidableEq K] {S T : Finset K}
    (hm : ∀ a ∈ S, ∀ b ∈ T, τ.φ (a * b) = τ.φ a * τ.φ b) : τ.max3 (S * T) = τ.max3 S * τ.max3 T := by
  apply le_antisymm
  · refine sup_value_le τ (mul_nonneg (sup_nonneg τ S) (sup_nonneg τ T)) fun c hc => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hc
    rw [hm a ha b hb, map_mul]
    exact mul_le_mul (le_sup_value_of_mem τ ha) (le_sup_value_of_mem τ hb) (τ.v.nonneg _) (sup_nonneg τ S)
  · rcases S.eq_empty_or_nonempty with rfl | hS
    · rw [sup_empty2, zero_mul]
      exact sup_nonneg τ _
    rcases T.eq_empty_or_nonempty with rfl | hT
    · rw [sup_empty2, mul_zero]
      exact sup_nonneg τ _
    obtain ⟨a, ha, hEq83⟩ := exists_mem_eq_sup_value τ hS
    obtain ⟨b, hb, hbEq⟩ := exists_mem_eq_sup_value τ hT
    rw [hEq83, hbEq, ← map_mul, ← hm a ha b hb]
    exact le_sup_value_of_mem τ (Finset.mul_mem_mul ha hb)

theorem sup_value_pos_iff [Field K] {S : Finset K} (h0 : τ.φ 0 = 0) (hNonzero : ∀ a ∈ S, a ≠ 0 → τ.φ a ≠ 0) :
    0 < τ.max3 S ↔ ∃ a ∈ S, a ≠ 0 := by
  constructor
  · intro hpos
    rcases S.eq_empty_or_nonempty with rfl | hS
    · rw [sup_empty2] at hpos
      exact absurd hpos (lt_irrefl 0)
    obtain ⟨a, ha, hEq83⟩ := exists_mem_eq_sup_value τ hS
    refine ⟨a, ha, fun h => ?_⟩
    rw [hEq83, h, h0, map_zero] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨a, ha, ha0⟩
    exact (τ.v.pos (hNonzero a ha ha0)).trans_le (le_sup_value_of_mem τ ha)

theorem eventually_map_mul_on_finsets [Field K] (S T : Finset K) :
    ∀ᶠ τ in gen K, ∀ a ∈ S, ∀ b ∈ T, τ.φ (a * b) = τ.φ a * τ.φ b := by
  rw [eventually_all_finset]
  intro a _
  rw [eventually_all_finset]
  intro b _
  exact gen_eventuallyRingHom.mul a b

theorem eventually_map_ne_zero_on_finset [Field K] (S : Finset K) : ∀ᶠ τ in gen K, ∀ a ∈ S, a ≠ 0 → τ.φ a ≠ 0 := by
  rw [eventually_all_finset]
  intro a _
  by_cases ha : a = 0
  · exact .of_forall fun _ h => absurd ha h
  · exact (gen_eventuallyRingHom.eventually_ne_zero2 ha).mono fun _ h _ => h

end ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph.FinsetSup

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph

open Filter
open scoped Classical Pointwise

theorem finset_sup_properties_hold : supSizeRulesStatement := by
  intro K _ S T
  refine ⟨fun τ => ⟨FinsetSup.sup_nonneg τ S, FinsetSup.sup_union2 τ S T,
    fun a ha => FinsetSup.le_sup_value_of_mem τ ha, FinsetSup.sup_singleton2 τ, FinsetSup.exists_mem_eq_sup_value τ⟩, ?_⟩
  filter_upwards [FinsetSup.eventually_map_mul_on_finsets S T, gen_eventuallyRingHom.eventually_map_zero2, FinsetSup.eventually_map_ne_zero_on_finset S] with τ hm h0 hNonzero
  exact ⟨FinsetSup.sup_value_mul τ hm, FinsetSup.sup_value_pos_iff τ h0 hNonzero⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph
