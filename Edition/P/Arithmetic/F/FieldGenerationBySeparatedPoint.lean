/- Reading edition
Shows that two functions generate the function field when their joint values isolate a
point and the first function has a simple zero after translation.
-/

module
public import P.Arithmetic.P.PlaneChartsAndHomogeneousEvaluation

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [hasGraphSizeBound k L]

theorem adjoin_pair_eq_top_of_simple_fiber {x y : L} (P : Place2 k L) {a b : k}
    (hx : P.ord2 (x - algebraMap k L a) = 1) (hy : P.1 (y - algebraMap k L b) < 1)
    (hsep : ∀ Q : Place2 k L, Q.1 (x - algebraMap k L a) < 1 → Q.1 (y - algebraMap k L b) < 1 → Q = P) :
    adjoin k {x, y} = ⊤ := by
  set M := adjoin k {x, y}
  have hxMem : x ∈ M := subset_adjoin k _ (Set.mem_insert x {y})
  have hyMem : y ∈ M := subset_adjoin k _ (Set.mem_insert_of_mem x rfl)
  have hM : M ≠ ⊥ := fun h => by
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 (h ▸ hxMem)
    rw [← hc, ← map_sub, P.order_algebraMap] at hx
    exact zero_ne_one hx
  have := hasGraphSizeBound.sub2 M hM
  let m := FunctionFieldMorphism.baseChange3 (k := k) M.val
  have hφ : ∀ f : M, m.φ f = f := fun _ => rfl
  have hCompanionInj : ∀ Q, m.upper_companion Q = m.upper_companion P → Q = P := fun Q hQ => by
    have key : ∀ (z : L) (hz : z ∈ M) (c : k), P.1 (z - algebraMap k L c) < 1 →
        Q.1 (z - algebraMap k L c) < 1 := fun z hz c h => by
      have e : z - algebraMap k L c = m.φ (⟨z, hz⟩ - algebraMap k M c) := rfl
      rw [e, valuation_map_lt_one_iff2, hQ, ← valuation_map_lt_one_iff2, ← e] at *
      exact h
    refine hsep Q (key x hxMem a ?_) (key y hyMem b hy)
    rw [← P.order_pos_iff_valuation_lt_one (fun h => by simp [h, Place2.ord2] at hx), hx]
    exact one_pos
  have hx' : x - algebraMap k L a = m.φ (⟨x, hxMem⟩ - algebraMap k M a) := rfl
  have he : m.e P = 1 := by
    have := m.order_map P (⟨x, hxMem⟩ - algebraMap k M a)
    rw [← hx', hx] at this
    exact Int.eq_one_of_mul_eq_one_right (m.ramification_index_pos P).le this.symm
  have hs : (m.finite_preimage (m.upper_companion P)).toFinset = {P} :=
    Finset.ext fun Q => by simpa using ⟨hCompanionInj Q, fun h => h ▸ rfl⟩
  have hSum := sum_ramification_eq_degree m (m.upper_companion P)
  rw [hs, Finset.sum_singleton, he] at hSum
  have hsurj := (m.degree_eq_one_iff_surjective).1 (by exact_mod_cast hSum.symm)
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨w, rfl⟩ := hsurj z
  exact w.2

end ArithmeticCore.FrobeniusProjectiveFiltration
