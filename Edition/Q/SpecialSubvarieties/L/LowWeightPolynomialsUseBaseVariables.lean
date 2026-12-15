/- Reading edition
Shows that a polynomial whose weighted degree under the given weight stays below the prime
p uses only base-level variables, so it is a renamed polynomial in n variables of total
degree at most that bound.
-/

module
public import Q.SpecialSubvarieties.T.TorusReflectionWeightAndPoleOrder
public import Q.SpecialSubvarieties.T.TruncatedSupportFiltrationAndChartBounds
public import Q.SpecialSubvarieties.W.WittConstraintSystemSetup
public import Q.SpecialSubvarieties.A.AuxiliaryVanishingPolynomialExistence
public import Q.SpecialSubvarieties.S.ShiftedDimensionGradedDerivation

@[expose] public section

noncomputable section
namespace WittAuxiliary
open MvPolynomial
open scoped Polynomial ENNReal

namespace ZeroSlotReduction

theorem exists_zero_slot_poly_of_degree_lt {p n D : ℕ} (hp : D < p) {k : Type*} [Field k] {H : MvPolynomial (V n) k}
    (hH : WeightedDegeneration (slotVectorWeight p) D H) : ∃ H₀ : MvPolynomial (Fin n) k,
      rename (fun i => ((i, 0) : V n)) H₀ = H ∧ H₀.totalDegree ≤ D := by
  have hp0 : 0 < p := by omega
  obtain ⟨H₀, hRenameEq⟩ := exists_rename_eq_of_vars_subset_range H _ (Prod.mk_left_injective 0)
    fun v hvMem => by
      obtain ⟨d, hd, hdvNeZero⟩ := (mem_vars_iff_mem_support v).1 hvMem
      have h1 := Finsupp.le_weight_of_ne_zero' (slotVectorWeight p) (Finsupp.mem_support_iff.1 hdvNeZero)
      refine ⟨v.1, Prod.ext rfl (by_contra fun h => ?_)⟩
      have := Nat.le_self_pow (Ne.symm h) p
      have := hH d hd
      simp only [slotVectorWeight] at h1
      omega
  refine ⟨H₀, hRenameEq, le_trans (b := H.totalDegree) ?_
    (Finset.sup_le fun a ha => (Finset.sum_le_sum fun v _ => ?_).trans (hH a ha))⟩
  · simpa [← hRenameEq, rename_rename, Function.comp_def, ← Function.id_def] using
      totalDegree_rename_le Prod.fst H
  · simpa [slotVectorWeight] using Nat.le_mul_of_pos_right (a v) (pow_pos hp0 v.2)

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k]

end ZeroSlotReduction
open ZeroSlotReduction

end WittAuxiliary
