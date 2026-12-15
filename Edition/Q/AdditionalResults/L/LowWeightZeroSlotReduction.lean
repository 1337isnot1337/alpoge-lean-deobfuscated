/- Reading edition
Shows that a polynomial of slot weight degree below p uses only zeroth slots and descends
to a polynomial of bounded total degree.
-/

module
public import Q.AdditionalResults.P.PoleOrderFiltrationEstimate
public import Q.AdditionalResults.W.WittChartFiltrationBounds
public import Q.AdditionalResults.A.AuxiliaryPolynomialConstruction
public import Q.AdditionalResults.U.UniformVanishingPolynomialBound
public import Q.AdditionalResults.S.ShiftOperatorsAreEigenFamilies

@[expose] public section

noncomputable section
namespace WittAuxiliary
open MvPolynomial
open scoped Polynomial ENNReal

namespace ZeroSlotReduction

theorem exists_zero_slot_poly_of_degree_lt {p n D : ℕ} (hp : D < p) {k : Type*} [Field k] {H : MvPolynomial (V n) k}
    (hH : WeightedDegeneration (slotVectorWeight p) D H) : ∃ H₀ : MvPolynomial (Fin n) k,
      rename (fun i => ((i, 0) : V n)) H₀ = H ∧ H₀.totalDegree ≤ D := by
  have hinj : Function.Injective (fun i : Fin n => ((i, 0) : V n)) := fun a b h => by simpa using h
  obtain ⟨H₀, rfl⟩ := exists_rename_eq_of_vars_subset_range H _ hinj (by
    intro v hVMemVars
    obtain ⟨a, ha, hva⟩ := (mem_vars v).1 hVMemVars
    have h1 := (Finsupp.le_weight_of_ne_zero' (slotVectorWeight p) (Finsupp.mem_support_iff.1 hva)).trans (hH a ha)
    refine ⟨v.1, Prod.ext rfl ?_⟩
    by_contra h
    have : p ≤ p ^ v.2 := Nat.le_self_pow (fun h' => h h'.symm) p
    simp only [slotVectorWeight] at h1
    omega)
  refine ⟨H₀, rfl, Finset.sup_le fun a ha => ?_⟩
  have := hH (a.mapDomain fun i => ((i, 0) : V n))
    (by rw [mem_support_iff, coeff_rename_mapDomain _ hinj]; exact mem_support_iff.1 ha)
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj hinj] at this
  simpa [slotVectorWeight] using this

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k]

end ZeroSlotReduction
open ZeroSlotReduction

end WittAuxiliary
