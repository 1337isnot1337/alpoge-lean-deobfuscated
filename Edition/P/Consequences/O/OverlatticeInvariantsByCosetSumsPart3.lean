/- Reading edition
Expresses the invariants g2 and g3 of a larger period lattice as corrections to the
original invariants using Weierstrass ℘ values at nonzero coset representatives.
-/

module
public import P.Consequences.W.WeierstrassInversePowerSumFormulasPart3
public import P.Consequences.E.EisensteinSumsOverSublatticesPart3

@[expose] public section

namespace ArithmeticResults

variable {L L' : PeriodPair} {s : Finset ℂ}

private lemma neg_coset_rep_not_mem_lattice (hs : NonzeroLatticeCosetRepresentatives L L' s) {t : ℂ} (ht : t ∈ s) :
    -t ∉ L.lattice := fun h ↦ (hs.2.1 t ht).2 (by simpa using neg_mem h)

theorem g2_eq_add_coset_sum (hs : NonzeroLatticeCosetRepresentatives L L' s) :
    L'.g₂ = L.g₂ + ∑ t ∈ s, (60 * L.weierstrassP t ^ 2 - 5 * L.g₂) := by
  have hsum : ∑ t ∈ s, L.sumInvPow (-t) 4 = ∑ t ∈ s, (L.weierstrassP t ^ 2 - L.g₂ / 12) :=
    Finset.sum_congr rfl fun t ht ↦ by
      rw [sum_inv_pow_four_eq L (neg_coset_rep_not_mem_lattice hs ht), L.weierstrassP_neg]
  rw [PeriodPair.g₂, eisensteinG_superlattice_decomposition hs (by norm_num), hsum, mul_add, Finset.mul_sum,
    PeriodPair.g₂]
  congr 1
  exact Finset.sum_congr rfl fun t _ ↦ by ring

theorem g3_eq_add_coset_sum (hs : NonzeroLatticeCosetRepresentatives L L' s) :
    L'.g₃ = L.g₃ + ∑ t ∈ s, (140 * L.weierstrassP t ^ 3 - 21 * L.g₂ * L.weierstrassP t -
      14 * L.g₃) := by
  have hsum : ∑ t ∈ s, L.sumInvPow (-t) 6 =
      ∑ t ∈ s, (L.weierstrassP t ^ 3 - 3 / 20 * L.g₂ * L.weierstrassP t - L.g₃ / 10) :=
    Finset.sum_congr rfl fun t ht ↦ by
      rw [sum_inv_pow_six_eq L (neg_coset_rep_not_mem_lattice hs ht), L.weierstrassP_neg]
  rw [PeriodPair.g₃, eisensteinG_superlattice_decomposition hs (by norm_num), hsum, mul_add, Finset.mul_sum,
    PeriodPair.g₃]
  congr 1
  exact Finset.sum_congr rfl fun t _ ↦ by ring

end ArithmeticResults
