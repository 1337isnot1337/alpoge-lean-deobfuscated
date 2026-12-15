/- Reading edition
Proves integrality of division-point x-coordinates and, for discriminant one, unit
estimates for coordinate differences, derivatives and the cubic derivative at two-torsion.
-/

module
public import P.Consequences.W.WeierstrassLawsOnDivisionLattices
public import P.Consequences.T.TorsionCoordinateValuations

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

private theorem mem_period_subgroup_iff {M : PeriodPair} {m : ℕ} {a : divisionLattice M m} :
    a ∈ periodSubgroup M m ↔ (a : ℂ) ∈ M.lattice :=
  Iff.rfl

private theorem nsmul_mem_period_subgroup (M : PeriodPair) (m : ℕ) (a : divisionLattice M m) :
    m • a ∈ periodSubgroup M m := by
  rw [mem_period_subgroup_iff]
  have h := a.2
  simp only [divisionLattice, AddSubgroup.mem_comap, AddMonoidHom.coe_mulLeft] at h
  simpa [nsmul_eq_mul] using h

private theorem valuation_discriminant_eq_one (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0)
    (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) (hΔ : latticeDiscriminant2 M = 1) :
    v ((⟨M.g₂, hg₂⟩ : K) ^ 3 - 27 * ⟨M.g₃, hg₃⟩ ^ 2) = 1 := by
  have : ((⟨M.g₂, hg₂⟩ : K) ^ 3 - 27 * ⟨M.g₃, hg₃⟩ ^ 2) = 1 := by
    apply Subtype.ext
    have hCast27 : ((27 : K) : ℂ) = 27 := by norm_cast
    simpa [latticeDiscriminant2, hCast27] using hΔ
  rw [this, map_one]

theorem division_point_x_valuation_le_one (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) (hv₂ : v ⟨M.g₂, hg₂⟩ ≤ 1) (hgThreeValLe : v ⟨M.g₃, hg₃⟩ ≤ 1)
    {m : ℕ} (hm : v (m : K) = 1)
    (hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
      M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K) {a : divisionLattice M m} (ha : (a : ℂ) ∉ M.lattice) :
    v (divisionPointX M K m a) ≤ 1 := by
  exact (division_points_coordinate_laws M K hK hg₂ hg₃).valuation_x_le_one_of_nsmul_mem v h2 hv₂ hgThreeValLe hm
    (mem_period_subgroup_iff.not.2 ha) (nsmul_mem_period_subgroup M m a)

theorem division_point_x_diff_is_unit (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) (hv₂ : v ⟨M.g₂, hg₂⟩ ≤ 1) (hgThreeValLe : v ⟨M.g₃, hg₃⟩ ≤ 1)
    (hΔ : latticeDiscriminant2 M = 1) {m : ℕ} (hm : v (m : K) = 1)
    (hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
      M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K) {a b : divisionLattice M m}
    (ha : (a : ℂ) ∉ M.lattice) (hb : (b : ℂ) ∉ M.lattice) (hab : (a : ℂ) - b ∉ M.lattice)
    (hab' : (a : ℂ) + b ∉ M.lattice) : v (divisionPointX M K m a - divisionPointX M K m b) = 1 := by
  refine (division_points_coordinate_laws M K hK hg₂ hg₃).valuation_sub_x_eq_one_of_torsion v h2 hv₂ hgThreeValLe
    (valuation_discriminant_eq_one M K v hg₂ hg₃ hΔ) hm (mem_period_subgroup_iff.not.2 ha)
    (mem_period_subgroup_iff.not.2 hb) (nsmul_mem_period_subgroup M m a) (nsmul_mem_period_subgroup M m b) ?_ ?_
  · rw [mem_period_subgroup_iff]; simpa using hab
  · rw [mem_period_subgroup_iff]; simpa using hab'

theorem division_point_y_is_unit (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) (hv₂ : v ⟨M.g₂, hg₂⟩ ≤ 1) (hgThreeValLe : v ⟨M.g₃, hg₃⟩ ≤ 1)
    (hΔ : latticeDiscriminant2 M = 1) {m : ℕ} (hm : v (m : K) = 1)
    (hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
      M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K) {a : divisionLattice M m} (ha : (a : ℂ) ∉ M.lattice)
    (hDouble4 : 2 * (a : ℂ) ∉ M.lattice) : v (divisionPointY M K m a) = 1 := by
  refine (division_points_coordinate_laws M K hK hg₂ hg₃).valuation_Y_eq_one v h2 hv₂ hgThreeValLe
    (valuation_discriminant_eq_one M K v hg₂ hg₃ hΔ) hm (mem_period_subgroup_iff.not.2 ha)
    (nsmul_mem_period_subgroup M m a) ?_
  rw [mem_period_subgroup_iff]; simpa [two_mul] using hDouble4

theorem two_torsion_cubic_deriv_is_unit (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) (hv₂ : v ⟨M.g₂, hg₂⟩ ≤ 1) (hgThreeValLe : v ⟨M.g₃, hg₃⟩ ≤ 1)
    (hΔ : latticeDiscriminant2 M = 1) {m : ℕ}
    (hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
      M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K) {a : divisionLattice M m}
    (ha : (a : ℂ) ∉ M.lattice) (hDouble4 : 2 * (a : ℂ) ∈ M.lattice) :
    v (12 * divisionPointX M K m a ^ 2 - ⟨M.g₂, hg₂⟩) = 1 := by
  refine (division_points_coordinate_laws M K hK hg₂ hg₃).valuation_deriv_term_eq_one v h2 hv₂ hgThreeValLe
    (valuation_discriminant_eq_one M K v hg₂ hg₃ hΔ) (mem_period_subgroup_iff.not.2 ha) ?_
  rw [mem_period_subgroup_iff]; simpa [two_mul] using hDouble4

end ArithmeticResults.DegreeTheory
