/- Reading edition
Reindexes lattice sums under multiplication by a nonzero complex scalar to derive scaling
formulas for the Weierstrass ℘ function and invariants g2 and g3.
-/

module
public import P.Consequences.S.ShiftedQExpansionsAndTorsionSeriesPart3

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private noncomputable def latticeEquivOfScale (L L' : PeriodPair) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ x : ℂ, x ∈ L'.lattice ↔ c * x ∈ L.lattice) : L'.lattice ≃ L.lattice where
  toFun l := ⟨c * l, (h l).mp l.2⟩
  invFun l := ⟨c⁻¹ * l, (h _).mpr (by rw [mul_inv_cancel_left₀ hc]; exact l.2)⟩
  left_inv l := Subtype.ext (inv_mul_cancel_left₀ hc _)
  right_inv l := Subtype.ext (mul_inv_cancel_left₀ hc _)

private lemma rescale_equiv_symm_apply (L L' : PeriodPair) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ x : ℂ, x ∈ L'.lattice ↔ c * x ∈ L.lattice) (l : L.lattice) :
    ((latticeEquivOfScale L L' hc h).symm l : ℂ) = c⁻¹ * l := rfl

private lemma lattice_g_rescale (L L' : PeriodPair) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ x : ℂ, x ∈ L'.lattice ↔ c * x ∈ L.lattice) (n : ℕ) : L'.G n = c ^ n * L.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (latticeEquivOfScale L L' hc h).symm.tsum_eq, ← tsum_mul_left]
  congr with l
  rw [rescale_equiv_symm_apply, mul_pow, mul_inv, inv_pow, inv_inv]

private lemma weierstrass_p_rescale (L L' : PeriodPair) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ x : ℂ, x ∈ L'.lattice ↔ c * x ∈ L.lattice) (z : ℂ) :
    L'.weierstrassP z = c ^ 2 * L.weierstrassP (c * z) := by
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP,
    ← (latticeEquivOfScale L L' hc h).symm.tsum_eq, ← tsum_mul_left]
  congr with l
  rw [rescale_equiv_symm_apply]
  have hz : z - c⁻¹ * (l : ℂ) = c⁻¹ * (c * z - l) := by
    rw [mul_sub, inv_mul_cancel_left₀ hc]
  rw [hz]
  simp only [one_div, mul_pow, mul_inv, inv_pow, inv_inv]
  ring

theorem weierstrass_rescaling_identities (L L' : PeriodPair) (c : ℂ) (hc : c ≠ 0)
    (h : ∀ x : ℂ, x ∈ L'.lattice ↔ c * x ∈ L.lattice) :
    (∀ z : ℂ, L'.weierstrassP z = c ^ 2 * L.weierstrassP (c * z)) ∧
      L'.g₂ = c ^ 4 * L.g₂ ∧ L'.g₃ = c ^ 6 * L.g₃ := by
  refine ⟨weierstrass_p_rescale L L' hc h, ?_, ?_⟩
  · rw [PeriodPair.g₂, PeriodPair.g₂, lattice_g_rescale L L' hc h]
    ring
  · rw [PeriodPair.g₃, PeriodPair.g₃, lattice_g_rescale L L' hc h]
    ring

end ArithmeticResults
