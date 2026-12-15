/- Reading edition
Divides both periods by a nonzero complex number and derives the corresponding scaling
laws for lattice sums, g2, g3, ℘ and its derivative.
-/

module
public import P.Consequences.W.WeierstrassPointConstructionAndMapPart3

@[expose] public section

namespace ArithmeticResults

private noncomputable def divPeriodPair (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) : PeriodPair where
  ω₁ := L.ω₁ / c
  ω₂ := L.ω₂ / c
  indep := LinearIndependent.pair_iff.mpr fun s t h ↦
    LinearIndependent.pair_iff.mp L.indep s t <| by
      rwa [← smul_div_assoc, ← smul_div_assoc, ← add_div, div_eq_zero_iff, or_iff_left hc]
        at h

private lemma mem_div_lattice_iff {L : PeriodPair} {c : ℂ} (hc : c ≠ 0) {z : ℂ} :
    z ∈ (divPeriodPair L hc).lattice ↔ c * z ∈ L.lattice := by
  simp only [PeriodPair.mem_lattice, divPeriodPair]
  refine exists₂_congr fun m n ↦ ?_
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hc, mul_comm z]

private noncomputable def divLatticeEquiv (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) :
    L.lattice ≃ (divPeriodPair L hc).lattice where
  toFun l := ⟨l / c, (mem_div_lattice_iff hc).mpr <| by
    rw [mul_div_cancel₀ _ hc]; exact l.2⟩
  invFun l := ⟨c * l, (mem_div_lattice_iff hc).mp l.2⟩
  left_inv l := Subtype.ext <| mul_div_cancel₀ _ hc
  right_inv l := Subtype.ext <| mul_div_cancel_left₀ _ hc

private lemma divLatticeEquiv_apply (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) (l : L.lattice) :
    ((divLatticeEquiv L hc l : ℂ)) = l / c := rfl

private lemma divPeriodPair_G (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) (n : ℕ) :
    (divPeriodPair L hc).G n = c ^ n * L.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (divLatticeEquiv L hc).tsum_eq, ← tsum_mul_left]
  congr with l
  rw [divLatticeEquiv_apply, div_pow, inv_div, div_eq_mul_inv]

private lemma divPeriodPair_weierstrassP (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    (divPeriodPair L hc).weierstrassP z = c ^ 2 * L.weierstrassP (c * z) := by
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP, ← (divLatticeEquiv L hc).tsum_eq,
    ← tsum_mul_left]
  congr with l
  rw [divLatticeEquiv_apply]
  have h : z - (l : ℂ) / c = (c * z - l) / c := by field_simp
  rw [h, div_pow, div_pow, one_div_div, one_div_div, mul_sub, div_eq_mul_one_div (c ^ 2),
    div_eq_mul_one_div (c ^ 2) ((l : ℂ) ^ 2)]

private lemma divPeriodPair_derivWeierstrassP (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    (divPeriodPair L hc).derivWeierstrassP z = c ^ 3 * L.derivWeierstrassP (c * z) := by
  rw [PeriodPair.derivWeierstrassP, PeriodPair.derivWeierstrassP,
    ← (divLatticeEquiv L hc).tsum_eq, mul_neg, ← tsum_mul_left]
  congr 1
  congr with l
  rw [divLatticeEquiv_apply]
  have h : z - (l : ℂ) / c = (c * z - l) / c := by field_simp
  rw [h, div_pow, div_div_eq_mul_div, mul_comm 2, mul_div_assoc]

theorem exists_rescaled_period_pair (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) :
    ∃ L' : PeriodPair, (∀ z, z ∈ L'.lattice ↔ c * z ∈ L.lattice) ∧ L'.g₂ = c ^ 4 * L.g₂ ∧
      L'.g₃ = c ^ 6 * L.g₃ ∧ ∀ z, L'.weierstrassP z = c ^ 2 * L.weierstrassP (c * z) ∧
        L'.derivWeierstrassP z = c ^ 3 * L.derivWeierstrassP (c * z) := by
  refine ⟨divPeriodPair L hc, fun z ↦ mem_div_lattice_iff hc, ?_, ?_,
    fun z ↦ ⟨divPeriodPair_weierstrassP L hc z, divPeriodPair_derivWeierstrassP L hc z⟩⟩
  · rw [PeriodPair.g₂, PeriodPair.g₂, divPeriodPair_G]
    ring
  · rw [PeriodPair.g₃, PeriodPair.g₃, divPeriodPair_G]
    ring

end ArithmeticResults
