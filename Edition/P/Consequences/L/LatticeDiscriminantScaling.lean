/- Reading edition
Constructs the period pair divided by c and shows its Eisenstein sums scale by cⁿ, so the
lattice discriminant of the scaled lattice equals c¹² times the original.
-/

module

public import P.Consequences.W.WeierstrassPeriodsAndTorsionProducts

@[expose] public section

namespace ArithmeticResults

private noncomputable def scaledPeriodPair3 (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) : PeriodPair where
  ω₁ := L.ω₁ / c
  ω₂ := L.ω₂ / c
  indep := LinearIndependent.pair_iff.mpr fun s t h ↦
    LinearIndependent.pair_iff.mp L.indep s t <| by
      rwa [← smul_div_assoc, ← smul_div_assoc, ← add_div, div_eq_zero_iff, or_iff_left hc]
        at h

private lemma mem_scaledPeriodPair_lattice {L : PeriodPair} {c : ℂ} (hc : c ≠ 0) {z : ℂ} :
    z ∈ (scaledPeriodPair3 L hc).lattice ↔ c * z ∈ L.lattice := by
  simp only [PeriodPair.mem_lattice, scaledPeriodPair3]
  refine exists₂_congr fun m n ↦ ?_
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hc, mul_comm z]

private lemma scaledPeriodPair_eisenstein2 (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) (n : ℕ) :
    (scaledPeriodPair3 L hc).G n = c ^ n * L.G n := by
  let e : L.lattice ≃ (scaledPeriodPair3 L hc).lattice :=
    { toFun l := ⟨l / c, (mem_scaledPeriodPair_lattice hc).mpr <| by
        rw [mul_div_cancel₀ _ hc]; exact l.2⟩
      invFun l := ⟨c * l, (mem_scaledPeriodPair_lattice hc).mp l.2⟩
      left_inv l := Subtype.ext <| mul_div_cancel₀ _ hc
      right_inv l := Subtype.ext <| mul_div_cancel_left₀ _ hc }
  rw [PeriodPair.G, PeriodPair.G, ← e.tsum_eq, ← tsum_mul_left]
  congr with l
  change ((l / c : ℂ) ^ n)⁻¹ = c ^ n * ((l : ℂ) ^ n)⁻¹
  rw [div_pow, inv_div, div_eq_mul_inv]

theorem lattice_discriminant_scaling : LatticeDiscriminantScaling := by
  intro L c hc
  refine ⟨scaledPeriodPair3 L hc, fun z ↦ mem_scaledPeriodPair_lattice hc, ?_⟩
  simp only [latticeDiscriminant2, PeriodPair.g₂, PeriodPair.g₃, scaledPeriodPair_eisenstein2]
  ring

end ArithmeticResults
