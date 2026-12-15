/- Reading edition
Shows that an integral model of a curve with nonzero discriminant has nonzero discriminant
itself, then transfers the supplied modular bound to local conductor data through imported
Ogg values.
-/

module

public import P.Consequences.T.TateReductionAndConductorSpecifications

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open WeierstrassCurve

private theorem model_disc_ne_zero {p : ℕ} [Fact p.Prime] {E : WeierstrassCurve ℚ_[p]}
    {W : WeierstrassCurve ℤ_[p]} (hE : E.Δ ≠ 0) (hW : IsModelOf2 W E) : W.Δ ≠ 0 := by
  obtain ⟨C, hC⟩ := hW
  have h := congrArg WeierstrassCurve.Δ hC
  rw [variableChange_Δ, baseChange, map_Δ] at h
  intro h0
  rw [h0, map_zero] at h
  exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hE h

theorem local_conductor_via_ogg : OggConclusionFromTateBounds := by
  intro hUniqueness hModular p _ E hE W κ hW hκ
  have hbound := hModular p W κ (model_disc_ne_zero hE hW) hκ
  have hSetEq5 : importedOggValues E = {W.Δ.valuation + 1 - κ.componentCount2} := by
    ext f
    refine ⟨?_, fun hf => ⟨W, κ, hW, hκ, by rw [Set.mem_singleton_iff.mp hf]; omega⟩⟩
    rintro ⟨W', κ', hW', hκ', hf⟩
    obtain ⟨rfl, hWitness⟩ := hUniqueness p E hE W W' κ κ' hW hW' hκ hκ'
    rw [Set.mem_singleton_iff]
    omega
  rw [importedConductorExponent, hSetEq5, csInf_singleton]
  omega

end ArithmeticResults.ConductorCount2
