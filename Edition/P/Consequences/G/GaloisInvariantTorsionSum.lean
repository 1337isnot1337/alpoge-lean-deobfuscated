/- Reading edition
Shows unit matrices stabilizing a line scale its generator, so sums over the line are
invariant, deducing that a sum of 6℘² − g2/2 over a torsion line lies in the field.
-/

module
public import P.Consequences.I.IsogenyEstimateStatements

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.IsogenyEstimate

open StatementData Matrix
open scoped Classical

namespace GaloisInvariantSumAlgebraic

theorem eigenvector_of_stabilizer_unit {p : ℕ} [Fact p.Prime] {ν : Fin 2 → ZMod p}
    {g : Matrix (Fin 2) (Fin 2) (ZMod p)} (hν : ν ≠ 0) (hg : g ∈ rowLineStabilizer ν) (hu : IsUnit g) :
    ∃ c : ZMod p, c ≠ 0 ∧ ν ᵥ* g = c • ν := by
  obtain ⟨c, hc⟩ := hg
  refine ⟨c, ?_, hc⟩
  rintro rfl
  obtain ⟨w, rfl⟩ := hu
  apply hν
  have h0 : ν ᵥ* (w * w⁻¹ : (Matrix (Fin 2) (Fin 2) (ZMod p))ˣ).val = 0 := by
    rw [Units.val_mul, ← Matrix.vecMul_vecMul, hc, zero_smul, Matrix.zero_vecMul]
  simpa using h0

theorem sum_smul_line_invariant {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommMonoid M] (ν : Fin 2 → ZMod p)
    (c : ZMod p) (hc : c ≠ 0) (f : (Fin 2 → ZMod p) → M) :
    ∑ t : ZMod p, f (t • c • ν) = ∑ t : ZMod p, f (t • ν) := by
  refine Fintype.sum_equiv (Equiv.mulRight₀ c hc) _ _ fun t => ?_
  simp [smul_smul]

end GaloisInvariantSumAlgebraic

open GaloisInvariantSumAlgebraic in
theorem galois_invariant_sum_algebraic_holds : GaloisInvariantSumAlgebraic := by
  intro p _ L j Λ ν h hν hG
  obtain ⟨-, -, ⟨u, -, hu, -⟩, x, y, hxy, hσ⟩ := hG
  set s : AlgebraicNumbers2 := ∑ t : ZMod p, (6 * x h (t • ν) ^ 2 - (u : AlgebraicNumbers2) / 2) with hsDef2
  have hs : s ∈ L := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup L, IntermediateField.mem_fixedField_iff]
    intro σ hLAux5
    obtain ⟨g, hgA, hgu, hg⟩ := hσ σ hLAux5
    obtain ⟨c, hc, hNuEquivariant⟩ := eigenvector_of_stabilizer_unit hν hgA hgu
    have hSigmaBound : σ (u : AlgebraicNumbers2) = u := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hLAux5 _ u.2
    have hSigmaEq2 : ∀ t : ZMod p, σ (x h (t • ν)) = x h (t • c • ν) := fun t => by
      rw [(hg h _).1, Matrix.smul_vecMul, hNuEquivariant]
    simp only [hsDef2, map_sum, map_sub, map_mul, map_pow, map_div₀, map_ofNat, hSigmaBound, hSigmaEq2]
    exact sum_smul_line_invariant ν c hc fun a => 6 * x h a ^ 2 - (u : AlgebraicNumbers2) / 2
  refine ⟨⟨s, hs⟩, ?_⟩
  simp only [hsDef2]
  push_cast
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [(hxy h _).1, hu]
  rfl

end ArithmeticResults.EllipticTorsionTheory.IsogenyEstimate
