/- Reading edition
Shows that a top-degree differential form satisfying the lattice condition equals a scalar
times an integral multiple of the wedge of the basis differentials.
-/

module
public import P.AbelianHeights.P.PlaceOrderArithmetic

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Neron2.faltingsComparisonAssembly

theorem log_lattice_form_factor : LogLatticeFormFactor := by
  intro L K _ _ _ g O T hTFinite hOSub c ω ⟨n, a, u, ha, hω⟩
  classical
  have hUnitRep : ∀ v : Kˣ, ∃ b : Fin g → K, (∀ i, b i ∈ O) ∧
      (v : K)⁻¹ • KaehlerDifferential.D L K (v : K) = ∑ i, b i • KaehlerDifferential.D L K (T i) := by
    intro v
    obtain ⟨c₀, hc₀, h1, h2⟩ := hOSub v v.ne_zero
    obtain ⟨b, hb, hD⟩ := hTFinite _ h1
    refine ⟨fun i => algebraMap L K c₀ / v * b i, fun i => mul_mem h2 (hb i), ?_⟩
    have hvFactor : (v : K) = algebraMap L K c₀ * ((v : K) / algebraMap L K c₀) := (mul_div_cancel₀ _ hc₀).symm
    have hDFactor : KaehlerDifferential.D L K (v : K) =
        algebraMap L K c₀ • KaehlerDifferential.D L K ((v : K) / algebraMap L K c₀) := by
      conv_lhs => rw [hvFactor]
      rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero]
    rw [hDFactor, hD, smul_smul, Finset.smul_sum]
    simp only [smul_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [div_eq_mul_inv, mul_comm (algebraMap L K c₀)]
  choose B hB hBEq using fun j i => hUnitRep (u j i)
  have hDetMem : ∀ j, (Matrix.of (B j)).det ∈ O := by
    intro j
    rw [Matrix.det_apply]
    exact sum_mem fun σ _ => by
      rw [Units.smul_def]
      exact zsmul_mem (prod_mem fun i _ => hB j (σ i) i) _
  refine ⟨∑ j, a j * (Matrix.of (B j)).det, sum_mem fun j _ => mul_mem (ha j) (hDetMem j), ?_⟩
  rw [hω]
  congr 1
  simp_rw [hBEq, iMulti_linear_combination_eq_det_smul, smul_smul, Finset.sum_smul]

end ArithmeticCore.AbelianHeights2.Neron2.faltingsComparisonAssembly
