/- Reading edition
Proves the ε-uniform height bound statement from a theta height versus discriminant
hypothesis by choosing a suitable level and combining existing constants.
-/

import P.AdditionalResults.R.RootDiscriminantGrowthBound
import P.Periods.E.EpsilonUniformHeightStatement
import P.Periods.T.ThetaDiscriminantBoundConsequences

namespace PeriodLatticeRealization

open FieldOfDefinitionBounds NumberField Module AbelianVarietyArithmetic diagonalEqualizer diagonalEqualizer.stepFiber Jacobian2

theorem uniform_height_bound_of_theta_discriminant (h : ArithmeticCore.AbelianHeights2.thetaHeightDiscriminantBound) : uniformHeightBoundStatement := fun g ε hε => by
  obtain ⟨M, hM, hMBound, C, hC⟩ := exists_level_discriminant_estimate h g hε
  obtain ⟨Φ, hΦ⟩ := exists_root_discr_bound
  refine ⟨M, hM, hMBound, fun d m hm => ⟨torsionFieldDegreeBound (g + M + d + m), (g + ε) * Φ (torsionFieldDegreeBound (g + M + d + m)) +
    ((Finset.range (torsionFieldDegreeBound (g + M + d + m) + 1)).sup C : ℕ), ?_⟩⟩
  rintro K _ A S σ U t u Ω N hK rfl good x hxSpec hN ker exp
  obtain ⟨e, ε, _, _, X, ρ, b, rfl, -, q⟩ := period_data_of_normalized_exp (A := model5 A) (g := AbelianVarietyGalois.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ hxSpec hN hm ker exp
  obtain ⟨L, _, y, e, deg, le, hLeBound⟩ := exists_uniform_residue_field_bound (n := AbelianVarietyGalois.dim A + M + d + m)
    (hK.trans (by omega)) (by omega) hM (by omega) hMBound good (b.toLevelStructure hm q) (by omega) hm (by omega) fun _ => b.hasCompatibleGaloisLift hm q
  refine ⟨L, inferInstance, y, e, deg, ?_⟩
  rw [← mul_div_assoc, ← add_assoc, ← mul_add]
  refine (div_le_div_of_nonneg_right (hC L y) (Nat.cast_nonneg _)).trans ?_
  rw [add_div, mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (hΦ K L _ S le deg hLeBound) (by positivity))
    ((div_le_self (Nat.cast_nonneg _) (Nat.one_le_cast.2 finrank_pos)).trans
      (Nat.cast_le.2 (Finset.le_sup (Finset.mem_range_succ_iff.2 deg))))

end PeriodLatticeRealization
