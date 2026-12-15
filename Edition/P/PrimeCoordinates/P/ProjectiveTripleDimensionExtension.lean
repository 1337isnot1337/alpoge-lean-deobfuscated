/- Reading edition
Establishes existence of a target dimension theory and a submodule system homomorphism for
a mass-one projective triple extension at each positive tolerance.
-/

module

public import P.PrimeCoordinates.P.PointFiltrationSupportLimitSplit
import P.PrimeCoordinates.U.UltralimitFiltrationLimits

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace LocalModels Matrix
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]

theorem IsProjectiveTripleExtension.exists_dimension_map_of_unit_mass (hM : M.mass2 = 1) {L : OnePoint K → TriBits M} (hL : IsProjectiveTripleExtension p L)
    {ε : ℝ} (hε : 0 < ε) : ∃ (M' : FiniteRankModel.{0} K) (φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := M') (φ.app Unit A) = FiniteRankModel.size2 A) (L' : OnePoint K → TriBits M'),
      IsProjectiveTripleExtension p L' ∧ hasAtomlessProjectiveLaws p L' ∧ (∀ s, dist (L' (embed2 p s)) (FiniteRankModel.mapFiltration φ hφ (L (embed2 p s))) ≤ ε) ∧
      ∀ y, cancelsOnTriple L y → cancelsOnTriple L' (FiniteRankModel.mapFiltration φ hφ y) := by
  obtain ⟨i₀, hi⟩ := exists_pow_lt_of_lt_one hε
    (inv_lt_one_of_one_lt₀ ((Nat.one_lt_cast (α := ℝ)).2 (Fact.out : p.Prime).one_lt))
  have w := BinaryValuation.inversePowerScale_pos (p := p) i₀
  have h0 : BinaryValuation.powerScale p i₀ 0 < ε := by simpa [BinaryValuation.powerScale, inv_pow] using hi
  obtain ⟨M', φ, hφ, L', h⟩ := BinaryValuation.exists_dimension_preserving_extension (𝒰 := hyperfilter ℕ) (ρ := ⟨ε, hε.le⟩)
    (fun n => (BinaryValuation.exists_iterated_perturbation hM hL i₀ n).some) (fun n => show _ ≤ ε by linarith [w n])
    (fun n => ⟨_, mul_pos two_pos (w n), Eventually.filter_mono hyperfilter_le_cofinite <|
      Nat.cofinite_eq_atTop ▸ (eventually_ge_atTop n).mono fun _ =>
        BinaryValuation.iteratedLaw_interval_bound_of_le (w · |>.le) (BinaryValuation.twice_inversePowerScale_succ_le i₀)⟩) hM
  exact ⟨M', φ, hφ, L', h.1, h.2.1, fun _ => h.2.2.1 _, h.2.2.2⟩
end AuxiliaryTheory.PrimeCoordinates
