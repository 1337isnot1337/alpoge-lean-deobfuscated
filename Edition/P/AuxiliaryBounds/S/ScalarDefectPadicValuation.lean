/- Reading edition
Computes the scalar defect of a nonzero algebraic integer at a prime as the ℓ-adic
valuation of its norm times the dimension of the subobject.
-/

module
public import P.AuxiliaryBounds.L.LocalDefectOfScalar
public import P.AuxiliaryBounds.S.ScalarExtensionOfSubmoduleSystems

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory

namespace ScalarExtensionData2
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : ArithmeticModel} (DimensionMeasure : ScalarExtensionData2 L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem valuation_eq_padicVal_norm_mul_dim (hb : ∀ j, b j = (ω j : L)) (deg : DegreeTheory A) (ℓ : Nat.Primes) (S : DimensionMeasure.W.M.Sub κ)
    (a : 𝓞 L) (ha : a ≠ 0) :
    DimensionMeasure.scalarDefect ω ℓ a S = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ≥0∞) * ENNReal.ofReal (FiniteRankModel.size2 S) := by
  set N : ℕ := padicValInt ℓ (Algebra.norm ℤ a) with hN
  have hfin := DimensionMeasure.scalarDefect_ne_top ω hb ℓ a ha S
  have hSubspaceBound : ∀ S' : DimensionMeasure.W.M.Sub κ, DimensionMeasure.W.Generated S' →
      (DimensionMeasure.scalarDefect ω ℓ a S').toReal = (N : ℝ) * FiniteRankModel.size2 S' := by
    intro S' hS'
    rw [DimensionMeasure.valuation_eq_of_generated ω hb deg ℓ S' hS' a ha, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (FiniteRankModel.dim_nonneg _)]
  have hlg : ∀ S' : DimensionMeasure.W.M.Sub κ, |FiniteRankModel.size2 S - FiniteRankModel.size2 S'| ≤ ValuedLattice.dist2 S S' := by
    intro S'
    have h := ValuedLattice.abs_val_sub_le_valDist S S'
    simpa only [FiniteRankModel.val_eq_dim] using h
  have hNCastNonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card D := Nat.cast_nonneg _
  set C : ℝ := (N : ℝ) * Fintype.card D + N + 1 with hC
  have hCPos : 0 < C := by positivity
  have key : (DimensionMeasure.scalarDefect ω ℓ a S).toReal = (N : ℝ) * FiniteRankModel.size2 S := by
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨S', hS', hdist⟩ := DimensionMeasure.exists_generated_dist_lt2 S (ε / C) (div_pos hε hCPos)
    have h1 := DimensionMeasure.scalarDefect_lipschitz_dist ω hb ℓ a ha S S'
    have h2 := hlg S'
    have h3 := hSubspaceBound S' hS'
    have hDistNonneg : 0 ≤ ValuedLattice.dist2 S S' := ValuedLattice.valDist_nonneg _ _
    have hCDistLeEps : C * ValuedLattice.dist2 S S' ≤ ε := by
      have := (lt_div_iff₀ hCPos).1 hdist
      nlinarith
    rw [Real.dist_eq]
    have h4 : |(N : ℝ) * FiniteRankModel.size2 S' - (N : ℝ) * FiniteRankModel.size2 S| ≤ (N : ℝ) * ValuedLattice.dist2 S S' := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hNCastNonneg, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left h2 hNCastNonneg
    calc |(DimensionMeasure.scalarDefect ω ℓ a S).toReal - (N : ℝ) * FiniteRankModel.size2 S|
        = |((DimensionMeasure.scalarDefect ω ℓ a S).toReal - (DimensionMeasure.scalarDefect ω ℓ a S').toReal) +
            ((N : ℝ) * FiniteRankModel.size2 S' - (N : ℝ) * FiniteRankModel.size2 S)| := by rw [h3]; ring_nf
      _ ≤ |(DimensionMeasure.scalarDefect ω ℓ a S).toReal - (DimensionMeasure.scalarDefect ω ℓ a S').toReal| +
            |(N : ℝ) * FiniteRankModel.size2 S' - (N : ℝ) * FiniteRankModel.size2 S| := abs_add_le _ _
      _ ≤ (N : ℝ) * Fintype.card D * ValuedLattice.dist2 S S' + (N : ℝ) * ValuedLattice.dist2 S S' := add_le_add h1 h4
      _ ≤ C * ValuedLattice.dist2 S S' := by rw [hC]; nlinarith
      _ ≤ ε := hCDistLeEps
  rw [← ENNReal.ofReal_toReal hfin, key, ENNReal.ofReal_mul hNCastNonneg, ENNReal.ofReal_natCast]

end ScalarExtensionData2

end ZeroEstimates.Field
