/- Reading edition
For a generated subspace, bounds the tau invariant of the regulator of a nonzero scalar
matrix by degree times dimension times the log house of the scalar, up to a constant.
-/

module
public import P.AuxiliaryBounds.S.ScalarMatrixLocalDefect
public import P.AuxiliaryBounds.S.ScalarExtensionOfSubmoduleSystems
public import P.ZeroEstimates.I.IntegralBasisHouseBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory NumberField

namespace ScalarExtensionData2
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : ArithmeticModel} (DimensionMeasure : ScalarExtensionData2 L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem height_bound_of_scalar (hb : ∀ j, b j = (ω j : L)) (deg : DegreeTheory A) (S : DimensionMeasure.W.M.Sub κ) (hS : DimensionMeasure.W.Generated S) :
    ∃ C : ℝ, ∀ a : 𝓞 L, a ≠ 0 →
      A.tau2 (reg2 ω (a • (1 : Matrix κ κ (𝓞 L)))) (DimensionMeasure.e κ S) ≤
        (Fintype.card D * FiniteRankModel.size2 S) * Real.log (NumberField.house (a : L)) + C := by
  classical
  obtain ⟨c₀, hc₀, hrep⟩ := exists_basis_coord_le_mul_house ω
  set H : ℝ := ∑ j, house ((ω j : 𝓞 L) : L)
  have hHNonneg : 0 ≤ H := Finset.sum_nonneg fun j _ => house_nonneg _
  set M : ℝ := c₀ * (H + 1) with hM
  have hlg : 0 ≤ (Fintype.card D : ℝ) * FiniteRankModel.size2 S := mul_nonneg (Nat.cast_nonneg _) (FiniteRankModel.dim_nonneg S)
  refine ⟨(Fintype.card D * FiniteRankModel.size2 S) * Real.log M +
      Fintype.card (κ × D) * Real.log (1 + Fintype.card (κ × D)), fun a ha => ?_⟩
  set g := reg2 ω (a • (1 : Matrix κ κ (𝓞 L)))
  have hinj : Function.Injective g.mulVec := by
    refine reg_mulVec_injective ω ?_
    intro v w hvw
    have h1 : (a • (1 : Matrix κ κ (𝓞 L))).mulVec v = a • v := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 : (a • (1 : Matrix κ κ (𝓞 L))).mulVec w = a • w := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [h1, h2] at hvw
    exact smul_right_injective _ ha hvw
  have hDeg := deg.commutant_bound_of_pow_sub g (DimensionMeasure.e κ S) (DimensionMeasure.generated_e S hS) hinj
  rw [DimensionMeasure.commutant_scalar_eq ω hb a ha S] at hDeg
  have hHeightBound : A.tau2 g (DimensionMeasure.e κ S) ≤ FiniteRankModel.size2 (DimensionMeasure.e κ S) * Real.log (matrixHeight g) + logRowSupport g := by
    linarith only [hDeg]
  rw [DimensionMeasure.eqMap] at hHeightBound
  have hCardLogBound : logRowSupport g ≤ Fintype.card (κ × D) * Real.log (1 + Fintype.card (κ × D)) := by
    unfold logRowSupport
    calc _ ≤ ∑ _k : κ × D, Real.log (1 + Fintype.card (κ × D)) := by
          refine Finset.sum_le_sum fun k _ => Real.log_le_log (by positivity) ?_
          have : ((Finset.univ.filter fun i => g k i ≠ 0).card : ℝ) ≤ Fintype.card (κ × D) := by
            exact_mod_cast Finset.card_filter_le _ _
          linarith
      _ = _ := by simp
  have hOneLeC0House : 1 ≤ c₀ * house (a : L) := by
    have hr : ω.repr a ≠ 0 := by simpa using ha
    obtain ⟨j, hj⟩ : ∃ j, ω.repr a j ≠ 0 := by
      by_contra h
      push_neg at h
      exact hr (Finsupp.ext h)
    calc (1 : ℝ) ≤ |(ω.repr a j : ℝ)| := by
          rw [← Int.cast_abs]
          exact_mod_cast Int.one_le_abs hj
      _ ≤ c₀ * house (a : L) := hrep a j
  have ha0 : 0 ≤ house (a : L) := house_nonneg _
  have hOneLeMHouse : 1 ≤ M * house (a : L) := by
    have : c₀ * house (a : L) ≤ M * house (a : L) := by
      rw [hM]
      apply mul_le_mul_of_nonneg_right _ ha0
      nlinarith
    linarith
  have hCoeffBound : ∀ p q, |((g p q : ℤ) : ℝ)| ≤ M * house (a : L) := by
    intro p q
    have hx : house ((((a • (1 : Matrix κ κ (𝓞 L))) p.1 q.1 : 𝓞 L)) : L) ≤ house (a : L) := by
      by_cases h : p.1 = q.1
      · simp [h]
      · have h0 : house (0 : L) = 0 := by
          have := (house_intCast (0 : ℤ) : house ((0 : ℤ) : L) = _)
          simpa using this
        simpa [Matrix.one_apply_ne h, h0] using ha0
    have hHouseLe : house ((ω q.2 : 𝓞 L) : L) ≤ H :=
      Finset.single_le_sum (f := fun j => house ((ω j : 𝓞 L) : L)) (fun j _ => house_nonneg _)
        (Finset.mem_univ q.2)
    calc |((g p q : ℤ) : ℝ)|
        ≤ c₀ * house ((((a • (1 : Matrix κ κ (𝓞 L))) p.1 q.1 * ω q.2 : 𝓞 L)) : L) := hrep _ _
      _ ≤ c₀ * (house (a : L) * H) := by
          apply mul_le_mul_of_nonneg_left _ hc₀
          push_cast
          exact (house_mul_le _ _).trans (mul_le_mul hx hHouseLe (house_nonneg _) ha0)
      _ ≤ M * house (a : L) := by
          rw [hM]
          nlinarith [mul_nonneg hc₀ ha0]
  have hsup : (matrixHeight g : ℝ) ≤ M * house (a : L) := by
    have : matrixHeight g ≤ ⌊M * house (a : L)⌋₊ := by
      unfold matrixHeight
      refine Finset.sup_le fun p _ => Nat.le_floor ?_
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact hCoeffBound p.1 p.2
    exact (Nat.cast_le.2 this).trans (Nat.floor_le (by linarith))
  have hLogLe : Real.log (matrixHeight g) ≤ Real.log M + Real.log (house (a : L)) := by
    have hMNeZero : M ≠ 0 := by
      rintro h
      rw [h, zero_mul] at hOneLeMHouse
      linarith
    have hHouseNeZero : house (a : L) ≠ 0 := by
      rintro h
      rw [h, mul_zero] at hOneLeMHouse
      linarith
    rw [← Real.log_mul hMNeZero hHouseNeZero]
    rcases (Nat.cast_nonneg (matrixHeight g) : (0 : ℝ) ≤ _).eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero]
      exact Real.log_nonneg hOneLeMHouse
    · exact Real.log_le_log hpos hsup
  calc A.tau2 g (DimensionMeasure.e κ S)
      ≤ (Fintype.card D * FiniteRankModel.size2 S) * Real.log (matrixHeight g) + logRowSupport g := hHeightBound
    _ ≤ (Fintype.card D * FiniteRankModel.size2 S) * (Real.log M + Real.log (house (a : L))) +
          Fintype.card (κ × D) * Real.log (1 + Fintype.card (κ × D)) :=
        add_le_add (mul_le_mul_of_nonneg_left hLogLe hlg) hCardLogBound
    _ = _ := by ring

end ScalarExtensionData2

end ZeroEstimates.Field
