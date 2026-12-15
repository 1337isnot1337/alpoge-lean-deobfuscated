/- Reading edition
For a generated subspace and a nonzero algebraic integer, the local defect at ℓ equals the
ℓ-adic valuation of its norm times the dimension.
-/

module
public import P.AuxiliaryBounds.S.ScalarRegulatorTauBound
public import P.ZeroEstimates.L.LogAdditiveNormIdentification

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

theorem valuation_eq_of_generated (hb : ∀ j, b j = (ω j : L)) (deg : DegreeTheory A) (ℓ : Nat.Primes) (S : DimensionMeasure.W.M.Sub κ)
    (hS : DimensionMeasure.W.Generated S) (a : 𝓞 L) (ha : a ≠ 0) :
    DimensionMeasure.scalarDefect ω ℓ a S = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ≥0∞) * ENNReal.ofReal (FiniteRankModel.size2 S) := by
  classical
  haveI : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  have hLogEllPos : 0 < Real.log (ℓ : ℕ) := Real.log_pos (by exact_mod_cast ℓ.2.one_lt)
  have hlg : 0 ≤ FiniteRankModel.size2 S := FiniteRankModel.dim_nonneg S
  have hd : (Module.finrank ℚ L : ℝ) = Fintype.card D := by
    rw [Module.finrank_eq_card_basis b]
  have hCardDPos : (0 : ℝ) < Fintype.card D := by
    rw [← hd]; exact_mod_cast Module.finrank_pos
  obtain ⟨C, hC⟩ := DimensionMeasure.height_bound_of_scalar ω hb deg S hS
  set χ : 𝓞 L → ℝ := fun x => Real.log (ℓ : ℕ) * (DimensionMeasure.scalarDefect ω ℓ x S).toReal with hChiDef
  have hχ : IsLogAdditive χ := by
    intro x y hx hy
    simp only [hChiDef]
    rw [DimensionMeasure.scalarDefect_mul ω hb ℓ x y hx hy S,
      ENNReal.toReal_add (DimensionMeasure.scalarDefect_ne_top ω hb ℓ x hx S) (DimensionMeasure.scalarDefect_ne_top ω hb ℓ y hy S)]
    ring
  have hnn : ∀ x : 𝓞 L, x ≠ 0 → 0 ≤ χ x := fun x _ =>
    mul_nonneg hLogEllPos.le ENNReal.toReal_nonneg
  have hChiLeLogHouse : ∀ x : 𝓞 L, x ≠ 0 →
      χ x ≤ (Fintype.card D * FiniteRankModel.size2 S) * Real.log (NumberField.house (x : L)) + C := by
    intro x hx
    have hw : A.Generated (DimensionMeasure.e κ S) := DimensionMeasure.generated_e S hS
    have hs := deg.summable (reg2 ω (x • (1 : Matrix κ κ (𝓞 L)))) (DimensionMeasure.e κ S) hw
    have hsum := A.summable_log_mul_localDefect hs
    have hle : Real.log (ℓ : ℕ) * A.localDefect ℓ (reg2 ω (x • (1 : Matrix κ κ (𝓞 L)))) (DimensionMeasure.e κ S) ≤
        A.tau2 (reg2 ω (x • (1 : Matrix κ κ (𝓞 L)))) (DimensionMeasure.e κ S) :=
      hsum.le_tsum ℓ (fun j _ => mul_nonneg (Real.log_nonneg (by exact_mod_cast j.2.one_lt.le))
        (by rw [A.localDefect_eq_toReal]; exact ENNReal.toReal_nonneg))
    have h1 : χ x = Real.log (ℓ : ℕ) * A.localDefect ℓ (reg2 ω (x • (1 : Matrix κ κ (𝓞 L)))) (DimensionMeasure.e κ S) := by
      simp only [hChiDef]; rw [A.localDefect_eq_toReal]; rfl
    rw [h1]
    exact hle.trans (hC x hx)
  have hint : ∀ q : ℤ, q ≠ 0 →
      χ (q : 𝓞 L) = (Fintype.card D * FiniteRankModel.size2 S) * (padicValInt ℓ q : ℝ) * Real.log (ℓ : ℕ) := by
    intro q hq
    simp only [hChiDef]
    rw [DimensionMeasure.scalarDefect_intCast ω ℓ q hq S, ENNReal.toReal_ofReal (by positivity)]
    ring
  have key := hχ.eq_const_mul_padicVal_norm (ℓ := (ℓ : ℕ)) hnn hChiLeLogHouse hint a ha
  simp only [hChiDef] at key
  rw [hd] at key
  have hT : (DimensionMeasure.scalarDefect ω ℓ a S).toReal =
      (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) * FiniteRankModel.size2 S := by
    have h2 : Real.log (ℓ : ℕ) * (DimensionMeasure.scalarDefect ω ℓ a S).toReal =
        Real.log (ℓ : ℕ) * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) * FiniteRankModel.size2 S) := by
      rw [key]; field_simp
    exact mul_left_cancel₀ hLogEllPos.ne' h2
  rw [← ENNReal.ofReal_toReal (DimensionMeasure.scalarDefect_ne_top ω hb ℓ a ha S), hT,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

end ScalarExtensionData2

end ZeroEstimates.Field
