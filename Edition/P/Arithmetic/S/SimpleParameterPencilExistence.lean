/- Reading edition
Defines a predicate for basepoint-free divisor-space section pairs whose ratio is
transcendental with simple orders and prescribed residue values on a finite set, and
proves existence for generic scalars under a degree bound.
-/

import P.Arithmetic.C.CutOutDivisorsAndSectionPairs
import P.Arithmetic.S.SectionPairRatioValuations
import P.Arithmetic.G.GenericShiftsHaveSimpleZeros

noncomputable section
namespace ArithmeticCore.Pipeline.NodalParameterChange
open coordinateData.V

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed k] [CharZero k] [hasGraphSizeBound k F]

def IsAdaptedSectionPair (E : Divisor3 k F) (S : Finset (Place2 k F)) (τ : Place2 k F → F) (α β : k) (z₀ z₁ : F) : Prop :=
  z₀ ∈ combinedStageValue E ∧ z₁ ∈ combinedStageValue E ∧ z₀ ≠ 0 ∧ (∀ P, P.1 z₀ = WithZero.exp (E P) ∨ P.1 z₁ = WithZero.exp (E P)) ∧
  (∀ P ∈ S, P.ev (z₀ / τ P) = 1 - α ∧ P.ev (z₁ / τ P) = 1 - β ∧
    P.ord2 (z₁ / z₀ - algebraMap k F ((1 - β) / (1 - α))) = 1) ∧
  (∀ P : Place2 k F, |P.ord2 (z₁ / z₀)| ≤ 1) ∧ (principalDivisorOfFunction k (z₁ / z₀))⁻.degree = E.degree ∧ Transcendental k (z₁ / z₀)

theorem exists_adapted_section_pair_off_finite_set (hIndexJ : Pipeline.LargeDegreeDimensionAndApproximation) (hH : Pipeline.FiberCardinalityBoundWithEventualEquality) {E : Divisor3 k F} {S : Finset (Place2 k F)} {τ : Place2 k F → F}
    (hτ : ∀ P ∈ S, P.1 (τ P) = WithZero.exp (E P)) (hE : 2 * (genus2 k F : ℤ) + 2 * S.card + 1 ≤ E.degree) :
    ∃ T : Finset k, ∀ α β, α ∉ T → β ∉ T → α ≠ β → α ≠ 1 → β ≠ 1 → ∃ z₀ z₁, IsAdaptedSectionPair E S τ α β z₀ z₁ := by
  obtain ⟨y₀, hy₀, y₁, hy₁, hGenNeZero, finite_cusp_cover_of_inputs, hRepSpec⟩ := exists_basepoint_free_pair_with_jets hIndexJ hτ hE
  have hpos : 0 < E.degree := by omega
  have hg := transcendental_ratio_of_exact_cover hGenNeZero finite_cusp_cover_of_inputs hpos
  obtain ⟨T, hT⟩ := eventually_ord_shift_eq_one hH hg
  refine ⟨T, fun α β hα hβ hαβ hα1 hBetaOne => ⟨y₁ - α • y₀, y₁ - β • y₀, ?_⟩⟩
  have mem : ∀ a : k, y₁ - a • y₀ ∈ combinedStageValue E := fun a => sub_mem hy₁ (Submodule.smul_mem _ _ hy₀)
  have ne : ∀ a : k, y₁ - a • y₀ ≠ 0 := fun a => by
    rw [sub_smul_eq_mul_ratio_sub hGenNeZero]
    exact mul_ne_zero hGenNeZero fun h => hg (by rw [sub_eq_zero.1 h]; exact isAlgebraic_algebraMap a)
  have hRatioStep := exact_val_of_two_distinct_shifts hy₀ hy₁ hGenNeZero finite_cusp_cover_of_inputs hαβ
  have hNotAlgebraic := transcendental_ratio_of_exact_cover (ne α) hRatioStep hpos
  have hDiffNeZero : y₁ - β • y₀ ≠ 0 := fun h => hNotAlgebraic (by rw [h, zero_div]; exact isAlgebraic_zero)
  refine ⟨mem α, mem β, ne α, hRatioStep, fun P hP => ⟨residue_ratio_div_tau_eq (hτ P hP) (hRepSpec P hP).1 (hRepSpec P hP).2 α,
    residue_ratio_div_tau_eq (hτ P hP) (hRepSpec P hP).1 (hRepSpec P hP).2 β, order_ratio_shift_sub_const_eq_one (hτ P hP) (hRepSpec P hP).1 (hRepSpec P hP).2 hα1 hαβ⟩,
    fun P => ?_, ?_, hNotAlgebraic⟩
  · have hPolyBound := order_sub_smul_add_divisor_le_one hy₀ hGenNeZero finite_cusp_cover_of_inputs hg (hT α hα) P
    have l1 := order_sub_smul_add_divisor_le_one hy₀ hGenNeZero finite_cusp_cover_of_inputs hg (hT β hβ) P
    have m0 := (mem_riemann_roch_iff_neg_le_order (ne α)).1 (mem α) P
    have m1 := (mem_riemann_roch_iff_neg_le_order hDiffNeZero).1 (mem β) P
    rw [order_div4 (ne α) hDiffNeZero, abs_le]
    constructor <;> omega
  · rw [ratio_pole_divisor_eq_add (mem α) (mem β) (ne α) hDiffNeZero hRatioStep, map_add, degree_principal_divisor, zero_add]

end ArithmeticCore.Pipeline.NodalParameterChange
