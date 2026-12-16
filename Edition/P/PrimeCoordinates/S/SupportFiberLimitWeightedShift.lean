/- Reading edition
Remove the bounded-step assumption by passing to quotient gradings. When every
step of y on the nodes is stable under the graded shifts, the weighted support
limit splits according to limitDensity and limitSlopeMap.
-/

module

public import P.PrimeCoordinates.S.SupportFiltrationEvalShift
public import P.PrimeCoordinates.P.PrimeProjectiveTripleConditions
public import P.PrimeCoordinates.S.SupportFiberLimitsAndUltraproducts
import P.PrimeCoordinates.W.WeightedSupportFiberLimitFormula

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace LocalModels Matrix
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

theorem SL2GradedModel.supportFiberLimit_add_weighted_of_bounded (S : SL2GradedModel M) {m : ℕ} (hS : S.toIntegerGrading.boundedStepSet m) (C : Finset (OnePoint (ZMod p)))
    (y : OnePoint K → UnitFiltration M) (hy : ∀ v ∈ C, ∀ a, S.IsStableUnderGradedShifts ((y (embed2 p v)).step a)) (ω : OnePoint (ZMod p) → ℝ≥0)
    (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (embed2 p v) = ω v) (s : OnePoint (ZMod p)) :
    supportFiberLimit p (C.map (embed2 p)) (fun v => w v • S.pointFiltration v ⊞₂ y v) (embed2 p s) =
      limitDensity C ω • S.pointFiltration (embed2 p (limitSlopeMap C ω s)) ⊞₂ supportFiberLimit p (C.map (embed2 p)) y (embed2 p s) :=
  ProjectiveSupportFibers.supportFiberLimit_add_weighted_of_bounded p hS C hy hw s

omit [IsAlgClosed K] in
private theorem tendsto_comp_of_dim_tendsto_zero {O : ℕ → UnitSubobject M} (hO : Tendsto (fun n => FiniteRankModel.relativeDimension (O n)) atTop (𝓝 0)) {F : UnitSubobject M → ℝ}
    (h₀ : ∀ O, 0 ≤ F O) (h : ∀ {ε : ℝ}, 0 < ε → ∃ δ > 0, ∀ O, FiniteRankModel.relativeDimension O ≤ δ → F O ≤ ε) :
    Tendsto (fun n => F (O n)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le (h₀ _), fun ε hε => ?_⟩
  obtain ⟨δ, hδ, small⟩ := h (half_pos hε)
  exact (hO.eventually_le_const hδ).mono fun n hn => (small _ hn).trans_lt (half_lt_self hε)

theorem SL2GradedModel.supportFiberLimit_add_weighted (S : SL2GradedModel M) (C : Finset (OnePoint (ZMod p)))
    (y : OnePoint K → UnitFiltration M) (hy : ∀ v ∈ C, ∀ a, S.IsStableUnderGradedShifts ((y (embed2 p v)).step a)) (ω : OnePoint (ZMod p) → ℝ≥0)
    (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (embed2 p v) = ω v) (s : OnePoint (ZMod p)) :
    supportFiberLimit p (C.map (embed2 p)) (fun v => w v • S.pointFiltration v ⊞₂ y v) (embed2 p s) =
      limitDensity C ω • S.pointFiltration (embed2 p (limitSlopeMap C ω s)) ⊞₂ supportFiberLimit p (C.map (embed2 p)) y (embed2 p s) := by
  choose O m hO0 short h₁ h₂ using fun n : ℕ => S.exists_small_invariant_covering_tails (Nat.one_div_pos_of_nat (n := n))
  have hO : Tendsto (fun n => FiniteRankModel.relativeDimension (O n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => FiniteRankModel.dim_nonneg _) short tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨x, hx⟩ : ∃ x, x = limitDensity C ω • S.pointFiltration (embed2 p (limitSlopeMap C ω s)) := ⟨_, rfl⟩
  have quot : ∀ n, supportFiberLimit p (C.map (embed2 p))
      (fun v => subquotientFiltration ⊤ (O n) le_top (w v • S.pointFiltration v) ⊞₂ subquotientFiltration ⊤ (O n) le_top (y v)) (embed2 p s) =
      subquotientFiltration ⊤ (O n) le_top x ⊞₂ supportFiberLimit p (C.map (embed2 p)) (fun v => subquotientFiltration ⊤ (O n) le_top (y v)) (embed2 p s) := fun n => by
    obtain ⟨S', bdd, pointFiltration, keep⟩ := S.exists_bounded_quotient_grading (hO0 n) (h₁ n) (h₂ n)
    simp only [hx, subquotientFiltration_smul, ← pointFiltration]
    exact S'.supportFiberLimit_add_weighted_of_bounded p bdd C _ (fun v hv a => keep _ (hy v hv a)) ω w hw s
  rw [← hx]
  generalize C.map (embed2 (K := K) p) = N, embed2 (K := K) p s = t at quot ⊢
  obtain ⟨z, hz⟩ : ∃ z, z = fun v => w v • S.pointFiltration v ⊞₂ y v := ⟨_, rfl⟩
  rw [← hz]
  have e₀ := tendsto_comp_of_dim_tendsto_zero hO (F := fun O => dist (supportFiberLimit p N z t) (x ⊞₂ supportFiberLimit p N y t) -
    dist (subquotientFiltration ⊤ O le_top (supportFiberLimit p N z t)) (subquotientFiltration ⊤ O le_top (x ⊞₂ supportFiberLimit p N y t)))
    (fun O => sub_nonneg.2 (dist_subquotient_le _ _ _ _ _)) fun hε => by
      simpa only [sub_le_iff_le_add'] using dist_le_dist_small_quotient_add _ _ hε
  have e₁ := tendsto_comp_of_dim_tendsto_zero hO (fun _ => dist_nonneg) (support_fiber_small_quotient_dist_le p N z t)
  have e₂ := tendsto_finsetSum N fun v _ =>
    tendsto_comp_of_dim_tendsto_zero hO (fun _ => dist_nonneg) (small_quotient_sum_dist_le (w v • S.pointFiltration v) (y v))
  have e₃ := tendsto_comp_of_dim_tendsto_zero hO (fun _ => dist_nonneg) (support_fiber_small_quotient_dist_le p N y t)
  have e₄ := tendsto_comp_of_dim_tendsto_zero hO (fun _ => dist_nonneg) (small_quotient_sum_dist_le x (supportFiberLimit p N y t))
  have all := (((e₀.add e₁).add e₂).add e₃).add e₄
  simp only [Finset.sum_const_zero, add_zero] at all
  refine dist_le_zero.1 (ge_of_tendsto' all fun n => ?_)
  have hBound := dist_supportFiberLimit_le p N (fun v => subquotientFiltration ⊤ (O n) le_top (z v))
    (fun v => subquotientFiltration ⊤ (O n) le_top (w v • S.pointFiltration v) ⊞₂ subquotientFiltration ⊤ (O n) le_top (y v)) t
  have box := ProjectiveSupportFibers.dist_box_le_right (subquotientFiltration ⊤ (O n) le_top x) (supportFiberLimit p N (fun v => subquotientFiltration ⊤ (O n) le_top (y v)) t)
    (subquotientFiltration ⊤ (O n) le_top (supportFiberLimit p N y t))
  rw [quot] at hBound
  have t₁ := dist_triangle_left (subquotientFiltration ⊤ (O n) le_top (supportFiberLimit p N z t)) (subquotientFiltration ⊤ (O n) le_top (x ⊞₂ supportFiberLimit p N y t))
    (supportFiberLimit p N (fun v => subquotientFiltration ⊤ (O n) le_top (z v)) t)
  have t₂ := dist_triangle_right (supportFiberLimit p N (fun v => subquotientFiltration ⊤ (O n) le_top (z v)) t)
    (subquotientFiltration ⊤ (O n) le_top (x ⊞₂ supportFiberLimit p N y t)) (subquotientFiltration ⊤ (O n) le_top x ⊞₂ subquotientFiltration ⊤ (O n) le_top (supportFiberLimit p N y t))
  have t₃ := dist_triangle (supportFiberLimit p N (fun v => subquotientFiltration ⊤ (O n) le_top (z v)) t)
    (subquotientFiltration ⊤ (O n) le_top x ⊞₂ supportFiberLimit p N (fun v => subquotientFiltration ⊤ (O n) le_top (y v)) t)
    (subquotientFiltration ⊤ (O n) le_top x ⊞₂ subquotientFiltration ⊤ (O n) le_top (supportFiberLimit p N y t))
  subst hz
  linarith
end AuxiliaryTheory.PrimeCoordinates
