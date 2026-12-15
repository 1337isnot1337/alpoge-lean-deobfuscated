/- Reading edition
Shows that for bounded SL2 models, a support-fiber limit of weighted point filtrations
plus extra data splits as a limit-density multiple of a single point filtration plus the
limit of the extra data.
-/

module

public import P.PrimeCoordinates.P.PencilPairScoreFiberShift
public import P.PrimeCoordinates.P.ProjectiveTripleCompatibilityDefs
public import P.PrimeCoordinates.S.SupportFibreLimitsAndUltraproducts
import P.PrimeCoordinates.W.WeightedProjectiveFiberLimit

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace LocalModels Matrix
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]

theorem SL2GradedModel.supportFiberLimit_add_weighted_of_bounded (S : SL2GradedModel M) {m : ℕ} (hS : S.toIntegerGrading.boundedStepSet m)
    (C : Finset (OnePoint (ZMod p)))
    (y : OnePoint K → TriBits M) (hy : ∀ v ∈ C, ∀ a, S.BoundedTensorSublattice ((y (embed2 p v)).step a))
    (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (embed2 p v) = ω v)
    (s : OnePoint (ZMod p)) :
    supportFiberLimit p (C.map (embed2 p)) (fun v => w v • S.pointFiltration v ⊞₂ y v) (embed2 p s) =
      limitDensity C ω • S.pointFiltration (embed2 p (limitSlopeMap C ω s)) ⊞₂ supportFiberLimit p (C.map (embed2 p)) y (embed2 p s) :=
  FiniteFieldDist.supportFiberLimit_add_weighted_of_bounded p hS C hy hw s

theorem SL2GradedModel.supportFiberLimit_add_weighted (S : SL2GradedModel M) (C : Finset (OnePoint (ZMod p)))
    (y : OnePoint K → TriBits M) (hy : ∀ v ∈ C, ∀ a, S.BoundedTensorSublattice ((y (embed2 p v)).step a))
    (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (embed2 p v) = ω v)
    (s : OnePoint (ZMod p)) :
    supportFiberLimit p (C.map (embed2 p)) (fun v => w v • S.pointFiltration v ⊞₂ y v) (embed2 p s) =
      limitDensity C ω • S.pointFiltration (embed2 p (limitSlopeMap C ω s)) ⊞₂ supportFiberLimit p (C.map (embed2 p)) y (embed2 p s) := by
  set N : Finset (OnePoint K) := C.map (embed2 p) with hN
  set D := limitDensity C ω • S.pointFiltration (embed2 p (limitSlopeMap C ω s)) with hD
  set X := supportFiberLimit p N (fun v => w v • S.pointFiltration v ⊞₂ y v) (embed2 p s)
  set H := supportFiberLimit p N y (embed2 p s)
  choose O n diagonal_equalizer_stable short hSumLe23 hlt using fun k : ℕ => S.exists_small_invariant_covering_tails (Nat.one_div_pos_of_nat (n := k))
  choose S' bdd hCardEq9 st' using fun k => S.exists_bounded_quotient_grading (diagonal_equalizer_stable k) (hSumLe23 k) (hlt k)
  have lim : Tendsto (fun k => FiniteRankModel.size2 (O k)) atTop (𝓝 0) :=
    squeeze_zero (fun k => FiniteRankModel.dim_nonneg _) short tendsto_one_div_add_atTop_nhds_zero_nat
  have ev : ∀ {P : UnitSubobject M → Prop}, (∃ δ > 0, ∀ O, FiniteRankModel.size2 O ≤ δ → P O) → ∀ᶠ k in atTop, P (O k) :=
    fun ⟨δ, hδ, h⟩ => (lim.eventually (Iic_mem_nhds hδ)).mono fun k hk => h _ hk
  have key : ∀ η > 0, dist X (D ⊞₂ H) ≤ (N.card + 4) * η := by
    intro η hη
    obtain ⟨k, h₁, h₂, h₃, h₄, h₅⟩ := (ev (dist_le_dist_small_quotient_add X (D ⊞₂ H) hη) |>.and <|
      ev (support_fiber_small_quotient_dist_le p N (fun v => w v • S.pointFiltration v ⊞₂ y v) (embed2 p s) hη) |>.and <|
      ev (support_fiber_small_quotient_dist_le p N y (embed2 p s) hη) |>.and <| ev (small_quotient_sum_dist_le D H hη) |>.and <|
      N.eventually_all.2 fun v _ => ev (small_quotient_sum_dist_le (w v • S.pointFiltration v) (y v) hη)).exists
    have exact := (S' k).supportFiberLimit_add_weighted_of_bounded p (bdd k) C (fun v => subquotientFiltration ⊤ (O k) le_top (y v))
      (fun v hv a => st' k _ (hy v hv a)) ω w hw s
    simp only [hCardEq9, ← subquotientFiltration_smul, ← hN, ← hD] at exact
    have h₆ := (dist_supportFiberLimit_le p N (fun v => subquotientFiltration ⊤ (O k) le_top (w v • S.pointFiltration v ⊞₂ y v)) _ (embed2 p s)).trans
      (Finset.sum_le_card_nsmul N _ _ h₅)
    rw [exact, nsmul_eq_mul] at h₆
    have h₇ := (FiniteFieldDist.dist_box_le_right (subquotientFiltration ⊤ (O k) le_top D) _ _).trans h₃
    rw [dist_comm] at h₂ h₄
    linarith [(dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add h₂ h₆)
      ((dist_triangle _ _ _).trans (add_le_add h₇ h₄)))]
  have h4 : (0 : ℝ) < N.card + 4 := by positivity
  exact eq_of_forall_dist_le fun ε hε => (key _ (div_pos hε h4)).trans_eq (mul_div_cancel₀ ε h4.ne')

end AuxiliaryTheory.PrimeCoordinates
