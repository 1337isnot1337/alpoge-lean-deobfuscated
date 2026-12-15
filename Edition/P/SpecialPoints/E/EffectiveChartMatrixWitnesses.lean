/- Reading edition
Bounds chart dimension and matrix entries, then replaces commuting idempotent and inverse
witnesses by bounded witnesses satisfying the same equations.
-/

import P.SpecialPoints.T.ThetaChartSetupCriteria
import P.SpecialPoints.E.ExponentialCoordinatesAndCountingEstimates
import P.SpecialPoints.G.GrowthFactorMonotonicity
import P.SpecialPoints.S.ScaleBoundsForLieDomainOperations
import P.PureShimura.A.AutomorphismsAndHolomorphicCharts
import P.PureShimura.C.CayleyParametrizationOfDomain
import P.PureShimura.C.CayleyChartComplexProjectors

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds2.ThetaChartSetup.FrameCountingBounds
open Matrix PureShimura2 PureShimura2.Datum2 Filter PureShimuraBounds2.K
variable {D : Datum2} {R b : ℕ}

theorem hNLe7 (c : FunctionalTranscendence.ThetaCoordinateChange D) : c.N ≤ D.n := by
  simpa using LinearMap.finrank_le_finrank_of_injective (f := c.B.mulVecLin) c.op.2.2.2.1
theorem eventually_ge_all {σ τ : Type} [Finite σ] [Finite τ] (f g : σ → τ → ℝ) : ∀ᶠ u in atTop, ∀ i j, f i j ≤ u ∧ g i j ≤ u :=
  eventually_all.2 fun _ => eventually_all.2 fun _ => (eventually_ge_atTop _).and (eventually_ge_atTop _)
variable (h : isBoundedDatum D R) (l : A 81 R ≤ b)
include h l
theorem hyPos : ‖D.y₀‖ ≤ b := by
  have : DomainSizeBound (hcLe3 h.1) D 0 := ⟨h⟩
  exact (pi_norm_le_iff_of_nonneg b.cast_nonneg).2 (ValuationMatrixBounds.real_eventual_of_bound (Setup6.hundred_le_lam (j := 80) h.1) (S := fun u => ∀ i, |D.y₀ i| ≤ u) (predicate_bound_of_prod_unit (hcLe3 h.1) 80)
    (eventually_all.2 fun _ => eventually_ge_atTop _) (Setup6.A_comp_eq_add.trans_le l) (u := b))
theorem exists_int_lift_of_reduction (c : FunctionalTranscendence.ThetaCoordinateChange D) (hB : hasBoundedCoords ℂ R c.B) :
    ∃ P : Matrix (Fin c.N) (Fin D.n) ℂ, (P * c.B = 1 ∧ c.B * P = D.pm D.y₀) ∧ ∀ i p, ‖P p i‖ ≤ b ∧ ‖c.B i p‖ ≤ b := by
  have := equivalenceExtension.hcLe3 everyAtom.real_equivalence_extension h.1
  have : DomainSizeBound (hcLe3 h.1) D 0 := ⟨h⟩
  have : levelPowerOperator (hcLe3 h.1) c.N 0 := ⟨(hNLe7 c).trans h.2.1.1⟩
  have : smallCols ℝ (hcLe3 h.1) c.B 1 := ⟨fun y => (smallCols.of_dist_le2 (K := ℝ) (s := hcLe3 h.1) (i := 0) (z := c.B y.1 y.2.1) (hB (y.1, y.2.1, ()))).al y.2.2⟩
  have : smallCols ℝ (hcLe3 h.1) (D.pm D.y₀) 10 := ⟨degreeBlock _ 10⟩
  obtain ⟨G, k⟩ := LinearGroup.Ab.survives c L.cayley_param_bijection L.lie_domain_chart_structure EntrywiseAnalyticAt.P.base_point_mem_domain
  rw [c.op.2.2.2.2] at k
  exact ValuationMatrixBounds.real_eventual_of_bound (Setup6.hundred_le_lam (j := 80) h.1) (S := fun u => ∃ P : Matrix (Fin c.N) (Fin D.n) ℂ,
    (P * c.B = 1 ∧ c.B * P = D.pm D.y₀) ∧ ∀ i p, ‖P p i‖ ≤ u ∧ ‖c.B i p‖ ≤ u) (predicate_bound_of_prod_unit (hcLe3 h.1) 80)
    ((eventually_ge_all _ _).mono fun u v => ⟨G, k, v⟩) (Setup6.A_comp_eq_add.trans_le l) (u := b)
theorem exists_bounded_idempotent_inverse (Y τ H : SquareMatrix D.n ℂ) [smallCols ℝ (hcLe3 h.1) Y 30] [smallCols ℝ (hcLe3 h.1) τ 30] [smallCols ℝ (hcLe3 h.1) H 30] {e Ψ : SquareMatrix D.n ℂ}
    (m : e * e = e ∧ (∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) ∧ e * Y = 0 ∧ Ψ * ((killingMatrix2 D.L ℂ)⁻¹ * τ + e - H) = 1) :
    ∃ e Ψ : SquareMatrix D.n ℂ, e * e = e ∧ (∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) ∧ e * Y = 0 ∧ Ψ * ((killingMatrix2 D.L ℂ)⁻¹ * τ + e - H) = 1 ∧
      ∀ i j, ‖e i j‖ ≤ b ∧ ‖Ψ i j‖ ≤ b := by
  have := equivalenceExtension.hcLe3 everyAtom.real_equivalence_extension h.1
  have : DomainSizeBound (hcLe3 h.1) D 0 := ⟨h⟩
  have u := (L.killing_det_ne_zero (R := ℂ) D.mem).isUnit
  obtain ⟨e, Ψ, Z, ⟨k, m⟩, n⟩ := ValuationMatrixBounds.real_eventual_of_bound (Setup6.hundred_le_lam (j := 80) h.1) (S := fun u => ∃ e Ψ Z : SquareMatrix D.n ℂ, (killingMatrix2 D.L ℂ * Z = τ ∧ e * e = e ∧
    (∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) ∧ e * Y = 0 ∧ Ψ * (Z + e - H) = 1) ∧ ∀ i j, ‖e i j‖ ≤ u ∧ ‖Ψ i j‖ ≤ u) (predicate_bound_of_prod_unit (hcLe3 h.1) 80)
    ((eventually_ge_all _ _).mono fun _ v => ⟨e, Ψ, _, ⟨mul_nonsing_inv_cancel_left _ _ u, m⟩, v⟩) (Setup6.A_comp_eq_add.trans_le l) (u := b)
  exact ⟨e, Ψ, m.1, m.2.1, m.2.2.1, by rw [← k, nonsing_inv_mul_cancel_left _ _ u]; exact m.2.2.2, n⟩
omit h l

theorem geometryFromTransportAndInverse_holds (F : ℕ → ℕ) : GeometryFromTransportAndInverse F := fun tr extraArg g us ch D R b h l => by
  obtain ⟨c, hc⟩ := (ch D R _ h le_rfl).1
  have h1 := ValuationMatrixBounds.bounded_datum_iterate g h 1
  have l1 : A 81 (F^[1] R) ≤ b := (ValuationMatrixBounds.A_iterate_le_iterate g R (k := 99)).trans l
  have c2 := (ch D _ b h1 (ValuationMatrixBounds.iterate_le_of_scale_le g l (j := 2))).2 c hc.1
  obtain ⟨P, p, q⟩ := exists_int_lift_of_reduction h1 l1 c hc.1
  have hMapEq := ValuationMatrixBounds.bounded_datum_mono2 h (ValuationMatrixBounds.iterate_le_of_scale_le g l (j := 0))
  obtain ⟨e, Ψ, m⟩ := extraArg D
  have : DomainSizeBound (hcLe3 h1.1) D 0 := ⟨h1⟩
  have : smallCols ℝ (hcLe3 h1.1) (D.pm D.y₀) 10 := ⟨degreeBlock _ 10⟩
  have : smallCols ℝ (hcLe3 h1.1) ((2 : ℂ)⁻¹ • (D.pm D.y₀ + D.bracket2 D.y₀)) 30 := ⟨degreeBlock _ 30⟩
  have : smallCols ℝ (hcLe3 h1.1) (Matrix.of fun i j =>
    (D.pm D.y₀ * ad D.L ℂ (Pi.single i 1) * D.pm D.y₀ * ad D.L ℂ (Pi.single j 1)).trace) 30 := ⟨degreeBlock _ 30⟩
  have : smallCols ℝ (hcLe3 h1.1) (D.complexAdjoint D.y₀) 30 := ⟨degreeBlock _ 30⟩
  exact ⟨⟨⟨hMapEq.1, hMapEq.2.1⟩, us D R b h (ValuationMatrixBounds.iterate_le_of_scale_le g l (j := 1)), fun y u y₁ v e => (tr D y u y₁ v e).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (show 65536 ≤ b from hMapEq.1)) (HeightSizeComparisons.FrameCountingBounds.complex_quadratic_form_nonneg u _))⟩, ⟨c, P, p⟩, c2.1, ⟨hyPos h1 l1, q⟩,
    fun y u => ⟨(c2.2.2 y u).1, fun v w => ((c2.2.2 y u).2.1 v w).imp_right fun k => k.trans ((mul_le_mul_of_nonneg_left
      (mem_closedBall_iff_norm.1 w) ValuationMatrixBounds.growth_pos.le).trans_eq (mul_inv_cancel₀ (a := ValuationMatrixBounds.bracket2 b y) ValuationMatrixBounds.growth_pos.ne'))⟩, exists_bounded_idempotent_inverse h1 l1 _ _ _ m⟩

end PureShimuraBounds2.ThetaChartSetup.FrameCountingBounds
