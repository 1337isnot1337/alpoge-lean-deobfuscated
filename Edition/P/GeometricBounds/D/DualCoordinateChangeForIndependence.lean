/- Reading edition
Applies a linear coordinate change to regular functions preserving independence with
controlled norms, and uses the projective norm identity ‖y0‖²(1+‖t‖²)=‖y‖² to derive the
packaged independence result.
-/

import P.GeometricBounds.H.HolomorphicConesAndChartIndependence

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

namespace DualCoordinates
variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : BranchedDomain X n} {ι : Type} [Fintype ι] {W : ι → X → ℂ}

theorem regular_linear_coord {k : ℕ} (hW : ∀ i, U.IsRegularFunction (W i)) (A : (ι → ℂ) →ₗ[ℂ] Fin k → ℂ) (j : Fin k) :
    U.IsRegularFunction fun x => A (fun i => W i x) j := by
  classical
  refine regular_congr (regular_finset_sum (s := Finset.univ) fun i _ =>
    regular_mul2 (hW i) (regular_const (A (Pi.single i 1) j))) fun x _ => ?_
  have h : (fun i => W i x) = ∑ i, W i x • (Pi.single i 1 : ι → ℂ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  simp only [h, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem exists_independent_linear_map_norm_bound (sh : BranchedDomainBasicProperties) (al : RatioDependenceAndSeparability) (hU : U.IsConnectedFiniteCover) (hW : ∀ i, U.IsRegularFunction (W i)) {a : ι}
    {b : Fin n → ι} (hi : U.Indep (W ∘ b) (W a)) : ∃ (A : (ι → ℂ) →ₗ[ℂ] Fin (n + 1) → ℂ) (C : ℝ),
      U.Indep (fun (j : Fin n) x => A (fun i => W i x) j.succ) (fun x => A (fun i => W i x) 0) ∧
        ∀ x ∈ U.Ω, ‖fun i => W i x‖ ≤ C * ‖A fun i => W i x‖ := by
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  obtain ⟨k, A, C, hA, hC, hk⟩ := exists_linear_normalization_of_irreducible (Z := cone2 U W) ⟨_, x₀, hx₀, 0, rfl⟩
    (cone_eval_mul_eq_zero_or sh hU fun i => (hW i).1)
  have h₁ : n + 1 ≤ k := hk (n + 1) (Fin.cons a b)
    ((cone_indep_iff_chart_indep W (LinearMap.funLeft ℂ ℂ (Fin.cons a b : Fin (n + 1) → ι))).2 hi)
  have h₂ : ¬ n + 2 ≤ k := fun hle => by
    have hA' : IsZariskiDenseOn (cone2 U W) (LinearMap.funLeft ℂ ℂ (Fin.castLE hle) ∘ₗ A) :=
      hA.comp (Fin.castLE_injective hle)
    exact (al n X U _ hU (regular_linear_coord hW _ 0)).1 _ (fun j => regular_linear_coord hW _ j.succ)
      ((cone_indep_iff_chart_indep W _).1 hA')
  obtain rfl : k = n + 1 := by omega
  exact ⟨A, C, (cone_indep_iff_chart_indep W A).1 hA, fun x hx => norm_le_mul_norm_of_cone_bound hC hx⟩

private theorem norm_sq_mul_affine_eq {y : Fin (n + 1) → ℂ} {t : Fin n → ℂ} (h : y 0 ≠ 0)
    (ht : ∀ j, t j = y j.succ / y 0) : ‖y 0‖ ^ 2 * (1 + normSq2 t) = normSq2 y := by
  have h₀ : ‖y 0‖ ≠ 0 := norm_ne_zero_iff.2 h
  simp only [normSq2, Fin.sum_univ_succ, mul_add, mul_one, Finset.mul_sum, ht, norm_div]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by field_simp

private theorem sum_norm_sq_le_of_norm_le_mul {κ : Type} [Fintype κ] {v : ι → ℂ} {w : κ → ℂ} {C : ℝ} (h : ‖v‖ ≤ C * ‖w‖) :
    normSq2 v ≤ Fintype.card ι * C ^ 2 * normSq2 w :=
  calc normSq2 v ≤ Fintype.card ι * ‖v‖ ^ 2 := sum_norm_sq_le_card_mul_norm_sq3 v
    _ ≤ Fintype.card ι * (C * ‖w‖) ^ 2 := by gcongr
    _ = Fintype.card ι * C ^ 2 * ‖w‖ ^ 2 := by ring
    _ ≤ Fintype.card ι * C ^ 2 * normSq2 w := by gcongr; exact norm_sq_le_sum_norm_sq2 w

end DualCoordinates

theorem dual_coordinate_result : ReductionFromCoordinateChange := by
  intro sh _ al re n X _ U ι _ W a b hU hW hi
  obtain ⟨A, C, hA, hC⟩ := DualCoordinates.exists_independent_linear_map_norm_bound sh al hU hW hi
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  obtain ⟨V, J, hV, h⟩ := (re n X U (fun _ => 1) hU (regular_const 1) ⟨x₀, hx₀, one_ne_zero⟩).2 _ _
    (fun j => DualCoordinates.regular_linear_coord hW A j.succ) (DualCoordinates.regular_linear_coord hW A 0) hA
  refine ⟨V, J, _, Fintype.card ι * C ^ 2 + Fintype.card (Fin (n + 1)) * ‖A.toContinuousLinearMap‖ ^ 2, hV,
    DualCoordinates.regular_linear_coord hW A 0, fun x hx => ?_⟩
  obtain ⟨-, h₀, hp⟩ := h x hx
  rw [DualCoordinates.norm_sq_mul_affine_eq h₀ hp]
  have h₁ := DualCoordinates.sum_norm_sq_le_of_norm_le_mul (hC x (omega_subset_of_scaled_auto hV hx))
  have h₂ := DualCoordinates.sum_norm_sq_le_of_norm_le_mul (A.toContinuousLinearMap.le_opNorm fun i => W i x)
  refine ⟨h₀, h₁.trans ?_, h₂.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sum_norm_sq_nonneg19 _)
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (sum_norm_sq_nonneg19 _)

end ArithmeticCore.MilnorWood2.ChartCover2
