/- Reading edition
Combines a Schwarz type disk estimate, continuity of generated sheaves and the Gram
determinant curvature bound to deduce a Schwarz bound for Higgs field norms on balls.
-/

import P.Varieties.S.Sl2WeightsAndHiggsCurvature

open Filter Topology Metric
open scoped InnerProductSpace ComplexConjugate
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel

namespace ProjectiveVarieties2.OperatorModel

theorem higgsSchwarzBound_of_laws : SchwarzDiskBound → GeneratedSheafContinuity → GramDetCurvatureBound → HiggsSchwarzBound := by
  intro hGen hg fs B _ _ _ n r O θ 𝓗 H Φ t₀ t R hDiffOn mp ht
  have _c := FiniteDimensional.complete ℂ B
  rcases Nat.eq_zero_or_pos r with z | hrZeroCond
  · rw [show (r : ℝ) = 0 from Nat.cast_eq_zero.2 z, div_zero, mul_zero]
    positivity
  have hAnalytic : ∀ s ∈ ball t₀ R, AnalyticAt ℂ Φ s := fun s u => hDiffOn.analyticAt (isOpen_ball.mem_nhds u)
  have q : ∀ v : EuclideanSpace ℂ (Fin r × Fin r), (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := fun v => inner_self_eq_norm_sq (𝕜 := ℂ) v
  have q' : ∀ v : EuclideanSpace ℂ (Fin r × Fin r), gramDet (fun _ : Fin 1 => v) = ‖v‖ ^ 2 := fun v => by
    rw [gramDet, Matrix.det_unique]
    exact q v
  let b := Module.finBasis ℂ B
  have e : ∀ x ξ, ‖exists_bounded_bezout_coefficients (θ x ξ)‖ ^ 2 = (∑ i, ∑ j, conj (b.coord i ξ) * (b.coord j ξ * ⟪exists_bounded_bezout_coefficients (θ x (b i)), exists_bounded_bezout_coefficients (θ x (b j))⟫_ℂ)).re := fun x ξ => by
    rw [← q]
    congr 1
    conv_lhs => rw [← b.sum_repr ξ]
    rw [map_sum, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, map_smul, map_smul, inner_smul_left, inner_smul_right]
    rfl
  have k : ∀ a : ℝ, 4 / ((n : ℝ) + 1) ^ 2 * (a / r) = 4 / ((n : ℝ) + 1) ^ 2 / r * a := fun a => by ring
  rw [k]
  refine hGen (fun s => ‖exists_bounded_bezout_coefficients (θ (Φ s) (deriv Φ s))‖ ^ 2) t₀ R _ (by positivity) (fun s u => ContinuousAt.continuousWithinAt ?_) (fun s u p => ?_) t ht
  · have c : ∀ i, ContinuousAt (fun s => b.coord i (deriv Φ s)) s := fun i => (b.coord i).continuous_of_finiteDimensional.continuousAt.comp (hAnalytic s u).deriv.continuousAt
    simp only [e]
    exact Complex.continuous_re.continuousAt.comp (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (Complex.continuous_conj.continuousAt.comp (c i)).mul
      ((c j).mul ((((hg B n r O θ 𝓗 H).2 _ (mp u)).1 (b i) (b j)).comp (hAnalytic s u).continuousAt)))
  · have := (fs B n r O θ 𝓗 H 1 Φ (fun _ => deriv Φ) s (hAnalytic s u) (mp u) (fun _ => (hAnalytic s u).deriv) (p.trans_eq (q' _).symm)).2 (Submodule.subset_span ⟨0, rfl⟩)
    simp only [q', k] at this
    exact this

end ProjectiveVarieties2.OperatorModel
