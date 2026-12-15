/- Reading edition
Establishes regularity from domination by finitely many regular functions and applies this
criterion to base pullbacks and polynomial root coordinates.
-/

import P.GeometricBounds.P.PolynomialRootTowerConstruction
import P.GeometricBounds.F.FiniteCoverOfSeparablePlaneFibers

noncomputable section

open Set Filter Topology Metric Polynomial

namespace ArithmeticCore.MilnorWood2.FiltrationDifferentials.PolynomialRootTower
open ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

theorem regular_of_le_sum_norms {X ι : Type} [TopologicalSpace X] [Fintype ι] {n : ℕ} {V : BranchedDomain X n} {f : X → ℂ}
    {F : ι → X → ℂ} (hf : V.IsRegularAlong f) (hF : ∀ i, V.IsRegularFunction (F i)) (h : ∀ x ∈ V.Ω, ‖f x‖ ≤ ∑ i, ‖F i x‖) :
    V.IsRegularFunction f := by
  obtain ⟨a, C, -, hb⟩ := exists_uniform_regular_bound hF
  refine ⟨hf, a, Fintype.card ι * C, fun x hx => (mul_le_mul_of_nonneg_left (h x hx) (by positivity)).trans ?_⟩
  rw [Finset.mul_sum, mul_assoc, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun i _ => hb i x hx

variable {B : Type} [TopologicalSpace B] {k d : ℕ} {U : BranchedDomain B 1} {u : B → WeightedPlaneAndMonicCoefficients k d} {Q : MvPolynomial (Fin 2) ℂ}

theorem regular_base_pullback {f : B → ℂ} (hf : U.IsRegularFunction f)
    (h : (rootTower U u (MvPolynomial.rename (fun _ => 0) U.Δ * Q)).IsRegularAlong fun z => f z.1) :
    (rootTower U u (MvPolynomial.rename (fun _ => 0) U.Δ * Q)).IsRegularFunction fun z => f z.1 := by
  obtain ⟨a, C, hC, hb⟩ := (regular_bound_eventually hf).exists
  obtain ⟨K, hK, hQ⟩ := ChartCover2.exists_pos_norm_eval_le Q
  refine regular_of_growth_bound h (a := a) (m := a * (U.Δ.totalDegree + 1) + Q.totalDegree * a) (C := C * K ^ a) fun z hz => ?_
  have h1 := hb z.1 hz.1
  have h2 := base_projection_norm_sq_le ![U.p z.1 0, z.2.1]
  have h3 := hQ ![U.p z.1 0, z.2.1]
  have h4 := sum_norm_sq_nonneg19 (U.p z.1)
  rw [base_projection_pair] at h2
  have h5 := h4.trans h2
  change ‖MvPolynomial.eval ![U.p z.1 0, z.2.1] (_ * _)‖ ^ a * ‖f z.1‖ ≤ _ * (1 + normSq2 ![U.p z.1 0, z.2.1]) ^ _
  rw [map_mul, eval_rename_base_projection, base_projection_pair, norm_mul, mul_pow, mul_right_comm, pow_add, mul_mul_mul_comm, pow_mul _ _ a,
    ← mul_pow]
  exact mul_le_mul (h1.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)

theorem regular_root_coordinate {Δ : MvPolynomial (Fin 2) ℂ} (hk : 0 < k) (h : (rootTower U u Δ).IsRegularAlong fun z => z.2.2)
    (hu : ∀ p, (rootTower U u Δ).IsRegularFunction fun z => (u z.1).1 p) : (rootTower U u Δ).IsRegularFunction fun z => z.2.2 := by
  have hT : (rootTower U u Δ).IsRegularFunction fun z => z.2.1 :=
    regular_congr (regular_eval_proj (MvPolynomial.X 1)) fun z _ => MvPolynomial.eval_X 1
  refine regular_of_le_sum_norms (ι := Option (Option (BelowDiagonalPairs k))) (F := fun o z => o.elim 1 fun o =>
    o.elim (z.2.1 ^ (k + 1)) fun p => (u z.1).1 p * z.2.1 ^ (p.1.1 : ℕ)) h ?_ fun z hz => ?_
  · rintro (_ | _ | p)
    exacts [regular_const 1, regular_pow hT _, regular_mul2 (hu p) (regular_pow hT _)]
  · simpa [Fintype.sum_option] using LaurentBasics.norm_root_le6 hk hz.2.2

end ArithmeticCore.MilnorWood2.FiltrationDifferentials.PolynomialRootTower
