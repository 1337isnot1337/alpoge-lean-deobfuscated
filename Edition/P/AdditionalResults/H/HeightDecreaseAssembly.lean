/- Reading edition
Combines descent data existence, interpolation, key consistency and Lie envelope steps
with a real inequality to produce an invertible matrix reducing heights by the factor k.
-/

import P.AdditionalResults.A.ArithmeticDescentFromHeightInputsCopy
import P.AdditionalResults.D.DyadicThetaDependenceAssembly
import P.AdditionalResults.B.BoundedDegreeMatrixHeight
import P.AdditionalResults.A.AdaptedHypersurfacesAndSampling
import P.AdditionalResults.I.IntegralCoefficientSpaceMirror
import P.AdditionalResults.E.EndomorphismEquationTowerBoundsB
import P.AdditionalResults.U.UniformHeightBoundsAssembly
set_option autoImplicit false

namespace DynamicalHeightDescent.Z
open ValuationHeights3 ValuationHeights3.Z SupplementaryConsequences SupplementaryConsequences.C Function Matrix
attribute [local irreducible] slotDegree
theorem basisThreePointLimit {k b c d w m G ω : ℝ} (k1_2 : 1 ≤ k) (x0 : 0 ≤ b * c) (d1 : 1 ≤ d) (m1 : 1 ≤ m) (w0 : 0 ≤ w) (hOmegaNonneg2 : 0 ≤ ω) (c1 : 4 * (k * k * (b * c) * d) ≤ m)
    (c2 : m * (w + 1) ≤ G) : b * (c * ((d * (k * (G * ω)) + w * ω) / m + ω)) ≤ G * ω / k := by
  have m0 := one_pos.trans_le m1
  have hGPos := one_pos.trans_le k1_2
  have hGNonneg : 0 ≤ G := le_trans (by positivity) c2
  have a0 := mul_nonneg hGPos.le x0
  have a1 : k * (b * c) ≤ k * (b * c) * (k * d) := le_mul_of_one_le_right a0 (one_le_mul_of_one_le_of_one_le k1_2 d1)
  have a2 : w + m ≤ G := le_trans (by linarith [le_mul_of_one_le_left w0 m1]) c2
  have a3 : k * (b * c) * (d * (k * G) + w + m) ≤ G * m := by
    linarith [mul_le_mul_of_nonneg_right c1 hGNonneg, mul_le_mul a1 a2 (add_nonneg w0 m0.le) (a0.trans a1), mul_nonneg hGNonneg m0.le]
  rw [le_div_iff₀ hGPos, div_add' _ _ _ m0.ne', ← mul_div_assoc, ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ m0]
  linarith [mul_le_mul_of_nonneg_right a3 hOmegaNonneg2]
theorem iterate_three_apply (f : ℕ → ℕ) (x : ℕ) : f^[3] x = f (f (f x)) := rfl
theorem iterate_four_apply (f : ℕ → ℕ) (x : ℕ) : f^[4] x = f (f (f (f x))) := rfl
theorem exists_invertible_active_keys_bound [HeightEliminationData] (exists_iteration_level : ExistsAdmissibleIterationLevel) (dyadic_theta_dependence_of_components : hErrorNonneg2) (cr : IsKeyConsistent) (en : LieEnvelopeDimensionCondition) {M κ δ k G : ℕ} {D : depth4 M κ δ} (o : D.withinBounds k G) (hMax2 : D.SubmodulesInCoordinateSpan) (a : W (level2 k) ≤ G)
    (lo : D.ActiveKeysBounded 1 (k * (G * HeightEliminationData.ω))) : ∃ g, g.det ≠ 0 ∧ D.ActiveKeysBounded g (G * HeightEliminationData.ω / k) := by
  obtain ⟨J, hJEq⟩ : ∃ x, x = W^[3 * T 42 k] k := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ x, x = W (W (W (W J))) := ⟨_, rfl⟩
  have a2 : k ≤ J := hJEq ▸ iterate_W_mono (Nat.zero_le _) le_rfl
  have a3 : J ≤ u := ((self_le_W J).trans ((self_le_W _).trans ((self_le_W _).trans (self_le_W _)))).trans_eq hu.symm
  have hGrowth := self_le_W u
  have a0 : u ≤ level2 k := by
    rw [hu, hJEq]
    exact ((iterate_add_apply W 4 (3 * T 42 k) k).trans (iterate_four_apply W _)).ge.trans (iterate_W_mono (boostedConfig 2 42 (Le.add Le.discriminant_estimates_le_bound (Le.mul Le.discriminant_estimates_le_bound (Le.pairSub le_rfl)))) le_rfl)
  have hA0Le := (monotone_W a0).trans a
  have hOmegaOne := HeightEliminationData.one
  have w0 := one_pos.trans_le hOmegaOne
  have hOneLeK : 1 ≤ k := by have := o.le; have := D.two; omega
  have k1_2 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hOneLeK
  have hOneLeProd : (1 : ℝ) ≤ k * (G * HeightEliminationData.ω) := one_le_mul_of_one_le_of_one_le k1_2 (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 (by omega)) hOmegaOne)
  obtain ⟨j, hjBound, hjLe, ⟨hRep⟩⟩ := exists_iteration_level _ _ _ D _ _ o ((HasLocalSubmoduleApproximation 40 (a2.trans a3)).trans hA0Le) _ (fun x => W (W (T 95 x))) hOneLeProd lo
    (fun _ _ h => monotone_W (monotone_W (T_mono le_rfl h))) fun x => (T_mono (by omega) le_rfl).trans ((self_le_W _).trans (self_le_W _))
  replace hjLe := (hjLe.trans (iterate_le_iterate_mul (c := 3) monotone_W (fun x => (monotone_W (monotone_W (HasLocalSubmoduleApproximation 95 (le_refl x)))).trans_eq (iterate_three_apply W x).symm) _ _)).trans hJEq.ge
  have hTripleLe : W (W (W (T 95 j))) ≤ u := hu ▸ monotone_W (monotone_W (monotone_W (HasLocalSubmoduleApproximation 95 hjLe)))
  have hGrowthTrans := (self_le_W _).trans (self_le_W (W (T 95 j)))
  have hGrowthThree := self_le_W (W (W (T 95 j)))
  have hT50Le : T 50 j ≤ T 95 j := T_mono (by omega) le_rfl
  have hTk40 := self_le_T 40 k
  have hTj50 := self_le_T 50 j
  have hT95Large : 65536 ≤ T 95 j := large_T _ _
  obtain ⟨construction⟩ := dyadic_theta_dependence_of_components _ _ _ D _ _ o _ j _ _ _ hTk40 hjBound hT50Le le_rfl (by omega) hOneLeProd lo hRep
  have c1 : 4 * (k * k * (T 40 (T 50 j) * T 20 (T 50 j)) * T 7 (T 40 k)) ≤ T 95 j := boostedConfig 4 91 (Le.mul Le.discriminant_estimates_le_bound
    ((((Le.pairSub (le_tower3 91 (hTk40.trans hjBound))).mul (Le.pairSub (le_tower3 91 (hTk40.trans hjBound)))).mul ((Le.pairSub (LiftConsistency 91 le_rfl)).mul (Le.pairSub (LiftConsistency 91 le_rfl)))).mul
      (Le.pairSub (T_mono (by omega) hjBound))))
  have c2 : T 95 j * (W (W (T 95 j)) + 1) ≤ G :=
    (((boostedConfig 2 0 ((Le.pairSub (le_tower3 0 hGrowthTrans)).mul ((Le.pairSub (self_le_T 0 _)).add Le.discriminant_estimates_le_bound)) le_rfl).trans (HasLocalSubmoduleApproximation _ le_rfl)).trans hTripleLe).trans (hGrowth.trans hA0Le)
  obtain ⟨A, B, Y, hOneLeY, y2, hCube, hDeltaFourth, hAux⟩ := cr _ _ _ D _ _ o _ _ _ _ (by omega) (by omega) ((LiftConsistency 33 (boostedConfig 2 0 (((Le.pairSub (le_tower3 (x := u) 0)).add
    (Le.pairSub (le_tower3 0))).add (Le.pairSub (le_tower3 0 hTripleLe))) le_rfl)).trans ((HasLocalSubmoduleApproximation 33 le_rfl).trans hA0Le)) (by positivity) construction
  have p : ∀ a x, (1 : ℝ) ≤ (T a x : ℕ) := fun a x => Nat.one_le_cast.2 (le_trans (by norm_num) (large_T a x))
  replace c1 := (Nat.cast_le (α := ℝ)).2 c1
  replace c2 := (Nat.cast_le (α := ℝ)).2 c2
  push_cast at c1 c2
  obtain ⟨g, g1, g2⟩ := en _ _ _ D _ _ o (T 50 j) _ (by omega) ((le_add_of_nonneg_left (by positivity)).trans
    (le_mul_of_one_le_left (by positivity) (p 20 (T 50 j)))) hMax2 ⟨A, B, Y, hOneLeY, y2, hCube, hDeltaFourth, fun x h => ⟨(hAux x h).1, fun a z t =>
      ((hAux x h).2 a z t).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hOmegaOne) (Nat.cast_nonneg _))⟩⟩
  exact ⟨g, g1, fun z hz => (g2 z hz).trans (basisThreePointLimit k1_2 (by positivity) (p _ _) (p _ _) (Nat.cast_nonneg _) w0.le c1 c2)⟩
end DynamicalHeightDescent.Z
