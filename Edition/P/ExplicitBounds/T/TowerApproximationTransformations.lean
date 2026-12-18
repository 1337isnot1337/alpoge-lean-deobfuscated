/- Reading edition
Transfers towerApproximation by centering, zero extension, nonnegative scaling, two-way
tailWeight-ordered linear updates, and diagonal scaling (+2 * T to m for |β| or |∏ β| in
(0, exp T]). Converts to admissibleFamily with error e + frameApproximationError * ∑ a.
-/

import P.ExplicitBounds.F.FiltrationApproximationTransfer
import P.ExplicitBounds.T.TowerCombinationGeometry
import P.ExplicitBounds.P.PowerHeightArithmetic

open scoped NNReal BigOperators

noncomputable section

namespace ArithBounds.TowerApproximation2

open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone

def towerApproxCentering : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntRandomVariable) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ),
    towerApproximation S Z a y e p m → towerApproximation S Z a y.centerByFirstMoment e p m

theorem tower_approx_centered : towerApproxCentering := by
  intro A d n S σ _ _ Z a y e p m h
  obtain ⟨B, hB, hq⟩ := approx_centered S Z _ y e p m h
  refine ⟨B, hB, fun P hP hNotMem17 E hE => ?_⟩
  have hc : (S.primePowerCombination P E a).centerByFirstMoment = S.primePowerCombination P E a := by
    simp [Filtration2.centerByFirstMoment, (S.primePowerCombinationLaws P hP).mean E a hE.1]
  simpa only [hc] using hq P hP hNotMem17 E hE

def towerApproxZeroExtension : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (i : τ ↪ σ) (Z : σ → IntRandomVariable) (a : σ × Fin n → ℝ≥0)
      (y : A.M.F) (e p m : ℝ),
    towerApproximation S (Z ∘ i) (fun x => a (i x.1, x.2)) y e p m →
        (∀ x, x.1 ∉ Set.range i → a x = 0) → towerApproximation S Z a y e p m

theorem tower_approx_extend_zero : towerApproxZeroExtension := by
  intro A d n S σ _ _ τ _ _ i Z a y e p m ⟨B, hB, hq⟩ ha
  refine ⟨B, hB, fun P hP hNotMem17 E hE => ?_⟩
  dsimp only
  rw [(S.primePowerCombinationLaws P hP).sub E i a hE.1 ha]
  exact hq P hP hNotMem17 (E ∘ i) (mod_approx_restrict _ Z E p hE i)

def towerApproxScaling : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntRandomVariable) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (ξ : ℝ≥0),
    towerApproximation S Z a y e p m → towerApproximation S Z (ξ • a) (ξ • y) (ξ * e) p m

theorem tower_approx_smul : towerApproxScaling := by
  intro A d n S σ _ _ Z a y e p m ξ ⟨B, hB, hq⟩
  refine ⟨B, hB, fun P hP hNotMem17 E hE => ?_⟩
  dsimp only
  rw [ArithmeticModel.reduce_smul, (S.primePowerCombinationLaws P hP).smul E ξ a hE.1, MetricCone.dist_smul_smul]
  exact mul_le_mul_of_nonneg_left (hq P hP hNotMem17 E hE) ξ.coe_nonneg

def towerToFrameApproximation : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntRandomVariable) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ),
    towerApproximation S Z a y e p m →
        approximatesResidues S Z (fun P E => S.admissibleFamily P E a) y (e + S.frameApproximationError * ∑ x, (a x : ℝ)) p m

theorem frame_approx_of_tower_approx : towerToFrameApproximation := by
  intro A d n S σ _ _ Z a y e p m ⟨B, hB, hq⟩
  refine ⟨B, hB, fun P hP hNotMem17 E hE => ?_⟩
  calc dist (A.reduceFiltration P y) (S.admissibleFamily P E a)
      ≤ dist (A.reduceFiltration P y) (S.primePowerCombination P E a) + dist (S.primePowerCombination P E a) (S.admissibleFamily P E a) := dist_triangle
          _ _ _
    _ ≤ e + S.frameApproximationError * ∑ x, (a x : ℝ) := add_le_add (hq P hP hNotMem17 E hE)
        ((dist_comm _ _).le.trans (S.frameApproximationBound P hP E a hE.1))

def towerApproxLinearUpdate : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntRandomVariable) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (α γ : σ) (β χ : ℤ) (T :
          ℝ),
    α ≠ γ → β ≠ 0 → |(β : ℝ)| ≤ Real.exp T →
        (∀ l, tailWeight (fun j => a (α, j)) l ≤ tailWeight (fun j => a (γ, j)) l) →
    (towerApproximation S Z a y e p m → towerApproximation S (updateLinearCombination Z α γ β χ) a y e p (m + 2 *
        T)) ∧
      (towerApproximation S (updateLinearCombination Z α γ β χ) a y e p m → towerApproximation S Z a y e p (m + 2 *
          T))

theorem tower_approx_linear_update_both_ways : towerApproxLinearUpdate := by
  intro A d n S σ _ _ Z a y e p m α γ β χ T hAlpha hβ hT hLevelLe
  have hunit := all_but_few_not_dvd S β T hβ (by simpa [Int.cast_abs] using hT)
  refine ⟨fun h => all_but_few_mono S _ _ _ _ (all_but_few_and S _ _ _ _ h hunit) le_rfl ?_,
    fun h => all_but_few_mono S _ _ _ _ (all_but_few_and S _ _ _ _ h hunit) le_rfl ?_⟩
  · rintro P hP ⟨h, -, hu⟩ E' hModApproxEPrime
    obtain ⟨E, hE, rfl⟩ := mod_approx_row_op_inv _ Z E' p α γ β χ hAlpha hu hModApproxEPrime
    dsimp only
    rw [(S.primePowerCombinationLaws P hP).invariant_under_unit_shear E a α γ _ _ hAlpha hu hE.1 hLevelLe]
    exact h E hE
  · rintro P hP ⟨h, -, hu⟩ E hE
    dsimp only
    rw [← (S.primePowerCombinationLaws P hP).invariant_under_unit_shear E a α γ _ _ hAlpha hu hE.1 hLevelLe]
    exact h _ (mod_approx_row_op _ Z E p α γ β χ hE hAlpha hu)

def towerApproxDiagonalScaling : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntRandomVariable) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (β : σ → ℤ) (T : ℝ),
    towerApproximation S Z a y e p m → ∏ α, β α ≠ 0 → |((∏ α, β α : ℤ) : ℝ)| ≤ Real.exp T →
    towerApproximation S (fun α ω => β α * Z α ω) a y e p (m + 2 * T)

theorem tower_approx_diagonal_scaling : towerApproxDiagonalScaling := by
  intro A d n S σ _ _ Z a y e p m β T h hβ hT
  have hunit := all_but_few_not_dvd S (∏ α, β α) T hβ (by simpa [Int.cast_abs] using hT)
  refine all_but_few_mono S _ _ _ _ (all_but_few_and S _ _ _ _ h hunit) le_rfl ?_
  rintro P hP ⟨h, -, hu⟩ E' hModApproxEPrime
  have hu' (α : σ) : IsUnit ((β α : ℤ) : ZMod ((P : ℕ) ^ n)) :=
    isUnit_of_dvd_unit (map_dvd (Int.castRingHom _) (Finset.dvd_prod_of_mem β
      (Finset.mem_univ α))) hu
  let u (α : σ) : (ZMod ((P : ℕ) ^ n))ˣ := (hu' α).unit
  let Φ : (σ → ZMod ((P : ℕ) ^ n)) →+ (σ → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun v α => ((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) * v α
      map_zero' := funext fun _ => mul_zero _
      map_add' := fun v w => by funext α; simp [mul_add] }
  have hE := mod_approx_push_hom _ (fun α ω => β α * Z α ω) E' p Z Φ hModApproxEPrime
    (fun w => ⟨fun α => u α * w α, funext fun α => (u α).inv_mul_cancel_left (w α)⟩)
    (fun ω => funext fun α => by
      simp only [Φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_mul]
      rw [← (hu' α).unit_spec]
      exact (u α).inv_mul_cancel_left _)
  have hScaledPhiEq : (fun α ω => (u α : ZMod ((P : ℕ) ^ n)) * Φ (fun α' => E' α' ω) α) = E' :=
    funext fun α => funext fun ω => (u α).mul_inv_cancel_left (E' α ω)
  dsimp only
  rw [← hScaledPhiEq, S.unitScalingInvariant P hP _ a u hE.1]
  exact h _ hE

end ArithBounds.TowerApproximation2
