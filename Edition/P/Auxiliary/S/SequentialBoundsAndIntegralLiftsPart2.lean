/- Reading edition
Develops sequential coefficient bounds for integer tensors, showing they add under
pairing, scale under tensor powers, transfer to weighted grid contractions, and yield
integral lifts with controlled valuation growth.
-/

module

public import P.Auxiliary.G.GridBoundaryFamilyLowerBoundPart2
public import P.Auxiliary.S.SequentialProbabilityBound
import P.Auxiliary.G.GridContractionOrderBoundsPart2
import P.Auxiliary.P.PatternTailEstimatesPart2
import P.Auxiliary.S.SupportIntegralPositionBoundsPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {V : Type} {Wi2 Wo OtherInput OtherOutput : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (Wi2 v)]
  [∀ v, Fintype (Wo v)] [∀ v, Fintype (OtherInput v)] [∀ v, Fintype (OtherOutput v)]

theorem HasSequentialBound.pairedTensor {S : (∀ v, Wi2 v × Wo v) → ℚ} {T : (∀ v, OtherInput v × OtherOutput v) → ℚ} {ord : V → ℕ}
    {h h' : ℝ} (hS : HasSequentialBound S ord h) (hT : HasSequentialBound T ord h') : HasSequentialBound (pairedTensor S T) ord (h + h') :=
  PowerBounds.sequential_bound_tensor hS hT

theorem HasSequentialBound.pairedTensorPow {T : (∀ v, Wi2 v × Wo v) → ℚ} {ord : V → ℕ} {h : ℝ} (hT : HasSequentialBound T ord h)
    (n : ℕ) : HasSequentialBound (pairedTensorPow n T) ord (n * h) :=
  PowerBounds.sequential_bound_tensor_pow hT n

theorem sequential_bound_of_fiber_mass {T : (∀ v, Wi2 v × Wo v) → ℚ} {ord : V → ℕ} (hOrdInjective2 : Function.Injective ord)
    (t : V) (ht : ∀ v ≠ t, ord t < ord v) [Subsingleton (Wi2 t)] (hW : ∀ v ≠ t, Subsingleton (Wo v))
    {h : ℝ} (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h) :
    HasSequentialBound T ord h :=
  PowerBounds.sequential_bound_of_fiber_mass hOrdInjective2 t ht hW hh

variable {T : (∀ v, Wi2 v × Wo v) → ℚ} {m R ν : ℕ}
  {u : (V → Fin m) → (Fin ν → (∀ v, Wi2 v) × Fin R) → Fin ν → ∀ v, Wo v}
  {θ : (V → Fin m) → (Fin ν → (∀ v, Wi2 v) × Fin R) → ℚ}

theorem grid_pow_transform_integral (hT : Integral T) (hθ : ∀ b z, θ b z = 0 ∨ θ b z = 1) :
    Integral (((gridFamily T m R).scale2 ν).weightedContraction u θ) := fun x => by
  rw [PowerBounds.weightedContraction_eq_grid]
  simpa using PowerBounds.gridContraction_int_multiple _ hθ (G := fun _ => scale2 ν T) (N := 1) (e := fun _ => 0)
    (fun _ w => (hT.scale2 ν w).imp fun n h => by simp [h]) x

theorem grid_pow_transform_abs_le {ord : V → ℕ} {h : ℝ} (hT : HasSequentialBound T ord h) (hR : 0 < R)
    (hθ : ∀ b z, θ b z = 0 ∨ θ b z = 1) (x) :
    |((((gridFamily T m R).scale2 ν).weightedContraction u θ x : ℚ) : ℝ)| ≤
      Real.exp (ν * (m + 1) ^ Fintype.card V * (h + Real.log R)) := by
  rw [PowerBounds.weightedContraction_eq_grid_split]
  refine (le_of_eq (by congr!)).trans ((PowerBounds.gridContraction_le_of_sequential (c := (R : ℝ) ^ ν)
    (PowerBounds.sequential_bound_tensor_pow hT ν) (by positivity)
    (fun q a v => (fun i => (a i).1 v, fun i => u q a i v)) hθ (fun _ => PowerBounds.sum_prod_replicated_coordinates)
    fun s => (fun i => (x s i).1, fun i => (x s i).2)).trans ?_)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀ (by exact_mod_cast hR))
    (Nat.pow_le_pow_left m.le_succ _)) (by positivity)).trans_eq ?_
  rw [← mul_pow, ← Real.exp_log (pow_pos (Nat.cast_pos.2 hR) ν), ← Real.exp_add,
    ← Real.exp_nat_mul, Real.log_pow]
  push_cast
  ring_nf

set_option linter.unusedVariables false in
theorem exists_grid_pow_integral_approx (F : Flat) (y : V → EuclideanPlane) (hT : Integral T) (h0 : T ≠ 0)
    {Y : (∀ v, Wi2 v × Wo v) → ℚ} (hY : Integral Y) {N : ℕ} (hN : ∀ x, ∃ n : ℤ, T x - Y x = N * n)
    {η κ : ℝ} (hη : 0 ≤ η) (hκ : κ ∈ Set.Icc 0 1)
    (hF : Y ≠ 0 → F.val (mkLabeled Y y) ≤ F.val (mkLabeled T y) - η) (m R : ℕ) :
    ∃ H : ℝ, ∀ (ν : ℕ) u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) →
      ∃ a : (∀ s : GridBoundary V m, Fin ν → Wi2 s.1.2 × Wo s.1.2) → ℚ, Integral a ∧
        (∀ x, |(a x : ℝ)| ≤ Real.exp (H * ν)) ∧
        (∀ x, ∃ n : ℤ, ((gridFamily T m R).scale2 ν).weightedContraction u θ x - a x =
          N ^ ⌊(1 - κ) * (ν * (m + 1) ^ Fintype.card V)⌋₊ * n) ∧
        (a ≠ 0 → F.val (mkLabeled a fun s => gridLabel y s.1) ≤
          ν * (m + 1) ^ Fintype.card V * (F.val (mkLabeled T y) + Flat.halfSupportIntegral y * Real.log 4 - κ * η) +
            (Flat.halfSupportIntegral fun s : GridBoundary V m => gridLabel y s.1) *
              ((m + 1) ^ Fintype.card V * Real.log (ν + 1))) := by
  classical
  have hE : Integral (T - Y) := fun x => (hN x).imp' (N * ·) fun n h => by simp [h]
  have hg0 := mul_nonneg (F.g_nonneg2 y) (Real.log_nonneg one_le_two)
  set f := fun x => |(Y x : ℝ)| + |((T - Y) x : ℝ)|
  set D : ℝ := (Fintype.card ((∀ v, Wi2 v) × Fin R) : ℝ) ^ m ^ Fintype.card V *
    (2 * ∑ x, f x) ^ (m + 1) ^ Fintype.card V
  refine ⟨Real.log (D + 1), fun ν u θ hθ => ⟨PowerBounds.patternTail Y (T - Y)
    (fun q a v i => ((a i).1 v, u q a i v)) θ (κ * (ν * (m + 1) ^ Fintype.card V)),
    PowerBounds.integral_patternTail _ hθ hY hE _, fun x => ?_, fun x => ?_, fun ha => ?_⟩⟩
  · refine (PowerBounds.abs_patternTail_le _ hθ (fun x => single_le_sum (f := f)
      (fun _ _ => by positivity) (mem_univ x)) (sum_nonneg fun _ _ => by positivity) _ x).trans ?_
    rw [← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < D + 1), Real.rpow_natCast]
    calc _ = D ^ ν := by simp only [Fintype.card_fun, Fintype.card_fin, D]; push_cast; ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) ν
  · refine (PowerBounds.gridContraction_sub_tail_int_multiple _ hθ hY (E := T - Y) hN ?_ x).imp fun n hn => by
      rw [PowerBounds.weightedContraction_eq_grid, ← hn, add_sub_cancel]
    linarith [Nat.floor_le (mul_nonneg (sub_nonneg.2 hκ.2)
      (by positivity : (0 : ℝ) ≤ ν * (m + 1) ^ Fintype.card V))]
  · refine (PowerBounds.val_patternTail_le _ F y hη (fun h => (hF h).trans (by linarith))
      (PowerBounds.val_sub_le_of_val_le _ y fun h => (hF h).trans (by linarith)) ha).trans_eq ?_
    simp only [TensorPowers.g_eq_halfSupport, ← halfSupport_eq_halfPerimeter, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring

end AuxiliaryTheory.PlanarValuation
