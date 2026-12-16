/- Reading edition
Defines scheduled constants from auxiliary statements and a level-indexed matrix growth
predicate, proving it is stable under products, sums, differences, negation, transposes,
scaling, constants and adjoint representations.
-/

import P.SpecialPoints.A.AckermannTowerComparisons
import P.SpecialPoints.I.IteratedScalesAndCoordinateBounds

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.H.G
open PureShimura2 PureShimura2.H PureShimura2.FinitenessEstimates Matrix PureShimuraBounds2.K
open Siegel2.uniformHeightOrSubspace (Control)
variable {s : Sc} {i j n : ℕ} {D : Datum2}
def ExponentVector (s : Sc) (j : ℕ) (P : ℕ → Prop) : Prop := ∃ c, levelPowerOperator s c j ∧ P c
def analyticConst (D : Datum2) := Setup6.rowSchedule fun h : BoundedInvariantProjector => h D
def periodConst (D : Datum2) := Setup6.rowSchedule fun h : LatticeCommutantBound => h D
def latticeIndexConst (D : Datum2) := Setup6.rowSchedule fun h : H.LatticeIndexBound => h D
def orbitConst2 (D : Datum2) := Setup6.rowSchedule fun h : gramFH2 => h D
def chartBoundConst (D : Datum2) := Setup6.rowSchedule fun h : VanishingPropagation => h D
def heightOrSubspaceConst (n : ℕ) := Setup6.rowSchedule fun h : Siegel2.uniformHeightOrSubspace.LatticeSpanDenominatorBound => h (Fin n × Fin n)
theorem dominanceTransferBound (s : Sc) (K : ℝ) (a k : ℕ) [h : levelPowerOperator s (a + k) i] (e : K ≤ a := by push_cast; rfl) :
    ExponentVector s i fun c => ∀ B : ℝ, 2 ≤ B → K * B ^ k ≤ B ^ c := ⟨_, h, doubleCoverPoly e k⟩
structure Z (s : Sc) (D : Datum2) : Prop extends hzPrimeBound D s.R where
  tensor2 : Control s.R (killingMatrix2 D.L ℝ) ∧ Control s.R (killingMatrix2 D.L ℝ)⁻¹
  hcAux7 : Control s.R (killingMatrix2 D.L ℂ) ∧ Control s.R (killingMatrix2 D.L ℂ)⁻¹
  w : Control s.R (toReal2 ((killingMatrix2 D.L ℤ).det • (killingMatrix2 D.L ℤ).adjugate))
  dt : levelPowerOperator s (killingMatrix2 D.L ℤ).det.natAbs 0
theorem Z.levelPowerOperator_dim (z : Z s D) : levelPowerOperator s D.n 0 := ⟨z.sz.1⟩
theorem hEstimate13 {a b c : ℕ} (p : a ≤ s.affineLineGrading j) (q : b ≤ s.affineLineGrading j) (r : c ≤ s.affineLineGrading j) : a + (b + c) ≤ s.affineLineGrading (j + 1) :=
  le_trans (by omega) (le_affineLineGrading_of_le s (3 * s.affineLineGrading j) _)
section
variable {X K : Type} [NormedField K] {w : X → ℝ → Prop} {m : X → ℝ} {M M' : X → SquareMatrix n K}
variable (s w m) in
def matrixGrowthAtLevel (j : ℕ) (M : X → SquareMatrix n K) : Prop := MainReduction3 w m (s.affineLineGrading j) M
theorem matrixGrowthAtLevel.up (h : matrixGrowthAtLevel s w m i M) (j : ℕ) (l : i ≤ j := by omega) : matrixGrowthAtLevel s w m j M := MainReduction3.up h (s.up l)
theorem matrixGrowthAtLevel.mul19 [levelPowerOperator s n 0] (h : matrixGrowthAtLevel s w 1 i M) (k : matrixGrowthAtLevel s w m j M') : matrixGrowthAtLevel s w m (max i j + 1) fun x => M x * M' x :=
  (MainReduction3.mul19 h k).up (hEstimate13 (le_affineLineGrading_of_le s n _) s.up s.up)
theorem matrixGrowthAtLevel.r [levelPowerOperator s n 0] (h : matrixGrowthAtLevel s w m i M) (k : matrixGrowthAtLevel s w 1 j M') : matrixGrowthAtLevel s w m (max i j + 1) fun x => M x * M' x :=
  (MainReduction3.r h k).up (hEstimate13 (le_affineLineGrading_of_le s n _) s.up s.up)
theorem matrixGrowthAtLevel.add (h : matrixGrowthAtLevel s w m i M) (k : matrixGrowthAtLevel s w m j M') : matrixGrowthAtLevel s w m (max i j + 1) fun x => M x + M' x :=
  (MainReduction3.add h k).up (hEstimate13 (le_affineLineGrading_of_le s 2 _) s.up s.up)
theorem matrixGrowthAtLevel.sub2 (h : matrixGrowthAtLevel s w m i M) (k : matrixGrowthAtLevel s w m j M') : matrixGrowthAtLevel s w m (max i j + 1) fun x => M x - M' x :=
  (MainReduction3.sub2 h k).up (hEstimate13 (le_affineLineGrading_of_le s 2 _) s.up s.up)
theorem matrixGrowthAtLevel.neg2 (h : matrixGrowthAtLevel s w m i M) : matrixGrowthAtLevel s w m i fun x => -M x := MainReduction3.neg2 h
theorem matrixGrowthAtLevel.translateWitt (h : matrixGrowthAtLevel s w m i M) : matrixGrowthAtLevel s w m i fun x => (M x)ᵀ := MainReduction3.translateWitt h
theorem matrixGrowthAtLevel.smul (h : matrixGrowthAtLevel s w m i M) (r : K) (e : ‖r‖ ≤ (2 : ℕ) := by norm_num) : matrixGrowthAtLevel s w m (i + 1) fun x => r • M x :=
  (MainReduction3.smul r e h).up (le_affineLineGrading_of_le s _ _)
theorem matrixGrowthAtLevel.const {C : SquareMatrix n K} (h : Control s.R C) : matrixGrowthAtLevel s w 1 0 fun _ => C := MainReduction3.const h
theorem matrixGrowthAtLevel.one2 : matrixGrowthAtLevel s w 1 0 fun _ => (1 : SquareMatrix n K) := MainReduction3.one2.up (Nat.zero_le _)
theorem matrixGrowthAtLevel.coord3 (h : ∀ x B, w x B → Control B (M x)) : matrixGrowthAtLevel s w 1 0 M := (MainReduction3.coord3 h).up (le_affineLineGrading_of_le s 1 _)
theorem matrixGrowthAtLevel.wt (h : ∀ x B, w x B → Control (m x) (M x)) : matrixGrowthAtLevel s w m 0 M := (MainReduction3.wt h).up (Nat.zero_le _)
theorem matrixGrowthAtLevel.adjoin_eq_ev (z : Z s D) {v : X → Vec2 D.n K} (h : ∀ x B, 2 ≤ B → w x B → ‖v x‖ ≤ s.R ∨ ‖v x‖ ≤ B) :
    matrixGrowthAtLevel s w 1 3 fun x => ad D.L K (v x) :=
  have := z.levelPowerOperator_dim
  have r : (1 : ℝ) ≤ s.R := Nat.one_le_cast.2 (le_affineLineGrading_of_le s 1 0)
  (MainReduction3.adjoin_eq_ev z.sz s.R fun x B b p => (h x B b p).elim (·.trans (by nlinarith)) (·.trans (by nlinarith))).up
    (le_affineLineGrading_of_le s (D.n * (s.affineLineGrading 0 * s.affineLineGrading 0) + 1) 3)
end
end PureShimuraBounds2.H.G
