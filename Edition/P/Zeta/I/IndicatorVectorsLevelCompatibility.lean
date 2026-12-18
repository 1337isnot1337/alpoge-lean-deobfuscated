/- Reading edition
Defines indicator vectors of finite index sets and a diagonal scaling map, using them to
show every cyclic span is level compatible with each integer weight. It also shows lattice
expressions survive negating the weight. The archive name toFamily2 v is the cyclic span of
v. The flatten names concern diagonal scaling by v, not flattening a nested structure.
-/

module
public import P.Zeta.B.BinomialShellPointDefinitions
public import P.CoordinateModels.C.CoordinateGradingsAndEquivariance
public import P.CoordinateModels.C.CyclotomicDefectIdealLatticeExpr
public import P.CoordinateModels.O.OverClosureAndLevelCompatibility
public import P.CoordinateModels.S.SupportedSubmodulesAndFilters
public import P.CoordinateModels.L.LevelCompatibleLatticeReindexing

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ProjectiveLineShells.LevelCompatibility

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone

variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : TorusOrbits m Ω κ)

theorem latticeExpr_neg {w : ℕ → ℤ} {B : Condition p m} (h : X.LatticeExpr w B) : X.LatticeExpr (-w) B := by
  refine ⟨h.1, fun k hk => ?_⟩
  have hk' : B ≤ supportedOn p m {l | (-k) l = w l} := by
    refine le_trans hk (supportedOn_mono ?_)
    intro l hl
    simp only [Set.mem_setOf_eq, Pi.neg_apply, Finsupp.coe_neg] at hl ⊢
    omega
  have h2 := h.2 (-k) hk'
  unfold TorusOrbits.levelCompatible at h2 ⊢
  have h3 := TorusOrbits.bounded_neg h2
  rwa [neg_neg] at h3

def indicatorVector (s : Finset ℕ) : LevelVector p m := ∑ l ∈ s, (basisVector l : LevelVector p m)

theorem indicatorVector_apply_mem {s : Finset ℕ} {a : ℕ} (ha : a ∈ s) : (indicatorVector s : LevelVector p m) a = 1 := by
  unfold indicatorVector
  rw [Finsupp.finset_sum_apply]
  simp [Finsupp.single_apply, ha]

theorem indicatorVector_mem_supportedOn (s : Finset ℕ) : (indicatorVector s : LevelVector p m) ∈ supportedOn p m (s : Set ℕ) := by
  unfold indicatorVector
  exact Submodule.sum_mem _ fun l hl => basisVector_mem_supportedOn (Finset.mem_coe.2 hl)

theorem latticeExpr_span_indicator (s : Finset ℕ) (k : ℕ →₀ ℤ) : X.LatticeExpr k (toFamily2 (indicatorVector s : LevelVector p m)) := by
  have hB : (toFamily2 (indicatorVector s : LevelVector p m)).FG := Submodule.fg_span_singleton _
  have hle : toFamily2 (indicatorVector s : LevelVector p m) ≤ supportedOn p m (s : Set ℕ) :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (indicatorVector_mem_supportedOn s)
  induction k using Finsupp.induction_linear with
  | zero =>
    exact TorusOrbits.LatticeExpr.of_le_const_level hB (c := 0) (le_trans hle (supportedOn_mono fun l _ => by simp))
  | add f g hf hg =>
    have h := TorusOrbits.LatticeExpr.add hf hg
    rwa [← Finsupp.coe_add] at h
  | single a c =>
    by_cases ha : a ∈ s
    · have h1 : X.LatticeExpr (Finsupp.single a (1 : ℤ)) (toFamily2 (indicatorVector s : LevelVector p m)) :=
        TorusOrbits.LatticeExpr.of_base hB (X.single_weight_line_of_coord_eq_one (indicatorVector_apply_mem ha))
      induction c using Int.induction_on with
      | zero => simpa using TorusOrbits.LatticeExpr.of_le_const_level hB (w := (0 : ℕ → ℤ)) (c := 0) (le_trans hle (supportedOn_mono fun l _ => by simp))
      | succ n ih =>
        have h := TorusOrbits.LatticeExpr.add ih h1
        rwa [← Finsupp.coe_add, ← Finsupp.single_add] at h
      | pred n ih =>
        have h := TorusOrbits.LatticeExpr.add ih (latticeExpr_neg X h1)
        rwa [← Finsupp.coe_neg, ← Finsupp.coe_add, ← Finsupp.single_neg, ← Finsupp.single_add,
          ← sub_eq_add_neg] at h
    · refine TorusOrbits.LatticeExpr.of_le_const_level hB (c := 0) (le_trans hle (supportedOn_mono fun l hl => ?_))
      have hla : l ≠ a := fun e => ha (e ▸ Finset.mem_coe.1 hl)
      simp [Finsupp.single_apply, Ne.symm hla]

def diagonalScaleMap (v : LevelVector p m) : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] LevelVector p m :=
  Finsupp.linearCombination (ZMod (p ^ (m + 1))) fun l => Finsupp.single l (v l)

theorem flatten_indicator_support (v : LevelVector p m) : diagonalScaleMap v (indicatorVector v.support) = v := by
  unfold diagonalScaleMap indicatorVector
  rw [map_sum]
  simp only [Finsupp.linearCombination_single, one_smul]
  exact Finsupp.sum_single v

theorem respectsWeights_flatten (v : LevelVector p m) (w : ℕ → ℤ) : respectsWeights (diagonalScaleMap v) w w := by
  intro l
  unfold diagonalScaleMap
  rw [Finsupp.linearCombination_single, one_smul]
  exact Finsupp.single_mem_supported _ _ (show l ∈ {l' | w l' = w l} from rfl)

theorem levelCompatible_span (v : LevelVector p m) (k : ℕ →₀ ℤ) : X.levelCompatible k (toFamily2 v) := by
  have h := TorusOrbits.LatticeExpr.map (latticeExpr_span_indicator X v.support k) (respectsWeights_flatten v k)
  rw [Submodule.map_span, Set.image_singleton, flatten_indicator_support] at h
  exact TorusOrbits.LatticeExpr.base_of_self h

theorem primeEventual_of_basis_element (k : ℕ →₀ ℤ) (w : LevelVector p m) (j : ℕ) : PrimeEventualFamily (X.leftComponent k) p fun _ (_ : Unit) => X.ζ (linearCombo w j) := by
  have h := levelCompatible_span X ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • w) k
  unfold TorusOrbits.levelCompatible at h
  unfold linearCombo
  exact h

end ZetaTheory.ProjectiveLineShells.LevelCompatibility
