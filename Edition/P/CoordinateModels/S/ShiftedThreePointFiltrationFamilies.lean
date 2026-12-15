/- Reading edition
Defines two three-point filtration families and a finite-slope sum from paired level
functions, and proves that renaming commutes with three-point evaluation.
-/

module
public import P.CoordinateModels.Z.ZetaEmbeddingsOfLevelLattices
public import P.PrimeCoordinates.I.IntervalDimensionRowInterpolation
import P.CoordinateModels.S.StandardPencilShiftedLiftEstimates

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} [W.IsDense] {η l : ℝ}

def middleShiftedTriple {n : ℕ} (x y : LevelFunction W n) (X Y : SampleDomain → ZMod (p ^ n)) : OnePoint (PrimeFieldClosure p) → W.M.F :=
  threePointFun (x X) (x (fun ω => X ω + Y ω) ⊞₂ y Y) (x Y)
def firstShiftedTriple {n : ℕ} (x y : LevelFunction W n) (X Y : SampleDomain → ZMod (p ^ n)) : OnePoint (PrimeFieldClosure p) → W.M.F :=
  threePointFun (x X ⊞₂ y Y) (x fun ω => X ω + Y ω) (x Y)
def finiteSlopeSum {n : ℕ} (x y : LevelFunction W n) (X Y : SampleDomain → ZMod (p ^ n)) (s : ZMod p) : W.M.F :=
  (x X ⊞₂ x Y) ⊞₂ (x (fun ω => X ω + (s.val : ZMod (p ^ n)) * Y ω) ⊞₂ y Y)

omit [W.IsDense] in
private theorem smul_threePointFamily (σ : RenamingGroup) (a b c : W.M.F) (v : OnePoint (PrimeFieldClosure p)) :
    σ • threePointFun a b c v = threePointFun (σ • a) (σ • b) (σ • c) v := by
  unfold threePointFun
  split_ifs <;> rfl

theorem shifted_triples_of_nondegenerate_pair (h : PrimeCoordinates.Orthogonal2 p η l) (L : OrderedLevels D η l) (j : ℕ) {X Y : SampleDomain → ZMod (p ^ (j + 1))}
    (hE : Uniform2 (pair2 X Y)) :
    let x := LevelFunction.mul (lo η l).toNNReal (L.G (j + 1))
    let y := LevelFunction.mul (lo η l).toNNReal ((L.G j).up (j + 1))
    projectiveLimit p (threePoints p) (middleShiftedTriple x y X Y) = projectiveLimit p (threePoints p) (firstShiftedTriple x y X Y) ∧
      ∀ s : ZMod p, dist (supportFiberLimit p (threePoints p) (middleShiftedTriple x y X Y) (embed2 p s)) (finiteSlopeSum x y X Y s) ^ 2 ≤
        2 * (η * l) ^ 2 * dyadicScale η := by
  intro x y
  obtain ⟨O, hG', -⟩ := L.step j
  have hG := L.good j
  have hx : O.Lift (lo η l).toNNReal ((lo η l).toNNReal • windowIndicator η l) x := by
    simpa using hG'.smul h hG (lo η l).toNNReal
  have ex := hx.symmetric2.eqv
  have hYEqv : Eqv y := (O.lift_smul_up_zero h hG _).symmetric2.eqv
  obtain ⟨σ, firstStandardForm, secondStandardForm⟩ := ProjectiveLifts.exists_renaming_of_fiberCount_eq hE
  have sum : ∀ c : ZMod (p ^ (j + 1)), σ • x (fun ω => X ω + c * Y ω) =
      x fun ω => ThreePointGrowth.firstStandardForm p j ω + c * ThreePointGrowth.secondStandardForm p j ω := fun c => by
    rw [ex σ _ (hE.pair_add_function_of_snd (c * ·)).toPaired, ThreePointGrowth.firstStandardForm, ThreePointGrowth.secondStandardForm, ← firstStandardForm, ← secondStandardForm]
    rfl
  have hSumOne := sum 1
  simp only [one_mul] at hSumOne
  refine ⟨ThreePointGrowth.projectiveLimit_eq_of_eq_off_support fun s hs => MulAction.injective σ ?_, fun s => ?_⟩
  · obtain ⟨middleShift, hMiddleShiftLimit⟩ := ThreePointGrowth.lift_middle_shift_limit h hG hx (.inl hs)
    obtain ⟨shiftWitness, hRight2⟩ := ThreePointGrowth.lift_first_shift_limit h hG hx (.inl hs)
    simp only [ThreePointGrowth.smul_supportFiberLimit, middleShiftedTriple, firstShiftedTriple, smul_threePointFamily, smul_box2, ex σ _ hE.toPaired, ex σ _ hE.snd, hYEqv σ _ hE.snd, hSumOne, firstStandardForm, secondStandardForm]
    exact O.graphSubgroup_injective h hG middleShift shiftWitness (hMiddleShiftLimit.trans hRight2.symm)
  · rw [← dist_smul σ]
    simp only [ThreePointGrowth.smul_supportFiberLimit, middleShiftedTriple, finiteSlopeSum, smul_threePointFamily, smul_box2, ex σ _ hE.toPaired, ex σ _ hE.snd, hYEqv σ _ hE.snd, hSumOne, sum, firstStandardForm, secondStandardForm]
    exact ThreePointGrowth.window_lift_finite_slope_estimate h hG hx s

end AuxiliaryTheory.CoordinateModels
