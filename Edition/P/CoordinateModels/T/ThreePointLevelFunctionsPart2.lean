/- Reading edition
Defines three-point functions and mixed sums built from two level functions on random
variables modulo pⁿ, proving that renaming permutations commute with the three-point
construction.
-/

module
public import P.CoordinateModels.Z.ZetaEmbeddingsOfLevelLatticesPart3
public import P.PrimeCoordinates.M.MixedLevelFunctionInterpolationPart2
import P.CoordinateModels.Z.ZilberPinkPencilLiftEstimates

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
  unfold threePointFun; split_ifs <;> rfl
theorem shifted_triples_of_nondegenerate_pair (h : PrimeCoordinates.WindowParameterBounds p η l) (L : OrderedLevels D η l) (j : ℕ)
    {X Y : SampleDomain → ZMod (p ^ (j + 1))}
    (hE : Uniform2 (pair2 X Y)) :
    let x := LevelFunction.mul (lo η l).toNNReal (L.G (j + 1))
    let y := LevelFunction.mul (lo η l).toNNReal ((L.G j).up (j + 1))
    projectiveLimit p (threePoints p) (middleShiftedTriple x y X Y) = projectiveLimit p (threePoints p) (firstShiftedTriple x y X Y) ∧
      ∀ s : ZMod p, dist (supportFiberLimit p (threePoints p) (middleShiftedTriple x y X Y) (embed2 p s)) (finiteSlopeSum x y X Y s) ^ 2 ≤
        2 * (η * l) ^ 2 * dyadicScale η := by
  intro x y
  obtain ⟨O, hOSpec, -⟩ := L.step j
  have hG := L.good j
  have hq := hOSpec.smul h hG (lo η l).toNNReal
  rw [mul_one] at hq
  have hP := DigitPartitions.nondegenerate_basis_pair (1 : LinearGroup p j) zero_ne_one
  obtain ⟨σ, rfl, rfl⟩ := Uniform2.conj_pair hP hE
  have hy (E) (hRenamed : Uniform2 E) :
      σ • ((lo η l).toNNReal • (L.G j).up (j + 1) E) = y (rename2 σ E) := by
    rw [smul_comm, ProjectiveGram.up_successor_equivariant h hG σ E hRenamed]
  have uS (s) := (nondegenerate_shear (p := p) hP s).1
  have uXY : Uniform2 fun ω => WindowEstimates.firstStandardForm p j ω + WindowEstimates.secondStandardForm p j ω := (hP.pair_add_function_of_snd id).toPaired
  refine ⟨WindowEstimates.projectiveLimit_eq_of_eq_off_support fun s hs => ?_, fun s => ?_⟩
  on_goal 2 =>
    have := WindowEstimates.window_lift_finite_slope_estimate h hG hq s
    dsimp only at this
    rw [← _root_.dist_smul σ] at this
  on_goal 1 =>
    obtain ⟨a1, a2⟩ := WindowEstimates.lift_middle_shift_limit h hG hq (Or.inl hs)
    obtain ⟨hLiftFirst, hLiftSecond⟩ := WindowEstimates.lift_first_shift_limit h hG hq (Or.inl hs)
    have := congrArg (σ • ·) (O.graphSubgroup_injective h hG a1 hLiftFirst (a2.trans hLiftSecond.symm))
  all_goals
    simp only [WindowEstimates.smul_supportFiberLimit, smul_threePointFamily, smul_box2, ProjectiveGram.scaledShiftFamily, component2, hq.symmetric2.eqv σ _ hP.toPaired,
      hq.symmetric2.eqv σ _ hP.snd, hy _ hP.snd, hq.symmetric2.eqv σ _ uXY, hq.symmetric2.eqv σ _ (uS _).toPaired,
      hy _ (uS _).snd] at this
    exact this
end AuxiliaryTheory.CoordinateModels
