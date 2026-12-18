/- Reading edition
Defines three-point families built from shifted sums of residue inputs and shows that
renamings act pointwise, preparing statements about shifted triples arising from a
nondegenerate pair.
-/

module
public import P.AuxiliaryBounds.G.GaussianTorusOrbitModels
public import P.AuxiliaryBounds.R.RowInterpolationOfLevelFunctions
import P.AuxiliaryBounds.P.ProjectivePencilLiftLimits

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.CoordinateModels
open _root_.AuxiliaryTheory
open MetricCone PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportData W} [W.IsDense] {η l : ℝ}

def threePointSumConfig {n : ℕ} (x y : DigitFamily W n) (X Y : SampleDomain → ZMod (p ^ n)) : OnePoint (PrimeFieldClosure p) → W.M.F :=
  threePointCase (x X) (x (fun ω => X ω + Y ω) ⊞₂ y Y) (x Y)
def threePointBoxConfig {n : ℕ} (x y : DigitFamily W n) (X Y : SampleDomain → ZMod (p ^ n)) : OnePoint (PrimeFieldClosure p) → W.M.F :=
  threePointCase (x X ⊞₂ y Y) (x fun ω => X ω + Y ω) (x Y)
def shearedSum {n : ℕ} (x y : DigitFamily W n) (X Y : SampleDomain → ZMod (p ^ n)) (s : ZMod p) : W.M.F :=
  (x X ⊞₂ x Y) ⊞₂ (x (fun ω => X ω + (s.val : ZMod (p ^ n)) * Y ω) ⊞₂ y Y)

omit [W.IsDense] in
private theorem smul_threePointCase (σ : RenamingGroup) (a b c : W.M.F) (v : OnePoint (PrimeFieldClosure p)) :
    σ • threePointCase a b c v = threePointCase (σ • a) (σ • b) (σ • c) v := by
  unfold threePointCase; split_ifs <;> rfl
theorem levelLift_spec (h : PrimeCoordinates.WindowBounds p η l) (L : OrderedLevels D η l) (j : ℕ)
    {X Y : SampleDomain → ZMod (p ^ (j + 1))}
    (hE : Uniform2 (pair2 X Y)) :
    let x := DigitFamily.mul (lo η l).toNNReal (L.G (j + 1))
    let y := DigitFamily.mul (lo η l).toNNReal ((L.G j).up (j + 1))
    projectiveLimit p (threePoints p) (threePointSumConfig x y X Y) = projectiveLimit p (threePoints p) (threePointBoxConfig x y X Y) ∧
      ∀ s : ZMod p, dist (supportFiberLimit p (threePoints p) (threePointSumConfig x y X Y) (embed2 p s)) (shearedSum x y X Y s) ^ 2 ≤
        2 * (η * l) ^ 2 * logWindowWidth η := by
  intro x y
  obtain ⟨O, hOSpec, -⟩ := L.step j
  have hG := L.good j
  have hq := hOSpec.smul h hG (lo η l).toNNReal
  rw [mul_one] at hq
  have hP := DigitPartitions.nondegenerate_pair_evenLinearForm (1 : LinearGroup p j) zero_ne_one
  obtain ⟨σ, rfl, rfl⟩ := Uniform2.conj_pair hP hE
  have hy (E) (hRenamed : Uniform2 E) :
      σ • ((lo η l).toNNReal • (L.G j).up (j + 1) E) = y (rename2 σ E) := by
    rw [smul_comm, Pigeonhole2.eqv_up2 h hG σ E hRenamed]
  have uS (s) := (nondegenerate_shear (p := p) hP s).1
  have uXY : Uniform2 fun ω => WindowEstimates.firstEvenForm p j ω + WindowEstimates.secondEvenForm p j ω := (hP.pair_add_comp_left id).of_pair_left
  refine ⟨WindowEstimates.projective_limit_eq_of_fiber_eq_off_support fun s hs => ?_, fun s => ?_⟩
  on_goal 2 =>
    have := WindowEstimates.window_lift_at_finite_point h hG hq s
    dsimp only at this
    rw [← _root_.dist_smul σ] at this
  on_goal 1 =>
    obtain ⟨a1, a2⟩ := WindowEstimates.lift_of_outside_or_embedded_point h hG hq (Or.inl hs)
    obtain ⟨hLiftFirst, hLiftSecond⟩ := WindowEstimates.lift_at_supported_or_rational_point h hG hq (Or.inl hs)
    have := congrArg (σ • ·) (O.eq_of_map_eq h hG a1 hLiftFirst (a2.trans hLiftSecond.symm))
  all_goals
    simp only [WindowEstimates.smul_support_fiber_limit, smul_threePointCase, smul_box2, Pigeonhole2.generatorShiftedStep, component2, hq.symmetric2.eqv σ _ hP.of_pair_left,
      hq.symmetric2.eqv σ _ hP.snd, hy _ hP.snd, hq.symmetric2.eqv σ _ uXY, hq.symmetric2.eqv σ _ (uS _).of_pair_left,
      hy _ (uS _).snd] at this
    exact this
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.CoordinateModels
