/- Reading edition
Uses (8m+5)κ norm and midpoint pairing bounds on open U ⊆ admissibleWindow p. Under
withinBounds, equates S.extendedRep projective limits and finds supportFiberLimit.
-/

module
public import P.CoordinateModels.S.ShiftedThreePointFiltrationFamilies
public import P.CoordinateModels.C.CofiniteExtensionOfGradingRep
import P.CoordinateModels.C.CoordinatePlaneProjectiveBounds
import P.CoordinateModels.W.WindowTestsAndOpenSetGramBounds
import P.Auxiliary.F.FiniteSumsInFlatMetricSubcones

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime]

theorem IsModularEmbedding.norm_from_zero_sq_bound {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} {ζ : Condition p m → M.F} (h : IsModularEmbedding m κ ζ) (g : LinearGroup p m) :
    norm2 (projectiveLimit p (threePoints p) (threePointFun (ζ (.span _ {PrimeCoordinates.basisImage g 0})) (ζ (skewLattice g 1)) (ζ (.span _ {PrimeCoordinates.basisImage g 1})))) ^ 2 ≤
      (8 * m + 5) * κ ∧
    norm2 (projectiveLimit p (threePoints p) (threePointFun (ζ (skewLattice g 0)) (ζ (.span _ {PrimeCoordinates.basisImage g 0 + PrimeCoordinates.basisImage g 1})) (ζ (.span _ {PrimeCoordinates.basisImage g 1})))) ^ 2 ≤
      (8 * m + 5) * κ ∧
    ∀ s, norm2 (ζ (.span _ {PrimeCoordinates.basisImage g 0, PrimeCoordinates.basisImage g 1}) ⊞₂ ζ (skewLattice g s)) ^ 2 = (8 * m + 5) * κ :=
  ⟨WeightedProjectiveGeometry.norm_limit_slopeBlock_one_sq_le g h, WeightedProjectiveGeometry.norm_limit_slopeBlock_zero_sq_le g h, WeightedProjectiveGeometry.norm_plane_box_slopeBlock_sq g h⟩

variable {W : ResidueClosureModel p} {D : WeightedSupportSystem W} [W.IsDense] (S : WindowWeightScheme D) {U : Set ℝ} (hU : IsOpen U) (hI : U ⊆ admissibleWindow p)
include hU hI

theorem WindowWeightScheme.pairing_lower_bound_of_nondegenerate_pair {X Y : SampleDomain → ZMod (p ^ (m + 1))} (hE : Uniform2 (pair2 X Y)) (s : ZMod p) :
    let x := S.G (identityIndicatorWeight U) (m + 1) (m + 1)
    let y := S.G (identityIndicatorWeight U) (m + 1) m
    let h := projectiveLimit p (threePoints p) (middleShiftedTriple x y X Y)
    let h' := projectiveLimit p (threePoints p) (firstShiftedTriple x y X Y)
    ∀ ξ, ξ = h ∨ ξ = h' ∨ ξ = CompleteCATZeroSpace.mid h h' →
      (8 * m + 5) * logInner p (identityIndicatorWeight U) (identityIndicatorWeight U) ≤ pairing2 (LocalModels.ProjectiveFiltration.eval2 ξ (embed2 p s)) (finiteSlopeSum x y X Y s) := by
  intro x y h h' ξ hξ
  refine WeightedProjectiveGeometry.gram_open_lower_bound_of_tests hE S s hU hI fun η l par sub => ?_
  obtain ⟨first, second⟩ := WeightedProjectiveGeometry.norm_sq_le_gram_projectiveLimits S hE ((isWindowWeight_windowIndicator (sub.trans hI)).smul _) (isWindowWeight_identityIndicator hU.measurableSet hI)
    (WeightedProjectiveGeometry.scaledWindow_le_restrictedWeight sub)
  rw [← (WeightedProjectiveGeometry.window_limits_eq_and_fiber_dist_le hE S par (sub.trans hI)).1] at second
  rcases hξ with rfl | rfl | rfl
  exacts [first, second, WeightedProjectiveGeometry.le_gram_mid first second]

omit hU hI in
private theorem WindowWeightScheme.block_filtration_span_singleton {γ : ℝ → ℝ≥0} (hγ : isWindowWeight p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) {a : LevelVector p m} (ha : IsPrimitive2 a) :
    S.extendedRep γ lam ι (.span _ {a}) = S.G γ (m + 1) (m + 1) (coordForm ι a) := by
  rw [← linePoint_full, S.extendedRep_of_fg (linePoint_fg _ _), S.finiteBlockFiltration_linePoint hγ ha le_rfl]

omit hU hI in
private theorem WindowWeightScheme.block_filtration_diagonal_pair {γ : ℝ → ℝ≥0} (hγ : isWindowWeight p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (g : LinearGroup p m) {j : ℕ}
    (hj : j ≤ m + 1) : S.extendedRep γ lam ι (diagonal2 g ![m + 1, j]) =
      S.G γ (m + 1) (m + 1) (coordForm ι (PrimeCoordinates.basisImage g 0)) ⊞₂ S.G γ (m + 1) j (coordForm ι (PrimeCoordinates.basisImage g 1)) := by
  rw [S.extendedRep_of_fg (diagonal_fg _ _), S.finiteBlockFiltration_diagonal hγ (Fin.forall_fin_two.2 ⟨le_rfl, hj⟩), WindowWeightScheme.diagonalGeneratorSum, cone_sum_fin_two]
  rfl

omit hU hI in
private theorem WindowWeightScheme.block_filtration_shear_and_line {γ : ℝ → ℝ≥0} (hγ : isWindowWeight p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (g : LinearGroup p m)
    (s : ZMod (p ^ (m + 1))) :
    S.extendedRep γ lam ι (skewLattice g s) = S.G γ (m + 1) (m + 1) (fun ω => coordForm ι (PrimeCoordinates.basisImage g 0) ω + s * coordForm ι (PrimeCoordinates.basisImage g 1) ω) ⊞₂
      S.G γ (m + 1) m (coordForm ι (PrimeCoordinates.basisImage g 1)) ∧
    S.extendedRep γ lam ι (.span _ {PrimeCoordinates.basisImage g 0 + s • PrimeCoordinates.basisImage g 1}) =
      S.G γ (m + 1) (m + 1) fun ω => coordForm ι (PrimeCoordinates.basisImage g 0) ω + s * coordForm ι (PrimeCoordinates.basisImage g 1) ω := by
  obtain ⟨g', e₀, e, diag⟩ := exists_shear_diagonal g s
  have form : coordForm ι (PrimeCoordinates.basisImage g 0 + s • PrimeCoordinates.basisImage g 1) = fun ω => coordForm ι (PrimeCoordinates.basisImage g 0) ω + s * coordForm ι (PrimeCoordinates.basisImage g 1) ω := by
    rw [coordForm, linear_form_add, linear_form_smul]
  exact ⟨by rw [diag, S.block_filtration_diagonal_pair hγ lam ι g' m.le_succ, e₀, e 1 one_ne_zero, form],
    by rw [S.block_filtration_span_singleton hγ lam ι ⟨g', e₀⟩, form]⟩

theorem WindowWeightScheme.sheared_projective_limits_and_fiber {lam : ℝ≥0} {ι : ℕ ↪ ℕ} (ok : withinBounds p (identityIndicatorWeight U) lam) (g : LinearGroup p m) :
    let ζ := S.extendedRep (m := m) (identityIndicatorWeight U) lam ι
    projectiveLimit p (threePoints p) (threePointFun (ζ (.span _ {PrimeCoordinates.basisImage g 0})) (ζ (skewLattice g 1)) (ζ (.span _ {PrimeCoordinates.basisImage g 1}))) =
      projectiveLimit p (threePoints p) (threePointFun (ζ (skewLattice g 0)) (ζ (.span _ {PrimeCoordinates.basisImage g 0 + PrimeCoordinates.basisImage g 1})) (ζ (.span _ {PrimeCoordinates.basisImage g 1}))) ∧
    ∀ s : ZMod p,
      supportFiberLimit p (threePoints p) (threePointFun (ζ (.span _ {PrimeCoordinates.basisImage g 0})) (ζ (skewLattice g 1)) (ζ (.span _ {PrimeCoordinates.basisImage g 1}))) (embed2 p s) =
        ζ (.span _ {PrimeCoordinates.basisImage g 0, PrimeCoordinates.basisImage g 1}) ⊞₂ ζ (skewLattice g s.val) := by
  intro ζ
  obtain ⟨first, second, norm⟩ := (S.extendedRep_valid (m := m) (ι := ι) ok).norm_from_zero_sq_bound g
  have hE : Uniform2 (pair2 (coordForm ι (PrimeCoordinates.basisImage g 0)) (coordForm ι (PrimeCoordinates.basisImage g 1))) :=
    (coord_forms_nondegenerate g 2).comp (uniform_fibers_equiv (finTwoArrowEquiv _))
  have test := S.pairing_lower_bound_of_nondegenerate_pair hU hI hE
  have one := S.block_filtration_shear_and_line ok.pf lam ι g 1
  have zero := (S.block_filtration_shear_and_line ok.pf lam ι g 0).1
  simp only [one_mul, one_smul] at one
  simp only [zero_mul, add_zero] at zero
  have eA : threePointFun (ζ (.span _ {PrimeCoordinates.basisImage g 0})) (ζ (skewLattice g 1)) (ζ (.span _ {PrimeCoordinates.basisImage g 1})) =
      WeightedProjectiveGeometry.weightedProjectiveTriple S (identityIndicatorWeight U) (coordForm ι (PrimeCoordinates.basisImage g 0)) (coordForm ι (PrimeCoordinates.basisImage g 1)) := by
    simp only [ζ, S.block_filtration_span_singleton ok.pf lam ι (basis_isPrimitive g _), one.1, WeightedProjectiveGeometry.weightedProjectiveTriple, middleShiftedTriple]
  have eB : threePointFun (ζ (skewLattice g 0)) (ζ (.span _ {PrimeCoordinates.basisImage g 0 + PrimeCoordinates.basisImage g 1})) (ζ (.span _ {PrimeCoordinates.basisImage g 1})) =
      WeightedProjectiveGeometry.weightedFirstShiftedTriple S (identityIndicatorWeight U) (coordForm ι (PrimeCoordinates.basisImage g 0)) (coordForm ι (PrimeCoordinates.basisImage g 1)) := by
    simp only [ζ, S.block_filtration_span_singleton ok.pf lam ι (basis_isPrimitive g _), one.2, zero, WeightedProjectiveGeometry.weightedFirstShiftedTriple, firstShiftedTriple]
  have hSpanEq : ∀ s : ZMod p, ζ (.span _ {PrimeCoordinates.basisImage g 0, PrimeCoordinates.basisImage g 1}) ⊞₂ ζ (skewLattice g s.val) =
      WeightedProjectiveGeometry.weightedSlopeSum S (identityIndicatorWeight U) (coordForm ι (PrimeCoordinates.basisImage g 0)) (coordForm ι (PrimeCoordinates.basisImage g 1)) s := fun s => by
    simp only [ζ, span_two_eq_diagonal, S.block_filtration_diagonal_pair ok.pf lam ι g le_rfl, (S.block_filtration_shear_and_line ok.pf lam ι g _).1, WeightedProjectiveGeometry.weightedSlopeSum, finiteSlopeSum]
  rw [eA] at first ⊢
  rw [eB] at second ⊢
  have fib : ∀ {ξ : FrobeniusProjectiveFiltration p W.M} (s : ZMod p), norm2 ξ ^ 2 ≤ (8 * m + 5) * logInner p (identityIndicatorWeight U) (identityIndicatorWeight U) →
      (8 * m + 5) * logInner p (identityIndicatorWeight U) (identityIndicatorWeight U) ≤
        pairing2 (ξ.eval2 (embed2 p s)) (WeightedProjectiveGeometry.weightedSlopeSum S (identityIndicatorWeight U) (coordForm ι (PrimeCoordinates.basisImage g 0)) (coordForm ι (PrimeCoordinates.basisImage g 1)) s) →
      ξ.eval2 (embed2 p s) = WeightedProjectiveGeometry.weightedSlopeSum S (identityIndicatorWeight U) (coordForm ι (PrimeCoordinates.basisImage g 0)) (coordForm ι (PrimeCoordinates.basisImage g 1)) s := fun s short le =>
    WeightedProjectiveGeometry.eq_of_norm_sq_le_gram (by rwa [LocalModels.ProjectiveFiltration.norm_eval, WeightedProjectiveGeometry.norm_weightedSlopeSum_sq S hE ok.pf]) (by rwa [WeightedProjectiveGeometry.norm_weightedSlopeSum_sq S hE ok.pf])
  refine ⟨WeightedProjectiveGeometry.eq_of_mid_norm_sq_ge first second ?_, fun s => ?_⟩
  · rw [← LocalModels.ProjectiveFiltration.norm_eval _ (embed2 p (0 : ZMod p)),
      fib 0 (WeightedProjectiveGeometry.mid_norm_sq_le first second) (test 0 _ (.inr (.inr rfl))), WeightedProjectiveGeometry.norm_weightedSlopeSum_sq S hE ok.pf]
  · rw [hSpanEq, ← generic_fiber_projective_limit, fib s first (test s _ (.inl rfl))]

end AuxiliaryTheory.CoordinateModels
