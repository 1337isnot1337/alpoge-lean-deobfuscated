/- Reading edition
Bounds three-point projective limit norms for modular embeddings and computes extended
representatives on spans, diagonal submodules and skew lattices in terms of scheme
generators.
-/

module
public import P.CoordinateModels.T.ThreePointLevelFunctionsPart2
public import P.CoordinateModels.E.ExtendedFiltrationForCofiniteBlocksPart2
import P.CoordinateModels.I.ImportedPlaneComplementAndBoundsPart2
import P.CoordinateModels.W.WindowTestPairingLowerBoundPart2
import P.Auxiliary.F.FiniteBoxSumsAndGramPairings

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime]

theorem IsModularEmbedding.norm_from_zero_sq_bound {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} {ζ : Condition p m → M.F} (h : IsModularEmbedding m κ ζ)
    (g : LinearGroup p m) :
    norm2 (projectiveLimit p (threePoints p) (threePointFun (ζ (.span _ {PrimeCoordinates.survives g 0})) (ζ (skewLattice g 1))
      (ζ (.span _ {PrimeCoordinates.survives g 1})))) ^ 2 ≤ (8 * m + 5) * κ ∧
    norm2 (projectiveLimit p (threePoints p) (threePointFun (ζ (skewLattice g 0)) (ζ (.span _ {PrimeCoordinates.survives g 0 + PrimeCoordinates.survives g 1}))
      (ζ (.span _ {PrimeCoordinates.survives g 1})))) ^ 2 ≤ (8 * m + 5) * κ ∧
    ∀ s, norm2 (ζ (.span _ {PrimeCoordinates.survives g 0, PrimeCoordinates.survives g 1}) ⊞₂ ζ (skewLattice g s)) ^ 2 =
      (8 * m + 5) * κ :=
  ⟨TensorConstruction.norm_limit_slopeBlock_one_sq_le g h, TensorConstruction.norm_limit_slopeBlock_zero_sq_le g h, TensorConstruction.norm_plane_box_slopeBlock_sq g h⟩

variable {W : ResidueClosureModel p} {D : WeightedSupportSystem W} [W.IsDense] (S : Scheme2 D) {U : Set ℝ} (hU : IsOpen U)
  (hI : U ⊆ admissibleWindow p)
include hU hI

theorem Scheme2.nondegenerate_pair_shear_result {X Y : SampleDomain → ZMod (p ^ (m + 1))} (hE : Uniform2 (pair2 X Y)) (s : ZMod p) :
    let x := S.G (indicatorWeight U) (m + 1) (m + 1)
    let y := S.G (indicatorWeight U) (m + 1) m
    let h := projectiveLimit p (threePoints p) (middleShiftedTriple x y X Y)
    let h' := projectiveLimit p (threePoints p) (firstShiftedTriple x y X Y)
    ∀ ξ, ξ = h ∨ ξ = h' ∨ ξ = CompleteCATZeroSpace.mid h h' →
      (8 * m + 5) * logInner p (indicatorWeight U) (indicatorWeight U) ≤ pairing2 (LocalModels.ProjectiveFiltration.eval2 ξ (embed2 p s)) (finiteSlopeSum x y X Y s) := by
  intro x y h h' ξ hξ
  refine TensorConstruction.gram_open_lower_bound_of_tests hE S s hU hI fun η l hl hw => ?_
  obtain ⟨hA, hB⟩ := TensorConstruction.norm_sq_le_gram_projectiveLimits S hE ((isWindowWeight_windowIndicator (hw.trans hI)).smul _)
    (isWindowWeight_identityIndicator hU.measurableSet hI) (TensorConstruction.scaledWindow_le_restrictedWeight hw)
  have hB' : norm2 (projectiveLimit p (threePoints p) (TensorConstruction.weightedProjectiveTriple S (TensorConstruction.schemeTensor η l) X Y)) ^ 2 ≤
      pairing2 (projectiveLimit p (threePoints p) (TensorConstruction.weightedProjectiveTriple S (TensorConstruction.schemeTensor η l) X Y)) h' := by
    rw [(TensorConstruction.window_limits_eq_and_fiber_dist_le hE S hl (hw.trans hI)).1]; exact hB
  rcases hξ with e | e | e <;> rw [e]
  exacts [hA, hB', TensorConstruction.le_gram_mid hA hB']

omit hU hI in
private theorem Scheme2.block_filtration_span_singleton {γ : ℝ → ℝ≥0} (hγ : isWindowWeight p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) {a : LevelVector p m}
    (ha : IsPrimitive2 a) :
    S.extendedRep γ lam ι (.span _ {a}) = S.G γ (m + 1) (m + 1) (coordForm ι a) := by
  rw [S.extendedRep_of_fg (Submodule.fg_span_singleton a), ← linePoint_full, S.finiteBlockFiltration_linePoint hγ ha le_rfl]

omit hU hI in
private theorem Scheme2.block_filtration_diagonal_pair {γ : ℝ → ℝ≥0} (hγ : isWindowWeight p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (g : LinearGroup p m) {j : ℕ}
    (hj : j ≤ m + 1) : S.extendedRep γ lam ι (diagonal2 g ![m + 1, j]) =
      S.G γ (m + 1) (m + 1) (coordForm ι (PrimeCoordinates.survives g 0)) ⊞₂
        S.G γ (m + 1) j (coordForm ι (PrimeCoordinates.survives g 1)) := by
  have hj' : ∀ l, (![m + 1, j] : Fin 2 → ℕ) l ≤ m + 1 := fun l => by fin_cases l <;> simp [hj]
  rw [S.extendedRep_of_fg (diagonal_fg g _), S.finiteBlockFiltration_diagonal hγ hj', Scheme2.diagonalGeneratorSum, cone_sum_fin_two]
  rfl

omit hU hI in
private theorem Scheme2.block_filtration_shear_and_line {γ : ℝ → ℝ≥0} (hγ : isWindowWeight p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (g : LinearGroup p m)
    (s : ZMod (p ^ (m + 1))) :
    S.extendedRep γ lam ι (skewLattice g s) =
      S.G γ (m + 1) (m + 1) (fun ω => coordForm ι (PrimeCoordinates.survives g 0) ω + s * coordForm ι (PrimeCoordinates.survives g 1) ω) ⊞₂
        S.G γ (m + 1) m (coordForm ι (PrimeCoordinates.survives g 1)) ∧
    S.extendedRep γ lam ι (.span _ {PrimeCoordinates.survives g 0 + s • PrimeCoordinates.survives g 1}) =
      S.G γ (m + 1) (m + 1) fun ω => coordForm ι (PrimeCoordinates.survives g 0) ω + s * coordForm ι (PrimeCoordinates.survives g 1) ω := by
  obtain ⟨g', h0, h1, he⟩ := exists_shear_diagonal g s
  have hf : coordForm ι (PrimeCoordinates.survives g' 0) =
      fun ω => coordForm ι (PrimeCoordinates.survives g 0) ω + s * coordForm ι (PrimeCoordinates.survives g 1) ω := by
    rw [h0]; simp only [coordForm, linear_form_add, linear_form_smul]
  constructor
  · rw [he, S.block_filtration_diagonal_pair hγ lam ι g' m.le_succ, hf, h1 1 one_ne_zero]
  · rw [← h0, S.block_filtration_span_singleton hγ lam ι (basis_isPrimitive g' 0), hf]

theorem Scheme2.base_proof {lam : ℝ≥0} {ι : ℕ ↪ ℕ} (ok : withinBounds p (indicatorWeight U) lam) (g : LinearGroup p m) :
    let ζ := S.extendedRep (m := m) (indicatorWeight U) lam ι
    projectiveLimit p (threePoints p)
        (threePointFun (ζ (.span _ {PrimeCoordinates.survives g 0})) (ζ (skewLattice g 1)) (ζ (.span _ {PrimeCoordinates.survives g 1}))) =
      projectiveLimit p (threePoints p) (threePointFun (ζ (skewLattice g 0)) (ζ (.span _ {PrimeCoordinates.survives g 0 + PrimeCoordinates.survives g 1}))
        (ζ (.span _ {PrimeCoordinates.survives g 1}))) ∧
    ∀ s : ZMod p,
      supportFiberLimit p (threePoints p)
          (threePointFun (ζ (.span _ {PrimeCoordinates.survives g 0})) (ζ (skewLattice g 1)) (ζ (.span _ {PrimeCoordinates.survives g 1})))
          (embed2 p s) =
        ζ (.span _ {PrimeCoordinates.survives g 0, PrimeCoordinates.survives g 1}) ⊞₂ ζ (skewLattice g s.val) := by
  intro ζ
  have hγ := ok.pf
  have core := (S.extendedRep_valid (ι := ι) ok).norm_from_zero_sq_bound g
  have eL := (S.block_filtration_shear_and_line hγ lam ι g 1).2
  rw [one_smul] at eL
  simp only [ζ, eL, span_two_eq_diagonal, S.block_filtration_diagonal_pair hγ lam ι g le_rfl, S.block_filtration_span_singleton hγ lam ι (basis_isPrimitive g _),
    fun s => (S.block_filtration_shear_and_line hγ lam ι g s).1, one_mul, zero_mul, add_zero] at core ⊢
  obtain ⟨hNormSqLe, hCoreLeft, hCoreRight⟩ := core
  have lc := S.nondegenerate_pair_shear_result hU hI (X := coordForm ι (PrimeCoordinates.survives g 0)) (Y := coordForm ι (PrimeCoordinates.survives g 1))
    (Locality.nondegenerate_comp_equiv (coord_forms_nondegenerate (ι := ι) g 2) (finTwoArrowEquiv _))
  simp only [middleShiftedTriple, firstShiftedTriple, finiteSlopeSum] at lc
  have fib (s : ZMod p) ξ hξ (hn : norm2 ξ ^ 2 ≤ _) := TensorConstruction.eq_of_norm_sq_le_gram
    (by rw [LocalModels.ProjectiveFiltration.normFromZero_genericFiber]; exact hn.trans (hCoreRight _).ge) ((hCoreRight _).trans_le (lc s ξ hξ))
  refine ⟨TensorConstruction.eq_of_mid_norm_sq_ge hNormSqLe hCoreLeft ?_, fun s => by rw [← generic_fiber_projective_limit p, fib s _ (.inl rfl) hNormSqLe]⟩
  rw [← LocalModels.ProjectiveFiltration.normFromZero_genericFiber _ (embed2 p ((0 : ZMod p) : OnePoint (ZMod p))),
    fib 0 _ (.inr (.inr rfl)) (TensorConstruction.mid_norm_sq_le hNormSqLe hCoreLeft)]
  exact (hCoreRight _).ge

end AuxiliaryTheory.CoordinateModels
