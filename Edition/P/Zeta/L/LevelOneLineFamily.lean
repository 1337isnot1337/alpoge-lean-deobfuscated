/- Reading edition
Builds a family of points indexed by the projective line at level one, identifies its
values at embedded nodes, and proves projective triple extension, norm and triple
cancellation properties.
-/

module
public import P.Zeta.B.BinomialShellPointDefinitions
public import P.CoordinateModels.E.ExtendedFiltrationForCofiniteBlocks
public import P.CoordinateModels.R.RestrictedCoordinateForms
public import P.PrimeCoordinates.P.ProjectiveTripleCompatibilityDefs
public import P.Zeta.P.PairReplacedInterpolation
public import P.Zeta.R.RampTableBasicProperties
public import P.Zeta.S.StepCancellationOfRampPoints
public import P.Zeta.R.RelativeTangentDecomposition
public import P.Zeta.O.OppositeModelPointsAtDistinctResidues
public import P.Zeta.N.NormsOfRampAndModelPoints
public import P.Zeta.C.CancellationAgainstModelPointPairs
public import P.Zeta.P.PointModelSupportAndPolarity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r : ℕ}

def levelOneValues (ι : ℕ ↪ ℕ) (r : ℕ) : SampleDomain → Fin (r + 1) → ZMod (p ^ 1) :=
  fun ω l => coordForm ι (basisVector (l : ℕ) : LevelVector p 0) ω

def linePointFamily (U : Set ℝ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (r : ℕ) (ℓ : OnePoint (ZMod p) → IntegralProjectivePoint)
    (s : OnePoint (PrimeFieldClosure p)) : W.M.F :=
  nodeShellPoint S 1 (descendingProfileFamily r 1 (indicatorWeight U)) (levelOneValues ι r) (ℓ (Function.invFun (embed2 (K := PrimeFieldClosure p) p) s)) ⊞₂
    ((r : ℝ≥0) / 2) • S.tailPart (indicatorWeight U) lam ι 0 (r + 1)

variable {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ} {ℓ : OnePoint (ZMod p) → IntegralProjectivePoint}

omit [W.IsDense] in
theorem prime_field_projective_embedding_zero : embed2 (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
  simp [embed2]

omit [W.IsDense] in
theorem prime_field_projective_embedding_one : embed2 (K := PrimeFieldClosure p) p ((1 : ZMod p) : OnePoint (ZMod p)) = ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
  simp [embed2]

omit [W.IsDense] in
theorem prime_field_projective_embedding_infty3 : embed2 (K := PrimeFieldClosure p) p (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty := rfl

omit [W.IsDense] in
theorem linePointFamily_embedding (s : OnePoint (ZMod p)) :
    linePointFamily S U lam ι r ℓ (embed2 (K := PrimeFieldClosure p) p s) = StandardDigitPoints.point2 S U lam ι r (ℓ s) := by
  unfold linePointFamily
  rw [Function.leftInverse_invFun (embed2 (K := PrimeFieldClosure p) p).injective s]
  rfl

theorem linePointFamily_isTripleExtension (hW : ZeroEstimates.StandardWindowConventions) (hUo : IsOpen U) (hUI : U ⊆ admissibleWindow p) (hWithin4 : withinBounds p (indicatorWeight U) lam)
    (hℓ : ∀ v, (ℓ v).weightLevelSet p = v) : IsProjectiveTripleExtension p (linePointFamily S U lam ι r ℓ) := by
  classical
  have hb := StandardDigitPoints.decreasing_profiles_descending_family (r := r) hW hUo hUI
  refine ⟨fun s s' h => ?_, fun s => ?_⟩
  · rw [linePointFamily_embedding, linePointFamily_embedding]
    exact StandardDigitPoints.point_models_opposite S hW hUo hUI hWithin4 (by rw [hℓ, hℓ]; exact h)
  · have hN : ({((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)), ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)), OnePoint.infty} :
          Finset (OnePoint (PrimeFieldClosure p))) =
        ({((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} :
          Finset (OnePoint (ZMod p))).map (embed2 (K := PrimeFieldClosure p) p) := by
      simp [Finset.map_insert, prime_field_projective_embedding_zero, prime_field_projective_embedding_one, prime_field_projective_embedding_infty3]
    rw [hN, linePointFamily_embedding]
    rw [supportFiberLimit_congr (p := p) (z := linePointFamily S U lam ι r ℓ)
      (z' := fun w => StandardDigitPoints.point2 S U lam ι r (ℓ (Function.invFun (embed2 (K := PrimeFieldClosure p) p) w)))
      (h := fun w hw => by
        obtain ⟨v, -, rfl⟩ := Finset.mem_map.1 hw
        rw [linePointFamily_embedding, Function.leftInverse_invFun (embed2 (K := PrimeFieldClosure p) p).injective v])]
    have hSymm := (S.tail_props (ι := ι) hWithin4 0 (r + 1)).1.symm
    have e := support_fiber_add_smul (p := p)
      (N := ({((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} :
        Finset (OnePoint (ZMod p))).map (embed2 (K := PrimeFieldClosure p) p))
      (z := fun w => nodeShellPoint S 1 (descendingProfileFamily r 1 (indicatorWeight U)) (StandardDigitPoints.digitIndex ι r) (ℓ (Function.invFun (embed2 (K := PrimeFieldClosure p) p) w)))
      (s := embed2 (K := PrimeFieldClosure p) p s) hSymm (fun w _ => StandardDigitPoints.ramp_point_cancels_on_steps S hW hUo hUI hWithin4 _)
      (fun _ => (r : ℝ≥0) / 2)
    refine e.trans ?_
    have hZeroNeOne : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ ((1 : ZMod p) : OnePoint (ZMod p)) := by simp
    have h0 : ((0 : ZMod p) : OnePoint (ZMod p)) ∉ ({OnePoint.infty} : Finset (OnePoint (ZMod p))) := by simp
    have h1 : ((1 : ZMod p) : OnePoint (ZMod p)) ∉ ({OnePoint.infty} : Finset (OnePoint (ZMod p))) := by simp
    have h2 := fibreInterp_pairReplaced_eq S hW le_rfl (StandardDigitPoints.digit_coords_nondegenerate (ι := ι)) hUo hUI hWithin4 hb StandardDigitPoints.ramp_table_dominated
      StandardDigitPoints.ramp_table_step_bound StandardDigitPoints.ramp_table_vanish_off hZeroNeOne h0 h1 ℓ hℓ s
    have hKey : pairReplacedFamily S U (descendingProfileFamily r 1 (indicatorWeight U)) (StandardDigitPoints.digitIndex ι r) ((0 : ZMod p) : OnePoint (ZMod p))
        ((1 : ZMod p) : OnePoint (ZMod p)) ℓ = fun v => nodeShellPoint S 1 (descendingProfileFamily r 1 (indicatorWeight U)) (StandardDigitPoints.digitIndex ι r) (ℓ v) := by
      funext v; unfold pairReplacedFamily; split_ifs <;> rfl
    rw [hKey] at h2
    have hc : ({((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} :
        Finset (OnePoint (ZMod p))).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp
    show fibreInterp p {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty}
      (fun v => nodeShellPoint S 1 (descendingProfileFamily r 1 (indicatorWeight U)) (StandardDigitPoints.digitIndex ι r) (ℓ v)) s ⊞₂ _ = _
    rw [h2, Finset.card_singleton, Nat.cast_one, one_smul]
    simp only [Finset.sum_const, Finset.card_map, hc, nsmul_eq_mul, Nat.cast_ofNat]
    exact StandardDigitPoints.shifted_point_eq S hW hUo hUI hWithin4 _

theorem linePointFamily_norm_eq (hW : ZeroEstimates.StandardWindowConventions) (hUo : IsOpen U) (hUI : U ⊆ admissibleWindow p) (hWithin4 : withinBounds p (indicatorWeight U) lam)
    (hℓ : ∀ v, (ℓ v).weightLevelSet p = v) (s : OnePoint (ZMod p)) :
    norm2 (linePointFamily S U lam ι r ℓ (embed2 (K := PrimeFieldClosure p) p s)) ^ 2 = (∑ i, rho2 r i ^ 2) * logInner p (indicatorWeight U) (indicatorWeight U) := by
  rw [linePointFamily_embedding]
  exact StandardDigitPoints.norm_sq_point_model S hW hUo hUI hWithin4 _

theorem cancelsOnTriple_of_pairwise (hℓ : ∀ v, (ℓ v).weightLevelSet p = v) {y : W.M.F}
    (hk : ∀ u v : OnePoint (ZMod p), u ≠ v →
      Filtration2.CancelsOnSteps (StandardDigitPoints.point2 S U lam ι r (ℓ u)) (StandardDigitPoints.point2 S U lam ι r (ℓ v)) y) :
    cancelsOnTriple (linePointFamily S U lam ι r ℓ) y := by
  unfold cancelsOnTriple
  rw [← prime_field_projective_embedding_zero, ← prime_field_projective_embedding_one, ← prime_field_projective_embedding_infty3, linePointFamily_embedding, linePointFamily_embedding, linePointFamily_embedding]
  exact ⟨hk _ _ (by simp), hk _ _ (by simp), hk _ _ (by simp)⟩

theorem cancels_on_triple_of_zero_on_window (hW : ZeroEstimates.StandardWindowConventions) (hUo : IsOpen U) (hUI : U ⊆ admissibleWindow p) (hWithin4 : withinBounds p (indicatorWeight U) lam)
    (hℓ : ∀ v, (ℓ v).weightLevelSet p = v) {a : ProfileFamily r} (ha : IsDecreasingTable 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0)
    (v : IntegralProjectivePoint) : cancelsOnTriple (linePointFamily S U lam ι r ℓ) (nodeShellPoint S 1 a (levelOneValues ι r) v) :=
  cancelsOnTriple_of_pairwise S hℓ fun u w h =>
    StandardDigitPoints.vanishing_table_cancels_on_model_pair S hW hUo hUI hWithin4 (by rw [hℓ, hℓ]; exact h) ha haU v

theorem cancels_on_triple_of_adapted (hW : ZeroEstimates.StandardWindowConventions) (hUo : IsOpen U) (hUI : U ⊆ admissibleWindow p) (hWithin4 : withinBounds p (indicatorWeight U) lam)
    (hℓ : ∀ v, (ℓ v).weightLevelSet p = v) {y : W.M.F} (hy : (SignedDigitExpansion.copySupport (initialCoordSet (p ^ (0 + 1)) ι (r + 1))).IsAdapted W y) :
    cancelsOnTriple (linePointFamily S U lam ι r ℓ) y :=
  cancelsOnTriple_of_pairwise S hℓ fun u w h =>
    StandardDigitPoints.cancelsOnSteps_of_adapted S hW hUo hUI hWithin4 (by rw [hℓ, hℓ]; exact h) hy

end ZetaTheory.ProjectiveLineShells
