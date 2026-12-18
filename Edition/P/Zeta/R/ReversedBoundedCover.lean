/- Reading edition
Proves eventually_cofinite_of_units_ne_one2: if a property P on OnePoint (PrimeFieldClosure p)
holds at the coercion of every unit s with s ≠ 1, then P holds eventually in the cofinite filter.
Proves bounded_cover_reversed: for U open with U ⊆ admissibleWindow p, withinBounds p
(indicatorWeight U) lam, IsLawfulSchemeCombination S U lam m ξ, the mapFiltration compatibility
with S.extendedRep, IsTruncatedAntitone (m + 1) c, SectionSpec S ι hφ ξ c η, and w satisfying
CancelsOnSteps, the pairing2 of ProjectiveFiltration.constantLift _ w with η equals the pairing2
of w with combinedCoordPoint S ι c. Warning: despite its name, bounded_cover_reversed states no
bound and no cover; its conclusion is an equality of pairing2 values.
-/

module
public import P.Zeta.T.TranslationSectionSpecification
public import P.Zeta.G.GeometricLimitCompleteness
public import P.Auxiliary.G.GenericFibersOfProjectiveFiltrations
public import P.Auxiliary.C.ConeMetricInnerProductLemmas

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.ReversedGram.ReversedCone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone AuxiliaryTheory.LocalModels Matrix ZetaTheory.WittFrameConstruction ZetaTheory.ProjectiveLineShells ZetaTheory.ProjectiveLineShells.SectionConstruction2

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {X : TorusOrbits m Ω (logInner p (indicatorWeight U) (indicatorWeight U))}
  {φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel} (hφ : FiniteRankModel.PreservesDim φ) {ξ : WittMatrixFiltrationFamily W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}


omit [NeZero p] in
private theorem eventually_cofinite_of_units_ne_one2 {P : OnePoint (PrimeFieldClosure p) → Prop}
    (h : ∀ s : (PrimeFieldClosure p)ˣ, (s : PrimeFieldClosure p) ≠ 1 → P ((s : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) : ∀ᶠ s in Filter.cofinite, P s := by
  rw [Filter.eventually_cofinite]
  refine (Set.toFinite ({OnePoint.infty, ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)), ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))} :
    Set (OnePoint (PrimeFieldClosure p)))).subset ?_
  intro s hs
  induction s using OnePoint.rec with
  | infty => simp
  | coe t =>
    by_cases h0 : t = 0
    · simp [h0]
    by_cases h1 : t = 1
    · simp [h1]
    exact absurd (h (Units.mk0 t h0) h1) hs

theorem bounded_cover_reversed (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam)
    (hξ : IsLawfulSchemeCombination S U lam m ξ)
    (hX : ∀ N, isTame N → FiniteRankModel.mapFiltration φ (hφ Unit) (X.ζ N) = S.extendedRep (indicatorWeight U) lam ι N) (hc : IsTruncatedAntitone (m + 1) c)
    {η : FrobeniusProjectiveFiltration p W.M} (hη : SectionSpec S ι hφ (X := X) (U := U) ξ c η) {w : W.M.F}
    (hw : (indexTwistedGrading hφ (X := X) r).CancelsOnSteps w) :
    pairing2 (ProjectiveFiltration.constantLift _ w) η = pairing2 w (combinedCoordPoint (U := U) (m := m) S ι c) := by
  classical
  haveI : Infinite (OnePoint (PrimeFieldClosure p)) := Infinite.of_injective _ OnePoint.coe_injective
  have hfix : ∀ (D : ℕ) (t : (PrimeFieldClosure p)ˣ), unitAction2 ((indexTwistedGrading hφ (X := X) r).tor p D t)⁻¹ • w = w := by
    intro D t
    refine AuxiliaryTheory.CoordinateModels.smul_eq_self_of_stab fun a => ?_
    rw [← map_inv, GradingRep.tor_val]
    exact GradingRep.stab_diagonal (hw a) _
  have hNonOne : ∀ s : (PrimeFieldClosure p)ˣ, (s : PrimeFieldClosure p) ≠ 1 →
      pairing2 w (η.eval2 ((s : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) = pairing2 w (combinedCoordPoint (U := U) (m := m) S ι c) := by
    intro s hs
    rw [hη.fib s hs]
    obtain ⟨c', hc'⟩ := twisted_grading_approximates_shell S ι hφ hU hUI ok hξ hX hc s
    have lim : Tendsto (fun D : ℕ => norm2 w * (|c'| / (p : ℝ) ^ D * √(AuxiliaryTheory.mass2 (W.M.Sub Unit))))
        atTop (𝓝 0) := by
      simpa using ((ZetaTheory.WittFrameConstruction.ControlledLimitLaws.tendsto_const_div_prime_pow p |c'|).mul_const
        (√(AuxiliaryTheory.mass2 (W.M.Sub Unit)))).const_mul (norm2 w)
    have hle : |pairing2 w (ξ (basisCoordForms ι r) (pascalShiftMatrix r (WittVector.teichmuller p (s : PrimeFieldClosure p))) (shiftIncrement (m + 1) c)) -
        pairing2 w (combinedCoordPoint (U := U) (m := m) S ι c)| ≤ 0 := by
      refine ge_of_tendsto lim ?_
      filter_upwards [hc'] with D hD
      have hpos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
      have hd := ZetaTheory.WittFrameConstruction.ControlledLimitLaws.dist_le_sqrt_of_rel_le (div_nonneg (abs_nonneg c') hpos.le)
        (hD.mono (div_le_div_of_nonneg_right (le_abs_self c') hpos.le))
      have he : pairing2 w (combinedCoordPoint (U := U) (m := m) S ι c) =
          pairing2 w (unitAction2 ((indexTwistedGrading hφ (X := X) r).tor p D (inverseFrobeniusUnit2 D s))⁻¹ • combinedCoordPoint (U := U) (m := m) S ι c) := by
        conv_rhs => rw [← hfix D (inverseFrobeniusUnit2 D s)]
        rw [ValPreservingAut.inner_smul_smul]
      rw [he]
      refine (abs_inner_sub_le_norm_mul_dist _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (normOf_nonneg _))
      rw [dist_comm]
      exact hd
    have h0 := abs_nonpos_iff.mp hle
    linarith
  have hEventuallyEq : ∀ᶠ s in cofinite, pairing2 ((ProjectiveFiltration.constantLift _ w : FrobeniusProjectiveFiltration p W.M).eval2 s) (η.eval2 s) = pairing2 w (combinedCoordPoint (U := U) (m := m) S ι c) :=
    eventually_cofinite_of_units_ne_one2 fun s hs => by rw [ProjectiveFiltration.genericFiber_constantLift]; exact hNonOne s hs
  exact tendsto_nhds_unique (ProjectiveFiltration.tendsto_gram_genericFiber (ProjectiveFiltration.constantLift _ w) η)
    (tendsto_const_nhds.congr' (hEventuallyEq.mono fun s h => h.symm))

end ZetaTheory.ProjectiveLineShells.ReversedGram.ReversedCone
