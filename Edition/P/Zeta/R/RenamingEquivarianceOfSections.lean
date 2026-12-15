/- Reading edition
Shows renaming group elements act compatibly with table points, generic fibres, local
pairings, gram pairings and norms of filtrations, so section data transfers along renamed
coordinates.
-/

module
public import P.Zeta.S.ShellFiltrationPredicate
public import P.Zeta.T.TriangularChangeOfDigitCoordinates
public import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
public import P.ZeroEstimates.L.LayeredDigitIncrementsAndSummationByParts
public import P.Auxiliary.P.ProjectiveFiltrationLocalPairing
public import P.Auxiliary.A.ApproximableFamilyTransport
public import P.Auxiliary.F.FiltrationPairingAndOpposites
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities
public import P.Auxiliary.D.DenseEquivariantModelPredicates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.SectionConstruction2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone AuxiliaryTheory.LocalModels ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n r : ℕ}

theorem window_indicator_le_p {U : Set ℝ} (hUI : U ⊆ admissibleWindow p) (μ : ℝ) : indicatorWeight U μ ≤ (p : ℝ≥0) := by
  unfold indicatorWeight
  by_cases hμ : μ ∈ U
  · rw [Set.indicator_of_mem hμ, Real.toNNReal_le_iff_le_coe, NNReal.coe_natCast]
    have h := (hUI hμ).2
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    linarith
  · simp [Set.indicator_apply, hμ]

theorem is_decreasing_profile_smul {a : ℕ → ℝ → ℝ≥0} (ha : ZeroEstimates.IsDecreasingProfile n a) (t : ℝ≥0) : ZeroEstimates.IsDecreasingProfile n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · show t • a m μ ≤ t * B
    rw [smul_eq_mul]
    exact mul_le_mul' le_rfl (hB m μ)
  · show t • a (m + 1) μ ≤ t • a m μ
    rw [smul_eq_mul, smul_eq_mul]
    exact mul_le_mul' le_rfl (hd m μ)
  · show t • a m = 0
    rw [hz m hm', _root_.smul_zero]

theorem scaled_table_valid {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleWindow p) {y : Fin (r + 1) → ℕ → ℝ≥0}
    (hy : IsTruncatedAntitone n y) : IsDecreasingTable n (windowProfileFamily2 y U) := by
  intro i
  refine ⟨fun m => (measurable_real_toNNReal.indicator hU).const_smul (y i m),
    ⟨y i 0 * p, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · show y i m • indicatorWeight U μ ≤ y i 0 * p
    rw [smul_eq_mul]
    exact mul_le_mul' (hy.1 i (Nat.zero_le m)) (window_indicator_le_p hUI μ)
  · show y i (m + 1) • indicatorWeight U μ ≤ y i m • indicatorWeight U μ
    rw [smul_eq_mul, smul_eq_mul]
    exact mul_le_mul' (hy.1 i (Nat.le_succ m)) le_rfl
  · show y i m • indicatorWeight U = 0
    rw [hy.2 i m hm, _root_.zero_smul]

theorem ramp_table_valid {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleWindow p) : IsDecreasingTable n (descendingProfileFamily r n (indicatorWeight U)) := by
  intro i
  have hb : ZeroEstimates.IsDecreasingProfile n (ZeroEstimates.Cone.prefixProfile n (indicatorWeight U)) :=
    ZeroEstimates.Cone.isDecreasingProfile_truncatedRamp (measurable_real_toNNReal.indicator hU) ⟨p, window_indicator_le_p hUI⟩ le_rfl
  show ZeroEstimates.IsDecreasingProfile n ((r - (i : ℕ)) • ZeroEstimates.Cone.prefixProfile n (indicatorWeight U))
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0]
  exact is_decreasing_profile_smul hb _

variable {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)}

theorem smul_tangent_point_rename {a : ProfileFamily r} (ha : IsDecreasingTable n a) (hDataZ : Uniform2 Z) (g : RenamingGroup) (v : ℤ) :
    g • finiteShellPoint S n a Z v = finiteShellPoint S n a (rename2 g Z) v := by
  unfold finiteShellPoint
  rw [(ZeroEstimates.Cone.cone_sum_equivariant_polar S ha).eqv g _ (Rational2.nondegenerate_binomialMatrix_map hDataZ _)]
  rfl

theorem smul_rev_point_rename {a : ProfileFamily r} (ha : IsDecreasingTable n a) (hDataZ : Uniform2 Z) (g : RenamingGroup) :
    g • infinityShellPoint S n a Z = infinityShellPoint S n a (rename2 g Z) := by
  unfold infinityShellPoint
  exact (ZeroEstimates.Cone.cone_sum_equivariant_polar S fun i => ha (Fin.rev i)).eqv g Z hDataZ

theorem smul_point_rename {a : ProfileFamily r} (ha : IsDecreasingTable n a) (hDataZ : Uniform2 Z) (g : RenamingGroup) (v : IntegralProjectivePoint) :
    g • nodeShellPoint S n a Z v = nodeShellPoint S n a (rename2 g Z) v := by
  cases v with
  | none => exact smul_rev_point_rename S ha hDataZ g
  | some v => exact smul_tangent_point_rename S ha hDataZ g v

theorem hom_generic_fiber_smul (g : RenamingGroup) (η : FrobeniusProjectiveFiltration p W.M) (s : OnePoint (PrimeFieldClosure p)) :
    (ProjectiveFiltration.hom (W.act.hom g) (W.hActDim g Unit) η).eval2 s = g • η.eval2 s := by
  rw [ProjectiveFiltration.generic_fiber_hom]
  rfl

theorem local_pairing_hom_smul (g : RenamingGroup) (η : FrobeniusProjectiveFiltration p W.M) (s : OnePoint (PrimeFieldClosure p)) (z : W.M.F) :
    ProjectiveFiltration.localPairing s (g • z) (ProjectiveFiltration.hom (W.act.hom g) (W.hActDim g Unit) η) = ProjectiveFiltration.localPairing s z η :=
  ProjectiveFiltration.local_pairing_hom η s z (W.act.hom g) (W.hActDim g Unit)

theorem hom_constant_lift (g : RenamingGroup) (z : W.M.F) :
    ProjectiveFiltration.hom (W.act.hom g) (W.hActDim g Unit) (ProjectiveFiltration.constantLift _ z : FrobeniusProjectiveFiltration p W.M) = (ProjectiveFiltration.constantLift _ (g • z) : FrobeniusProjectiveFiltration p W.M) :=
  ProjectiveFiltration.ext_genericFiber _ _ fun s => by rw [hom_generic_fiber_smul, ProjectiveFiltration.genericFiber_constantLift, ProjectiveFiltration.genericFiber_constantLift]

theorem gram_hom_invariant (g : RenamingGroup) (η η' : FrobeniusProjectiveFiltration p W.M) :
    pairing2 (ProjectiveFiltration.hom (W.act.hom g) (W.hActDim g Unit) η) (ProjectiveFiltration.hom (W.act.hom g) (W.hActDim g Unit) η') = pairing2 η η' := by
  unfold ProjectiveFiltration.hom
  exact Filtration2.inner_map _ _ _ (ApproximableFamily.hom_inf _ _) η η'

theorem norm_hom_invariant (g : RenamingGroup) (η : FrobeniusProjectiveFiltration p W.M) : norm2 (ProjectiveFiltration.hom (W.act.hom g) (W.hActDim g Unit) η) = norm2 η := by
  unfold ProjectiveFiltration.hom
  exact (Filtration2.inner_le_map_and_norm_map _ _ _ η η).2

theorem gram_constant_lift_hom (g : RenamingGroup) (z : W.M.F) (η : FrobeniusProjectiveFiltration p W.M) :
    pairing2 (ProjectiveFiltration.constantLift _ (g • z) : FrobeniusProjectiveFiltration p W.M) (ProjectiveFiltration.hom (W.act.hom g) (W.hActDim g Unit) η) = pairing2 (ProjectiveFiltration.constantLift _ z) η := by
  rw [← hom_constant_lift, gram_hom_invariant]

theorem gram_constant_lift_hom_inv (g : RenamingGroup) (u : W.M.F) (η : FrobeniusProjectiveFiltration p W.M) :
    pairing2 (ProjectiveFiltration.constantLift _ u : FrobeniusProjectiveFiltration p W.M) (ProjectiveFiltration.hom (W.act.hom g) (W.hActDim g Unit) η) = pairing2 (ProjectiveFiltration.constantLift _ (g⁻¹ • u)) η := by
  rw [← gram_constant_lift_hom g (g⁻¹ • u) η, smul_inv_smul]

theorem extended_degree_renaming_le (g : RenamingGroup) (η : FrobeniusProjectiveFiltration p W.M) : (ProjectiveFiltration.hom (W.act.hom g) (W.hActDim g Unit) η).extendedDegree ≤ η.extendedDegree := by
  unfold ProjectiveFiltration.extendedDegree ProjectiveFiltration.hom
  refine lintegral_mono fun a => ?_
  rw [Filtration2.step_map]
  exact ApproximableFamily.degree_hom_le _ _ _

theorem section_data_rename {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleWindow p) {Z Z' : SampleDomain → Fin (r + 1) → ZMod (p ^ n)}
    (hDataZ : Uniform2 Z) {g : RenamingGroup}
    (hg : rename2 g Z = Z') {v₀ : ℤ} {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : IsTruncatedAntitone n c) {η : FrobeniusProjectiveFiltration p W.M}
    (hη : IsShellFiltration S n U Z v₀ c η) : IsShellFiltration S n U Z' v₀ c (ProjectiveFiltration.hom (W.act.hom g) (W.hActDim g Unit) η) := by
  subst hg
  have hMapBound : ∀ {y : Fin (r + 1) → ℕ → ℝ≥0}, IsTruncatedAntitone n y → IsDecreasingTable n (windowProfileFamily2 y U) := fun hy => scaled_table_valid hU hUI hy
  have hD := extended_degree_renaming_le g η
  refine ⟨ne_top_of_le_ne_top hη.hasFiniteDegree hD, fun s => ?_, fun u hu => ?_, fun B => ?_, ?_, fun y hy hgy => ?_,
    fun hf2 => ?_, fun hf => ?_, fun hf x hx => ?_, fun hf y hy hfy hgy => ?_, fun hf y hy hfy v => ?_,
    fun hi v => ?_, fun hi v y hy hgy => ?_⟩
  · rw [hom_generic_fiber_smul]
    exact (hη.fix s).smul g
  · rw [gram_constant_lift_hom_inv g]
    obtain ⟨I, hI⟩ := hu
    exact hη.pos _ ((hI.smul g⁻¹).fixed_by_finite_coord_stabilizer ((Locality.loc_restrict I).rename2 g⁻¹))
  · rw [gram_constant_lift_hom_inv g, show g⁻¹ • B.neg2 W = (B.move g⁻¹).neg2 W from (mul_smul g⁻¹ B.g _).symm]
    exact hη.neg _
  · rw [norm_hom_invariant]
    exact hη.norm_sq_eq_weighted_step_sum
  · rw [← smul_tangent_point_rename S (hMapBound hy) hDataZ, local_pairing_hom_smul]
    exact hη.con y hy hgy
  · rw [hom_generic_fiber_smul, hη.fib hf2, smul_tangent_point_rename S (hMapBound hc) hDataZ]
  · exact (ENNReal.toReal_mono hη.hasFiniteDegree hD).trans (hη.dg hf)
  · rw [← smul_rev_point_rename S (ramp_table_valid hU hUI) hDataZ, ← smul_comm g x, local_pairing_hom_smul]
    exact hη.contract3 hf x hx
  · rw [← smul_rev_point_rename S (hMapBound hy) hDataZ, local_pairing_hom_smul]
    exact hη.hLocalRelation hf y hy hfy hgy
  · rw [← smul_point_rename S (hMapBound hy) hDataZ, gram_constant_lift_hom]
    exact hη.gen hf y hy hfy v
  · rw [hom_generic_fiber_smul, hη.hFiberEq hi v, smul_point_rename S (hMapBound hc) hDataZ]
  · rw [← smul_tangent_point_rename S (hMapBound hy) hDataZ, local_pairing_hom_smul]
    exact hη.hConjCompat hi v y hy hgy

end ZetaTheory.ProjectiveLineShells.SectionConstruction2
