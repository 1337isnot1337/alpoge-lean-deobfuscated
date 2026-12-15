/- Reading edition
Builds operations on graded families of centred stabilizer-fixed outputs, namely pullback
along balanced maps, zero, reweighting by a partition element, projection from product
inputs, and weight cutting, checking equivariance, zero mean and fixedness each time.
-/

module
public import P.Zeta.A.ActionCloseness
public import P.Zeta.G.GradedFamilyProjection
public import P.ZeroEstimates.P.ProportionalPairsAndIntegerMatrixData
public import P.ZeroEstimates.P.PlainLimitApproximationDefinitions
public import P.PrimeCoordinates.C.CutOutWeightProjections
public import P.PrimeCoordinates.E.EvaluationTransferPenalizedEnergy
public import P.Zeta.R.RenamingEquivarianceOfGradedFibres
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
public import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.R.RenamingSupportsAndConjugationPart2
public import P.PrimeCoordinates.C.ClosedSubconeAndFixedProjectionEstimates
public import P.PrimeCoordinates.R.RenamingGroupFixedProjection
public import P.PrimeCoordinates.F.FiltrationBoundsAndGaussianTruncation
public import P.PrimeCoordinates.H.HyperplaneElementsAndSupports
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.Auxiliary.E.EquivariantModelPermutationAction
public import P.Auxiliary.J.JointMeasureTranslationAndIndicators
public import P.Auxiliary.F.FiniteRangeFiltrationIntegrals

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone
variable {w : ZeroEstimates.Setup2}
namespace TransferCertificate

section Comap

variable {Γ Γ' : Type} [Fintype Γ] [Fintype Γ']

theorem nondegenerate_comp_balanced {f : Γ' → Γ} (hf : isBalancedMap f) (X : SampleDomain → Γ') (hX : Uniform2 X) :
    Uniform2 fun o => f (X o) :=
  hX.comp hf

def comap2 (f : Γ' → Γ) (hf : isBalancedMap f) (y : StructuralData w Γ) : StructuralData w Γ' :=
  y.comap2 f (nondegenerate_comp_balanced hf)

end Comap

section Zero

variable {Γ : Type} [Fintype Γ]

theorem eqv_zero : Eqv fun _ : SampleDomain → Γ => (0 : w.A.M.F) := by
  intro g _ _
  exact action_zero g

theorem zero_firstMoment : (0 : w.A.M.F).mean2 = 0 :=
  Filtration2.first_moment_eq_zero2

theorem zero_fixedByStabilizer2 (X : SampleDomain → Γ) : Invariant2 X (0 : w.A.M.F) := by
  intro g _
  exact action_zero g

def topPath : StructuralData w Γ where
  Y _ := 0
  eqv := eqv_zero
  mean _ _ := zero_firstMoment
  fix X _ := zero_fixedByStabilizer2 X

def add (y y' : StructuralData w Γ) : StructuralData w Γ := y.addFamily y'

end Zero

section Independence3

variable {Γ Θ : Type} [Fintype Γ] [Fintype Θ]

theorem partitionElement_firstMoment_zero (Z : SampleDomain → Θ) (hDataZ : Loc Z) : (partitionValue w.A.toEquivariantModel Z).mean2 = 0 :=
  (w.A.toEquivariantModel.degree_norm_embed (partitionPath_isAdapted hDataZ)).1

theorem reweight_eqv (ρ : ℝ≥0) (φ : Γ → Θ) (y : StructuralData w Γ) :
    Eqv fun X : SampleDomain → Γ => y.Y X ⊞₂ ρ • partitionValue w.A.toEquivariantModel fun o => φ (X o) := by
  intro g X hX
  have hL : Loc fun o => φ (X o) := hX.1.comp φ
  simp only
  rw [smul_box2, smul_comm, smul_partitionElement g hL, y.eqv g X hX]
  rfl

theorem reweight_mean (ρ : ℝ≥0) (φ : Γ → Θ) (y : StructuralData w Γ) (X : SampleDomain → Γ) (hX : Uniform2 X) :
    (y.Y X ⊞₂ ρ • partitionValue w.A.toEquivariantModel fun o => φ (X o)).mean2 = 0 := by
  have hL : Loc fun o => φ (X o) := hX.1.comp φ
  rw [Filtration2.degree_box, Filtration2.degree_smul, y.mean X hX, partitionElement_firstMoment_zero _ hL, mul_zero, add_zero]

theorem reweight_fix (ρ : ℝ≥0) (φ : Γ → Θ) (y : StructuralData w Γ) (X : SampleDomain → Γ) (hX : Uniform2 X) :
    Invariant2 X (y.Y X ⊞₂ ρ • partitionValue w.A.toEquivariantModel fun o => φ (X o)) := by
  have h₁ := y.fix X hX
  have hL : Loc fun o => φ (X o) := hX.1.comp φ
  have h₂ : Invariant2 X (partitionValue w.A.toEquivariantModel fun o => φ (X o)) :=
    (partitionElement_fixedByStabilizer hL).mono fun ω ω' h => congrArg φ h
  intro g hg
  rw [smul_box2, smul_comm, h₁ g hg, h₂ g hg]

def reweight (ρ : ℝ≥0) (φ : Γ → Θ) (y : StructuralData w Γ) : StructuralData w Γ where
  Y X := y.Y X ⊞₂ ρ • partitionValue w.A.toEquivariantModel fun o => φ (X o)
  eqv := reweight_eqv ρ φ y
  mean := reweight_mean ρ φ y
  fix := reweight_fix ρ φ y

end Independence3

section Push

variable {Γ Φ : Type} [Fintype Γ] [Fintype Φ]

open Classical in
def pushY (y : StructuralData w (Γ × Φ)) (X : SampleDomain → Γ) : w.A.M.F :=
  if h : ∃ U : SampleDomain → Φ, Uniform2 (pair2 X U) then stabilizerProj X (y.Y (pair2 X h.choose)) else 0

theorem pushY_eq (y : StructuralData w (Γ × Φ)) (X : SampleDomain → Γ) (U : SampleDomain → Φ) (h : Uniform2 (pair2 X U)) :
    pushY y X = stabilizerProj X (y.Y (pair2 X U)) := by
  have hex : ∃ U : SampleDomain → Φ, Uniform2 (pair2 X U) := ⟨U, h⟩
  rw [pushY, dif_pos hex]
  obtain ⟨g, hg2, hgU⟩ := Uniform2.conj_pair hex.choose_spec h
  have hfix : Invariant2 X (stabilizerProj X (y.Y (pair2 X hex.choose))) := ForwardStep.fixed_proj X _
  have hp : rename2 g (pair2 X hex.choose) = pair2 (rename2 g X) (rename2 g hex.choose) := rfl
  calc stabilizerProj X (y.Y (pair2 X hex.choose))
      = g • stabilizerProj X (y.Y (pair2 X hex.choose)) := (hfix g hg2).symm
    _ = stabilizerProj (rename2 g X) (g • y.Y (pair2 X hex.choose)) := smul_stabilizer_proj g X _
    _ = stabilizerProj X (y.Y (pair2 X U)) := by rw [y.eqv g _ hex.choose_spec, hp, hg2, hgU]

theorem pushY_eqv (y : StructuralData w (Γ × Φ)) : Eqv (pushY y) := by
  intro g X hX
  by_cases hex : ∃ U : SampleDomain → Φ, Uniform2 (pair2 X U)
  · obtain ⟨U, hU⟩ := hex
    have hp : rename2 g (pair2 X U) = pair2 (rename2 g X) (rename2 g U) := rfl
    have hU' : Uniform2 (pair2 (rename2 g X) (rename2 g U)) := by rw [← hp]; exact hU.rename2 g
    rw [pushY_eq y X U hU, pushY_eq y _ _ hU', smul_stabilizer_proj, y.eqv g _ hU, hp]
  · have hex' : ¬ ∃ U : SampleDomain → Φ, Uniform2 (pair2 (rename2 g X) U) := by
      rintro ⟨U', hU'⟩
      apply hex
      refine ⟨rename2 g⁻¹ U', ?_⟩
      have hu := hU'.rename2 g⁻¹
      have hp : rename2 g⁻¹ (pair2 (rename2 g X) U') = pair2 (rename2 g⁻¹ (rename2 g X)) (rename2 g⁻¹ U') := rfl
      rwa [hp, RenamingInvariance.rename_inv_rename] at hu
    rw [pushY, dif_neg hex, pushY, dif_neg hex', action_zero]

theorem pushY_mean (y : StructuralData w (Γ × Φ)) (X : SampleDomain → Γ) (hX : Uniform2 X) : (pushY y X).mean2 = 0 := by
  by_cases hex : ∃ U : SampleDomain → Φ, Uniform2 (pair2 X U)
  · obtain ⟨U, hU⟩ := hex
    rw [pushY_eq y X U hU]
    exact ForwardStep.firstMoment_stabilizerProj_eq_zero X (y.mean _ hU)
  · rw [pushY, dif_neg hex]
    exact Filtration2.first_moment_eq_zero2

theorem pushY_fix (y : StructuralData w (Γ × Φ)) (X : SampleDomain → Γ) (hX : Uniform2 X) : Invariant2 X (pushY y X) := by
  by_cases hex : ∃ U : SampleDomain → Φ, Uniform2 (pair2 X U)
  · obtain ⟨U, hU⟩ := hex
    rw [pushY_eq y X U hU]
    exact ForwardStep.fixed_proj X _
  · rw [pushY, dif_neg hex]
    intro g _
    exact action_zero g

def push (y : StructuralData w (Γ × Φ)) : StructuralData w Γ where
  Y := pushY y
  eqv := pushY_eqv y
  mean := pushY_mean y
  fix := pushY_fix y

end Push

section Auxiliary38

variable {Γ : Type} [Fintype Γ]

theorem cut_eqv (θ : ℝ≥0) (y : StructuralData w Γ) : Eqv fun X => cut2 w.A.toEquivariantModel θ (y.Y X) := by
  intro g X hX
  simp only
  rw [smul_weight_cut g ((y.fix X hX).fixed_by_finite_coord_stabilizer hX.1) θ, y.eqv g X hX]

theorem cut_mean (θ : ℝ≥0) (y : StructuralData w Γ) (X : SampleDomain → Γ) (hX : Uniform2 X) :
    (cut2 w.A.toEquivariantModel θ (y.Y X)).mean2 = 0 := by
  unfold PrimeCoordinates.cut2
  split_ifs with h
  · have hn : (indexElement w.A.toEquivariantModel h.choose).mean2 = 0 :=
      (w.A.toEquivariantModel.degree_norm_embed (AuxiliaryTheory.PrimeCoordinates.negStep_top_adapted h.choose)).1
    refine ForwardStep.firstMoment_stabilizerProj_eq_zero _ ?_
    rw [Filtration2.degree_box, Filtration2.degree_smul, y.mean X hX, hn, mul_zero, add_zero]
  · exact y.mean X hX

theorem cut_fix (θ : ℝ≥0) (y : StructuralData w Γ) (X : SampleDomain → Γ) (hX : Uniform2 X) :
    Invariant2 X (cut2 w.A.toEquivariantModel θ (y.Y X)) :=
  weight_cut_preserves_fixed hX.1 (y.fix X hX) θ

def cutOutInWeight (θ : ℝ≥0) (y : StructuralData w Γ) : StructuralData w Γ where
  Y X := cut2 w.A.toEquivariantModel θ (y.Y X)
  eqv := cut_eqv θ y
  mean := cut_mean θ y
  fix := cut_fix θ y

end Auxiliary38

end TransferCertificate
end ZetaTheory
