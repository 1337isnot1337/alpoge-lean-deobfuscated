/- Reading edition
Transfers approximatesResidues under monotonicity, centering, perturbations, equivariant
renaming, surjective homs, contractions and integer-step ⊞₂. Adding lift and prime-count
bounds yields P, E matching dist y y' within e+e'+S.stepApproximationError.
-/

import P.ExplicitBounds.F.FiltrationReductionEstimates
import P.PrimeCoordinates.T.ThreePointGenericFiberLifts
import P.Auxiliary.F.FiltrationTruncationGeometry
import P.Auxiliary.M.MetricConeInnerProductsAndAddition
import P.PrimeCoordinates.R.RenamingSupportsAndConjugation
import P.ExplicitBounds.E.ExceptionalPrimeSetLaws
import P.ExplicitBounds.B.BoxLawAndCouplingLaws
import P.ExplicitBounds.M.ModularReductionApproximationLaws

noncomputable section

namespace ArithBounds.TowerApproximation2

open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone

def approxParameterMonotonicity : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntRandomVariable) (w : ResidueFamily A n σ) (y : A.M.F) (e p m : ℝ) (e' p' m' : ℝ),
      approximatesResidues S Z w y e p m → e ≤ e' → p' ≤ p → m ≤ m' → approximatesResidues S Z w y e' p' m'

theorem approx_mono : approxParameterMonotonicity := by
  intro A d n S σ _ _ Z w y e p m e' p' m' h he hp hm
  obtain ⟨B, hB, h⟩ := h
  exact ⟨B, hB.trans hm, fun P hP hNotMem17 E hE => (h P hP hNotMem17 E ⟨hE.1, hE.2.trans hp⟩).trans he⟩

def approxCentering : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntRandomVariable) (w : ResidueFamily A n σ) (y : A.M.F) (e p m : ℝ), approximatesResidues S Z w y e p m →
      approximatesResidues S Z (fun P E => (w P E).centerByFirstMoment) y.centerByFirstMoment e p m

theorem approx_centered : approxCentering := by
  intro A d n S σ _ _ Z w y e p m h
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP hNotMem17 E hE => ?_⟩
  rw [PrimeCoordinates.Lift.reduce_centered]
  exact (Filtration2.dist_centerByFirstMoment_le (show AuxiliaryTheory.mass2 ((A.res P).M.Sub Unit) = 1 from (A.res P).mass) _ _).trans
    (h P hP hNotMem17 E hE)

def approxFamilyReplacement : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntRandomVariable) (w : ResidueFamily A n σ) (y : A.M.F) (e p m : ℝ) (Z' : σ → IntRandomVariable) (π :
          ℝ),
      approximatesResidues S Z w y e p m → FamilyDisagreementBound Z Z' π → approximatesResidues S Z' w y e (p - π) m

theorem approx_of_family_disagreement : approxFamilyReplacement := by
  intro A d n S σ _ _ Z w y e p m Z' π h hoff
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP hNotMem17 E hE => h P hP hNotMem17 E ?_⟩
  simpa using mod_approx_of_coupled _ Z' Z E (p - π) π hE (coupled_symm Z Z' π hoff)

def approxFiltrationPerturbation : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntRandomVariable) (w : ResidueFamily A n σ) (y : A.M.F) (e p m : ℝ) (y' : A.M.F) (e' : ℝ),
      approximatesResidues S Z w y e p m → dist y' y ≤ e' → approximatesResidues S Z w y' (e + e') p m

theorem approx_of_filtration_dist : approxFiltrationPerturbation := by
  intro A d n S σ _ _ Z w y e p m y' e' h hy
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP hNotMem17 E hE => ?_⟩
  have hDistLe17 : dist (A.reduceFiltration P y') (A.reduceFiltration P y) ≤ dist y' y := by
    simpa using (ArithmeticModel.lipschitz_reduce P).dist_le_mul y' y
  linarith [dist_triangle (A.reduceFiltration P y') (A.reduceFiltration P y) (w P E), h P hP hNotMem17 E hE]

def approxTargetPerturbation : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntRandomVariable) (w : ResidueFamily A n σ) (y : A.M.F) (e p m : ℝ) (w' : ResidueFamily A n σ) (e' :
          ℝ),
      approximatesResidues S Z w y e p m →
    (∀ P ∈ S.candidatePrimes, ∀ E, Uniform2 (fun ω α => E α ω) → dist (w P E) (w' P E) ≤ e') →
        approximatesResidues S Z w' y (e + e') p m

theorem approx_of_target_dist : approxTargetPerturbation := by
  intro A d n S σ _ _ Z w y e p m w' e' h hw
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP hNotMem17 E hE => ?_⟩
  linarith [dist_triangle (A.reduceFiltration P y) (w P E) (w' P E), h P hP hNotMem17 E hE, hw P hP E hE.1]

def uniformRenamedApproximation : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntRandomVariable) (w : ResidueFamily A n σ) (y : A.M.F) (e p m : ℝ), approximatesResidues S Z w y e p m →
      renamingEquivariant S w → (∀ α, Loc (Z α)) →
    S.HoldsOutsideExceptions m fun P => ∀ (g : finiteRenamingGroup) E, NondegenerateModApprox ((P : ℕ) ^ n) (renameFamily g Z) E p →
        dist (A.reduceFiltration P (g • y)) (w P E) ≤ e

theorem approx_all_renamings : uniformRenamedApproximation := by
  intro A d n S σ _ _ Z w y e p m h hw hL
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP hNotMem17 g E hE => ?_⟩
  have hRenameInv : renameFamily g⁻¹ (renameFamily g Z) = Z := funext
      fun α => PrimeCoordinates.RenamingInvariance.rename_inv_rename g (Z α)
  have hInverseRename : NondegenerateModApprox ((P : ℕ) ^ n) Z (fun α => rename2 g⁻¹ (E α)) p := by
    simpa [hRenameInv] using mod_approx_rename _ (renameFamily g Z) E p hE (fun α => (hL α).rename2 g) g⁻¹
  have hRenameInverseCancel : (fun α => rename2 g (rename2 g⁻¹ (E α))) = E := funext fun α => by
    simpa using PrimeCoordinates.RenamingInvariance.rename_inv_rename g⁻¹ (E α)
  have key := hw P hP (fun α => rename2 g⁻¹ (E α)) g hInverseRename.1
  rw [hRenameInverseCancel] at key
  have hReduceAction : A.reduceFiltration P (g • y) = g • A.reduceFiltration P y := ArithmeticModel.reduce_action P g y
  rw [← key, hReduceAction, _root_.dist_smul]
  exact h P hP hNotMem17 _ hInverseRename

def approxRenaming : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntRandomVariable) (w : ResidueFamily A n σ) (y : A.M.F) (e p m : ℝ) (g : finiteRenamingGroup), approximatesResidues S Z w y e
          p m →
      renamingEquivariant S w → (∀ α, Loc (Z α)) → approximatesResidues S (renameFamily g Z) w (g • y) e p m

theorem approx_rename : approxRenaming := by
  intro A d n S σ _ _ Z w y e p m g h hw hL
  obtain ⟨B, hB, h⟩ := approx_all_renamings S Z w y e p m h hw hL
  exact ⟨B, hB, fun P hP hNotMem17 E hE => h P hP hNotMem17 g E hE⟩

def approxSurjectivePullback : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (Z : σ → IntRandomVariable) (Y : τ → IntRandomVariable) (v :
          ResidueFamily A n τ)
      (y : A.M.F) (e p m m' : ℝ)
    (Φ : ∀ P : Nat.Primes, (σ → ZMod ((P : ℕ) ^ n)) →+ (τ → ZMod ((P : ℕ) ^ n))),
    approximatesResidues S Y v y e p m →
    S.HoldsOutsideExceptions m' (fun P => Function.Surjective (Φ P) ∧
      ∀ ω, Φ P (fun α => (Z α ω : ZMod ((P : ℕ) ^ n))) = fun β => (Y β ω : ZMod ((P : ℕ) ^ n))) →
    approximatesResidues S Z (fun P E => v P fun β ω => Φ P (fun α => E α ω) β) y e p (m + m')

theorem approx_surjective_pullback : approxSurjectivePullback := by
  intro A d n S σ _ _ τ _ _ Z Y v y e p m m' Φ h hΦ
  refine all_but_few_mono S _ _ _ _ (all_but_few_and S _ _ _ _ h hΦ) le_rfl fun P _ hP E hE => ?_
  exact hP.1 _ (mod_approx_push_hom _ Z E p Y (Φ P) hE hP.2.1 hP.2.2)

def approxCompatibleContraction : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntRandomVariable) (w : ResidueFamily A n σ) (y : A.M.F) (e p m : ℝ) (f : A.M.F → A.M.F)
      (localMaps : ∀ P : Nat.Primes, (A.res P).M.F → (A.res P).M.F),
    (∀ P ∈ S.candidatePrimes, LipschitzWith 1 (localMaps P)) → (∀ P ∈ S.candidatePrimes, ∀ x, A.reduceFiltration P (f x) = localMaps P (A.reduceFiltration P
        x)) →
    approximatesResidues S Z w y e p m → approximatesResidues S Z (fun P E => localMaps P (w P E)) (f y) e p m

theorem approx_map_contraction : approxCompatibleContraction := by
  intro A d n S σ _ _ Z w y e p m f localMaps hL hc h
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP hNotMem17 E hE => ?_⟩
  rw [hc P hP]
  exact ((hL P hP).dist_le_mul _ _).trans (by simpa using h P hP hNotMem17 E hE)

def approxBoxSum : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntRandomVariable) (w : ResidueFamily A n σ) (y : A.M.F) (e p m : ℝ) (w' : ResidueFamily A n σ) (y' :
          A.M.F)
      (e' m' : ℝ),
    approximatesResidues S Z w y e p m → approximatesResidues S Z w' y' e' p m' → S.IsBoundedFiniteIntegerStep y → S.IsBoundedFiniteIntegerStep y' →
    approximatesResidues S Z
        (fun P E => w P E ⊞₂ w' P E) (y ⊞₂ y') (e + e' + S.stepApproximationError) p (m + m' + S.degreeErrorBudget)

theorem approx_box_sum : approxBoxSum := by
  intro A d n S σ _ _ Z w y e p m w' y' e' m' h h' hy hy'
  refine all_but_few_mono S _ _ _ _ (all_but_few_and S _ _ _ _ (all_but_few_and S _ _ _ _ h h')
    (filtration_reduction_bounds S y y' hy hy')) le_rfl fun P _ ⟨⟨hw, hw'⟩, ht⟩ E hE => ?_
  linarith [hw E hE, hw' E hE, ht.2.1, dist_box_le_add_dist (A.reduceFiltration P y) (A.reduceFiltration P y') (w P E) (w' P E),
    dist_triangle (A.reduceFiltration P (y ⊞₂ y')) (A.reduceFiltration P y ⊞₂ A.reduceFiltration P y') (w P E ⊞₂ w' P E)]

def approxDistanceWitness : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntRandomVariable) (w : ResidueFamily A n σ) (y : A.M.F) (e p m : ℝ) (w' : ResidueFamily A n σ) (y' :
          A.M.F)
      (e' m' m'' : ℝ),
    approximatesResidues S Z w y e p m → approximatesResidues S Z w' y' e' p m' → S.IsBoundedFiniteIntegerStep y → S.IsBoundedFiniteIntegerStep y' → primeBlockLiftExistence S Z p m'' →
    m + m' + m'' + S.degreeErrorBudget < S.candidatePrimes.card →
    ∃ P ∈ S.candidatePrimes, ∃ E, Uniform2
        (fun ω α => E α ω) ∧ |dist y y' - dist (w P E) (w' P E)| ≤ e + e' + S.stepApproximationError

theorem exists_approx_distance_witness : approxDistanceWitness := by
  intro A d n S σ _ _ Z w y e p m w' y' e' m' m'' h h' hy hy' hLift hlt
  obtain ⟨P, hP, ⟨⟨hw, hw'⟩, ⟨E, hE⟩⟩, ht⟩ := exists_of_all_but_few S _ _
    (all_but_few_and S _ _ _ _ (all_but_few_and S _ _ _ _ (all_but_few_and S _ _ _ _ h h') hLift)
      (filtration_reduction_bounds S y y' hy hy')) hlt
  have hDistLe17 : dist (A.reduceFiltration P y) (A.reduceFiltration P y') ≤ dist y y' := by
    simpa using (ArithmeticModel.lipschitz_reduce P).dist_le_mul y y'
  refine ⟨P, hP, E, hE.1, abs_le.2 ⟨?_, ?_⟩⟩ <;>
  linarith [hw E hE, hw' E hE, ht.2.2.1,
    dist_triangle4 (w P E) (A.reduceFiltration P y) (A.reduceFiltration P y') (w' P E),
    dist_triangle4 (A.reduceFiltration P y) (w P E) (w' P E) (A.reduceFiltration P y'), dist_comm (w P E) (A.reduceFiltration P y),
    dist_comm (w' P E) (A.reduceFiltration P y')]

end ArithBounds.TowerApproximation2
