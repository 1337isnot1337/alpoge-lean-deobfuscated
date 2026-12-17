/- Reading edition
Constructs integral support families from bounded distinct integer translations and shows
that parameter pairs avoiding the translation nodes give adapted inputs. Coprimality in
the admissible pair definition is not used for adaptedness; only a nonzero second
coordinate and avoidance of the nodes are.
-/

import P.ExplicitBounds.P.PrimeBlockTowerApproximation
import P.Auxiliary.G.GenericFiberReductionAtIntegralNodes
import P.Auxiliary.P.PrimeWeightedPairingLowerBounds
import P.ExplicitBounds.B.BoxLawShearPerturbation
import P.ExplicitBounds.R.RenamingCouplingExistence

noncomputable section

namespace ArithBounds.CoordinateTranslation

open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithBounds.TowerApproximation2

variable {A : ArithmeticModel} {σ : Type} [Fintype σ] [DecidableEq σ]

structure TranslationFamily (Z : σ → IntRandomVariable) (α γ : σ) (y : A.M.F) (ρ k : ℕ) (N : Fin k → ℤ) (H : ℕ)
    (π' : ℝ) where
  translation : Fin k → finiteRenamingGroup
  zeroTranslation : ∀ v, N v = 0 → translation v = 1
  translation_update : ∀ v, FamilyDisagreementBound (renameFamily (translation v) Z) (updateLinearCombination Z α γ 1 (N v)) π'
  nodeIntegralSupportData : ArithmeticModel.IntegralSupportData A k
  nodeEq : ∀ v, nodeIntegralSupportData.mappedLift v = ClassWordReduction.branchSpace (N v)
  zEq : ∀ v, nodeIntegralSupportData.z v = translation v • y
  radius_eq : ∀ v, nodeIntegralSupportData.R v = ρ
  H_eq_map_weight : nodeIntegralSupportData.H = H
  injective : Function.Injective N
  abs_le : ∀ v, |N v| ≤ H

namespace TranslationFamily

variable {Z : σ → IntRandomVariable} {α γ : σ} {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ}
variable (F : TranslationFamily Z α γ y ρ k N H π')

def fiber2 (s : ℤ × ℤ) : A.M.F := F.nodeIntegralSupportData.eval2 (intPairToRat s)

def IsAdmissiblePair (_F : TranslationFamily Z α γ y ρ k N H π') (s : ℤ × ℤ) : Prop :=
  IsCoprime s.1 s.2 ∧ s.2 ≠ 0 ∧ ∀ v, s.1 ≠ N v * s.2

def degreeBudget3 (_F : TranslationFamily Z α γ y ρ k N H π') {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) :
    ℝ :=
  k * d.D y + S.degreeEstimateConstant * (k * ρ : ℝ) ^ 2 * Real.log (2 * H * (k * ρ))

end TranslationFamily

omit [Fintype σ] in
private lemma coordinateUpdate_one_zero (Z : σ → IntRandomVariable) (α γ : σ) : updateLinearCombination Z α γ 1 0 = Z := by
  funext β ω
  by_cases h : β = α
  · subst h
    simp [updateLinearCombination]
  · simp [updateLinearCombination, Function.update_of_ne h]

def translationFamilyExistence : Prop :=
  ∀ {A : ArithmeticModel} {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IntRandomVariable) (z : σ → ℝ) (α γ : σ)
      (y : A.M.F) (ρ k H : ℕ)
    (N : Fin k → ℤ) (π : ℝ),
    ApproxProductUniform Z z π → α ≠ γ → Function.Injective N → (∀ v, |N v| ≤ H) → 1 ≤ H → A.isFiniteBasic y →
        LocalModels.IsIntegerStep y ρ →
    Nonempty (TranslationFamily Z α γ y ρ k N H (2 * π + 2 * H * Real.exp (z γ - z α)))

theorem exists_translationFamily : translationFamilyExistence := by
  intro A σ _ _ Z z α γ y ρ k H N π hC hαγ hinj hle _ hfin hint
  classical
  have key : ∀ v, ∃ g : finiteRenamingGroup, (N v = 0 → g = 1) ∧
      FamilyDisagreementBound (renameFamily g Z) (updateLinearCombination Z α γ 1 (N v)) (2 * π + 2 * H * Real.exp (z γ - z
          α)) := by
    intro v
    obtain ⟨g, hg⟩ := exists_renaming_coupling_of_box_laws Z _ z π _ hC
        (box_law_row_op Z z π hC α γ hαγ (N v))
    have hAbsNLeH : |(N v : ℝ)| ≤ H := by exact_mod_cast hle v
    have hoff : FamilyDisagreementBound (renameFamily g Z) (updateLinearCombination Z α γ 1 (N v)) (2 * π + 2 * H * Real.exp (z γ
        - z α)) :=
      le_trans hg (by nlinarith [mul_le_mul_of_nonneg_right hAbsNLeH (Real.exp_pos (z γ - z α)).le])
    by_cases h : N v = 0
    · refine ⟨1, fun _ => rfl, ?_⟩
      rw [h, coordinateUpdate_one_zero]
      change prob (fun ω => ∃ β, Z β ω ≠ Z β ω) ≤ _
      simpa [prob] using le_trans MeasureTheory.measureReal_nonneg hoff
    · exact ⟨g, fun h' => absurd h' h, hoff⟩
  choose g hg1 hg using key
  let E : ArithmeticModel.IntegralSupportData A k :=
    { g := fun v => intMatrixCast ℚ (ClassWordReduction.branchSpace (N v))
      det := fun v => by simp [intMatrixCast, Matrix.det_fin_two]
      pairwise_first_rows_independent := fun v w hvw e => hvw (hinj (by simpa [intMatrixCast] using e.symm))
      z := fun v => g v • y
      R := fun _ => ρ
      int := fun v => FiltrationApproximation.isIntegerStep_modularAction (A := A.toEquivariantModel) hint (g v)
      mappedLift := fun v => ClassWordReduction.branchSpace (N v)
      cast := fun _ => rfl
      one := fun v => by simp [Matrix.det_fin_two]
      fin := fun v => hfin.modularAction (g v)
      H := H
      bound := fun v => by
        unfold matrixHeight
        refine Finset.sup_le fun p _ => ?_
        have h1 := abs_le.1 (hle v)
        rcases p with ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [ClassWordReduction.branchSpace] <;> omega }
  exact ⟨⟨g, hg1, hg, E, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, hinj, hle⟩⟩

def admissiblePairAdapted : Prop :=
  ∀ {A : ArithmeticModel} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntRandomVariable} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : TranslationFamily Z α γ y ρ k N H π') (s : ℤ × ℤ), F.IsAdmissiblePair s →
        F.nodeIntegralSupportData.IsAdapted (intPairToRat s)

theorem adapted_of_admissiblePair : admissiblePairAdapted := by
  rintro A σ _ _ Z α γ y ρ k H N π' F s ⟨-, h2, hN⟩
  refine ⟨fun e => h2 (by simpa [intPairToRat] using congrArg Prod.snd e), fun v => ?_⟩
  have hg : F.nodeIntegralSupportData.g v = intMatrixCast ℚ (ClassWordReduction.branchSpace (N v)) := by
    rw [F.nodeIntegralSupportData.cast v, F.nodeEq v]
  change F.nodeIntegralSupportData.ratio_scalar_descends v ((s.1 : ℚ), (s.2 : ℚ)) ≠ 0
  rw [ClassWordReduction.node_linear_form_eq_sub_mul F.nodeIntegralSupportData.toData2 hg s.1 s.2]
  exact Int.cast_ne_zero.2 (sub_ne_zero.2 (hN v))

end ArithBounds.CoordinateTranslation
