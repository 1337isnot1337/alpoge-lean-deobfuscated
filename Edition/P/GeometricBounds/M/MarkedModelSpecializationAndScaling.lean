/- Reading edition
Defines conditions for analytic specialization, base change of marked sections, valuation
thresholds for scaling and existence of integral models with prescribed special fibers.
-/

import P.GeometricBounds.M.MarkedFiltrationHeightBoundFramework
import P.GeometricBounds.L.LocalModelGrowthInterfaces

noncomputable section

open Set
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.StepBounds
open Cone Genus2 Genus2.LocalModelGrowth

def AnalyticModelFromGerm : Prop := ∀ (G : GermFieldModel) (g n N : ℕ) (e : ℤ) (R : Type) [CommRing R] [Algebra ℚ R]
  [Algebra.FiniteType ℚ R] (M : PointedFiltration R g n) (ρ : ℂ → R →+* ℂ) ρ' (D : PointedFiltration G.O g n) Φ, 0 < g → 0 < N → M.IsStandard →
  G.UsesStepsOf ρ N ρ' → D.IsStandard → D.MatchedGenerated → (M.map ρ').EquivariantBasisChanges (D.map G.O.subtype) (G.s ^ e) Φ →
    ∃ M', importedIsModel (fun s => M.map (ρ s)) N e M' ∧ M' 0 = D.map G.ev

def MarkedSectionBaseChange : Prop := ∀ (g n : ℕ) (R R' ι : Type) [CommRing R] [CommRing R'] (ρ : R →+* R') (M : PointedFiltration R g n),
  0 < g → IsUnit (small g : R) → M.IsStandard → (M.map ρ).IsStandard ∧ (∀ S b D, M.IsGlobalSection S b D → (M.map ρ).IsGlobalSection S (ρ ∘ b) (D.map ρ)) ∧
    ∀ M' : ι → PointedFiltration R g n, M.IsCompleteSectionFamily M' → (M.map ρ).IsCompleteSectionFamily fun a => (M' a).map ρ

def ForAllMarkedSectionFamilies (P : ∀ {g n r : ℕ} {K : Type} [Field K] (Q : System), (Fin Q.N → PointedFiltrationCoord n) → PointedFiltration K g n →
    (Fin r → PointedFiltration K g n) → Prop) : Prop := ∀ g n S₀ Q co cell, 0 < g → MarkedSystemPresentation g n S₀ Q co cell → ∀ (K : Type)
  [Field K] [CharZero K] (r : ℕ) (M : PointedFiltration K g n) (M' : Fin r → PointedFiltration K g n), M.IsForm2 S₀ →
    Q.IsPoint2 (M.coordinate9 ∘ co) → M.IsCompleteSectionFamily M' → P Q co M M'

def SectionFamilyCoordinateProperties : Prop := ForAllMarkedSectionFamilies fun {g n r _} _ Q co M M' => Q.IsSplitAlong (M.coordinate9 ∘ co) ∧ 0 < r ∧
  Prod.snd '' Q.forms2 (M.coordinate9 ∘ co) = range (fun a => (M' a).coordinate9 ∘ co) ∧ ∀ a, ∃ p ∈ scalingBox g n, (M' a).coordinate9 p ≠ 0

def SectionScalingValuationThreshold : Prop := ForAllMarkedSectionFamilies fun {g n _ K} _ Q co M M' => ∀ (O : ValuationSubring K) (s : Kˣ), O.valuation s < 1 →
  (∀ a p, (M' a).coordinate9 p ≠ 0 → ∃ l : ℤ, O.valuation ((M' a).coordinate9 p) = O.valuation (s ^ l : Kˣ) ^ small g) → ∃ e : ℤ,
    (∀ j : ℤ, Q.ImportedBelow (M.coordinate9 ∘ co) O (s ^ j : Kˣ) ↔ -e ≤ j) ∧
    (∃ a, ∀ p ∈ scalingBox g n, ((s ^ e : Kˣ) : K) ^ p.lossWeight * (M' a).coordinate9 p ∈ O) ∧
    ∀ a, ∃ p ∈ scalingBox g n, 1 ≤ O.valuation (((s ^ e : Kˣ) : K) ^ p.lossWeight * (M' a).coordinate9 p)

def IntegralModelFromScalingThreshold : Prop := ForAllMarkedSectionFamilies fun {g n _ K} _ Q co M M' => ∀ (O : ValuationSubring K) (ev : O →+* ℂ) (μ : Kˣ),
  IsFieldPlace O ev → (∃ a, ∀ p ∈ scalingBox g n, (μ : K) ^ p.lossWeight * (M' a).coordinate9 p ∈ O) →
  (∀ a, ∃ p ∈ scalingBox g n, 1 ≤ O.valuation ((μ : K) ^ p.lossWeight * (M' a).coordinate9 p)) → ∃ (D : PointedFiltration O g n) (Φ : _),
    D.IsStandard ∧ D.MatchedGenerated ∧ M.EquivariantBasisChanges (D.map O.subtype) μ Φ ∧ ¬(D.map ev).errorSubspace ∧
    (μ = 1 → (D.map ev).IsAdmissible4 → Q.Good (M.coordinate9 ∘ co) O)

def GoodIntegralModelAtUnitScale : Prop := ForAllMarkedSectionFamilies fun {g n _ K} _ Q co M _ => ∀ (O : ValuationSubring K) (ev : O →+* ℂ), IsFieldPlace O ev →
  Q.Good (M.coordinate9 ∘ co) O → ∃ (D : PointedFiltration O g n) (Φ : _), D.IsStandard ∧ D.MatchedGenerated ∧ M.EquivariantBasisChanges (D.map O.subtype) 1 Φ ∧
    (D.map ev).IsAdmissible4

end ArithmeticCore.MilnorWood2.StepBounds
