/- Reading edition
Defines auxiliary variables and polynomial equations encoding normalized coordinates,
chart ratios, shifted ratios and homogeneous evaluations, and bounds the number of
variables.
-/

module
public import P.Consequences.C.CoordinateEliminationBounds
public import P.Consequences.R.RationalTangentAndCotangentHeightPrinciples
public import P.Consequences.E.EvaluationAfterParameterSpecialization

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open NumberField Height Module MvPolynomial

namespace Vojta
open ArithmeticCore.V.Vojta

variable {r : ℕ} {B : Finset (Fin (r + 1))}

abbrev ChartVariable (r : ℕ) (B : Finset (Fin (r + 1))) : Type :=
  Unit ⊕ Fin (r + 1) ⊕ (Fin (r + 1) × B) ⊕ (Fin (r + 1) × B) ⊕ B

def ChartVariable.doubleLowerThreshold : ChartVariable r B := Sum.inl ()

def ChartVariable.coord2 (l : Fin (r + 1)) : ChartVariable r B := Sum.inr (Sum.inl l)

def ChartVariable.differenceQuotient (l : Fin (r + 1)) (b : B) : ChartVariable r B := Sum.inr (Sum.inr (Sum.inl (l, b)))

def ChartVariable.shift (l : Fin (r + 1)) (b : B) : ChartVariable r B :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inl (l, b))))

def ChartVariable.sectionRatio (b : B) : ChartVariable r B := Sum.inr (Sum.inr (Sum.inr (Sum.inr b)))

def renameToChartVariables (q : MvPolynomial (Option (Fin (r + 1))) ℤ) : MvPolynomial (ChartVariable r B) ℤ :=
  rename (fun o : Option (Fin (r + 1)) => o.elim ChartVariable.doubleLowerThreshold ChartVariable.coord2) q

theorem card_chart_variable :
    Fintype.card (ChartVariable r B) =
      1 + (r + 1 + ((r + 1) * B.card + ((r + 1) * B.card + B.card))) := by
  simp [ChartVariable, Fintype.card_sum, Fintype.card_prod]

theorem card_chart_variable_le_growth {G : ℕ → ℕ} (hG : Good G) {g : ℕ} (hr : r + 1 ≤ g) :
    Fintype.card (ChartVariable r B) ≤ G g := by
  have hB : B.card ≤ r + 1 := by simpa using B.card_le_univ
  have h3 : (g + 2) ^ 3 ≤ G g := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)
  have hm : (r + 1) * B.card ≤ g * g := Nat.mul_le_mul hr (hB.trans hr)
  rw [card_chart_variable]
  nlinarith

theorem aeval_rename_to_chart_variables {A : Type} [CommRing A] (v : ChartVariable r B → A)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    aeval v (renameToChartVariables q) = aeval (fun o : Option (Fin (r + 1)) => o.elim (v ChartVariable.doubleLowerThreshold)
      fun l => v (ChartVariable.coord2 l)) q := by
  rw [renameToChartVariables, aeval_rename]
  congr 2
  funext o
  cases o <;> rfl

def augmentedEquations (μ : MvPolynomial Unit ℤ) (qs : MvPolynomial (Option (Fin (r + 1))) ℤ) (e : ℕ)
    (o : Fin (r + 1)) : ChartVariable r B → MvPolynomial (ChartVariable r B) ℤ
  | Sum.inl () => rename (fun _ => ChartVariable.doubleLowerThreshold) μ
  | Sum.inr (Sum.inl l) => if l = o then X (ChartVariable.coord2 l) - 1 else 0
  | Sum.inr (Sum.inr (Sum.inl (l, b))) =>
    X (ChartVariable.differenceQuotient l b) * X (ChartVariable.coord2 b.1) - X (ChartVariable.coord2 l)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (l, b)))) =>
    X (ChartVariable.shift l b) - 1 - X (ChartVariable.differenceQuotient l b)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr b))) =>
    X (ChartVariable.sectionRatio b) * X (ChartVariable.coord2 b.1) ^ e - renameToChartVariables qs

def freeCoordinateVariables (o : Fin (r + 1)) : Finset (ChartVariable r B) :=
  (Finset.univ.erase o).image ChartVariable.coord2

def augmentedCoordinates2 {F : Type} [Field F] (t : F) (ζ : Fin (r + 1) → F) (e : ℕ) (σ : F) :
    ChartVariable r B → F
  | Sum.inl () => t
  | Sum.inr (Sum.inl l) => ζ l
  | Sum.inr (Sum.inr (Sum.inl (l, b))) => ζ l / ζ b
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (l, b)))) => 1 + ζ l / ζ b
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr b))) => σ / ζ b ^ e

def chartGrowthBound (G : ℕ → ℕ) (m : ℕ) : ℕ := G^[16] m

end Vojta

end ArithmeticResults.GeneratedCotangent2
