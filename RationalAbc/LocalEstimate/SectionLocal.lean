import RationalAbc.LocalEstimate.SectionTransport
import RationalAbc.LocalEstimate.SectionWords

/-!
# Integral realizations of a path of affine jets

Project 11, P.M66005:42–102. Assume a common box of input constraints
for all queries −n, including zero. A local realization identifies
steps and the loss of every integral row with their lattice versions.
No translation or evaluation inequality is required of this realization.

With an admissible box, the degree laws give finite loss at zero.
At every query the integral change of basis gives the local expansion
when the nodes are distinct and the query avoids them.
-/

noncomputable section
open scoped NNReal ENNReal
namespace RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
open LinearSystems PrimeGeometry.Estimates

variable {G : ValuedSpace.{0} ℚ} {D : DegreeData G} {k ρ : ℕ} {N : Fin k → ℤ}
  {A : PrimeArithmetic} {U : UnitModel A} {F : ℕ → A.Global} {p : Nat.Primes}

/-- Realize the rational jet steps and integral image losses on the
same local lattice as the projection supplying the shifted cost. -/
structure IntegralPath (D : DegreeData G) (U : UnitModel A) (F : ℕ → A.Global)
    (E : ∀ n : ℕ, AffineJet G N ρ (-(n : ℤ))) (p : Nat.Primes) extends Projection U.P p where
  M : SubmoduleModel.{0} ℤ
  red : Reduction G M
  identify : M.Sub Unit ≃o space
  steps : ∀ n a, red.single ((E n).x.step a) = identify.symm (embed (U.step (F n) a))
  row_loss : ∀ {e} (t : Matrix Unit (Fin e) ℤ) (S : G.Sub (Fin e)),
    D.loss t S p = index (identify (red.single (S.map (t.map (Int.castRingHom ℚ)))))
      (identify ((red.lower e S).map t))
  integer_action : ∀ (m : ℕ), 0 < m → ∀ x, identify
    ((identify.symm (embed x)).map ((m : ℤ) • (1 : Matrix Unit Unit ℤ))) =
    shift (m.factorization p) (embed x)

namespace IntegralPath
variable {E : ∀ n : ℕ, AffineJet G N ρ (-(n : ℤ))} (B : IntegralPath D U F E p)

theorem loss_eq (inj : Function.Injective (fun v => (N v : ℚ)))
    (away : ∀ v, ((0 : ℤ) : ℚ) ≠ (N v : ℚ)) (j : ℕ) :
    B.index (B.embed (U.step (F 0) (((k * ρ : ℕ) : ℝ) - j)))
      (B.identify ((B.red.lower (j + 1) ((E 0).space (j + 1))).map (evalRow 0 (j + 1)))) =
        (E 0).atZeroLoss D j p := by
  have row : evalRow 0 (j + 1) = valueRow 0 (j + 1) := by ext i a; simp [evalRow, valueRow]
  rw [AffineJet.atZeroLoss, B.row_loss, row, AffineJet.space,
    ← output_cut N ρ 0 inj (E 0).cover (E 0).levels away (E 0).read, B.steps, B.identify.apply_symm_apply]

def coefficients (law : D.Laws) (adm : D.admissible (cutBox N ρ (E 0).z))
    (fixed : ∀ n, cutBox N ρ (E n).z = cutBox N ρ (E 0).z)
    (inj : Function.Injective (fun v => (N v : ℚ)))
    (away : ∀ (n : ℕ) v, ((-(n : ℤ) : ℤ) : ℚ) ≠ (N v : ℚ)) :
    Coefficients U k (k * ρ) F p where
  toProjection := B.toProjection
  M := B.M
  identify := B.identify
  words j := B.red.lower (j + 1) ((E 0).space (j + 1))
  finite j := by
    rw [B.loss_eq inj (away 0)]
    exact (E 0).atZeroLoss_finite law adm j p
  integer_action := B.integer_action
  translated := by
    intro n _ j
    have h := translated_integral B.red n (E n) inj (away n) j
    rw [fixed n] at h
    simp only [B.steps] at h
    exact h

end IntegralPath
end RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
