import RationalAbc.LocalEstimate.CongruenceImage
import RationalAbc.LocalEstimate.JetSteps

/-!
# Evaluating the translated polynomial at zero

For index n, evaluating the basis (X+n)^i at zero gives the row
1, n, n², … . A separate filtration cut controls each coefficient.
For any row, the image of a coefficient box lies in every subspace
containing the individual coordinate images.

Project 11, P.M54162:14–17,50–58,79–81 and P.M66005:82–93.
The inclusion for the translated coefficient space and the local
meaning of multiplication by an integer are still inputs.
-/

noncomputable section
open scoped NNReal ENNReal
namespace RationalAbcReading.LocalGeometry
open LinearSystems LinearSystems.SubmoduleModel PrimeGeometry.Estimates
open Preliminary.Exchange.ProjectiveInterpolation Polynomial
namespace PrimeCosts
namespace Congruence

/-- P.M75980:27–32 at the matrix with rows (1,n) and (0,1). -/
def translate (n e : ℕ) : Matrix (Fin e) (Fin e) ℤ :=
  fun i j => ((X + C (n : ℤ)) ^ (j : ℕ)).coeff i

def evalRow (n e : ℕ) : Matrix Unit (Fin e) ℤ := fun _ i => (n : ℤ) ^ (i : ℕ)

theorem translate_cast (n e : ℕ) :
    (translate n e).map (Int.castRingHom ℚ) =
      JetSteps.changeMatrix !![1, (n : ℚ); 0, 1] e := by
  ext i j
  rw [Matrix.map_apply, translate, ← Polynomial.coeff_map]
  simp [JetSteps.changeMatrix, JetSteps.linearForm]

theorem evaluation_after_translation (n j : ℕ) :
    evalRow 0 (j + 1) * translate n (j + 1) = evalRow n (j + 1) := by
  ext x i
  rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (j + 1))]
  · simp [evalRow, translate, Polynomial.coeff_zero_eq_eval_zero]
  · intro a _ ne
    have pos : (a : ℕ) ≠ 0 := fun h => ne (Fin.ext h)
    simp [evalRow, zero_pow pos]
  · simp

-- P.M54162:50–58. Each input coordinate can be chosen independently.
def coefficientBox {R : Type} [CommRing R] {M : SubmoduleModel.{0} R} {e : ℕ} (V : Fin e → M.Sub Unit) : M.Sub (Fin e) :=
  Finset.univ.inf fun i => (V i).comap2 (coordinateMatrix R fun _ : Unit => i)

theorem row_bound {R : Type} [CommRing R] {M : SubmoduleModel.{0} R} {e : ℕ} (V : Fin e → M.Sub Unit)
    (c : Matrix Unit (Fin e) R) {Z : M.Sub Unit}
    (h : ∀ i, (V i).map (c () i • (1 : Matrix Unit Unit R)) ≤ Z) :
    (coefficientBox V).map c ≤ Z := by
  rintro _ ⟨x, hx, rfl⟩
  have eq : matrixAction M.W c x =
      ∑ i, matrixAction M.W (c () i • (1 : Matrix Unit Unit R)) fun _ => x i := by
    funext k
    cases k
    simp [matrixAction_apply, Matrix.smul_apply]
  change matrixAction M.W c x ∈ Z.1
  rw [eq]
  exact Z.1.sum_mem fun i hi => h i ⟨_, Sub.mem_comap_coordinateMatrix.1
    (Sub.mem_finset_inf.1 hx i hi), rfl⟩

variable {A : PrimeArithmetic} {U : UnitModel A} {k R : ℕ} {F : ℕ → A.Global} {p : Nat.Primes}

/-- Integral coefficient spaces at one prime. The identification with
the unit lattice allows the image calculation in the integer module.
The translated bound projects P.M66005:10–40,82–89. -/
structure Coefficients (U : UnitModel A) (k R : ℕ) (F : ℕ → A.Global)
    (p : Nat.Primes) extends Projection U.P p where
  M : SubmoduleModel.{0} ℤ
  identify : M.Sub Unit ≃o space
  words : ∀ j : ℕ, M.Sub (Fin (j + 1))
  finite : ∀ j : ℕ, index (embed (U.step (F 0) ((R : ℝ) - j)))
    (identify ((words j).map (evalRow 0 (j + 1)))) ≠ ⊤
  integer_action : ∀ (m : ℕ), 0 < m → ∀ x, identify
    ((identify.symm (embed x)).map ((m : ℤ) • (1 : Matrix Unit Unit ℤ))) =
    shift (m.factorization p) (embed x)
  translated : ∀ n : ℕ, 0 < n → ∀ j : ℕ, words j ≤
    (coefficientBox (M := M) fun i : Fin (j + 1) =>
      identify.symm (embed (U.step (F n) ((R : ℝ) - j - (i : ℕ) * k)))).map (translate n (j + 1))

/-- Supply the translated expansion, before the comparison with a divisor. -/
def Coefficients.evaluation (D : Coefficients U k R F p) : Evaluation U k R F p where
  toProjection := D.toProjection
  image j := D.identify ((D.words j).map (evalRow 0 (j + 1)))
  finite := D.finite
  expansion := by
    intro n hn j Z h
    refine (D.identify.monotone (Sub.map_mono2 (evalRow 0 (j + 1)) (D.translated n hn j))).trans ?_
    rw [Sub.map_map, evaluation_after_translation]
    apply D.identify.le_symm_apply.mp
    refine row_bound _ _ (fun i => ?_)
    apply D.identify.le_symm_apply.mpr
    rw [show evalRow n (j + 1) () i = ((n ^ (i : ℕ) : ℕ) : ℤ) by simp [evalRow],
      D.integer_action _ (pow_pos hn _)]
    simpa [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul] using h i

end Congruence
end PrimeCosts
end RationalAbcReading.LocalGeometry
