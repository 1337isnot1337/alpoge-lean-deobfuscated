/- Reading edition
Defines modular defect using coordinate relations and transcendence degree, then
formulates counting, finiteness and differential algebra statements for modular varieties.
-/

import Mathlib
import P.AdditionalResults.H.HeightRadicalsAndCyclicIsogenyBounds
import P.AdditionalResults.M.ModularCurveUnlikelyIntersections

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness

noncomputable section

def quotientTranscendenceDegree {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : ℕ :=
  (Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ q)).toNat

def HasModularRankAtMost {n : ℕ} (Y : Set (Fin n → ℂ)) (r : ℕ) : Prop :=
  ∃ T : Finset (Fin n), T.card ≤ r ∧ ∀ i : Fin n,
    (∃ c : ℂ, ModularUnlikelyIntersections.IsCM2 c ∧ ∀ x ∈ Y, x i = c) ∨
      ∃ a ∈ T, ∃ N : ℕ, ∀ x ∈ Y, ModularUnlikelyIntersections.IsModularRelated N (x a) (x i)

def sectionMassDefect {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : ℤ :=
  ((sInf {r : ℕ | HasModularRankAtMost (ModularUnlikelyIntersections.complexZeroLocus q) r} : ℕ) : ℤ) - (quotientTranscendenceDegree q : ℤ)

def jComplex (z : ℂ) : ℂ := if h : 0 < z.im then ModularUnlikelyIntersections.jScaled ⟨z, h⟩ else 0

def jMap {n : ℕ} (z : Fin n → ℂ) : Fin n → ℂ := fun i => jComplex (z i)

def commonZeros {n : ℕ} (generators6 : Finset (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {y | ∀ F ∈ generators6, MvPolynomial.eval y F = 0}

def IsModularIncidence {n : ℕ} (generators6 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (fiberTranslationCentralizer : Finset (Fin n))
    (g : Fin n → Matrix (Fin 2) (Fin 2) ℝ) (z : Fin n → ℂ) : Prop :=
  jMap z ∈ commonZeros generators6 ∧ ∀ i : Fin n,
    |(z i).re| ≤ 1 / 2 ∧ 1 ≤ ‖z i‖ ∧ 0 < (z i).im ∧ 0 < (g i).det ∧
      ((g i 0 0 : ℝ) : ℂ) * z (a i) + ((g i 0 1 : ℝ) : ℂ) =
        z i * (((g i 1 0 : ℝ) : ℂ) * z (a i) + ((g i 1 1 : ℝ) : ℂ)) ∧
      (i ∈ fiberTranslationCentralizer → a i = i ∧ g i 1 0 ≠ 0)

def LocalModelGrowth {n : ℕ} (generators6 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (fiberTranslationCentralizer : Finset (Fin n))
    (p : Fin n → ℂ) : Prop :=
  ∃ (g : ℂ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ → Fin n → ℂ),
    (∀ (i : Fin n) (r s : Fin 2), AnalyticOnNhd ℂ (fun w => g w i r s) (Metric.ball 0 2)) ∧
    (∀ i : Fin n, AnalyticOnNhd ℂ (fun w => z w i) (Metric.ball 0 2)) ∧
    z 0 = p ∧ (∃ w ∈ Metric.ball (0 : ℂ) 2, z w ≠ z 0) ∧
    (∀ w ∈ Metric.ball (0 : ℂ) 2, jMap (z w) ∈ commonZeros generators6 ∧ ∀ i : Fin n,
      0 < (z w i).im ∧ (g w i).det ≠ 0 ∧
        g w i 0 0 * z w (a i) + g w i 0 1 = z w i * (g w i 1 0 * z w (a i) + g w i 1 1) ∧
        (i ∈ fiberTranslationCentralizer → g w i 1 0 ≠ 0)) ∧
    ∀ (i i' : Fin n) (r s r' s' : Fin 2), ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 2, MvPolynomial.eval ![g w i r s, g w i' r' s'] H = 0

def ModularIncidenceCounting : Prop :=
  ∀ (n : ℕ) (generators6 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (fiberTranslationCentralizer : Finset (Fin n)),
    (∀ i, a (a i) = a i) → (∀ i, a i ∈ fiberTranslationCentralizer → i ∈ fiberTranslationCentralizer) → ∀ ε : ℝ, 0 < ε →
    ∃ c : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ (N : Fin n → ℕ) (CellAssignment : Finset (Fin n → ℂ)),
      (∀ z ∈ CellAssignment, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T) ∧
          (∀ i, (g i).det = N i) ∧ IsModularIncidence generators6 a fiberTranslationCentralizer g z) →
      c * T ^ ε < (CellAssignment.card : ℝ) → ∃ p ∈ CellAssignment, LocalModelGrowth generators6 a fiberTranslationCentralizer p

def FiniteCoverBelowDefect : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → CyclicIsogenyBounds.UniformHeightInequality A B →
    ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime → ∀ e : ℤ,
      ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
        (∀ q ∈ Qs, q.IsPrime ∧ p ≤ q ∧ sectionMassDefect q < e) ∧
          ∀ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime → p ≤ q → sectionMassDefect q < e →
            ∃ q' ∈ Qs, q' ≤ q

def OptimalSubgroupDescent : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → CyclicIsogenyBounds.UniformHeightInequality A B →
    ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime →
      {q : Ideal (MvPolynomial (Fin n) ℂ) | q.IsPrime ∧ p ≤ q ∧
        ∀ q' : Ideal (MvPolynomial (Fin n) ℂ), q'.IsPrime → p ≤ q' → q' < q →
          sectionMassDefect q < sectionMassDefect q'}.Finite

def ZilberPinkStatement2 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → CyclicIsogenyBounds.UniformHeightInequality A B →
    ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime →
      ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
        (∀ q ∈ Qs, q.IsPrime ∧ p ≤ q ∧ sectionMassDefect q ≤ 0) ∧
          ∀ x ∈ ModularUnlikelyIntersections.complexZeroLocus p, (∀ i : Fin n, ModularUnlikelyIntersections.IsCM2 (x i)) → ∃ q ∈ Qs, x ∈ ModularUnlikelyIntersections.complexZeroLocus q

def growthRate (C : Type) {F : Type} [Field C] [Field F] [Algebra C F] (s : Set F) : ℕ∞ :=
  (AlgebraicIndependent.matroid C F).eRk s

def jInvariantFromQR {ι F : Type} [Field F] (Q R : ι → F) (i : ι) : F :=
  1728 * Q i ^ 3 / (Q i ^ 3 - R i ^ 2)

def DifferentialModularRankDichotomy : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] [IsAlgClosed C] [CharZero C]
    (D : Derivation C F F), (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) →
    ∀ (ι : Type) [Fintype ι] [Nonempty ι] (t P Q R : ι → F),
      (∀ i, D (t i) ≠ 0) → (∀ i, Q i ^ 3 ≠ R i ^ 2) →
      (∀ i, D (P i) = D (t i) * (P i ^ 2 - Q i) ∧ D (Q i) = D (t i) * (4 * (P i * Q i - R i)) ∧
        D (R i) = D (t i) * (6 * (P i * R i - Q i ^ 2))) →
      (Fintype.card ι : ℕ∞) + 1 ≤ growthRate C (Set.range t) + growthRate C (Set.range (jInvariantFromQR Q R)) ∨
        ∃ i k : ι, i ≠ k ∧ growthRate C {t i, t k} ≤ 1 ∧ growthRate C {jInvariantFromQR Q R i, jInvariantFromQR Q R k} ≤ 1

end

end ModularFiniteness
