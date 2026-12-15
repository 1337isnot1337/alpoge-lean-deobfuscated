/- Reading edition
Defines two packaging statements asserting that superelliptic equations and smooth plane
curves over number fields reduce to bounded-height packaged curve data capturing every
solution or rational point.
-/

import P.Arithmetic.N.NumberFieldCurveHeightStatementsPart2

noncomputable section
namespace ArithBounds.EffectiveMordell2
open ArithmeticCore ArithmeticCore.D
open NumberField Polynomial

def superellipticPackaging (cS : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N m a : ℕ) (F : Type) [Field F] [NumberField F], 2 ≤ N → 3 ≤ a * (N - 1) →
      (m = a * N ∨ m + 1 = a * N) →
    ∀ f : F[X], Squarefree f → f.natDegree = m →
      ∃ (G : (hFLe3 F)[X]) (α β : F) (lam : hFLe3 F), Data2 a N G α β lam ∧
        nestedCoeffHeightSum G + StatementData.ht α + StatementData.ht β + sourceHP lam ≤ cS N m * (1 + sourceHU f) ∧
        ∀ s t : F, s ^ N = f.eval t → G.eval₂ (MvPolynomial.eval ![1, t]) s = 0

def planeCurvePackaging (heightBound6 : ℕ → ℕ) : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] [NumberField F], 4 ≤ N → ∀ G : MvPolynomial (Fin 3) F, ProjectiveSmoothnessCondition N G →
    ∃ (G' : (hFLe3 F)[X]) (α β : F) (lam : hFLe3 F), Data2 1 N G' α β lam ∧
      nestedCoeffHeightSum G' + StatementData.ht α + StatementData.ht β + sourceHP lam ≤ heightBound6 N * (1 + sourceHP G) ∧
      ∀ P : Fin 3 → F, P ≠ 0 → MvPolynomial.eval P G = 0 → ∀ i j, P i ≠ 0 →
        StatementData.ht (P j / P i) ≤ heightBound6 N * (1 + sourceHP G) ∨
        ∃ s t : F, G'.eval₂ (MvPolynomial.eval ![1, t]) s = 0 ∧ StatementData.ht (P j / P i) ≤
            heightBound6 N * (1 + sourceHP G + StatementData.ht t)

end ArithBounds.EffectiveMordell2
