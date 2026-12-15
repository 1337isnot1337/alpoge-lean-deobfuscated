/- Reading edition
Defines the determinant of frame logarithmic derivatives and expands both unity and an
individual logarithmic derivative using interpolation entries and these determinants.
-/

module
public import P.Consequences.E.EffectiveFrameAndLocalHeightStatements
public import P.Consequences.F.FrameLogarithmicDeterminantExpansions

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.DeriveLogDerivativeHeightBound
open Module MvPolynomial LocalDerivativeReduction

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : importedLogForms ρ}
  {K : Type} [Field K] [CharZero K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

def representativeOrZero {n g : ℕ} (s : Fin n → Fin g) (j : Fin n) (a : Fin g) : k := if a = s j then 1 else 0

theorem selector_pairing_eq_delta {n g : ℕ} (s : Fin n → Fin g) (e : Fin n → Fin g → k)
    (he : ∀ i j, e i (s j) = if i = j then 1 else 0) (j m : Fin n) :
    ∑ a, representativeOrZero s j a * e m a = if j = m then 1 else 0 := by
  simp only [representativeOrZero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, he m j]
  exact if_congr eq_comm rfl rfl

def frameLogJacobian4 (Φ : ω.GenericFrame o ξ) (y : Fin Φ.n → K) : K :=
  (Matrix.of fun m t => Φ.D t (y m) / y m).det

def ExpandsAsSum (Φ : ω.GenericFrame o ξ) (lam : Fin Φ.n → Fin ω.g → k) (q : K)
    (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1)) : Prop :=
  ∀ b β, ξ b ≠ 0 → (∀ l ∈ ω.Λ b, β l = false) →
    q = ∑ τ : Fin Φ.n → Fin (r + 2), (∏ m, augmentedChartCoeff ω lam ξ b β (J m) (τ m)) *
      frameLogJacobian4 Φ (fun m => augmentedChartCoords ξ b β (u₀ b β) (τ m))

theorem has_polynomial_expansion_one [CharZero k] (hρ : Homogeneous2 ρ) (Φ : ω.GenericFrame o ξ) (lam : Fin Φ.n → Fin ω.g → k)
    (hLamLowerBound : ∀ j m, ∑ a, lam j a * Φ.e m a = if j = m then 1 else 0)
    (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) : ExpandsAsSum Φ lam 1 u₀ Fin.succ :=
  fun b β hb hβ => one_eq_sum_log_jacobians hρ Φ lam hLamLowerBound hb β hβ (u₀ b β)

theorem has_polynomial_expansion_log_deriv [CharZero k] (hρ : Homogeneous2 ρ) (Φ : ω.GenericFrame o ξ) (lam : Fin Φ.n → Fin ω.g → k)
    (hLamLowerBound : ∀ j m, ∑ a, lam j a * Φ.e m a = if j = m then 1 else 0) (u : K) (i : Fin Φ.n) :
    ExpandsAsSum Φ lam (Φ.D i u / u) (fun _ _ => u) fun m => if m = i then 0 else m.succ :=
  fun b β hb hβ => log_derivative_eq_sum_mul_log_jacobian hρ Φ lam hLamLowerBound hb β hβ u i

end ArithmeticResults.LogCotangent2.DeriveLogDerivativeHeightBound
