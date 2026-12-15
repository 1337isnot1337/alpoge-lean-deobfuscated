/- Reading edition
Defines a formal Schwarzian differential expression, proves that it raises congruence
order by one, and computes the coefficient change caused by a monomial perturbation of a
normalized series.
-/

module
public import P.Consequences.A.AdaptedLiftCoefficientCriteria

@[expose] public section

namespace ArithmeticResults

open PowerSeries

variable {R : Type*} [CommRing R]

noncomputable def schwarzianResidual2 (s r₁ r₀ c : R) (ψ : R⟦X⟧) : R⟦X⟧ :=
  (2 * d⁄dX ψ * d⁄dX (d⁄dX (d⁄dX ψ)) - 3 * d⁄dX (d⁄dX ψ) ^ 2) * (X ^ 2 * (X + C s) ^ 2) *
      (ψ ^ 2 * (C c * ψ + C s) ^ 2) +
    d⁄dX ψ ^ 4 * ((C c * ψ) ^ 2 + C r₁ * (C c * ψ) + C r₀) * (X ^ 2 * (X + C s) ^ 2) -
    d⁄dX ψ ^ 2 * (X ^ 2 + C r₁ * X + C r₀) * (ψ ^ 2 * (C c * ψ + C s) ^ 2)

def schwarzianVariationFactor (s r₀ : R) (n : ℕ) : R :=
  2 * s ^ 2 * ((n : R) - 1) * ((n : R) * ((n : R) - 2) * s ^ 2 + r₀)

private lemma X_pow_pred_dvd_derivative {f : R⟦X⟧} {m : ℕ} (h : X ^ m ∣ f) :
    X ^ (m - 1) ∣ d⁄dX f := by
  rw [X_pow_dvd_iff] at h ⊢
  intro i hi
  rw [coeff_derivative, h (i + 1) (by omega), zero_mul]

private lemma X_pow_dvd_of_le {f : R⟦X⟧} {a b : ℕ} (hab : a ≤ b) (h : X ^ b ∣ f) :
    X ^ a ∣ f :=
  (pow_dvd_pow X hab).trans h

private lemma dvd_mul_sub_mul_of_split {p x₁ x₂ y₁ y₂ : R⟦X⟧} (h₁ : p ∣ (x₁ - x₂) * y₁)
    (h₂ : p ∣ x₂ * (y₁ - y₂)) : p ∣ x₁ * y₁ - x₂ * y₂ := by
  have e : x₁ * y₁ - x₂ * y₂ = (x₁ - x₂) * y₁ + x₂ * (y₁ - y₂) := by ring
  rw [e]
  exact dvd_add h₁ h₂

private lemma X_pow_dvd_mul_of_le_add {f g : R⟦X⟧} {a b k : ℕ} (hk : k ≤ a + b) (hf : X ^ a ∣ f)
    (hg : X ^ b ∣ g) : X ^ k ∣ f * g :=
  X_pow_dvd_of_le hk (by rw [pow_add]; exact mul_dvd_mul hf hg)

private lemma split_middle {p a₁ a₂ b c₁ c₂ : R⟦X⟧} (h₁ : p ∣ (a₁ - a₂) * (b * c₁))
    (h₂ : p ∣ (a₂ * b) * (c₁ - c₂)) : p ∣ a₁ * b * c₁ - a₂ * b * c₂ := by
  have e : a₁ * b * c₁ - a₂ * b * c₂ = (a₁ - a₂) * (b * c₁) + (a₂ * b) * (c₁ - c₂) := by ring
  rw [e]
  exact dvd_add h₁ h₂

private lemma dvd_mul_sub_mul {p a₁ a₂ b₁ b₂ c : R⟦X⟧} (h₁ : p ∣ (a₁ - a₂) * (b₁ * c))
    (h₂ : p ∣ a₂ * ((b₁ - b₂) * c)) : p ∣ a₁ * b₁ * c - a₂ * b₂ * c := by
  have e : a₁ * b₁ * c - a₂ * b₂ * c = (a₁ - a₂) * (b₁ * c) + a₂ * ((b₁ - b₂) * c) := by ring
  rw [e]
  exact dvd_add h₁ h₂

private noncomputable def schwarzianDerivativeTerm (s c : R) (ψ : R⟦X⟧) : R⟦X⟧ :=
  (2 * d⁄dX ψ * d⁄dX (d⁄dX (d⁄dX ψ)) - 3 * d⁄dX (d⁄dX ψ) ^ 2) * (X ^ 2 * (X + C s) ^ 2) *
    (ψ ^ 2 * (C c * ψ + C s) ^ 2)

private noncomputable def schwarzianTargetTerm (s r₁ r₀ c : R) (ψ : R⟦X⟧) : R⟦X⟧ :=
  d⁄dX ψ ^ 4 * ((C c * ψ) ^ 2 + C r₁ * (C c * ψ) + C r₀) * (X ^ 2 * (X + C s) ^ 2)

private noncomputable def schwarzianSourceTerm (s r₁ r₀ c : R) (ψ : R⟦X⟧) : R⟦X⟧ :=
  d⁄dX ψ ^ 2 * (X ^ 2 + C r₁ * X + C r₀) * (ψ ^ 2 * (C c * ψ + C s) ^ 2)

private lemma schwarzian_residual_eq_terms (s r₁ r₀ c : R) (ψ : R⟦X⟧) :
    schwarzianResidual2 s r₁ r₀ c ψ = schwarzianDerivativeTerm s c ψ + schwarzianTargetTerm s r₁ r₀ c ψ -
      schwarzianSourceTerm s r₁ r₀ c ψ := rfl

theorem schwarzian_residual_congr_succ (s r₁ r₀ c : R) {ψ₁ ψ₂ : R⟦X⟧} (h₁ : X ∣ ψ₁) (h₂ : X ∣ ψ₂) (m : ℕ)
    (h : X ^ m ∣ ψ₁ - ψ₂) :
    X ^ (m + 1) ∣ schwarzianResidual2 s r₁ r₀ c ψ₁ - schwarzianResidual2 s r₁ r₀ c ψ₂ := by
  have e1 : X ^ (m - 1) ∣ d⁄dX ψ₁ - d⁄dX ψ₂ := by
    rw [← map_sub]; exact X_pow_pred_dvd_derivative h
  have e2 : X ^ (m - 1 - 1) ∣ d⁄dX (d⁄dX ψ₁) - d⁄dX (d⁄dX ψ₂) := by
    rw [← map_sub]; exact X_pow_pred_dvd_derivative e1
  have e3 : X ^ (m - 1 - 1 - 1) ∣ d⁄dX (d⁄dX (d⁄dX ψ₁)) - d⁄dX (d⁄dX (d⁄dX ψ₂)) := by
    rw [← map_sub]; exact X_pow_pred_dvd_derivative e2
  have sq₁ : X ^ 2 ∣ ψ₁ ^ 2 := pow_dvd_pow_of_dvd h₁ 2
  have sq₂ : X ^ 2 ∣ ψ₂ ^ 2 := pow_dvd_pow_of_dvd h₂ 2
  have hB : X ^ 2 ∣ X ^ 2 * (X + C s) ^ 2 := dvd_mul_right _ _
  have q : X ^ (m + 1) ∣ ψ₁ ^ 2 - ψ₂ ^ 2 := by
    have e : ψ₁ ^ 2 - ψ₂ ^ 2 = (ψ₁ - ψ₂) * (ψ₁ + ψ₂) := by ring
    rw [e, pow_succ]
    exact mul_dvd_mul h (dvd_add h₁ h₂)
  have lin : X ^ m ∣ C c * ψ₁ - C c * ψ₂ := by
    rw [← mul_sub]; exact h.mul_left _
  have map_cast_comm : X ^ m ∣ (C c * ψ₁ + C s) ^ 2 - (C c * ψ₂ + C s) ^ 2 := by
    refine dvd_trans ?_ (sub_dvd_pow_sub_pow _ _ 2)
    rw [add_sub_add_right_eq_sub]; exact lin
  have hC : X ^ (m + 1) ∣ ψ₁ ^ 2 * (C c * ψ₁ + C s) ^ 2 - ψ₂ ^ 2 * (C c * ψ₂ + C s) ^ 2 :=
    dvd_mul_sub_mul_of_split (q.mul_right _) (X_pow_dvd_mul_of_le_add (by omega) sq₂ map_cast_comm)
  have t1 : X ^ (m + 1) ∣ schwarzianDerivativeTerm s c ψ₁ - schwarzianDerivativeTerm s c ψ₂ := by
    unfold schwarzianDerivativeTerm
    have hA : X ^ (m - 1 - 1 - 1) ∣
        (2 * d⁄dX ψ₁ * d⁄dX (d⁄dX (d⁄dX ψ₁)) - 3 * d⁄dX (d⁄dX ψ₁) ^ 2) -
          (2 * d⁄dX ψ₂ * d⁄dX (d⁄dX (d⁄dX ψ₂)) - 3 * d⁄dX (d⁄dX ψ₂) ^ 2) := by
      have e : (2 * d⁄dX ψ₁ * d⁄dX (d⁄dX (d⁄dX ψ₁)) - 3 * d⁄dX (d⁄dX ψ₁) ^ 2) -
          (2 * d⁄dX ψ₂ * d⁄dX (d⁄dX (d⁄dX ψ₂)) - 3 * d⁄dX (d⁄dX ψ₂) ^ 2) =
          2 * (d⁄dX ψ₁ * d⁄dX (d⁄dX (d⁄dX ψ₁)) - d⁄dX ψ₂ * d⁄dX (d⁄dX (d⁄dX ψ₂))) -
            3 * (d⁄dX (d⁄dX ψ₁) ^ 2 - d⁄dX (d⁄dX ψ₂) ^ 2) := by ring
      rw [e]
      refine dvd_sub (dvd_mul_of_dvd_right ?_ _) (dvd_mul_of_dvd_right ?_ _)
      · exact dvd_mul_sub_mul_of_split ((X_pow_dvd_of_le (by omega) e1).mul_right _) (e3.mul_left _)
      · exact (X_pow_dvd_of_le (by omega) e2).trans (sub_dvd_pow_sub_pow _ _ 2)
    exact split_middle (X_pow_dvd_mul_of_le_add (by omega) hA
      (X_pow_dvd_mul_of_le_add (le_refl 4) hB (dvd_mul_of_dvd_left sq₁ _))) (dvd_mul_of_dvd_right hC _)
  have t2 : X ^ (m + 1) ∣ schwarzianTargetTerm s r₁ r₀ c ψ₁ - schwarzianTargetTerm s r₁ r₀ c ψ₂ := by
    unfold schwarzianTargetTerm
    have hS : X ^ m ∣ ((C c * ψ₁) ^ 2 + C r₁ * (C c * ψ₁) + C r₀) -
        ((C c * ψ₂) ^ 2 + C r₁ * (C c * ψ₂) + C r₀) := by
      have e : ((C c * ψ₁) ^ 2 + C r₁ * (C c * ψ₁) + C r₀) -
          ((C c * ψ₂) ^ 2 + C r₁ * (C c * ψ₂) + C r₀) =
          ((C c * ψ₁) ^ 2 - (C c * ψ₂) ^ 2) + C r₁ * (C c * ψ₁ - C c * ψ₂) := by ring
      rw [e]
      exact dvd_add (lin.trans (sub_dvd_pow_sub_pow _ _ 2)) (lin.mul_left _)
    exact dvd_mul_sub_mul (X_pow_dvd_mul_of_le_add (by omega) (e1.trans (sub_dvd_pow_sub_pow _ _ 4))
      (dvd_mul_of_dvd_right hB _)) (dvd_mul_of_dvd_right (X_pow_dvd_mul_of_le_add (by omega) hS hB) _)
  have hEstimate13 : X ^ (m + 1) ∣ schwarzianSourceTerm s r₁ r₀ c ψ₁ - schwarzianSourceTerm s r₁ r₀ c ψ₂ := by
    unfold schwarzianSourceTerm
    exact split_middle (X_pow_dvd_mul_of_le_add (by omega) (e1.trans (sub_dvd_pow_sub_pow _ _ 2))
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left sq₁ _) _)) (dvd_mul_of_dvd_right hC _)
  rw [schwarzian_residual_eq_terms, schwarzian_residual_eq_terms]
  have e : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : R⟦X⟧,
      a₁ + b₁ - c₁ - (a₂ + b₂ - c₂) = (a₁ - a₂) + (b₁ - b₂) - (c₁ - c₂) := by intros; ring
  rw [e]
  exact dvd_sub (dvd_add t1 t2) hEstimate13


private def schwarzianResidualPolynomial {S : Type*} [CommRing S] (s r₁ r₀ c x ω d₁ d₂ d₃ : S) : S :=
  (2 * d₁ * d₃ - 3 * d₂ ^ 2) * (x ^ 2 * (x + s) ^ 2) * (ω ^ 2 * (c * ω + s) ^ 2) +
    d₁ ^ 4 * ((c * ω) ^ 2 + r₁ * (c * ω) + r₀) * (x ^ 2 * (x + s) ^ 2) -
    d₁ ^ 2 * (x ^ 2 + r₁ * x + r₀) * (ω ^ 2 * (c * ω + s) ^ 2)

private def schwarzianDifferenceQuotient {S : Type*} [CommRing S] (s r₁ r₀ c x t w e p b₂ b₃ e₁ e₂ e₃ : S) :
    S :=
  (2 * (x ^ 2 * e₁ * b₃ + (p + t * e₁) * e₃) - 3 * e₂ * (2 * x * b₂ + t * e₂)) *
      ((x + s) ^ 2 * (w + t * e) ^ 2 * (c * x * (w + t * e) + s) ^ 2) +
    x ^ 2 * (2 * p * b₃ - 3 * b₂ ^ 2) * (x + s) ^ 2 * e * (c * x * (w + t * e + w) + s) *
      ((w + t * e) * (c * x * (w + t * e) + s) + w * (c * x * w + s)) +
    (x + s) ^ 2 * (e₁ * ((p + t * e₁) ^ 3 + (p + t * e₁) ^ 2 * p + (p + t * e₁) * p ^ 2 +
      p ^ 3) * ((c * (x * (w + t * e))) ^ 2 + r₁ * (c * (x * (w + t * e))) + r₀) +
      p ^ 4 * c * x * e * (c * x * (w + t * e + w) + r₁)) -
    (x ^ 2 + r₁ * x + r₀) *
      (e₁ * (p + t * e₁ + p) * ((w + t * e) * (c * x * (w + t * e) + s)) ^ 2 +
        p ^ 2 * e * (c * x * (w + t * e + w) + s) *
          ((w + t * e) * (c * x * (w + t * e) + s) + w * (c * x * w + s)))

private theorem schwarzian_polynomial_difference {S : Type*} [CommRing S]
    (s r₁ r₀ c x t w e p b₂ b₃ e₁ e₂ e₃ D₂ D₃ : S)
    (h₂ : x ^ 2 * D₂ = x ^ 2 * b₂ + x * t * e₂) (h₃ : x ^ 3 * D₃ = x ^ 3 * b₃ + x * t * e₃) :
    schwarzianResidualPolynomial s r₁ r₀ c x (x * (w + t * e)) (p + t * e₁) D₂ D₃ -
        schwarzianResidualPolynomial s r₁ r₀ c x (x * w) p b₂ b₃ =
      x ^ 2 * t * schwarzianDifferenceQuotient s r₁ r₀ c x t w e p b₂ b₃ e₁ e₂ e₃ := by
  unfold schwarzianResidualPolynomial schwarzianDifferenceQuotient
  linear_combination
    (2 * (p + t * e₁) * x *
      ((x + s) ^ 2 * (w + t * e) ^ 2 * (c * x * (w + t * e) + s) ^ 2)) * h₃ +
    (-3 * (x ^ 2 * D₂ + x ^ 2 * b₂ + x * t * e₂) *
      ((x + s) ^ 2 * (w + t * e) ^ 2 * (c * x * (w + t * e) + s) ^ 2)) * h₂

variable {R : Type*} [CommRing R]

private theorem X_mul_derivative_X_pow_mul (k : ℕ) (g : R⟦X⟧) :
    X * derivative (X ^ k * g) = X ^ k * ((k : R⟦X⟧) * g + X * derivative g) := by
  rcases k with _ | k
  · simp
  · simp only [Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul,
      nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast
    ring

private theorem derivative_X_pow_succ_mul (m : ℕ) (e : R⟦X⟧) :
    derivative (X ^ (m + 1) * e) = X ^ m * (((m : R⟦X⟧) + 1) * e + X * derivative e) := by
  simp only [Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul,
    nsmul_eq_mul, Nat.add_sub_cancel]
  push_cast
  ring

private theorem derivative_X_mul (g : R⟦X⟧) : derivative (X * g) = g + X * derivative g := by
  simp only [Derivation.leibniz, derivative_X, smul_eq_mul]
  ring

private theorem schwarzian_difference_factorization (s r₁ r₀ c : R) (w e : R⟦X⟧) (m : ℕ) (hm : m ≠ 0) :
    ∃ Q : R⟦X⟧, schwarzianResidual2 s r₁ r₀ c (X * w + X ^ (m + 1) * e) - schwarzianResidual2 s r₁ r₀ c (X * w) =
        X ^ (m + 2) * Q ∧
      constantCoeff Q = schwarzianVariationFactor s r₀ (m + 1) * constantCoeff w ^ 3 * constantCoeff e := by
  obtain ⟨p, hp⟩ : ∃ q : R⟦X⟧, q = derivative (X * w) := ⟨_, rfl⟩
  obtain ⟨e₁, he₁⟩ : ∃ q : R⟦X⟧, q = ((m : R⟦X⟧) + 1) * e + X * derivative e := ⟨_, rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ q : R⟦X⟧, q = (m : R⟦X⟧) * e₁ + X * derivative e₁ := ⟨_, rfl⟩
  obtain ⟨e₃, heThreeEq⟩ : ∃ q : R⟦X⟧, q = (m : R⟦X⟧) * e₂ + X * derivative e₂ - e₂ := ⟨_, rfl⟩
  have hd₁ : derivative (X * w + X ^ (m + 1) * e) = p + X ^ m * e₁ := by
    rw [map_add, derivative_X_pow_succ_mul, hp, he₁]
  have hd₂ : X ^ 2 * derivative (p + X ^ m * e₁) = X ^ 2 * derivative p + X * X ^ m * e₂ := by
    rw [map_add, he₂]
    linear_combination X * X_mul_derivative_X_pow_mul m e₁
  have hd₃ : X ^ 3 * derivative (derivative (p + X ^ m * e₁)) =
      X ^ 3 * derivative (derivative p) + X * X ^ m * e₃ := by
    have hg := X_mul_derivative_X_pow_mul m e₁
    have h₁ := derivative_X_mul (derivative (X ^ m * e₁))
    have h₂ := X_mul_derivative_X_pow_mul m e₂
    rw [← he₂] at hg
    rw [hg] at h₁
    rw [map_add, map_add]
    linear_combination (-X ^ 2) * h₁ + X * h₂ - X * hg + (-X * X ^ m) * heThreeEq
  refine ⟨schwarzianDifferenceQuotient (C s) (C r₁) (C r₀) (C c) X (X ^ m) w e p (derivative p)
    (derivative (derivative p)) e₁ e₂ e₃, ?_, ?_⟩
  · have key := schwarzian_polynomial_difference (C s) (C r₁) (C r₀) (C c) X (X ^ m) w e p (derivative p)
      (derivative (derivative p)) e₁ e₂ e₃ _ _ hd₂ hd₃
    have hφ : X * w + X ^ (m + 1) * e = X * (w + X ^ m * e) := by ring
    have hExpansion : ∀ ψ : R⟦X⟧, schwarzianResidual2 s r₁ r₀ c ψ = schwarzianResidualPolynomial (C s) (C r₁) (C r₀) (C c) X ψ
        (derivative ψ) (derivative (derivative ψ)) (derivative (derivative (derivative ψ))) :=
      fun ψ => by unfold schwarzianResidual2 schwarzianResidualPolynomial; ring
    rw [hExpansion, hExpansion, hd₁, hφ, ← hp]
    linear_combination key
  · have hX : constantCoeff (X ^ m : R⟦X⟧) = 0 := by
      rw [map_pow, constantCoeff_X, zero_pow hm]
    have hp0 : constantCoeff p = constantCoeff w := by
      rw [hp, derivative_X_mul]; simp
    have h₁ : constantCoeff e₁ = ((m : R) + 1) * constantCoeff e := by
      rw [he₁]; simp
    have h₂ : constantCoeff e₂ = (m : R) * constantCoeff e₁ := by
      rw [he₂]; simp
    have h₃ : constantCoeff e₃ = (m : R) * constantCoeff e₂ - constantCoeff e₂ := by
      rw [heThreeEq]; simp
    simp only [schwarzianDifferenceQuotient, map_add, map_mul, map_sub, map_pow, constantCoeff_C,
      constantCoeff_X, hX, hp0, h₃, h₂, h₁, map_ofNat, schwarzianVariationFactor]
    push_cast
    ring

private theorem schwarzian_coeff_variation_aux (s r₁ r₀ c : R) {ψ : R⟦X⟧} (h₀ : constantCoeff ψ = 0)
    (h₁ : coeff 1 ψ = 1) {n : ℕ} (hn : 2 ≤ n) (δ : R) :
    coeff (n + 1) (schwarzianResidual2 s r₁ r₀ c (ψ + C δ * X ^ n)) =
      coeff (n + 1) (schwarzianResidual2 s r₁ r₀ c ψ) + schwarzianVariationFactor s r₀ n * δ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨w, hw⟩ := X_dvd_iff.mpr h₀
  obtain ⟨Q, hQ, hDenPos⟩ := schwarzian_difference_factorization s r₁ r₀ c w (C δ) m (by omega)
  have hw0 : constantCoeff w = 1 := by
    rw [hw, coeff_succ_X_mul] at h₁
    rw [← coeff_zero_eq_constantCoeff_apply, h₁]
  have hsum : ψ + C δ * X ^ (m + 1) = X * w + X ^ (m + 1) * C δ := by rw [hw]; ring
  have key : schwarzianResidual2 s r₁ r₀ c (ψ + C δ * X ^ (m + 1)) =
      schwarzianResidual2 s r₁ r₀ c ψ + X ^ (m + 2) * Q := by
    rw [hsum, ← hQ, hw]
    ring
  have hXLe3 : coeff (m + 1 + 1) (X ^ (m + 2) * Q) = constantCoeff Q := by
    rw [mul_comm]
    simpa using coeff_mul_X_pow Q (m + 2) 0
  rw [key, map_add, hXLe3, hDenPos, hw0, constantCoeff_C]
  ring

theorem schwarzian_coeff_variation (s r₁ r₀ c : R) {ψ : R⟦X⟧} (h₀ : constantCoeff ψ = 0)
    (h₁ : coeff 1 ψ = 1) {n : ℕ} (hn : 2 ≤ n) (δ : R) :
    coeff (n + 1) (schwarzianResidual2 s r₁ r₀ c (ψ + C δ * X ^ n)) =
      coeff (n + 1) (schwarzianResidual2 s r₁ r₀ c ψ) + schwarzianVariationFactor s r₀ n * δ :=
  schwarzian_coeff_variation_aux s r₁ r₀ c h₀ h₁ hn δ

theorem X_cube_dvd_schwarzian_residual_X (s r₁ r₀ c : R) : X ^ 3 ∣ schwarzianResidual2 s r₁ r₀ c X := by
  unfold schwarzianResidual2
  simp only [derivative_X, Derivation.map_one_eq_zero, map_zero]
  exact ⟨(2 * C s * C c ^ 2 + C r₁ * C c - 2 * C c * C s - C r₁ * C c ^ 2) * X ^ 2 +
      (C s ^ 2 * C c ^ 2 + C r₀ - C s ^ 2 - C r₀ * C c ^ 2) * X +
      (C s ^ 2 * C r₁ * C c + 2 * C s * C r₀ - C s ^ 2 * C r₁ - 2 * C c * C s * C r₀), by ring⟩

end ArithmeticResults
