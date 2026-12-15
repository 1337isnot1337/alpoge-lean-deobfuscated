/- Reading edition
Proves the quasi-periodicity of theta series with characteristics under lattice
translations τp + q by reindexing the summation and tracking the exponential factor for
symmetric τ.
-/

module
public import P.AbelianHeights.P.ProjectiveThetaRigidityCriteria

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

private def thetaSeriesTerm {g : ℕ} (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : ThetaCharacteristic g N) (n : Fin g → ℤ) : ℂ :=
  let u : Fin g → ℂ := fun j => n j + ((c.1 j : ℕ) : ℂ) / N
  exp (Real.pi * I * (u ⬝ᵥ τ *ᵥ u) +
    2 * Real.pi * I * (u ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / N))

private lemma thetaSeries_eq_tsum {g : ℕ} (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (c : ThetaCharacteristic g N) :
    thetaSeries N τ z c = ∑' n, thetaSeriesTerm N τ z c n :=
  rfl

private lemma dot_product_mul_vec_comm_of_is_symm2 {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (x y : Fin g → ℂ) : x ⬝ᵥ τ *ᵥ y = y ⬝ᵥ τ *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hτ.eq, dotProduct_comm]

private lemma thetaTerm_translate_lattice {g N : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (z : Fin g → ℂ) (p q : Fin g → ℤ) (c : ThetaCharacteristic g N)
    (n : Fin g → ℤ) :
    thetaSeriesTerm N τ (z + periodVector2 τ p q) c n =
      exp (-(Real.pi * I * ((fun j => (p j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (p j : ℂ))) -
          2 * Real.pi * I * ((fun j => (p j : ℂ)) ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / N) +
          2 * Real.pi * I * ((fun j => ((c.1 j : ℕ) : ℂ) / N) ⬝ᵥ fun j => (q j : ℂ))) *
        thetaSeriesTerm N τ z c (n + p) := by
  set pComplex : Fin g → ℂ := fun j => (p j : ℂ)
  set qComplex : Fin g → ℂ := fun j => (q j : ℂ)
  set nComplex : Fin g → ℂ := fun j => (n j : ℂ)
  set α : Fin g → ℂ := fun j => ((c.1 j : ℕ) : ℂ) / N
  set w : Fin g → ℂ := fun j => z j + ((c.2 j : ℕ) : ℂ) / N
  have hu : (fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / N) = nComplex + α := rfl
  have hSumDecomp : (fun j => ((n + p) j : ℂ) + ((c.1 j : ℕ) : ℂ) / N) = nComplex + α + pComplex := by
    funext j
    simp only [Pi.add_apply, Int.cast_add, nComplex, α, pComplex]
    ring
  have hz : (fun j => (z + periodVector2 τ p q) j + ((c.2 j : ℕ) : ℂ) / N) =
      w + τ *ᵥ pComplex + qComplex := by
    funext j
    simp only [periodVector2, Pi.add_apply, w, pComplex, qComplex]
    ring
  have hk : (((n ⬝ᵥ q : ℤ)) : ℂ) = nComplex ⬝ᵥ qComplex := by
    simp [dotProduct, nComplex, qComplex]
  simp only [thetaSeriesTerm]
  rw [hu, hSumDecomp, hz, show (fun j => z j + ((c.2 j : ℕ) : ℂ) / N) = w from rfl]
  conv_rhs => rw [← mul_one (exp _ * exp _), ← exp_int_mul_two_pi_mul_I (n ⬝ᵥ q)]
  rw [← exp_add, ← exp_add, hk]
  congr 1
  simp only [mulVec_add, dotProduct_add, add_dotProduct]
  rw [dot_product_mul_vec_comm_of_is_symm2 hτ pComplex nComplex, dot_product_mul_vec_comm_of_is_symm2 hτ pComplex α]
  ring

end ArithmeticCore.AbelianHeights2

public section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

theorem theta_translation_formula : ThetaTranslationFormula := by
  intro g N τ z p q c hτ
  simp only [thetaSeries_eq_tsum, thetaTerm_translate_lattice hτ]
  rw [tsum_mul_left]
  congr 1
  exact (Equiv.addRight p).tsum_eq (thetaSeriesTerm N τ z c)

end ArithmeticCore.AbelianHeights2

end
