/- Reading edition
Establishes closure properties for monomials with coefficient one and bounds the
logarithmic height of an algebraic integer’s norm by its degree times its logarithmic
house.
-/

import P.Arithmetic.N.NumberFieldReductionAndDegreeEstimates

section

noncomputable section
namespace ArithmeticCore.HeightElimination
open MvPolynomial NumberField
open AuxiliaryTheory.CoordinateModels.PrimeFactorGroups (ex ex_bounds)

section Poly
variable {σ : Type} {f g : MvPolynomial σ ℤ} {n n' : ℕ} {c c' : ℤ}

def IsBoundedMonomial2 (f : MvPolynomial σ ℤ) (n : ℕ) : Prop := (∃ s, f = monomial s 1) ∧ f.totalDegree ≤ n
def Control (f : MvPolynomial σ ℤ) (n : ℕ) (c : ℤ) : Prop := f.totalDegree ≤ n ∧ ∀ a, |f.coeff a| ≤ c

theorem bounded_monomial_one : IsBoundedMonomial2 (1 : MvPolynomial σ ℤ) 0 := ⟨⟨0, by simp⟩, by simp⟩
theorem IsBoundedMonomial2.mono (hf : IsBoundedMonomial2 f n) (h : n ≤ n') : IsBoundedMonomial2 f n' := ⟨hf.1, hf.2.trans h⟩
theorem IsBoundedMonomial2.mul (hf : IsBoundedMonomial2 f n) (hg : IsBoundedMonomial2 g n') : IsBoundedMonomial2 (f * g) (n + n') := by
  refine ⟨?_, (totalDegree_mul _ _).trans (add_le_add hf.2 hg.2)⟩
  obtain ⟨s, rfl⟩ := hf.1
  obtain ⟨s', rfl⟩ := hg.1
  exact ⟨s + s', by rw [MvPolynomial.monomial_mul_monomial, one_mul]⟩
theorem IsBoundedMonomial2.pow (hf : IsBoundedMonomial2 f n) (e : ℕ) : IsBoundedMonomial2 (f ^ e) (e * n) := by
  induction e with
  | zero => rw [pow_zero, zero_mul]; exact bounded_monomial_one
  | succ e ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hf
theorem IsBoundedMonomial2.rowSchedule (hf : IsBoundedMonomial2 f n) (h : n ≤ n') : Control f n' 1 := by
  classical
  refine ⟨hf.2.trans h, fun a => ?_⟩
  obtain ⟨s, rfl⟩ := hf.1
  rw [coeff_monomial]
  split_ifs <;> simp
theorem Control.sub2 (hf : Control f n c) (hg : Control g n c') : Control (f - g) n (c + c') := by
  refine ⟨(totalDegree_sub _ _).trans (max_le hf.1 hg.1), fun a => ?_⟩
  rw [MvPolynomial.coeff_sub]
  exact (abs_sub _ _).trans (add_le_add (hf.2 a) (hg.2 a))
theorem Control.mono (hf : Control f n c) (h : c ≤ c') : Control f n c' := ⟨hf.1, fun a => (hf.2 a).trans h⟩
end Poly

section Field
variable {F : Type} [Field F] [NumberField F]

theorem logHouse_nonneg2 (x : 𝓞 F) : 0 ≤ logHouse x := Real.log_nonneg (le_max_left _ _)
theorem integer_log_height_nonneg8 (x : ℤ) : 0 ≤ integerLogHeight x := Real.log_nonneg (le_max_left _ _)

theorem abs_int_norm_le_house_pow_finrank2 (x : 𝓞 F) : |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤
    house (x : F) ^ Module.finrank ℚ F := by
  have h1 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h2 := Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F)
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← h1]
    simp
  rw [h3, h2, norm_prod, ← AlgHom.card ℚ F ℂ, ← Finset.card_univ, ← Finset.prod_const]
  gcongr with σ
  exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom

theorem integer_log_height_norm_le (x : 𝓞 F) : integerLogHeight (Algebra.norm ℤ x) ≤ Module.finrank ℚ F * logHouse x := by
  unfold integerLogHeight logHouse
  rw [← Real.log_pow]
  refine Real.log_le_log (by positivity)
      (max_le (one_le_pow₀ (le_max_left _ _)) ((abs_int_norm_le_house_pow_finrank2 x).trans ?_))
  exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _

end Field

end ArithmeticCore.HeightElimination
