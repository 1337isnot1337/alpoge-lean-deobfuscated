/- Reading edition
Clears denominators in rational multivariate polynomials, bounds polynomial sizes, shows
nonzero rationals have unit valuation, proves renamed polynomials avoid omitted variables,
and establishes coordinate valuation properties.
-/

module
public import P.Arithmetic.T.TranscendenceBasisValuationInputs

@[expose] public section

noncomputable section
namespace ArithmeticCore.ProofSteps
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Complete2

namespace CoordinateValuationProps

theorem exists_int_clear_denominators {σ : Type*} (P : MvPolynomial σ ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ P' : MvPolynomial σ ℤ, map (algebraMap ℤ ℚ) P' = C (d : ℚ) * P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.den, by exact_mod_cast a.den_nz, C a.num, ?_⟩
    rw [map_C, ← C_mul]
    congr 1
    rw [mul_comm]
    push_cast
    exact (Rat.mul_den_eq_num a).symm
  | add P Q hP hQ =>
    obtain ⟨d₁, h₁, P₁, e₁⟩ := hP
    obtain ⟨d₂, h₂, Q₁, e₂⟩ := hQ
    refine ⟨d₁ * d₂, mul_ne_zero h₁ h₂, C d₂ * P₁ + C d₁ * Q₁, ?_⟩
    simp only [map_add, map_mul, map_C, e₁, e₂, Int.cast_mul, C_mul]
    simp only [algebraMap_int_eq, eq_intCast]
    ring
  | mul_X P j hP =>
    obtain ⟨d, hd, P₁, e₁⟩ := hP
    exact ⟨d, hd, P₁ * X j, by rw [map_mul, map_X, e₁, mul_assoc]⟩

theorem le_two_pow (s : ℕ) : s ≤ 2 ^ s := by
  induction s with
  | zero => simp
  | succ k ih =>
    have : 0 < 2 ^ k := by positivity
    rw [pow_succ]
    omega

theorem exists_bounded5 {σ : Type} (c : MvPolynomial σ ℤ) : ∃ h, Bounded2 h c :=
  ⟨c.totalDegree + ∑ a ∈ c.support, (c.coeff a).natAbs, Nat.le_add_right _ _,
    (le_two_pow _).trans (Nat.pow_le_pow_right two_pos (Nat.le_add_left _ _))⟩

variable {K : Type} [Field K] [CharZero K]

theorem valuation_ratCast_eq_one {O : ValuationSubring K} (hQ : ∀ q : ℚ, (q : K) ∈ O) {q : ℚ} (hq : q ≠ 0) :
    O.valuation (q : K) = 1 := by
  have hq' : (q : K) ≠ 0 := Rat.cast_ne_zero.mpr hq
  refine (O.valuation_eq_one_iff ⟨q, hQ q⟩).mp (isUnit_iff_exists_inv.mpr ⟨⟨((q⁻¹ : ℚ) : K), hQ _⟩, ?_⟩)
  ext
  simp [hq']

theorem not_X_dvd_rename {σ τ : Type*} [DecidableEq τ] {f : σ → τ} {i : τ} (hf : ∀ j, f j ≠ i)
    {P : MvPolynomial σ ℤ} (hP : rename f P ≠ 0) : ¬ X i ∣ rename f P := by
  rintro ⟨r, hr⟩
  let φ : MvPolynomial τ ℤ →ₐ[ℤ] MvPolynomial τ ℤ := aeval fun j ↦ if j = i then 0 else X j
  have h1 : φ (rename f P) = rename f P := by
    rw [aeval_rename]
    have : ((fun j ↦ if j = i then 0 else X j) ∘ f : σ → MvPolynomial τ ℤ) = X ∘ f :=
      funext fun j ↦ if_neg (hf j)
    rw [this]
    conv_rhs => rw [← aeval_X_left_apply (rename f P), aeval_rename]
  have h2 : φ (rename f P) = 0 := by
    rw [hr, map_mul]
    simp [φ]
  exact hP (h1.symm.trans h2)

end CoordinateValuationProps

open CoordinateValuationProps in
theorem coordinate_valuation_props : CoordinateValuationProps := by
  intro K _ _ O n z i hZero hO
  obtain ⟨⟨hQ, hEvalMem3⟩, hlt, -⟩ := hO 0
  refine ⟨fun a ↦ ?_, fun htop ↦ ?_, ?_⟩
  · rw [eq_ratCast]
    exact hQ a
  · have hu : IsUnit (⟨z i, hEvalMem3 i⟩ : O) := by
      refine isUnit_iff_exists_inv.mpr ⟨⟨(z i)⁻¹, htop ▸ ValuationSubring.mem_top _⟩, ?_⟩
      ext
      exact mul_inv_cancel₀ hZero
    exact (ne_of_lt hlt) ((O.valuation_eq_one_iff _).mp hu)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
  let f : Fin (m + 1 - 1) → Fin (m + 1) := fun j ↦ i.succAbove (Fin.cast (Nat.add_sub_cancel m 1) j)
  have hf : Function.Injective f := (Fin.succAbove_right_injective).comp (Fin.cast_injective _)
  refine ⟨z ∘ f, fun j ↦ hEvalMem3 (f j), fun P hP ↦ ?_⟩
  obtain ⟨d, hd, P', hP'⟩ := exists_int_clear_denominators P
  have hPolyNeZero : P' ≠ 0 := by
    rintro rfl
    rw [map_zero] at hP'
    exact mul_ne_zero (by rw [Ne, C_eq_zero]; exact_mod_cast hd) hP hP'.symm
  have hc0 : rename f P' ≠ 0 := (map_ne_zero_iff _ (rename_injective f hf)).mpr hPolyNeZero
  obtain ⟨h, hb⟩ := exists_bounded5 (rename f P')
  have hWitness := (hO h).2.2 (rename f P') hb (not_X_dvd_rename (fun j ↦ Fin.succAbove_ne i _) hc0)
  have key : aeval z (rename f P') = ((d : ℚ) : K) * aeval (z ∘ f) P := by
    rw [aeval_rename, ← aeval_map_algebraMap ℚ (z ∘ f) P', hP', map_mul, aeval_C, eq_ratCast]
  rw [key, map_mul, valuation_ratCast_eq_one hQ (Int.cast_ne_zero.mpr hd), one_mul] at hWitness
  exact hWitness

end ArithmeticCore.ProofSteps
