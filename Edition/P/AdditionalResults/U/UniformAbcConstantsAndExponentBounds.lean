/- Reading edition
Derives natural valued constants from uniform abc bounds, preserves computability under
the effective hypothesis, and specializes uniform exponent bounds to individual
polynomials.
-/

module
public import P.AdditionalResults.E.EffectiveDiophantineBoundStatements

@[expose] public section

namespace ReciprocalBoundConsequences

open StatementData ArithmeticResults Polynomial

private theorem log_abs_discriminant_nonneg (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(NumberField.discr K : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
  exact_mod_cast h

private theorem logarithmic_radical_nonneg {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ logarithmicRadical2 x := by
  unfold logarithmicRadical2
  refine div_nonneg (finsum_nonneg fun v => finsum_nonneg fun _ => ?_) (Nat.cast_nonneg _)
  exact Real.log_natCast_nonneg _

theorem height_conductor_bound_mono {d : ℕ} {ε ε' A A' : ℝ} (h : FieldInequalityAt d ε A) (hε : ε ≤ ε') (hA : A ≤ A') :
    FieldInequalityAt d ε' A' := by
  intro F _ _ hd x hx0 hx1
  have h1 := h F hd x hx0 hx1
  have hn := logarithmic_radical_nonneg x
  have hD : 0 ≤ 1 + Real.log |(NumberField.discr F : ℝ)| := by
    linarith [log_abs_discriminant_nonneg F]
  have h2 : (1 + ε) * logarithmicRadical2 x ≤ (1 + ε') * logarithmicRadical2 x :=
    mul_le_mul_of_nonneg_right (by linarith) hn
  have h3 : A * (1 + Real.log |(NumberField.discr F : ℝ)|) ≤
      A' * (1 + Real.log |(NumberField.discr F : ℝ)|) :=
    mul_le_mul_of_nonneg_right hA hD
  linarith

theorem exists_nat_bounds_of_uniform_abc_at {ε : ℝ} (h : UniformAbcAt ε) : ∃ a : ℕ → ℕ, ∀ d, FieldInequalityAt d ε (a d) := by
  choose A hA using h
  exact ⟨fun d => ⌈A d⌉₊, fun d => height_conductor_bound_mono (hA d) le_rfl (Nat.le_ceil _)⟩

theorem exists_nat_bounds_of_uniform_abc (h : Uniform3) : ∃ A : ℕ → ℕ → ℕ, heightConductorFamily A := by
  have hU : ∀ n : ℕ, UniformAbcAt (1 / ((n : ℝ) + 1)) := fun n => h _ (by positivity)
  choose A hA using fun d n => hU n d
  exact ⟨fun d n => ⌈A d n⌉₊, fun d n => height_conductor_bound_mono (hA d n) le_rfl (Nat.le_ceil _)⟩

theorem polynomial_bound_of_tenth_bound {s : ℕ → ℕ → ℕ} (h : perfectPowerFamily s) :
    PolynomialPowerExponentBound := by
  intro f hf
  refine ⟨s f.natDegree (∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff i).natAbs),
    fun x y m hy hfx => h _ _ f le_rfl (fun i => ?_) hf x y m hy hfx⟩
  rw [Int.abs_eq_natAbs]
  by_cases hi : i ≤ f.natDegree
  · have := Finset.single_le_sum (f := fun j => (f.coeff j).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    exact_mod_cast this
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hi)]
    simp only [Int.natAbs_zero, Nat.cast_zero]
    positivity

theorem computable_bounds_of_effective_abc (h : EffectiveUniformAbc) :
    ∃ A : ℕ → ℕ → ℕ, Computable₂ A ∧ heightConductorFamily A := by
  obtain ⟨A, hA, hApprox⟩ := h
  exact ⟨A, hA, fun d n => by simpa using hApprox d n⟩

end ReciprocalBoundConsequences
