/- Reading edition
Uses a ℚ-linear functional φ on ℝ to project real bivariate polynomials onto rational
ones, showing evaluation commutes with φ, and reduces a real-coefficient statement to the
rational case.
-/

module
public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice

@[expose] public section

namespace ArithmeticCore.Deduction2.BinaryValues2

open MvPolynomial

namespace RationalProjection

noncomputable def proj (φ : Module.Dual ℚ ℝ) (f : MvPolynomial (Fin 2) ℝ) : BinaryPolynomial2 :=
  ∑ d ∈ f.support, monomial d (φ (f.coeff d))

theorem eval_proj_eq_dual_eval (φ : Module.Dual ℚ ℝ) (f : MvPolynomial (Fin 2) ℝ) (x : Fin 2 → ℚ) :
    eval x (proj φ f) = φ (eval (fun i => (x i : ℝ)) f) := by
  have hp : ∀ d : Fin 2 →₀ ℕ, (d.prod fun i k => (x i : ℝ) ^ k) =
      ((d.prod fun i k => x i ^ k : ℚ) : ℝ) := by
    intro d
    simp [Finsupp.prod]
  conv_rhs => rw [f.as_sum]
  simp only [proj, map_sum, eval_monomial]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [hp, mul_comm (f.coeff d), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem eval_map_algebraMap_rat (g : BinaryPolynomial2) (x : Fin 2 → ℚ) :
    eval (fun i => (x i : ℝ)) (map (algebraMap ℚ ℝ) g) = (eval x g : ℝ) := by
  have h := aeval_algebraMap_apply (B := ℝ) x g
  rw [eval_map, ← aeval_def]
  simpa [Function.comp_def] using h

end RationalProjection

open RationalProjection in
theorem real_case_of_rational_case : CantorPairingAssembly := by
  intro hD hF hL f e he
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℝ) ≠ 0)
  have hCastPair : ∀ x y : ℕ, (fun i => ((![(x : ℚ), (y : ℚ)] i : ℚ) : ℝ)) = ![(x : ℝ), (y : ℝ)] := by
    intro x y
    funext i
    fin_cases i <;> simp
  have hProjEval : ∀ x y : ℕ, eval ![(x : ℚ), (y : ℚ)] (proj φ f) = e (x, y) := by
    intro x y
    rw [eval_proj_eq_dual_eval, hCastPair, he x y, ← nsmul_one, map_nsmul, hφ, nsmul_one]
  have hg : IsNatPairingPoly (proj φ f) := by
    refine ⟨e, fun x y => ?_⟩
    rw [← hProjEval x y]
    simp [val, ev]
  obtain ⟨d, e', c, h2⟩ := hF _ hg (hD _ hg)
  obtain ⟨rfl, hde⟩ := hL _ d e' c hg h2
  have hfg : f = map (algebraMap ℚ ℝ) (proj φ f) := by
    refine funext_set (fun _ => Set.range ((↑) : ℕ → ℝ))
      (fun _ => Set.infinite_range_of_injective Nat.cast_injective) fun x hx => ?_
    obtain ⟨a, ha⟩ := hx 0 trivial
    obtain ⟨b, hb⟩ := hx 1 trivial
    have hx' : x = ![(a : ℝ), (b : ℝ)] := by
      funext i
      fin_cases i <;> simp [ha, hb]
    rw [hx', ← hCastPair, eval_map_algebraMap_rat, hProjEval, hCastPair, he a b, Rat.cast_natCast]
  have h3 := congrArg (map (algebraMap ℚ ℝ)) h2
  rw [map_mul, map_ofNat, ← hfg] at h3
  rcases hde with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left
    rw [h3]
    simp only [Fin.isValue, C_1, one_mul, C_0, add_zero, map_add, map_pow, map_X, map_mul, map_C,
      eq_ratCast, Rat.cast_ofNat, add_left_inj, add_right_inj, mul_eq_mul_right_iff, X_ne_zero,
      or_false]
    exact map_ofNat C 3
  · right
    rw [h3]
    simp only [Fin.isValue, C_1, one_mul, C_0, add_zero, map_add, map_pow, map_X, map_mul, map_C,
      eq_ratCast, Rat.cast_ofNat, add_right_inj, mul_eq_mul_right_iff, X_ne_zero, or_false]
    exact map_ofNat C 3

end ArithmeticCore.Deduction2.BinaryValues2
