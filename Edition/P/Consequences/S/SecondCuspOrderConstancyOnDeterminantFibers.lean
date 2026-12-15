/- Reading edition
Uses determinant-one lifts and adjugate symmetry to prove that the second cusp order is
independent of the coordinate and matrix within a fixed nonzero determinant fiber.
-/

module
public import P.Consequences.C.CuspOrderAndModularRatioTransformations
public import P.Consequences.T.TwoVariableQExpansionProducts

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : CoeffFamily p}
  {F : ModMatrix p → ModMatrix p → ℍ → ℂ} {ψ : ModMatrix p}

private lemma isCoprime_of_cast_ne_zero {x : ℤ} (hx : (x : ZMod p) ≠ 0) :
    IsCoprime x p := by
  have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
  exact ((hp.irreducible.coprime_iff_not_dvd).mpr hx).symm

private lemma exists_coprime_lift {x : ℤ} (hx : IsCoprime x p) (y : ℤ) :
    ∃ y' : ℤ, (y' : ZMod p) = y ∧ IsCoprime x y' := by
  obtain ⟨u, v, h⟩ := hx
  refine ⟨y + (1 - y) * v * p, by simp, (1 - y) * u, 1, ?_⟩
  linear_combination (1 - y) * h

private lemma exists_coprime_lifts {x y : ZMod p} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ x₀ y₀ : ℤ, (x₀ : ZMod p) = x ∧ (y₀ : ZMod p) = y ∧ IsCoprime x₀ y₀ := by
  rcases h with hx | hy
  · obtain ⟨y₀, hy₀, hSelection⟩ := exists_coprime_lift
      (isCoprime_of_cast_ne_zero (p := p) (x := (x.val : ℤ))
        (by rwa [Int.cast_natCast, ZMod.natCast_zmod_val])) (y.val : ℤ)
    refine ⟨x.val, y₀, by rw [Int.cast_natCast, ZMod.natCast_zmod_val], ?_, hSelection⟩
    rwa [Int.cast_natCast, ZMod.natCast_zmod_val] at hy₀
  · obtain ⟨x₀, hx₀, hSelection⟩ := exists_coprime_lift
      (isCoprime_of_cast_ne_zero (p := p) (x := (y.val : ℤ))
        (by rwa [Int.cast_natCast, ZMod.natCast_zmod_val])) (x.val : ℤ)
    refine ⟨x₀, y.val, ?_, by rw [Int.cast_natCast, ZMod.natCast_zmod_val], hSelection.symm⟩
    rwa [Int.cast_natCast, ZMod.natCast_zmod_val] at hx₀

private lemma exists_SL_lift {M : ModMatrix p} (hM : M.det = 1) :
    ∃ g : SL(2, ℤ), g.1.map ((↑) : ℤ → ZMod p) = M := by
  have hAction4 : M 1 0 ≠ 0 ∨ M 1 1 ≠ 0 := by
    by_contra h
    push Not at h
    rw [det_fin_two, h.1, h.2] at hM
    simp at hM
  obtain ⟨c₀, d₀, hc, hd, hSelection⟩ := exists_coprime_lifts hAction4
  obtain ⟨g₀, -, hg₀⟩ := ModularGroup.bottom_row_surj (R := ℤ)
    (show ![c₀, d₀] ∈ {cd : Fin 2 → ℤ | IsCoprime (cd 0) (cd 1)} from hSelection)
  have hAux2 : g₀.1 1 0 = c₀ := congrFun hg₀ 0
  have hEleven : g₀.1 1 1 = d₀ := congrFun hg₀ 1
  have hN : g₀.1 0 0 * g₀.1 1 1 - g₀.1 0 1 * g₀.1 1 0 = 1 := by
    have := g₀.2
    rwa [det_fin_two] at this
  rw [hAux2, hEleven] at hN
  have hN' : ((g₀.1 0 0 : ℤ) : ZMod p) * M 1 1 - ((g₀.1 0 1 : ℤ) : ZMod p) * M 1 0 = 1 := by
    rw [← hc, ← hd]
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod p) hN
  rw [det_fin_two] at hM
  set x : ZMod p := M 0 1 * ((g₀.1 0 0 : ℤ) : ZMod p) - M 0 0 * ((g₀.1 0 1 : ℤ) : ZMod p) with hx
  let T : SL(2, ℤ) := ⟨!![1, (x.val : ℤ); 0, 1], by simp [det_fin_two]⟩
  refine ⟨T * g₀, ?_⟩
  rw [show (T * g₀).1 = T.1 * g₀.1 from rfl]
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [T, hAux2, hEleven, hc, hd, ZMod.intCast_cast, ZMod.cast_id']
  · linear_combination (-((g₀.1 0 0 : ℤ) : ZMod p)) * hM + M 0 0 * hN'
  · linear_combination (-((g₀.1 0 1 : ℤ) : ZMod p)) * hM + M 0 1 * hN'

private lemma upperTriangular_adjugate (a : ℤ) (b : ZMod p) (d : ℤ) :
    (upperTriangular a b d : ModMatrix p).adjugate = upperTriangular d (-b) a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperTriangular, adjugate_fin_two]

private lemma secondCuspOrder_zero (ψ : ModMatrix p) :
    secondCuspOrder 0 c ψ m₀ N₀ = 2 * p * N₀ - firstCuspOrder c ψ m₀ N₀ - p * jExponent c ψ m₀ := by
  simp only [secondCuspOrder, firstCuspOrder]
  ring

private lemma jExponent_mul_det_one
    (hL : ∀ (g h : SL(2, ZMod p)) m X, c (g.1 * ψ * h.1) m (g.1 * X * h.1) = c ψ m X)
    {M : ModMatrix p} (hM : M.det = 1) : jExponent c (M * ψ) m₀ = jExponent c ψ m₀ := by
  simp only [jExponent]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have := hL ⟨M, hM⟩ 1 (-((p * k : ℕ) : ℤ) ^ 2) 0
  simpa using this

private lemma jExponent_adjugate (hA : ∀ m X, c ψ.adjugate m X.adjugate = c ψ m X) :
    jExponent c ψ.adjugate m₀ = jExponent c ψ m₀ := by
  simp only [jExponent]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have := hA (-((p * k : ℕ) : ℤ) ^ 2) 0
  rwa [adjugate_zero] at this

private lemma level_factor_adjugate (ψ : ModMatrix p) : levelFactor ψ.adjugate = levelFactor ψ := by
  simp [levelFactor, adjugate_fin_two]

private lemma exponentSum_adjugate (hA : ∀ m X, c ψ.adjugate m X.adjugate = c ψ m X) :
    exponentSum2 1 c ψ m₀ = exponentSum2 0 c ψ.adjugate m₀ := by
  simp only [exponentSum2, triangularCoeff, ite_true, ite_false,
    one_ne_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  calc ∑ b : ZMod p, (x : ℤ) * c ψ (-((y : ℤ) * x)) (upperTriangular (y : ℤ) b (x : ℤ))
      = ∑ b : ZMod p, (x : ℤ) * c ψ.adjugate (-((x : ℤ) * y)) (upperTriangular (x : ℤ) (-b) (y : ℤ)) :=
        Finset.sum_congr rfl fun b _ => by rw [← upperTriangular_adjugate, hA, mul_comm (y : ℤ)]
    _ = ∑ b : ZMod p, (x : ℤ) * c ψ.adjugate (-((x : ℤ) * y)) (upperTriangular (x : ℤ) b (y : ℤ)) :=
        Fintype.sum_equiv (Equiv.neg _) _ _ fun b => rfl

private lemma second_cusp_order_one_eq_zero_adjugate (hA : ∀ m X, c ψ.adjugate m X.adjugate = c ψ m X) :
    secondCuspOrder 1 c ψ m₀ N₀ = secondCuspOrder 0 c ψ.adjugate m₀ N₀ := by
  simp only [secondCuspOrder]
  rw [exponentSum_adjugate hA, level_factor_adjugate, jExponent_adjugate hA]

theorem IsAdmissibleData.second_cusp_order_eq_of_det_eq (hF : MatrixFourierIdentities) (H : IsAdmissibleData t N₀ m₀ c F) (hp : 1000 ≤ p)
    (ht : t ≠ 0) {ψ ψ' : ModMatrix p} (hψ : ψ.det = t) (hψ' : ψ'.det = t) (k k' : Fin 2) :
    secondCuspOrder k c ψ m₀ N₀ = secondCuspOrder k' c ψ' m₀ N₀ := by
  obtain ⟨-, -, -, -, -, -, -, hL, -, -⟩ := H.2.2 ψ hψ
  have hunit : IsUnit ψ.det := by rw [hψ]; exact ht.isUnit
  have P0 : ∀ φ : ModMatrix p, φ.det = t → secondCuspOrder 0 c φ m₀ N₀ = secondCuspOrder 0 c ψ m₀ N₀ := by
    intro φ hφ
    have hM : (φ * ψ⁻¹).det = 1 := by
      have h1 : (φ * ψ⁻¹).det * ψ.det = 1 * ψ.det := by
        rw [← det_mul, nonsing_inv_mul_cancel_right ψ φ hunit, hφ, hψ, one_mul]
      exact mul_right_cancel₀ (hψ ▸ ht) h1
    obtain ⟨g, hg⟩ := exists_SL_lift hM
    have hφ' : φ = g.1.map ((↑) : ℤ → ZMod p) * ψ := by
      rw [hg]
      exact (nonsing_inv_mul_cancel_right ψ φ hunit).symm
    rw [secondCuspOrder_zero, secondCuspOrder_zero, hφ', H.first_cusp_order_sl2_mul hF hp ht hψ g, hg,
      jExponent_mul_det_one hL hM]
  have P : ∀ (j : Fin 2) (φ : ModMatrix p), φ.det = t →
      secondCuspOrder j c φ m₀ N₀ = secondCuspOrder 0 c ψ m₀ N₀ := by
    intro j φ hφ
    fin_cases j
    · exact P0 φ hφ
    · obtain ⟨-, -, -, -, -, -, -, -, hA, -⟩ := H.2.2 φ hφ
      rw [show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, second_cusp_order_one_eq_zero_adjugate hA]
      exact P0 _ (by simp [det_adjugate, hφ])
  rw [P k ψ hψ, P k' ψ' hψ']

end ArithmeticResults
