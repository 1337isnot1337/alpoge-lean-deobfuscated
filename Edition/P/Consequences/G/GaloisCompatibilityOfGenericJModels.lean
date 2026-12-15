/- Reading edition
Constructs a geometric point equivalence with the standard model for j distinct from 0 and
1728 and studies its Galois compatibility up to sign.
-/

module

public import P.Consequences.B.BadReductionGaloisLineStabilizer

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve

section Change

variable {F : Type} [Field F] (W : WeierstrassCurve F) (C : WeierstrassCurve.VariableChange F)

private def changeX (x : F) : F :=
  ((C.u⁻¹ : Fˣ) : F) ^ 2 * (x - C.r)

private def changeY (x y : F) : F :=
  ((C.u⁻¹ : Fˣ) : F) ^ 3 * (y - C.s * (x - C.r) - C.t)

private lemma polynomial_eval_variable_change (x y : F) :
    (C • W).toAffine.polynomial.evalEval (changeX C x) (changeY C x y) =
      ((C.u⁻¹ : Fˣ) : F) ^ 6 * W.toAffine.polynomial.evalEval x y := by
  rw [Affine.evalEval_polynomial, Affine.evalEval_polynomial]
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, changeX, changeY]
  ring

private lemma polynomialX_eval_variable_change (x y : F) :
    (C • W).toAffine.polynomialX.evalEval (changeX C x) (changeY C x y) =
      ((C.u⁻¹ : Fˣ) : F) ^ 4 * (W.toAffine.polynomialX.evalEval x y +
        C.s * W.toAffine.polynomialY.evalEval x y) := by
  rw [Affine.evalEval_polynomialX, Affine.evalEval_polynomialX, Affine.evalEval_polynomialY]
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₄,
    changeX, changeY]
  ring

private lemma polynomialY_eval_variable_change (x y : F) :
    (C • W).toAffine.polynomialY.evalEval (changeX C x) (changeY C x y) =
      ((C.u⁻¹ : Fˣ) : F) ^ 3 * W.toAffine.polynomialY.evalEval x y := by
  rw [Affine.evalEval_polynomialY, Affine.evalEval_polynomialY]
  simp only [variableChange_a₁, variableChange_a₃, changeX, changeY]
  ring

private lemma equation_variable_change_iff (x y : F) :
    (C • W).toAffine.Equation (changeX C x) (changeY C x y) ↔
      W.toAffine.Equation x y := by
  rw [Affine.Equation, Affine.Equation, polynomial_eval_variable_change, mul_eq_zero,
    or_iff_right (pow_ne_zero _ (Units.ne_zero _))]

private lemma nonsingular_variable_change_iff (x y : F) :
    (C • W).toAffine.Nonsingular (changeX C x) (changeY C x y) ↔
      W.toAffine.Nonsingular x y := by
  have hWitness : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  rw [Affine.Nonsingular, Affine.Nonsingular, equation_variable_change_iff,
    polynomialX_eval_variable_change, polynomialY_eval_variable_change]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hc
    rcases h with h | h <;> apply h <;> simp [hc.1, hc.2]
  · by_cases hY : W.toAffine.polynomialY.evalEval x y = 0
    · left
      rw [hY, mul_zero, add_zero]
      exact mul_ne_zero (pow_ne_zero _ hWitness) (h.resolve_right (not_not.mpr hY))
    · exact Or.inr (mul_ne_zero (pow_ne_zero _ hWitness) hY)

private lemma changeX_injective {x₁ x₂ : F}
    (h : changeX C x₁ = changeX C x₂) : x₁ = x₂ := by
  have := mul_left_cancel₀ (pow_ne_zero 2 (Units.ne_zero C.u⁻¹)) h
  linear_combination this

private lemma changeY_injective {x y₁ y₂ : F}
    (h : changeY C x y₁ = changeY C x y₂) : y₁ = y₂ := by
  have := mul_left_cancel₀ (pow_ne_zero 3 (Units.ne_zero C.u⁻¹)) h
  linear_combination this

private lemma negY_variable_change (x y : F) :
    (C • W).toAffine.negY (changeX C x) (changeY C x y) =
      changeY C x (W.toAffine.negY x y) := by
  simp only [Affine.negY, variableChange_a₁, variableChange_a₃, changeX, changeY]
  ring

private lemma slope_variable_change [DecidableEq F] {x₁ x₂ y₁ y₂ : F}
    (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    (C • W).toAffine.slope (changeX C x₁) (changeX C x₂)
        (changeY C x₁ y₁) (changeY C x₂ y₂) =
      ((C.u⁻¹ : Fˣ) : F) * (W.toAffine.slope x₁ x₂ y₁ y₂ - C.s) := by
  have hWitness : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ W.toAffine.negY x₂ y₂ := fun hy ↦ hxy ⟨hx, hy⟩
    obtain rfl := Affine.Y_eq_of_Y_ne h₁ h₂ hx hy
    subst hx
    have hy' : changeY C x₁ y₁ ≠
        (C • W).toAffine.negY (changeX C x₁) (changeY C x₁ y₁) := by
      rw [negY_variable_change]
      exact fun h ↦ hy (changeY_injective C h)
    have hd : y₁ - W.toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
    rw [Affine.slope_of_Y_ne rfl hy', Affine.slope_of_Y_ne rfl hy, negY_variable_change]
    have hden : changeY C x₁ y₁ - changeY C x₁ (W.toAffine.negY x₁ y₁) =
        ((C.u⁻¹ : Fˣ) : F) ^ 3 * (y₁ - W.toAffine.negY x₁ y₁) := by
      simp only [changeY]
      ring
    have hnum : 3 * changeX C x₁ ^ 2 + 2 * (C • W).toAffine.a₂ * changeX C x₁ +
        (C • W).toAffine.a₄ - (C • W).toAffine.a₁ * changeY C x₁ y₁ =
        ((C.u⁻¹ : Fˣ) : F) ^ 4 * (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁ -
          C.s * (y₁ - W.toAffine.negY x₁ y₁)) := by
      simp only [Affine.negY, variableChange_a₁, variableChange_a₂, variableChange_a₄,
        changeX, changeY]
      ring
    rw [hden, hnum]
    field_simp
  · have hx' : changeX C x₁ ≠ changeX C x₂ :=
      fun h ↦ hx (changeX_injective C h)
    have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    rw [Affine.slope_of_X_ne hx', Affine.slope_of_X_ne hx]
    have hden : changeX C x₁ - changeX C x₂ =
        ((C.u⁻¹ : Fˣ) : F) ^ 2 * (x₁ - x₂) := by
      simp only [changeX]
      ring
    have hnum : changeY C x₁ y₁ - changeY C x₂ y₂ =
        ((C.u⁻¹ : Fˣ) : F) ^ 3 * (y₁ - y₂ - C.s * (x₁ - x₂)) := by
      simp only [changeY]
      ring
    rw [hden, hnum]
    field_simp

private lemma addX_variable_change (x₁ x₂ ℓ : F) :
    (C • W).toAffine.addX (changeX C x₁) (changeX C x₂)
        (((C.u⁻¹ : Fˣ) : F) * (ℓ - C.s)) =
      changeX C (W.toAffine.addX x₁ x₂ ℓ) := by
  simp only [Affine.addX, variableChange_a₁, variableChange_a₂, changeX]
  ring

private lemma addY_variable_change (x₁ x₂ y₁ ℓ : F) :
    (C • W).toAffine.addY (changeX C x₁) (changeX C x₂)
        (changeY C x₁ y₁) (((C.u⁻¹ : Fˣ) : F) * (ℓ - C.s)) =
      changeY C (W.toAffine.addX x₁ x₂ ℓ) (W.toAffine.addY x₁ x₂ y₁ ℓ) := by
  simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, variableChange_a₁,
    variableChange_a₂, variableChange_a₃, changeX, changeY]
  ring

private def changePoint : W.toAffine.Point → (C • W).toAffine.Point
  | .zero => .zero
  | .some x y h => .some _ _ ((nonsingular_variable_change_iff W C x y).mpr h)

open Classical in
private lemma changePoint_add [DecidableEq F] (P Q : W.toAffine.Point) :
    changePoint W C (P + Q) = changePoint W C P + changePoint W C Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rfl
  · rfl
  · rfl
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
  · change changePoint W C (_ + _) = Affine.Point.some _ _ _ + Affine.Point.some _ _ _
    rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
    refine (Affine.Point.add_of_Y_eq (congrArg (changeX C) hxy.1) ?_).symm
    rw [negY_variable_change, hxy.2, hxy.1]
  · have hxy' : ¬(changeX C x₁ = changeX C x₂ ∧ changeY C x₁ y₁ =
        (C • W).toAffine.negY (changeX C x₂) (changeY C x₂ y₂)) := by
      rintro ⟨hx, hy⟩
      obtain rfl := changeX_injective C hx
      rw [negY_variable_change] at hy
      exact hxy ⟨rfl, changeY_injective C hy⟩
    change changePoint W C (_ + _) = Affine.Point.some _ _ _ + Affine.Point.some _ _ _
    rw [Affine.Point.add_some hxy, Affine.Point.add_some hxy']
    change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq, slope_variable_change W C h₁.1 h₂.1 hxy, addX_variable_change,
      addY_variable_change]
    exact ⟨rfl, rfl⟩

private lemma changePoint_injective :
    Function.Injective (changePoint W C) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · exact absurd h.symm (Affine.Point.some_ne_zero _)
  · exact absurd h (Affine.Point.some_ne_zero _)
  · have h' : Affine.Point.some _ _ _ = Affine.Point.some _ _ _ := h
    rw [Affine.Point.some.injEq] at h'
    obtain rfl := changeX_injective C h'.1
    obtain rfl := changeY_injective C h'.2
    rfl

private lemma changePoint_surjective :
    Function.Surjective (changePoint W C) := by
  rintro (_ | ⟨x', y', h'⟩)
  · exact ⟨.zero, rfl⟩
  have hvu : ((C.u⁻¹ : Fˣ) : F) * C.u = 1 := Units.inv_mul C.u
  have hX : changeX C ((C.u : F) ^ 2 * x' + C.r) = x' := by
    simp only [changeX]
    linear_combination (((C.u⁻¹ : Fˣ) : F) * C.u + 1) * x' * hvu
  have hY : changeY C ((C.u : F) ^ 2 * x' + C.r)
      ((C.u : F) ^ 3 * y' + (C.u : F) ^ 2 * C.s * x' + C.t) = y' := by
    simp only [changeY]
    linear_combination (((C.u⁻¹ : Fˣ) : F) ^ 2 * (C.u : F) ^ 2 +
      ((C.u⁻¹ : Fˣ) : F) * C.u + 1) * y' * hvu
  refine ⟨.some _ _ ((nonsingular_variable_change_iff W C _ _).mp (by rw [hX, hY]; exact h')), ?_⟩
  change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
  rw [Affine.Point.some.injEq]
  exact ⟨hX, hY⟩


variable {W C}

private def variableChangePoint {E : WeierstrassCurve F} (h : C • W = E) :
    W.toAffine.Point → E.toAffine.Point
  | .zero => .zero
  | .some x y hn => .some (changeX C x) (changeY C x y)
      (h ▸ (nonsingular_variable_change_iff W C x y).mpr hn)

private lemma changePointTo_rfl (P : W.toAffine.Point) :
    variableChangePoint (rfl : C • W = C • W) P = changePoint W C P := by
  cases P <;> rfl

open Classical in
private lemma changePointTo_add {E : WeierstrassCurve F} (h : C • W = E)
    (P Q : W.toAffine.Point) : variableChangePoint h (P + Q) = variableChangePoint h P + variableChangePoint h Q := by
  subst h
  simp only [changePointTo_rfl]
  exact changePoint_add W C P Q

private lemma changePointTo_bijective {E : WeierstrassCurve F} (h : C • W = E) :
    Function.Bijective (variableChangePoint h) := by
  subst h
  have he : variableChangePoint (rfl : C • W = C • W) = changePoint W C := funext changePointTo_rfl
  rw [he]
  exact ⟨changePoint_injective W C, changePoint_surjective W C⟩

open Classical in
private noncomputable def changePointEquiv {E : WeierstrassCurve F} (h : C • W = E) :
    W.toAffine.Point ≃+ E.toAffine.Point :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk' (variableChangePoint h) (changePointTo_add h)) (changePointTo_bijective h)

private lemma changePointTo_xRep {E : WeierstrassCurve F} (h : C • W = E) (P : W.toAffine.Point)
    (hP : P ≠ 0) : (variableChangePoint h P).xRep 0 = changeX C (P.xRep 0) := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y hn => rfl

private lemma two_cubic_variable_change {E : WeierstrassCurve F} (h : C • W = E) (x : F) :
    importedTwoCubic E (changeX C x) = ((C.u⁻¹ : Fˣ) : F) ^ 6 * importedTwoCubic W x := by
  subst h
  simp only [importedTwoCubic, variableChange_b₂, variableChange_b₄, variableChange_b₆, changeX]
  ring

private lemma discriminant_variable_change {E : WeierstrassCurve F} (h : C • W = E) :
    E.Δ = ((C.u⁻¹ : Fˣ) : F) ^ 12 * W.Δ := by
  subst h
  exact variableChange_Δ W C

open Classical in
private lemma torsion_factor_variable_change {E : WeierstrassCurve F} (h : C • W = E)
    (p : ℕ) (T : W.toAffine.Point) (hT : addOrderOf T = p) :
    normalizedTorsionProduct E p (variableChangePoint h T) = normalizedTorsionProduct W p T := by
  have hWitness : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  have hk : ∀ k ∈ Finset.Ico 1 p, importedTwoCubic E ((k • variableChangePoint h T).xRep 0) =
      ((C.u⁻¹ : Fˣ) : F) ^ 6 * importedTwoCubic W ((k • T).xRep 0) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hNonzero : k • T ≠ 0 := fun h0 ↦ by
      have := addOrderOf_le_of_nsmul_eq_zero (by omega) h0
      omega
    have hmul : k • variableChangePoint h T = variableChangePoint h (k • T) :=
      (map_nsmul (changePointEquiv h) k T).symm
    rw [hmul, changePointTo_xRep h _ hNonzero, two_cubic_variable_change h]
  unfold normalizedTorsionProduct
  rw [Finset.prod_congr rfl hk, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico,
    discriminant_variable_change h, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  have h12 : ((C.u⁻¹ : Fˣ) : F) ^ (6 * ((p - 1) * 2)) = ((C.u⁻¹ : Fˣ) : F) ^ (12 * (p - 1)) := by
    ring_nf
  rw [h12, mul_div_mul_left _ _ (pow_ne_zero _ hWitness)]


private lemma changePointTo_eq_or_neg {E : WeierstrassCurve F} {C' : VariableChange F}
    (h : C • W = E) (h' : C' • W = E) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hc₄ : W.c₄ ≠ 0) (hC6 : W.c₆ ≠ 0) :
    (∀ P, variableChangePoint h' P = variableChangePoint h P) ∨ ∀ P, variableChangePoint h' P = -variableChangePoint h P := by
  subst h
  have hWitness : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  have hEstimate12 := congrArg WeierstrassCurve.c₄ h'
  have hSix2 := congrArg WeierstrassCurve.c₆ h'
  have e1 := congrArg WeierstrassCurve.a₁ h'
  have e2 := congrArg WeierstrassCurve.a₂ h'
  have e3 := congrArg WeierstrassCurve.a₃ h'
  rw [variableChange_c₄, variableChange_c₄] at hEstimate12
  rw [variableChange_c₆, variableChange_c₆] at hSix2
  rw [variableChange_a₁, variableChange_a₁] at e1
  rw [variableChange_a₂, variableChange_a₂] at e2
  rw [variableChange_a₃, variableChange_a₃] at e3
  have hConstraint := mul_right_cancel₀ hc₄ hEstimate12
  have hWeight4 := mul_right_cancel₀ hC6 hSix2
  have f2 : ((C.u⁻¹ : Fˣ) : F) ^ 4 *
      (((C'.u⁻¹ : Fˣ) : F) ^ 2 - ((C.u⁻¹ : Fˣ) : F) ^ 2) = 0 := by
    linear_combination hWeight4 - ((C'.u⁻¹ : Fˣ) : F) ^ 2 * hConstraint
  have hsq : (((C'.u⁻¹ : Fˣ) : F) - ((C.u⁻¹ : Fˣ) : F)) *
      (((C'.u⁻¹ : Fˣ) : F) + ((C.u⁻¹ : Fˣ) : F)) = 0 := by
    linear_combination (mul_eq_zero.mp f2).resolve_left (pow_ne_zero 4 hWitness)
  rcases mul_eq_zero.mp hsq with hm | hp
  · left
    have hVEq : ((C'.u⁻¹ : Fˣ) : F) = ((C.u⁻¹ : Fˣ) : F) := sub_eq_zero.mp hm
    rw [hVEq] at e1 e2 e3
    have hs : C'.s = C.s := by
      have : ((C.u⁻¹ : Fˣ) : F) * (2 * (C'.s - C.s)) = 0 := by linear_combination e1
      simpa [hWitness, h2, sub_eq_zero] using this
    rw [hs] at e2
    have hr : C'.r = C.r := by
      have : ((C.u⁻¹ : Fˣ) : F) ^ 2 * (3 * (C'.r - C.r)) = 0 := by linear_combination e2
      simpa [hWitness, h3, sub_eq_zero] using this
    rw [hr] at e3
    have ht : C'.t = C.t := by
      have : ((C.u⁻¹ : Fˣ) : F) ^ 3 * (2 * (C'.t - C.t)) = 0 := by linear_combination e3
      simpa [hWitness, h2, sub_eq_zero] using this
    intro P
    cases P with
    | zero => rfl
    | some x y hn =>
      change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
      rw [Affine.Point.some.injEq]
      simp only [changeX, changeY]
      rw [hVEq, hs, hr, ht]
      exact ⟨rfl, rfl⟩
  · right
    have hvSpec : ((C'.u⁻¹ : Fˣ) : F) = -((C.u⁻¹ : Fˣ) : F) := eq_neg_of_add_eq_zero_left hp
    rw [hvSpec] at e1 e2 e3
    have hs : C'.s + C.s + W.a₁ = 0 := by
      have : ((C.u⁻¹ : Fˣ) : F) * (2 * (C'.s + C.s + W.a₁)) = 0 := by linear_combination -e1
      simpa [hWitness, h2] using this
    have hr : C'.r = C.r := by
      have : ((C.u⁻¹ : Fˣ) : F) ^ 2 * (3 * (C'.r - C.r)) = 0 := by
        linear_combination e2 + ((C.u⁻¹ : Fˣ) : F) ^ 2 * (C'.s - C.s) * hs
      simpa [hWitness, h3, sub_eq_zero] using this
    rw [hr] at e3
    have ht : C'.t + C.t + W.a₃ + C.r * W.a₁ = 0 := by
      have : ((C.u⁻¹ : Fˣ) : F) ^ 3 * (2 * (C'.t + C.t + W.a₃ + C.r * W.a₁)) = 0 := by
        linear_combination -e3
      simpa [hWitness, h2] using this
    intro P
    cases P with
    | zero => rfl
    | some x y hn =>
      change Affine.Point.some _ _ _ = -Affine.Point.some _ _ _
      rw [Affine.Point.neg_some, Affine.Point.some.injEq, negY_variable_change]
      simp only [changeX, changeY, Affine.negY]
      rw [hvSpec, hr]
      constructor
      · ring
      · linear_combination ((C.u⁻¹ : Fˣ) : F) ^ 3 * (x - C.r) * hs +
          ((C.u⁻¹ : Fˣ) : F) ^ 3 * ht

end Change

private lemma standard_j_model_discriminant {K : Type} [Field K] (j : K) (h : j - 1728 ≠ 0) :
    (curveWithJInvariant2 j).Δ = j ^ 2 / (j - 1728) ^ 3 := by
  simp only [curveWithJInvariant2, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  field_simp
  ring

private lemma standard_j_model_c4 {K : Type} [Field K] (j : K) (h : j - 1728 ≠ 0) :
    (curveWithJInvariant2 j).c₄ = j / (j - 1728) := by
  simp only [curveWithJInvariant2, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  field_simp
  ring

section Galois

variable {F : Type} [Field F]

private lemma base_change_algClosure_eq_map (V : WeierstrassCurve F) :
    V.baseChange (AlgebraicClosure F) = V.map (algebraMap F (AlgebraicClosure F)) := rfl

private lemma galois_variable_change_eq {W N : WeierstrassCurve F} {C : VariableChange (AlgebraicClosure F)}
    (h : C • W.baseChange (AlgebraicClosure F) = N.baseChange (AlgebraicClosure F))
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    C.map ((σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) :
      AlgebraicClosure F →+* AlgebraicClosure F) • W.baseChange (AlgebraicClosure F) =
        N.baseChange (AlgebraicClosure F) := by
  rw [← map_baseChange W (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F), map_variableChange,
    h, map_baseChange]

private lemma galois_changePointTo {W N : WeierstrassCurve F}
    {C : VariableChange (AlgebraicClosure F)}
    (h : C • W.baseChange (AlgebraicClosure F) = N.baseChange (AlgebraicClosure F))
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : GeometricPoints W) :
    galoisAction N σ (variableChangePoint h P) = variableChangePoint (galois_variable_change_eq h σ) (galoisAction W σ P) := by
  cases P with
  | zero => rfl
  | some x y hn =>
    change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq]
    simp [changeX, changeY, VariableChange.map]

end Galois

theorem generic_j_model_point_equivalence : TwistToJModelEquivalence := by
  classical
  intro F _ _ W hΔ hj0 hj1
  have hd : jInv2 W - 1728 ≠ 0 := sub_ne_zero.mpr hj1
  have hDeltaAux5 : (curveWithJInvariant2 (jInv2 W)).Δ ≠ 0 := by
    rw [standard_j_model_discriminant _ hd]
    exact div_ne_zero (pow_ne_zero 2 hj0) (pow_ne_zero 3 hd)
  have hIndexBound17 : jInv2 (curveWithJInvariant2 (jInv2 W)) = jInv2 W := by
    change (curveWithJInvariant2 (jInv2 W)).c₄ ^ 3 / (curveWithJInvariant2 (jInv2 W)).Δ = jInv2 W
    rw [standard_j_model_c4 _ hd, standard_j_model_discriminant _ hd]
    field_simp
  refine ⟨hDeltaAux5, hIndexBound17, ?_⟩
  have : CharZero (AlgebraicClosure F) :=
    charZero_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective
  have hcFour : W.c₄ ≠ 0 := fun h ↦ hj0 (by simp [jInv2, h])
  have hSixAux : W.c₆ ≠ 0 := fun h ↦ hj1 (by
    have hr := W.c_relation
    rw [h] at hr
    unfold jInv2
    field_simp
    linear_combination -hr)
  have : (W.baseChange (AlgebraicClosure F)).IsElliptic :=
    ⟨by rw [base_change_algClosure_eq_map, map_Δ]; exact ((map_ne_zero _).mpr hΔ).isUnit⟩
  have : ((curveWithJInvariant2 (jInv2 W)).baseChange (AlgebraicClosure F)).IsElliptic :=
    ⟨by rw [base_change_algClosure_eq_map, map_Δ]; exact ((map_ne_zero _).mpr hDeltaAux5).isUnit⟩
  have hjRange : (W.baseChange (AlgebraicClosure F)).j =
      ((curveWithJInvariant2 (jInv2 W)).baseChange (AlgebraicClosure F)).j := by
    have key : ∀ V : WeierstrassCurve F, ∀ _ : (V.baseChange (AlgebraicClosure F)).IsElliptic,
        (V.baseChange (AlgebraicClosure F)).j = algebraMap F (AlgebraicClosure F) (jInv2 V) := by
      intro V _
      simp only [WeierstrassCurve.j, Units.val_inv_eq_inv_val, coe_Δ']
      rw [base_change_algClosure_eq_map, map_Δ, map_c₄, jInv2, div_eq_inv_mul, map_mul, map_inv₀, map_pow]
    rw [key W inferInstance, key _ inferInstance, hIndexBound17]
  obtain ⟨C, hC⟩ := exists_variableChange_of_j_eq _ _ hjRange
  have hcFourBaseNe : (W.baseChange (AlgebraicClosure F)).c₄ ≠ 0 := by
    rw [base_change_algClosure_eq_map, map_c₄]; exact (map_ne_zero _).mpr hcFour
  have hcSixBaseNe : (W.baseChange (AlgebraicClosure F)).c₆ ≠ 0 := by
    rw [base_change_algClosure_eq_map, map_c₆]; exact (map_ne_zero _).mpr hSixAux
  refine ⟨changePointEquiv hC, fun σ ↦ ?_, fun p T hT ↦ (torsion_factor_variable_change hC p T hT).symm⟩
  rcases changePointTo_eq_or_neg hC (galois_variable_change_eq hC σ) two_ne_zero three_ne_zero hcFourBaseNe hcSixBaseNe
    with hs | hs
  · refine ⟨1, Or.inl rfl, fun P ↦ ?_⟩
    rw [one_smul]
    change variableChangePoint hC (galoisAction W σ P) = galoisAction _ σ (variableChangePoint hC P)
    rw [galois_changePointTo hC σ, hs]
  · refine ⟨-1, Or.inr rfl, fun P ↦ ?_⟩
    rw [neg_one_zsmul]
    change variableChangePoint hC (galoisAction W σ P) = -galoisAction _ σ (variableChangePoint hC P)
    rw [galois_changePointTo hC σ, hs, neg_neg]

end ArithmeticResults
