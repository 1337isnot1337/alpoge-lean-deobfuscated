/- Reading edition
Reduces descent of Jacobian relation coefficients to a cyclotomic subfield to linear
definability, by expanding complex coefficients in a subfield basis and selecting a
nonvanishing coordinate polynomial pair.
-/

module

public import P.AbelianHeights.J.JacobianIdentityRationalDefinition

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {g M : ℕ}

section Descent

variable {σ : Type} (K : Subfield ℂ)

private theorem linear_map_mem_subfield {f : MvPolynomial σ ℂ →ₗ[ℂ] ℂ} (hf : ∀ m, f (monomial m 1) ∈ K)
    {P : MvPolynomial σ ℂ} (hP : ∀ m, P.coeff m ∈ K) : f P ∈ K := by
  rw [P.as_sum, map_sum]
  refine K.sum_mem fun m _ => ?_
  have : monomial m (P.coeff m) = P.coeff m • monomial m (1 : ℂ) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul, smul_eq_mul]
  exact K.mul_mem (hP m) (hf m)

open Classical in
private def basisCoordinate {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W) (x : ℂ) (β : Fin n) :
    K :=
  if hx : x ∈ W then w.repr ⟨x, hx⟩ β else 0

private theorem basisCoordinate_zero {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W)
    (β : Fin n) : basisCoordinate K w 0 β = 0 := by
  simp only [basisCoordinate, W.zero_mem, dite_true]
  have : (⟨0, W.zero_mem⟩ : W) = 0 := rfl
  rw [this, map_zero, Finsupp.zero_apply]

private theorem sum_basis_mul_coordinate {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W) {x : ℂ}
    (hx : x ∈ W) : ∑ β, (w β : ℂ) * (basisCoordinate K w x β : ℂ) = x := by
  have h := congrArg (fun y : W => (y : ℂ)) (w.sum_repr ⟨x, hx⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h
  conv_rhs => rw [← h]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [basisCoordinate, hx, dite_true]
  rw [mul_comm]
  rfl

private def coordinatePolynomial4 {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W)
    (P : MvPolynomial σ ℂ) (β : Fin n) : MvPolynomial σ ℂ :=
  ∑ m ∈ P.support, monomial m (basisCoordinate K w (P.coeff m) β : ℂ)

private theorem coeff_coordinatePolynomial {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W)
    (P : MvPolynomial σ ℂ) (β : Fin n) (m : σ →₀ ℕ) :
    (coordinatePolynomial4 K w P β).coeff m = basisCoordinate K w (P.coeff m) β := by
  classical
  rw [coordinatePolynomial4, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, basisCoordinate_zero]; rfl

private theorem sum_basis_smul_coordinatePolynomial {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W)
    {P : MvPolynomial σ ℂ} (hP : ∀ m, P.coeff m ∈ W) :
    ∑ β, (w β : ℂ) • coordinatePolynomial4 K w P β = P := by
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [coeff_sum]
  simp only [coeff_smul, smul_eq_mul, coeff_coordinatePolynomial]
  exact sum_basis_mul_coordinate K w (hP m)

private theorem exists_subfield_solution {ι : Type}
    (ℓ : ι → (MvPolynomial σ ℂ × MvPolynomial σ ℂ) →ₗ[ℂ] ℂ)
    (hℓ : ∀ i m, ℓ i (monomial m 1, 0) ∈ K ∧ ℓ i (0, monomial m 1) ∈ K)
    (lam : (MvPolynomial σ ℂ × MvPolynomial σ ℂ) →ₗ[ℂ] ℂ) {A B : MvPolynomial σ ℂ}
    (hAB : ∀ i, ℓ i (A, B) = 0) (hLamPos11 : lam (A, B) ≠ 0) :
    ∃ A' B' : MvPolynomial σ ℂ, (∀ m, A'.coeff m ∈ K) ∧ (∀ m, B'.coeff m ∈ K) ∧
      (∀ m, A'.coeff m ≠ 0 → A.coeff m ≠ 0) ∧ (∀ m, B'.coeff m ≠ 0 → B.coeff m ≠ 0) ∧
      (∀ i, ℓ i (A', B') = 0) ∧ lam (A', B') ≠ 0 := by
  classical
  let S : Finset ℂ := A.support.image A.coeff ∪ B.support.image B.coeff
  let W : Submodule K ℂ := Submodule.span K (S : Set ℂ)
  have hW : ∀ (P : MvPolynomial σ ℂ), (P = A ∨ P = B) → ∀ m, P.coeff m ∈ W := by
    intro P hP m
    by_cases hm : m ∈ P.support
    · refine Submodule.subset_span ?_
      rcases hP with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm)
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm)
    · rw [notMem_support_iff.mp hm]; exact W.zero_mem
  let w := Module.finBasis K W
  have hind : LinearIndependent K (fun β => (w β : ℂ)) :=
    w.linearIndependent.map' W.subtype W.ker_subtype
  have hsum : ∀ f : (MvPolynomial σ ℂ × MvPolynomial σ ℂ) →ₗ[ℂ] ℂ,
      f (A, B) = ∑ β, (w β : ℂ) * f (coordinatePolynomial4 K w A β, coordinatePolynomial4 K w B β) := by
    intro f
    have hA := sum_basis_smul_coordinatePolynomial K w (hW A (Or.inl rfl))
    have hB := sum_basis_smul_coordinatePolynomial K w (hW B (Or.inr rfl))
    have : (A, B) = ∑ β, (w β : ℂ) • (coordinatePolynomial4 K w A β, coordinatePolynomial4 K w B β) := by
      ext1
      · rw [Prod.fst_sum]; simp only [Prod.smul_fst]; exact hA.symm
      · rw [Prod.snd_sum]; simp only [Prod.smul_snd]; exact hB.symm
    conv_lhs => rw [this]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
  have hCoeffMem : ∀ (P : MvPolynomial σ ℂ) β m, (coordinatePolynomial4 K w P β).coeff m ∈ K := by
    intro P β m
    rw [coeff_coordinatePolynomial]
    exact (basisCoordinate K w (P.coeff m) β).2
  have hEllMem : ∀ i β, ℓ i (coordinatePolynomial4 K w A β, coordinatePolynomial4 K w B β) ∈ K := by
    intro i β
    have hsplit : ℓ i (coordinatePolynomial4 K w A β, coordinatePolynomial4 K w B β) =
        (ℓ i ∘ₗ LinearMap.inl ℂ _ _) (coordinatePolynomial4 K w A β) +
          (ℓ i ∘ₗ LinearMap.inr ℂ _ _) (coordinatePolynomial4 K w B β) := by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.inl_apply,
        LinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rw [hsplit]
    exact K.add_mem (linear_map_mem_subfield K (fun m => (hℓ i m).1) (hCoeffMem A β))
      (linear_map_mem_subfield K (fun m => (hℓ i m).2) (hCoeffMem B β))
  have hVanish41 : ∀ i β, ℓ i (coordinatePolynomial4 K w A β, coordinatePolynomial4 K w B β) = 0 := by
    intro i
    have hz : ∑ β, (⟨ℓ i (coordinatePolynomial4 K w A β, coordinatePolynomial4 K w B β), hEllMem i β⟩ : K) •
        (w β : ℂ) = 0 := by
      rw [← hAB i, hsum (ℓ i)]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Subfield.smul_def, smul_eq_mul, mul_comm]
    have h0 := Fintype.linearIndependent_iff.mp hind _ hz
    intro β
    exact congrArg Subtype.val (h0 β)
  obtain ⟨β, -, hβ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum lam ▸ hLamPos11)
  refine ⟨coordinatePolynomial4 K w A β, coordinatePolynomial4 K w B β, hCoeffMem A β, hCoeffMem B β, ?_, ?_,
    fun i => hVanish41 i β, right_ne_zero_of_mul hβ⟩
  · intro m hm h
    rw [coeff_coordinatePolynomial, h, basisCoordinate_zero] at hm
    exact hm rfl
  · intro m hm h
    rw [coeff_coordinatePolynomial, h, basisCoordinate_zero] at hm
    exact hm rfl

end Descent

theorem coefficient_descent_of_definability (h : jacobianIdentityLinearlyDefined g M) :
    thetaJacobianCoefficientDescent g M := by
  intro hM τ _ I b A B d e hA hB hRel21 z hz _
  obtain ⟨ι, ℓ, hℓ, hiff⟩ := h hM I b
  let lam : (MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ ×
      MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ) →ₗ[ℂ] ℂ :=
    (MvPolynomial.aeval (thetaConstantsAndValues M τ z)).toLinearMap ∘ₗ LinearMap.snd ℂ _ _
  have hLamPos11 : ∀ P Q, lam (P, Q) = eval (thetaConstantsAndValues M τ z) Q := by
    intro P Q
    simp [lam]
  obtain ⟨A', B', hMapData, hInjective, hAPrime3, hBPrime, hVanish41, hPowNeZero⟩ :=
    exists_subfield_solution (levelSquaredCyclotomicField M) ℓ hℓ lam ((hiff A B).mp hRel21)
      (by rw [hLamPos11]; exact hz)
  refine ⟨A', B', hMapData, hInjective, ⟨fun m hm => hA.1 (hAPrime3 m hm), fun m hm => hA.2 (hAPrime3 m hm)⟩,
    ⟨fun m hm => hB.1 (hBPrime m hm), fun m hm => hB.2 (hBPrime m hm)⟩, (hiff A' B').mpr hVanish41, ?_⟩
  rwa [hLamPos11] at hPowNeZero


section Linear

variable {σ : Type}

private theorem sum_support_eq_sum_superset (f : (σ →₀ ℕ) → ℂ) (P : MvPolynomial σ ℂ) {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : ∑ m ∈ P.support, P.coeff m * f m = ∑ m ∈ s, P.coeff m * f m :=
  Finset.sum_subset h fun m _ hm => by rw [notMem_support_iff.mp hm, zero_mul]

private def monomialLinearFunctional (f : (σ →₀ ℕ) → ℂ) : MvPolynomial σ ℂ →ₗ[ℂ] ℂ where
  toFun P := ∑ m ∈ P.support, P.coeff m * f m
  map_add' P Q := by
    classical
    rw [sum_support_eq_sum_superset f (P + Q) (support_add (p := P) (q := Q)),
      sum_support_eq_sum_superset f P Finset.subset_union_left, sum_support_eq_sum_superset f Q Finset.subset_union_right,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [show (P + Q).coeff m = P.coeff m + Q.coeff m from by simp, add_mul]
  map_smul' r P := by
    rw [sum_support_eq_sum_superset f (r • P) (support_smul (a := r) (f := P)), RingHom.id_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [coeff_smul, smul_eq_mul, mul_assoc]

private theorem monomialLinearFunctional_apply (f : (σ →₀ ℕ) → ℂ) (P : MvPolynomial σ ℂ) :
    monomialLinearFunctional f P = ∑ m ∈ P.support, P.coeff m * f m := rfl

private theorem monomialLinearFunctional_monomial (f : (σ →₀ ℕ) → ℂ) (m : σ →₀ ℕ) :
    monomialLinearFunctional f (monomial m 1) = f m := by
  classical
  rw [monomialLinearFunctional_apply, sum_support_eq_sum_superset f _ (support_monomial_subset (s := m) (a := (1 : ℂ))),
    Finset.sum_singleton]
  simp

private theorem exists_ne_zero_of_functional_ne_zero {f : (σ →₀ ℕ) → ℂ} {P : MvPolynomial σ ℂ}
    (h : monomialLinearFunctional f P ≠ 0) : ∃ m, f m ≠ 0 := by
  obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨m, right_ne_zero_of_mul hm⟩

private theorem eval_eq_sum_monomials3 (x : σ → ℂ) (P : MvPolynomial σ ℂ) :
    eval x P = ∑ m ∈ P.support, P.coeff m * eval x (monomial m 1) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← smul_eval, smul_monomial, smul_eq_mul, mul_one]

end Linear


section BasicSection

private def wronskianVariableMatrix {R : Type} [CommRing R] (I : Option (Fin g) → ThetaCharacteristic g M) :
    Matrix (Option (Fin g)) (Option (Fin g)) (MvPolynomial (ThetaDerivativeIndex g M) R) :=
  Matrix.of fun s t => t.elim (X (Sum.inl (Sum.inr (I s)))) fun j => X (Sum.inr (I s, j))

private def thetaSquareTimesBasePower {R : Type} [CommRing R] (I : Option (Fin g) → ThetaCharacteristic g M)
    (b : ThetaCharacteristic g M) : MvPolynomial (ThetaDerivativeIndex g M) R :=
  X (Sum.inl (Sum.inl b)) ^ 2 * X (Sum.inl (Sum.inr (I none))) ^ (g + 1)

private theorem coeff_map_subtype_mem {τ : Type} (K : Subfield ℂ) (P : MvPolynomial τ K)
    (m : τ →₀ ℕ) : (MvPolynomial.map K.subtype P).coeff m ∈ K := by
  rw [coeff_map]
  exact (P.coeff m).2

private theorem map_subtype_wronskianVariableMatrix (K : Subfield ℂ) (I : Option (Fin g) → ThetaCharacteristic g M) :
    MvPolynomial.map K.subtype (wronskianVariableMatrix (R := K) I).det = (wronskianVariableMatrix (R := ℂ) I).det := by
  rw [RingHom.map_det]
  congr 1
  ext s t
  cases t <;> simp [wronskianVariableMatrix]

private theorem map_subtype_weightedSlope (K : Subfield ℂ) (I : Option (Fin g) → ThetaCharacteristic g M)
    (b : ThetaCharacteristic g M) :
    MvPolynomial.map K.subtype (thetaSquareTimesBasePower (R := K) I b) = thetaSquareTimesBasePower (R := ℂ) I b := by
  simp [thetaSquareTimesBasePower]

private theorem eval_wronskianVariableMatrix (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (I : Option (Fin g) → ThetaCharacteristic g M) :
    eval (thetaValuesAndDerivatives M τ z) (wronskianVariableMatrix (R := ℂ) I).det * (2 * Real.pi * Complex.I) ^ g =
      thetaWronskianDet M τ z I := by
  have hTwoPiINeZero : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  let v : Option (Fin g) → ℂ := fun t => t.elim 1 fun _ => 2 * Real.pi * Complex.I
  have hProdEq : ∏ t, v t = (2 * Real.pi * Complex.I) ^ g := by
    rw [Fintype.prod_option]
    simp [v]
  rw [RingHom.map_det, ← hProdEq, mul_comm, ← Matrix.det_mul_row]
  unfold thetaWronskianDet
  congr 1
  ext s t
  cases t with
  | none => simp [v, wronskianVariableMatrix, thetaValuesAndDerivatives, thetaConstantsAndValues]
  | some j =>
    simp only [v, wronskianVariableMatrix, thetaValuesAndDerivatives, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, Option.elim, eval_X, Sum.elim_inr, normalizedThetaDerivative2]
    rw [mul_div_cancel₀ _ hTwoPiINeZero]

end BasicSection

theorem jacobian_definability_reduction : jacobianDefinabilityReduction := by
  intro g M hTheta29 hScaleEq24 huniq hM I b
  let K := levelSquaredCyclotomicField M
  let D : MvPolynomial (ThetaDerivativeIndex g M) ℂ := (wronskianVariableMatrix (R := ℂ) I).det
  let Y : MvPolynomial (ThetaDerivativeIndex g M) ℂ := thetaSquareTimesBasePower (R := ℂ) I b
  let linearEval : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ →ₗ[ℂ]
      MvPolynomial (ThetaDerivativeIndex g M) ℂ := (rename Sum.inl).toLinearMap
  let polyPair2 : (MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ ×
      MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ) →ₗ[ℂ]
        MvPolynomial (ThetaDerivativeIndex g M) ℂ :=
    LinearMap.mulRight ℂ D ∘ₗ linearEval ∘ₗ LinearMap.snd ℂ _ _ -
      LinearMap.mulRight ℂ Y ∘ₗ linearEval ∘ₗ LinearMap.fst ℂ _ _
  have hQ : ∀ A B, polyPair2 (A, B) = rename Sum.inl B * D - rename Sum.inl A * Y := fun _ _ => rfl
  let ℓ : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) →
      (MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ ×
        MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ) →ₗ[ℂ] ℂ := fun shiftPair3 =>
    monomialLinearFunctional (fun m => thetaMonomialFourierCoeff m shiftPair3.1 shiftPair3.2) ∘ₗ polyPair2
  have hℓ : ∀ shiftPair3 A B, ℓ shiftPair3 (A, B) = thetaPolynomialFourierCoeff (polyPair2 (A, B)) shiftPair3.1 shiftPair3.2 := fun _ _ _ => rfl
  have hEvalProp : ∀ (shiftPair3 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ)) m, monomialLinearFunctional (fun m => thetaMonomialFourierCoeff m shiftPair3.1 shiftPair3.2)
      (monomial m 1) ∈ K := fun shiftPair3 m => by
    rw [monomialLinearFunctional_monomial]; exact (hScaleEq24 hM m shiftPair3.1 shiftPair3.2).1
  refine ⟨_, ℓ, fun shiftPair3 m => ⟨?_, ?_⟩, fun A B => ?_⟩
  · show monomialLinearFunctional _ (polyPair2 (monomial m 1, 0)) ∈ K
    have : polyPair2 (monomial m 1, 0) = MvPolynomial.map K.subtype
        (-(rename Sum.inl (monomial m 1) * thetaSquareTimesBasePower (R := K) I b)) := by
      simp [hQ, Y, map_rename, map_subtype_weightedSlope]
    rw [this]
    exact linear_map_mem_subfield K (hEvalProp shiftPair3) (coeff_map_subtype_mem K _)
  · show monomialLinearFunctional _ (polyPair2 (0, monomial m 1)) ∈ K
    have : polyPair2 (0, monomial m 1) = MvPolynomial.map K.subtype
        (rename Sum.inl (monomial m 1) * (wronskianVariableMatrix (R := K) I).det) := by
      simp [hQ, D, map_rename, map_subtype_wronskianVariableMatrix]
    rw [this]
    exact linear_map_mem_subfield K (hEvalProp shiftPair3) (coeff_map_subtype_mem K _)
  have hTwoPiINeZero : (2 * Real.pi * Complex.I) ^ g ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero)
  have heval : ∀ τ z, eval (thetaValuesAndDerivatives M τ z) (polyPair2 (A, B)) * (2 * Real.pi * Complex.I) ^ g =
      eval (thetaConstantsAndValues M τ z) B * thetaWronskianDet M τ z I -
        (2 * Real.pi * Complex.I) ^ g * eval (thetaConstantsAndValues M τ z) A * thetaConstant M τ b ^ 2 *
          thetaSeries M τ z (I none) ^ (g + 1) := by
    intro τ z
    rw [← eval_wronskianVariableMatrix τ z I, hQ]
    have hPolyProp : ∀ P : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ,
        eval (thetaValuesAndDerivatives M τ z) (rename Sum.inl P) = eval (thetaConstantsAndValues M τ z) P := by
      intro P
      rw [eval_rename]
      rfl
    rw [map_sub, map_mul, map_mul, hPolyProp, hPolyProp]
    simp only [D, Y, thetaSquareTimesBasePower, map_mul, map_pow, eval_X, thetaValuesAndDerivatives, Sum.elim_inl, thetaConstantsAndValues,
      Sum.elim_inr]
    ring
  have hMatrixCriterion : thetaJacobianIdentity M I b A B ↔ ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
      ∀ z : Fin g → ℂ, eval (thetaValuesAndDerivatives M τ z) (polyPair2 (A, B)) = 0 := by
    refine forall_congr' fun τ => forall_congr' fun _ => forall_congr' fun z => ?_
    have hz := heval τ z
    constructor
    · intro h
      rw [h, sub_self] at hz
      exact (mul_eq_zero.mp hz).resolve_right hTwoPiINeZero
    · intro h
      rw [h, zero_mul] at hz
      exact (sub_eq_zero.mp hz.symm)
  rw [hMatrixCriterion]
  constructor
  · intro hRel21
    have h0 := huniq (M ^ 2) (fun shiftPair3 => ℓ shiftPair3 (A, B)) (pow_pos hM 2) (fun shiftPair3 hAv => ?_)
      (fun τ z hτ => by
        have := hTheta29 hM (polyPair2 (A, B)) τ z hτ
        rw [hRel21 τ hτ z] at this
        exact this)
    · exact fun shiftPair3 => congrFun h0 shiftPair3
    · obtain ⟨m, hm⟩ := exists_ne_zero_of_functional_ne_zero hAv
      exact (hScaleEq24 hM m shiftPair3.1 shiftPair3.2).2 hm
  · intro h0 τ hτ z
    have h := (hTheta29 hM (polyPair2 (A, B)) τ z hτ).2
    have hz : ∀ shiftPair3 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ),
        thetaPolynomialFourierCoeff (polyPair2 (A, B)) shiftPair3.1 shiftPair3.2 * expCharacter shiftPair3.1 shiftPair3.2 τ z = 0 := by
      intro shiftPair3
      rw [← hℓ, h0 shiftPair3, zero_mul]
    simp only [hz] at h
    exact h.unique hasSum_zero

theorem theta_jacobian_coefficient_descent (hTheta29 : thetaDerivativeFourierExpansion g M)
    (hScaleEq24 : thetaMonomialCoeffArithmetic g M) (huniq : exp_series_coeffs_unique g) :
    thetaJacobianCoefficientDescent g M :=
  coefficient_descent_of_definability (jacobian_definability_reduction g M hTheta29 hScaleEq24 huniq)

end ArithmeticCore.AbelianHeights2
