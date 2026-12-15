/- Reading edition
Shows that rational polynomials vanishing on the generators lie in the rational span of a
generating set of the integer ideal, and characterizes plane model pairs by explicit
parity and nonvanishing conditions.
-/

module
public import P.AbelianHeights.Z.ZilberPinkPipelineStatements
public import P.AbelianHeights.W.WeightedThetaPresentationPolynomials

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.Specialization12 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem aeval_map_rat_eq (P : NormalThetaPresentation g M) (F : MvPolynomial P.PresentationVariable2 ℤ) :
    aeval P.generator4 (castPoly2 ℚ F) = aeval P.generator4 F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [castPoly2]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, map_X, aeval_X]

private theorem exists_clear_denominators5 {τ : Type*} (r : MvPolynomial τ ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ z : MvPolynomial τ ℤ,
      map (Int.castRingHom ℚ) z = (N : MvPolynomial τ ℚ) * r := by
  induction r using MvPolynomial.induction_on' with
  | monomial u c =>
    refine ⟨c.den, c.den_pos, monomial u c.num, ?_⟩
    rw [map_monomial, show ((c.den : ℕ) : MvPolynomial τ ℚ) = C (c.den : ℚ) from
      (map_natCast (C : ℚ →+* MvPolynomial τ ℚ) c.den).symm, C_mul_monomial]
    congr 1
    simp [Rat.den_mul_eq_num]
  | add p q hp hq =>
    obtain ⟨N₁, h₁, z₁, e₁⟩ := hp
    obtain ⟨N₂, h₂, z₂, e₂⟩ := hq
    refine ⟨N₁ * N₂, mul_pos h₁ h₂, (N₂ : MvPolynomial τ ℤ) * z₁ + (N₁ : MvPolynomial τ ℤ) * z₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_natCast, map_natCast, e₁, e₂]
    push_cast
    ring

private theorem mem_rat_span_of_aeval_eq_zero (P : NormalThetaPresentation g M) {m : ℕ}
    (f : Fin m → MvPolynomial P.PresentationVariable2 ℤ)
    (hSpanTop7 : ∀ F ∈ P.relationIdeal2, ∃ n : ℕ, 0 < n ∧ n • F ∈ Ideal.span (Set.range f))
    {Q : MvPolynomial P.PresentationVariable2 ℚ} (hQ : aeval P.generator4 Q = 0) :
    Q ∈ Ideal.span (Set.range fun j => castPoly2 ℚ (f j)) := by
  obtain ⟨N, hN, z, hz⟩ := exists_clear_denominators5 Q
  have hzI : z ∈ P.relationIdeal2 := by
    refine RingHom.mem_ker.mpr ?_
    rw [← aeval_map_rat_eq, hz, map_mul, hQ, mul_zero]
  obtain ⟨n, hn, hnz⟩ := hSpanTop7 z hzI
  have hmem : castPoly2 ℚ (n • z) ∈ Ideal.span (Set.range fun j => castPoly2 ℚ (f j)) := by
    have h := Ideal.mem_map_of_mem (castPoly2 ℚ) hnz
    rw [Ideal.map_span, ← Set.range_comp] at h
    exact h
  have hCastEq : castPoly2 ℚ (n • z) = C ((n : ℚ) * N) * Q := by
    rw [nsmul_eq_mul, map_mul, map_natCast, hz]
    simp only [map_mul, map_natCast]
    ring
  have hScaleNe : (n : ℚ) * N ≠ 0 := by positivity
  have hQ' : Q = C (((n : ℚ) * N)⁻¹) * castPoly2 ℚ (n • z) := by
    rw [hCastEq, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hScaleNe, C_1, one_mul]
  rw [hQ']
  exact Ideal.mul_mem_left _ _ hmem
def eliminationIdeal (P : NormalThetaPresentation g M) {m : ℕ} (f : Fin m → MvPolynomial P.PresentationVariable2 ℤ)
    (σ₀ : ThetaCharacteristic g 2 → ThetaCharacteristic g M) : Ideal (MvPolynomial P.PresentationVariable2 ℚ) :=
  Ideal.span (Set.range fun o : Option (Fin m) =>
    o.elim (castPoly2 ℚ (selectedThetaMonomial (η := P.η) σ₀)) fun j => castPoly2 ℚ (f j))

theorem plane_model_pair_iff {P : NormalThetaPresentation g M} {m : ℕ} (f : Fin m → MvPolynomial P.PresentationVariable2 ℤ)
    (hf : ∀ j, f j ∈ P.relationIdeal2) (hSpanTop7 : ∀ F ∈ P.relationIdeal2, ∃ n : ℕ, 0 < n ∧ n • F ∈ Ideal.span (Set.range f))
    (σ₀ : ThetaCharacteristic g 2 → ThetaCharacteristic g M) (n₂ : (ThetaCharacteristic g 2 → ThetaCharacteristic g M) → ℤ) :
    IsRegularPair P σ₀ n₂ ↔ IsParityLift σ₀ ∧ (∀ σ, n₂ σ ≠ 0 → IsParityLift σ) ∧
      (selectedThetaProduct M σ₀).1 ≠ 0 ∧ thetaProductLinearCombination M n₂ ≠ 0 ∧
        ∀ x, castPoly2 ℚ (thetaProductPolynomial (η := P.η) n₂) * x ∈ eliminationIdeal P f σ₀ → x ∈ eliminationIdeal P f σ₀ := by
  have hAevalMem : ∀ Q : MvPolynomial P.PresentationVariable2 ℚ, aeval P.generator4 Q ∈ P.ring := fun Q => by
    rw [NormalThetaPresentation.ring, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨Q, rfl⟩
  set ψ : MvPolynomial P.PresentationVariable2 ℚ →+* P.ring :=
    (aeval P.generator4 : MvPolynomial P.PresentationVariable2 ℚ →ₐ[ℚ] FunctionField3 g).toRingHom.codRestrict P.ring hAevalMem with hPsiEq
  have hPsiEq2 : ∀ Q, (ψ Q : FunctionField3 g) = aeval P.generator4 Q := fun Q => rfl
  have hψs : Function.Surjective ψ := by
    intro y
    have hy : (y : FunctionField3 g) ∈ (aeval P.generator4 : MvPolynomial P.PresentationVariable2 ℚ →ₐ[ℚ] FunctionField3 g).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact y.2
    obtain ⟨Q, hQ⟩ := hy
    exact ⟨Q, Subtype.ext hQ⟩
  have ht : (ψ (castPoly2 ℚ (selectedThetaMonomial (η := P.η) σ₀)) : FunctionField3 g) =
      algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (selectedThetaProduct M σ₀).1 := by
    rw [hPsiEq2, aeval_map_rat_eq, P.aeval_selectedThetaMonomial]
  have hc : (ψ (castPoly2 ℚ (thetaProductPolynomial (η := P.η) n₂)) : FunctionField3 g) =
      algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (thetaProductLinearCombination M n₂) := by
    rw [hPsiEq2, aeval_map_rat_eq, P.aeval_thetaProductPolynomial]
  set t := castPoly2 ℚ (selectedThetaMonomial (η := P.η) σ₀) with htDef2
  set c := castPoly2 ℚ (thetaProductPolynomial (η := P.η) n₂) with hcEq
  set I := eliminationIdeal P f σ₀ with hI3
  set J : Ideal P.ring := Ideal.span {ψ t} with hJDef2
  have hTMem : t ∈ I := Ideal.subset_span ⟨none, rfl⟩
  have hKI : Ideal.span (Set.range fun j => castPoly2 ℚ (f j)) ≤ I :=
    Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact Ideal.subset_span ⟨some j, rfl⟩)
  set π : MvPolynomial P.PresentationVariable2 ℚ →+* P.ring ⧸ J := (Ideal.Quotient.mk J).comp ψ with hPermDef
  have hSurjective : Function.Surjective π := Ideal.Quotient.mk_surjective.comp hψs
  have hπ : ∀ x, π x = 0 ↔ x ∈ I := by
    intro x
    rw [hPermDef, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, hJDef2, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨z, rfl⟩ := hψs y
      have h : aeval P.generator4 z * aeval P.generator4 t = aeval P.generator4 x := congrArg Subtype.val hy
      have hDiffMem : x - z * t ∈ Ideal.span (Set.range fun j => castPoly2 ℚ (f j)) := by
        refine mem_rat_span_of_aeval_eq_zero P f hSpanTop7 ?_
        rw [map_sub, map_mul, h, sub_self]
      have hsum := I.add_mem (hKI hDiffMem) (I.mul_mem_left z hTMem)
      rwa [sub_add_cancel] at hsum
    · intro hx
      have hle : I ≤ J.comap ψ := Ideal.span_le.mpr (by
        rintro _ ⟨o, rfl⟩
        cases o with
        | none => exact Ideal.subset_span (Set.mem_singleton _)
        | some j =>
          have h0 : ψ (castPoly2 ℚ (f j)) = 0 :=
            Subtype.ext (by rw [hPsiEq2, aeval_map_rat_eq]; exact RingHom.mem_ker.mp (hf j))
          show ψ (castPoly2 ℚ (f j)) ∈ J
          rw [h0]
          exact J.zero_mem)
      exact Ideal.mem_span_singleton'.mp (hle hx)
  have hreg : IsSMulRegular (P.ring ⧸ J) (Ideal.Quotient.mk J (ψ c)) ↔ ∀ x, c * x ∈ I → x ∈ I := by
    have hMkEq : Ideal.Quotient.mk J (ψ c) = π c := rfl
    rw [hMkEq]
    constructor
    · intro h x hx
      rw [← hπ] at hx ⊢
      refine h (?_ : π c • π x = π c • 0)
      simp only [smul_eq_mul, mul_zero]
      rw [← map_mul, hx]
    · intro h
      refine fun a b hab => ?_
      obtain ⟨x, rfl⟩ := hSurjective a
      obtain ⟨y, rfl⟩ := hSurjective b
      simp only [smul_eq_mul] at hab
      rw [← map_mul, ← map_mul] at hab
      rw [← sub_eq_zero, ← map_sub, hπ]
      apply h
      rw [← hπ, mul_sub, map_sub, hab, sub_self]
  have hFibreCond : (∀ x₁ x₂ : P.ring,
      (x₁ : FunctionField3 g) = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (selectedThetaProduct M σ₀).1 →
      (x₂ : FunctionField3 g) = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (thetaProductLinearCombination M n₂) →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂)) ↔
        IsSMulRegular (P.ring ⧸ J) (Ideal.Quotient.mk J (ψ c)) := by
    constructor
    · intro h
      exact h _ _ ht hc
    · intro h x₁ x₂ h₁ h₂
      obtain rfl : x₁ = ψ t := Subtype.ext (h₁.trans ht.symm)
      obtain rfl : x₂ = ψ c := Subtype.ext (h₂.trans hc.symm)
      exact h
  unfold IsRegularPair
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (hFibreCond.trans hreg))))

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
