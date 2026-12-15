/- Reading edition
Uses Kronecker and Fricke hypotheses to establish integrality of scaled Fricke values at
integral j and a valuation bound under a prime determinant compatibility condition.
-/

module
public import P.Consequences.C.CyclotomicExpansionValueIntegrality

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups


private lemma sl2_reduction_mul_vec_ne_zero {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  have hDetModP : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    rw [show g.1.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix g.1 from rfl,
      ← RingHom.map_det, Matrix.SpecialLinearGroup.det_coe, map_one]
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, hDetModP, one_smul, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this

private lemma sl2_reduction_mul_mul_vec {p : ℕ} (g h : SL(2, ℤ)) (b : Fin 2 → ZMod p) :
    ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec b) := by
  rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
  exact congrArg (· *ᵥ b) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private def nonzeroVectorPermutation (p : ℕ) (g : SL(2, ℤ)) : Equiv.Perm {b : Fin 2 → ZMod p // b ≠ 0} where
  toFun b := ⟨(g.1.map ((↑) : ℤ → ZMod p)).mulVec b.1, sl2_reduction_mul_vec_ne_zero g b.2⟩
  invFun b := ⟨(g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec b.1, sl2_reduction_mul_vec_ne_zero g⁻¹ b.2⟩
  left_inv b := Subtype.ext (by simp only [← sl2_reduction_mul_mul_vec, inv_mul_cancel]; simp)
  right_inv b := Subtype.ext (by simp only [← sl2_reduction_mul_mul_vec, mul_inv_cancel]; simp)

theorem scaled_fricke_integral_of_j_integral (hT : KroneckerFrickeInputs) (k : Fin 3) (p : ℕ) [Fact p.Prime]
    {τ₀ : ℍ} (hj : IsIntegral ℤ (modularJ τ₀)) {v : Fin 2 → ZMod p} (hWitness : v ≠ 0) :
    IsIntegral ℤ ((frickeScale k p : ℂ) * frickeFunction k p v τ₀) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  classical
  let F : {b : Fin 2 → ZMod p // b ≠ 0} → ℍ → ℂ :=
    fun b τ => (frickeScale k p : ℂ) * frickeFunction k p b.1 τ
  have hE := fun b : {b : Fin 2 → ZMod p // b ≠ 0} => hT.frickeExpansion k p b.1 b.2
  have hPermAction : ∀ γ : SL(2, ℤ), ∃ e : Equiv.Perm {b : Fin 2 → ZMod p // b ≠ 0},
      ∀ i τ, F i (γ • τ) = F (e i) τ := by
    intro γ
    refine ⟨(nonzeroVectorPermutation p γ).symm, fun i τ => ?_⟩
    have hi : (γ.1.map ((↑) : ℤ → ZMod p)).mulVec (((nonzeroVectorPermutation p γ).symm i).1) = i.1 :=
      congrArg Subtype.val ((nonzeroVectorPermutation p γ).apply_symm_apply i)
    simp only [F]
    rw [← hT.frickeInvariant k p γ ((nonzeroVectorPermutation p γ).symm i).1 τ, hi]
  exact is_integral_value_of_integral_j hT.symmetricFunctions F p (fun b => (hE b).choose) hPermAction
    (fun b => (hE b).choose_spec.1) (fun b => (hE b).choose_spec.2) hj ⟨v, hWitness⟩

theorem scaled_fricke_valuation_le_one (hT : KroneckerFrickeInputs) {M : Type} [Field M] [NumberField M]
    (ιM : M →+* ℂ) (p : ℕ) [Fact p.Prime] (w' : HeightOneSpectrum (𝓞 M)) {l : ℕ} (hl : l.Prime)
    (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = l) (hFixed69 : IsMobiusTransform A τ₀ τ₀) (k : Fin 3)
    (v : Fin 2 → ZMod p) (hWitness : v ≠ 0) (x : M) (hx : ιM x = frickeScale k p * frickeFunction k p v τ₀) :
    w'.valuation M x ≤ 1 := by
  have hC : IsIntegral ℤ (ιM.toIntAlgHom x) := by
    rw [RingHom.toIntAlgHom_apply, hx]
    exact scaled_fricke_integral_of_j_integral hT k p (is_integral_j_of_prime_det_fixed hT hl hA hFixed69) hWitness
  have hxi : IsIntegral ℤ x := (isIntegral_algHom_iff _ ιM.injective).1 hC
  exact w'.valuation_le_one (K := M) (⟨x, hxi⟩ : 𝓞 M)

end ArithmeticResults
