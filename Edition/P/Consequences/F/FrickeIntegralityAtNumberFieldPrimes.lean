/- Reading edition
Proves integrality of nonzero-index Fricke values at primes away from 6p when j is
integral and the number field contains a primitive pth root of unity.
-/

module
public import P.Consequences.S.SerreUniformityReductionStatements
import P.Consequences.M.ModularCorollaryAssemblyChain
import P.Consequences.F.FrickeCyclotomicSeriesAction
import P.Consequences.T.TorsionWeierstrassModularTransformation
import Mathlib.RingTheory.Valuation.Integral

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section Helpers

@[instance_reducible]
private noncomputable def slModVectorAction (p : ℕ) : MulAction SL(2, ℤ) (Fin 2 → ZMod p) where
  smul g b := (g.1.map ((↑) : ℤ → ZMod p)).mulVec b
  one_smul b := by
    show ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec b = b
    simp
  mul_smul g h b := by
    show ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec b)
    rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
    exact congrArg (· *ᵥ b) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private lemma sl_two_reduction_mul_vec_ne_zero2 {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  have hDetModP : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    rw [show g.1.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix g.1 from rfl,
      ← RingHom.map_det, Matrix.SpecialLinearGroup.det_coe, map_one]
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, hDetModP, one_smul, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this

variable {F : Type} [Field F] [NumberField F]

private lemma vanishing_order_nonneg_iff_valuation_le_one2 {v : HeightOneSpectrum (𝓞 F)} (x : F) :
    0 ≤ projectiveVanishingOrder v x ↔ v.valuation F x ≤ 1 := by
  unfold projectiveVanishingOrder
  by_cases hx : v.valuation F x = 0
  · simp [hx]
  · rw [neg_nonneg, WithZero.log_le_iff_le_exp hx, WithZero.exp_zero]

private lemma valuation_twelve_mul_eq_one_of_six_mul {v : HeightOneSpectrum (𝓞 F)} {p : ℕ} (hp : p ≠ 0)
    (hOrdZero3 : projectiveVanishingOrder v (6 * p : F) = 0) : v.valuation F (12 * p : F) = 1 := by
  have hVal6p : v.valuation F (6 * p : F) = 1 := by
    have hVal6pNe : v.valuation F (6 * p : F) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 hp)
    unfold projectiveVanishingOrder at hOrdZero3
    rw [← WithZero.exp_log hVal6pNe, neg_eq_zero.1 hOrdZero3, WithZero.exp_zero]
  have hn : ∀ n : ℕ, v.valuation F (n : F) ≤ 1 := fun n => by
    exact_mod_cast v.valuation_le_one (K := F) (n : 𝓞 F)
  have h2 : v.valuation F (2 : F) ≤ 1 := by simpa using hn 2
  have h3 : v.valuation F (3 * p : F) ≤ 1 := by simpa using hn (3 * p)
  have h2' : v.valuation F (2 : F) = 1 := by
    refine le_antisymm h2 (not_lt.1 fun hlt => ?_)
    have := mul_lt_one_of_lt_of_le hlt h3
    rw [← map_mul, show (2 : F) * (3 * p) = 6 * p by ring, hVal6p] at this
    exact lt_irrefl _ this
  rw [show (12 * p : F) = 2 * (6 * p) by ring, map_mul, h2', hVal6p, one_mul]

private lemma eval_orbit_polynomial_at_basis_vector {ι : Type} [Fintype ι] [DecidableEq ι] (S : Finset (Equiv.Perm ι))
    (f : ι → ℍ → ℂ) (τ : ℍ) (a : ι) (g : Option ι → Polynomial ℂ) (hg0 : g none = Polynomial.X)
    (hg1 : ∀ b, g (some b) = if b = a then 1 else 0) :
    MvPolynomial.eval₂Hom Polynomial.C g (∏ e ∈ S, (MvPolynomial.X none -
      ∑ b, MvPolynomial.X (some b) * MvPolynomial.C (f (e b) τ))) =
    ∏ e ∈ S, (Polynomial.X - Polynomial.C (f (e a) τ)) := by
  rw [map_prod]
  refine Finset.prod_congr rfl fun e _ => ?_
  simp only [map_sub, map_sum, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, hg0,
    hg1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end Helpers

theorem fricke_integral_at_prime {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ)
    {p : ℕ} [Fact p.Prime] {ζ : L} (hζ : IsPrimitiveRoot ζ p) {w : HeightOneSpectrum (𝓞 L)}
    (hw : projectiveVanishingOrder w (6 * p : L) = 0) {τ : ℍ} {j ξ : L} (hj : ι j = modularJ τ) (hJIntegral : 0 ≤ projectiveVanishingOrder w j)
    {k : Fin 3} {v : Fin 2 → ZMod p} (hWitness : v ≠ 0) (hξ : ι ξ = frickeFunction k p v τ) :
    w.valuation L ξ ≤ 1 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set T := (w.valuation L).integer
  have hIntegers : (w.valuation L).Integers T := Valuation.integer.integers _
  have hinj : Function.Injective ι := ι.injective
  set R : Subring ℂ := T.map ι
  have hClosureLe : cyclotomicIntegers p ≤ R := by
    rw [cyclotomicIntegers, Subring.closure_le, Set.singleton_subset_iff]
    have hprim : IsPrimitiveRoot (ι ζ) p := hζ.map_of_injective hinj
    have hCharPow : ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow]
      simp
    obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one hCharPow
    refine ⟨ζ ^ i, ?_, by rw [map_pow, hi]⟩
    have hZetaIntegral : IsIntegral T ζ := ⟨Polynomial.X ^ p - Polynomial.C 1,
      Polynomial.monic_X_pow_sub_C 1 hp0, by simp [hζ.pow_eq_one]⟩
    exact Subring.pow_mem _ (hIntegers.mem_of_integral hZetaIntegral) i
  have hJMem : modularJ τ ∈ R := hj ▸ ⟨j, (vanishing_order_nonneg_iff_valuation_le_one2 j).1 hJIntegral, rfl⟩
  let _ := slModVectorAction p
  set Ξ : (Fin 2 → ZMod p) → ℍ → ℂ :=
    fun b τ => if b = 0 then 0 else (frickeScale k p : ℂ) * frickeFunction k p b τ
  have hExpansions : ∀ b, ∃ β : ℕ → ℂ, (∀ n, β n ∈ cyclotomicIntegers p) ∧ HasShiftedQExpansion2 p p (Ξ b) β := by
    intro b
    by_cases hb : b = 0
    · have h0 : Ξ b = fun _ => 0 := funext fun τ => by simp [Ξ, hb]
      refine ⟨0, fun _ => zero_mem _, ?_⟩
      rw [h0]
      exact ⟨mdifferentiable_const, fun τ => by simp [hasSum_zero]⟩
    · obtain ⟨β, hβ, hE⟩ := fricke_integral_expansion k p b hb
      have h1 : Ξ b = fun τ => (frickeScale k p : ℂ) * frickeFunction k p b τ :=
        funext fun τ => by simp [Ξ, hb]
      exact ⟨β, hβ, h1 ▸ hE⟩
  have hinv : ∀ (g : SL(2, ℤ)) b τ, Ξ (g • b) (g • τ) = Ξ b τ := by
    intro g b τ
    change Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec b) (g • τ) = Ξ b τ
    by_cases hb : b = 0
    · simp [Ξ, hb]
    · simp only [Ξ, hb, sl_two_reduction_mul_vec_ne_zero2 g hb, ↓reduceIte]
      rw [fricke_invariance k p g b τ]
  obtain ⟨H, hH⟩ := modular_function_polynomial_in_j (cyclotomicIntegers p) (Fin 2 → ZMod p) p p Ξ
    (Fact.out : p.Prime).pos hExpansions hinv
  let ψ : Polynomial (cyclotomicIntegers p) →+* R :=
    Polynomial.eval₂RingHom (Subring.inclusion hClosureLe) ⟨modularJ τ, hJMem⟩
  have hψ : R.subtype.comp ψ = Polynomial.eval₂RingHom (cyclotomicIntegers p).subtype (modularJ τ) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_ <;> simp [ψ]
  let coeffMap : Option (Fin 2 → ZMod p) → Polynomial R :=
    fun o => o.elim Polynomial.X fun b => if b = v then 1 else 0
  let coeffMapComplex : Option (Fin 2 → ZMod p) → Polynomial ℂ :=
    fun o => o.elim Polynomial.X fun b => if b = v then 1 else 0
  let Q : Polynomial R := MvPolynomial.eval₂Hom Polynomial.C coeffMap (MvPolynomial.map ψ H)
  have key : ∀ Hc : MvPolynomial (Option (Fin 2 → ZMod p)) R,
      (MvPolynomial.eval₂Hom Polynomial.C coeffMap Hc).map R.subtype =
        MvPolynomial.eval₂Hom Polynomial.C coeffMapComplex (MvPolynomial.map R.subtype Hc) := by
    intro Hc
    induction Hc using MvPolynomial.induction_on with
    | C c => simp
    | add f g hf hg => simp only [map_add, Polynomial.map_add, hf, hg]
    | mul_X f o hf =>
      simp only [map_mul, Polynomial.map_mul, hf, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']
      congr 1
      cases o with
      | none => simp [coeffMap, coeffMapComplex]
      | some b => by_cases h : b = v <;> simp [coeffMap, coeffMapComplex, h]
  have hQ := congrArg (MvPolynomial.eval₂Hom Polynomial.C coeffMapComplex) (hH τ)
  rw [← hψ, ← MvPolynomial.map_map, ← key,
    eval_orbit_polynomial_at_basis_vector _ _ _ v coeffMapComplex rfl fun b => rfl] at hQ
  have hQMonic : (Q.map R.subtype).Monic := by
    rw [← hQ]
    exact Polynomial.monic_prod_of_monic _ _ fun e _ => Polynomial.monic_X_sub_C _
  have hQMonic2 : Q.Monic := Polynomial.monic_of_injective Subtype.val_injective hQMonic
  have hEvalZero : (Q.map R.subtype).eval (Ξ v τ) = 0 := by
    rw [← hQ, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (i := Equiv.refl _) ?_ (by simp)
    refine Finset.mem_filter.2 ⟨?_, 1, fun b => one_smul _ b⟩
    convert Finset.mem_univ (Equiv.refl (Fin 2 → ZMod p))
  let eT : T ≃+* R := T.equivMapOfInjective ι hinj
  let polyT : Polynomial T := Q.map (eT.symm : R →+* T)
  set y : L := (frickeScale k p : L) * ξ with hy
  have hIotaY : ι y = Ξ v τ := by
    simp only [y, map_mul, map_natCast, hξ, Ξ, hWitness, ↓reduceIte]
  have hint : IsIntegral T y := by
    refine ⟨polyT, hQMonic2.map _, hinj ?_⟩
    rw [Polynomial.hom_eval₂, map_zero, hIotaY, Polynomial.eval₂_map, ← hEvalZero, Polynomial.eval_map]
    congr 1
    ext x
    change ι ((eT.symm x : T) : L) = (x : ℂ)
    rw [← Subring.coe_equivMapOfInjective_apply T ι hinj, RingEquiv.apply_symm_apply]
  have hy1 : w.valuation L y ≤ 1 := hIntegers.mem_of_integral hint
  have h12 : w.valuation L (frickeScale k p : L) = 1 := by
    have h : (frickeScale k p : L) = (12 * p : L) ^ (k.val + 1) := by
      simp [frickeScale]
    rw [h, map_pow, valuation_twelve_mul_eq_one_of_six_mul hp0 hw, one_pow]
  rwa [hy, map_mul, h12, one_mul] at hy1

end ArithmeticResults.DegreeTheory
