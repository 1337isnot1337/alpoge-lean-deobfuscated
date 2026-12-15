/- Reading edition
Establishes modular invariance of torsion ℘-difference ratios and uses expansion
hypotheses to show that a power of p clears denominators of their reciprocals at
cyclotomic integral j-values.
-/

module
public import P.Consequences.E.ExceptionalPrimesAndTorsionGaloisDataPart3
public import P.Consequences.F.FrickeFunctionStatementsDuplicatePart2
public import P.Consequences.Q.QExpansionPolynomialInJStatementsPart3
import P.Consequences.C.ConstantOrbitProductsOfWpRatiosPart3
import P.Consequences.C.CyclotomicQExpansionsOfWpRatiosPart3
import P.Consequences.T.TorsionWeierstrassModularTransformationPart3
import P.Consequences.L.LatticeInvariantsAsEisensteinPart3
import P.Consequences.A.AnalyticityAndUniquenessOfQSeriesPart3
import P.Consequences.O.OrbitPolynomialQExpansionIntegralityPart3
import P.Consequences.M.ModularJSurjectivityAndOrbitsPart3

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix
open scoped MatrixGroups Manifold

section Helpers

private lemma map_sl_mul_mod (p : ℕ) (g h : SL(2, ℤ)) :
    (g * h).1.map ((↑) : ℤ → ZMod p) = g.1.map (↑) * h.1.map (↑) := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

@[instance_reducible]
private noncomputable def modularVectorPairAction (p : ℕ) :
    MulAction SL(2, ℤ) ((Fin 2 → ZMod p) × (Fin 2 → ZMod p)) where
  smul g x := ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ x.1, (g.1.map ((↑) : ℤ → ZMod p)) *ᵥ x.2)
  one_smul x := by
    show (((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)) *ᵥ x.1,
      ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)) *ᵥ x.2) = x
    simp
  mul_smul g h x := by
    show (((g * h).1.map ((↑) : ℤ → ZMod p)) *ᵥ x.1, ((g * h).1.map ((↑) : ℤ → ZMod p)) *ᵥ x.2) =
      ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ ((h.1.map ((↑) : ℤ → ZMod p)) *ᵥ x.1),
        (g.1.map ((↑) : ℤ → ZMod p)) *ᵥ ((h.1.map ((↑) : ℤ → ZMod p)) *ᵥ x.2))
    rw [map_sl_mul_mod, mulVec_mulVec, mulVec_mulVec]

private lemma modular_mul_vec_injective (p : ℕ) (g : SL(2, ℤ)) :
    Function.Injective ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ ·) := by
  intro u w h
  have h' := congrArg ((g⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ ·) h
  simp only at h'
  rwa [mulVec_mulVec, mulVec_mulVec, ← map_sl_mul_mod, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec,
    one_mulVec] at h'

private lemma wp_difference_ratio_sl_invariant (p : ℕ) [Fact p.Prime] (g : SL(2, ℤ)) (a b : Fin 2 → ZMod p) (τ : ℍ) :
    wpDifferenceRatio p ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ a) ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ b)
      (g • τ) = wpDifferenceRatio p a b τ := by
  have hΔ := (lattice_invariants_smul g τ).2.2
  have hF : automorphyFactor g τ ≠ 0 := by
    intro h
    have := latticeDisc_ne_zero (g • τ)
    rw [hΔ, h] at this
    simp at this
  have hD := latticeDisc_ne_zero τ
  simp only [wpDifferenceRatio, torsion_wp_smul, hΔ]
  field_simp

private lemma is_integral_p_pow_24_mul_wp_ratio (hS : orbitPolynomialIntegral) {p : ℕ} [Fact p.Prime]
    {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) {τ : ℍ}
    (hτ : modularJ τ ∈ cyclotomicIntegers p) :
    IsIntegral (cyclotomicIntegers p) ((p : ℂ) ^ 24 * wpDifferenceRatio p a b τ) := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let _ := modularVectorPairAction p
  set R := cyclotomicIntegers p with hR
  let good : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → Prop :=
    fun x => x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ x.1 ≠ x.2 ∧ x.1 ≠ -x.2
  let f : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → ℍ → ℂ :=
    fun x σ => if good x then (p : ℂ) ^ 24 * wpDifferenceRatio p x.1 x.2 σ else 0
  have hApprox : ∀ x, ∃ β : ℕ → ℂ, (∀ n, β n ∈ R) ∧ HasShiftedQExpansion p (2 * p) (f x) β := by
    intro x
    by_cases hx : good x
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hx
      obtain ⟨β, -, -, -, hβ, hExpand, -⟩ := exists_cyclotomic_q_expansion_wp_ratio p x.1 x.2 h₁ h₂ h₃ h₄
      have e : f x = fun σ => (p : ℂ) ^ 24 * wpDifferenceRatio p x.1 x.2 σ :=
        funext fun σ => ite_eq_left (⟨h₁, h₂, h₃, h₄⟩)
      rw [e]
      exact ⟨fun n => PowerSeries.coeff n β, hβ, hExpand.mdifferentiable2 hp, hExpand⟩
    · have e : f x = fun _ => 0 := funext fun σ => ite_eq_right (hx)
      rw [e]
      exact ⟨0, fun _ => zero_mem _, mdifferentiable_const, fun σ => by simp [hasSum_zero]⟩
  have hGoodInv : ∀ (g : SL(2, ℤ)) x, good (g • x) ↔ good x := by
    intro g x
    set G := g.1.map ((↑) : ℤ → ZMod p) with hG
    have hi : Function.Injective (G *ᵥ ·) := modular_mul_vec_injective p g
    have h0 : ∀ u, G *ᵥ u = 0 ↔ u = 0 := fun u =>
      ⟨fun h => hi (h.trans (mulVec_zero _).symm), fun h => by rw [h, mulVec_zero]⟩
    have h1 : ∀ u u', G *ᵥ u = G *ᵥ u' ↔ u = u' := fun u u' => hi.eq_iff
    have h2 : ∀ u u', G *ᵥ u = -(G *ᵥ u') ↔ u = -u' := fun u u' => by
      rw [← mulVec_neg]
      exact hi.eq_iff
    change good (G *ᵥ x.1, G *ᵥ x.2) ↔ _
    simp only [good, ne_eq, h0, h1, h2]
  have hinv : ∀ (g : SL(2, ℤ)) x σ, f (g • x) (g • σ) = f x σ := by
    intro g x σ
    by_cases hx : good x
    · simp only [f]
      rw [ite_eq_left (((hGoodInv g x).2 hx)), ite_eq_left (hx)]
      change (p : ℂ) ^ 24 * wpDifferenceRatio p ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ x.1)
        ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ x.2) (g • σ) = _
      rw [wp_difference_ratio_sl_invariant]
    · simp only [f]
      rw [ite_eq_right ((mt (hGoodInv g x).1 hx)), ite_eq_right (hx)]
  obtain ⟨H, hH⟩ := hS R ((Fin 2 → ZMod p) × (Fin 2 → ZMod p)) p (2 * p) f hp hApprox hinv
  set x₀ : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) := (a, b) with hx₀
  let ψ : Polynomial R →+* R := Polynomial.eval₂RingHom (RingHom.id R) ⟨modularJ τ, hτ⟩
  have hψ : R.subtype.comp ψ = Polynomial.eval₂RingHom R.subtype (modularJ τ) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_ <;> simp [ψ]
  let polyFamilyR : Option ((Fin 2 → ZMod p) × (Fin 2 → ZMod p)) → Polynomial R :=
    fun o => o.elim Polynomial.X fun y => if y = x₀ then 1 else 0
  let polyFamilyC : Option ((Fin 2 → ZMod p) × (Fin 2 → ZMod p)) → Polynomial ℂ :=
    fun o => o.elim Polynomial.X fun y => if y = x₀ then 1 else 0
  let Q : Polynomial R := MvPolynomial.eval₂Hom Polynomial.C polyFamilyR (MvPolynomial.map ψ H)
  have key : ∀ Hc : MvPolynomial (Option ((Fin 2 → ZMod p) × (Fin 2 → ZMod p))) R,
      (MvPolynomial.eval₂Hom Polynomial.C polyFamilyR Hc).map R.subtype =
        MvPolynomial.eval₂Hom Polynomial.C polyFamilyC (MvPolynomial.map R.subtype Hc) := by
    intro Hc
    induction Hc using MvPolynomial.induction_on with
    | C c => simp
    | add f g hf hg => simp only [map_add, Polynomial.map_add, hf, hg]
    | mul_X f o hf =>
      simp only [map_mul, Polynomial.map_mul, hf, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']
      congr 1
      cases o with
      | none => simp [polyFamilyR, polyFamilyC]
      | some y => by_cases h : y = x₀ <;> simp [polyFamilyR, polyFamilyC, h]
  have hfac : ∀ e : Equiv.Perm ((Fin 2 → ZMod p) × (Fin 2 → ZMod p)),
      MvPolynomial.eval₂Hom Polynomial.C polyFamilyC (MvPolynomial.X none -
        ∑ y, MvPolynomial.X (some y) * MvPolynomial.C (f (e y) τ)) =
        Polynomial.X - Polynomial.C (f (e x₀) τ) := by
    intro e
    simp only [map_sub, map_sum, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, polyFamilyC,
      Option.elim, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hQ := key (MvPolynomial.map ψ H)
  rw [MvPolynomial.map_map, hψ, ← hH τ, map_prod] at hQ
  simp only [hfac] at hQ
  have hQMonic : (Q.map R.subtype).Monic := by
    rw [hQ]
    exact Polynomial.monic_prod_of_monic _ _ fun e _ => Polynomial.monic_X_sub_C _
  have hQMonic2 : Q.Monic := Polynomial.monic_of_injective Subtype.val_injective hQMonic
  have hQEvalZero : (Q.map R.subtype).eval (f x₀ τ) = 0 := by
    rw [hQ, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (i := Equiv.refl _) ?_ (by simp)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨1, fun y => one_smul _ y⟩
  have hfx : f x₀ τ = (p : ℂ) ^ 24 * wpDifferenceRatio p a b τ :=
    ite_eq_left (⟨ha, hb, hab, hab'⟩)
  refine ⟨Q, hQMonic2, ?_⟩
  rw [← hfx, ← Polynomial.eval_map]
  exact hQEvalZero

end Helpers

theorem exists_integral_p_pow_div_wp_ratio2 (hQExpPoly : QExpansionPolynomialInJ) {p : ℕ} [Fact p.Prime]
    {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) {τ : ℍ}
    (hτ : modularJ τ ∈ cyclotomicIntegers p) :
    ∃ m : ℕ, IsIntegral (cyclotomicIntegers p) ((p : ℂ) ^ m / wpDifferenceRatio p a b τ) := by
  classical
  have hS := orbit_polynomial_integral hQExpPoly
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨s, k, m, c, y, hTransfer, hk, hs, hc0, hy, hCoeff, hHeightProd⟩ :=
    wp_ratio_orbit_product_constant hS j_surjective_and_orbits p a b ha hb hab hab'
  set t : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → ℂ :=
    fun x => (p : ℂ) ^ 24 * wpDifferenceRatio p x.1 x.2 τ with ht
  have hpτ : (∏ x ∈ s, t x) ^ k = c := hHeightProd τ
  have hint : ∀ x ∈ s, IsIntegral (cyclotomicIntegers p) (t x) := fun x hx => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hs x hx
    exact is_integral_p_pow_24_mul_wp_ratio hS h₁ h₂ h₃ h₄ hτ
  have hsplit : ∏ x ∈ s, t x = t (a, b) * ∏ x ∈ s.erase (a, b), t x :=
    (Finset.mul_prod_erase s t hTransfer).symm
  have htNeZero : t (a, b) ≠ 0 := by
    intro h0
    apply hc0
    rw [← hpτ, hsplit, h0, zero_mul, zero_pow hk.ne']
  have hPowDiv : (p : ℂ) ^ m / t (a, b) ^ k = y * (∏ x ∈ s.erase (a, b), t x) ^ k := by
    rw [div_eq_iff (pow_ne_zero _ htNeZero), ← hCoeff, ← hpτ, hsplit, mul_pow]
    ring
  have hyI : IsIntegral (cyclotomicIntegers p) y := isIntegral_algebraMap (x := (⟨y, hy⟩ : cyclotomicIntegers p))
  have hI1 : IsIntegral (cyclotomicIntegers p) ((p : ℂ) ^ m / t (a, b) ^ k) := by
    rw [hPowDiv]
    exact hyI.mul ((IsIntegral.prod _ fun x hx => hint x (Finset.mem_of_mem_erase hx)).pow k)
  have hpI : ∀ n : ℕ, IsIntegral (cyclotomicIntegers p) ((p : ℂ) ^ n) := fun n => by
    exact_mod_cast isIntegral_natCast (R := cyclotomicIntegers p) (B := ℂ) (p ^ n)
  have hPowSplit : ((p : ℂ) ^ m / t (a, b)) ^ k = ((p : ℂ) ^ m) ^ (k - 1) * ((p : ℂ) ^ m / t (a, b) ^ k) := by
    rw [div_pow, mul_div_assoc', ← pow_succ, Nat.sub_add_cancel hk]
  have hz : IsIntegral (cyclotomicIntegers p) ((p : ℂ) ^ m / t (a, b)) := by
    refine IsIntegral.of_pow hk ?_
    rw [hPowSplit, ← pow_mul]
    exact (hpI _).mul hI1
  have hU : wpDifferenceRatio p a b τ ≠ 0 := fun h => htNeZero (by simp [ht, h])
  refine ⟨m, ?_⟩
  have e : (p : ℂ) ^ m / wpDifferenceRatio p a b τ = (p : ℂ) ^ 24 * ((p : ℂ) ^ m / t (a, b)) := by
    simp only [ht]
    field_simp
  rw [e]
  exact (hpI 24).mul hz

end ArithmeticResults
