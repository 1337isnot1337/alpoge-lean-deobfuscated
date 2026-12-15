/- Reading edition
Establishes algebraicity of a local factor after removing a power of the modular j
difference and obtains a common vanishing order bounded by A/p.
-/

module
public import P.Consequences.S.SerreUniformityReductionStatements
public import P.Consequences.T.TorsionInertiaAndLocalOrderBounds
public import P.Consequences.A.ApproximationOrderAndLeadingRoot
public import P.Consequences.G.GaloisConjugatesOfModularPolynomials
public import P.Consequences.G.GaloisTorsionBasisForPrescribedJ
public import P.Consequences.E.ExtendEmbeddingToAlgebraicValues
import P.Consequences.M.ModularCorollaryAssemblyChain
import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module Polynomial UpperHalfPlane Filter
open scoped MatrixGroups NNReal Classical

private lemma map_specialize_first_variable {R K E : Type*} [CommRing R] [Field K] [Field E] (f : R →+* K)
    (σ : K →+* E) (Q : Polynomial (MvPolynomial (Fin 2) R)) (a : K) :
    (specializeFirstVariable f Q a).map (mapRingHom σ) = specializeFirstVariable (σ.comp f) Q (σ a) := by
  unfold specializeFirstVariable
  rw [Polynomial.map_map, MvPolynomial.comp_eval₂Hom]
  congr 2
  · ext x
    simp
  · funext i
    fin_cases i <;> simp

private lemma std_add_char_one_is_algebraic (p : ℕ) [Fact p.Prime] :
    IsAlgebraic ℚ (ZMod.stdAddChar (1 : ZMod p) : ℂ) := by
  refine (IsIntegral.of_pow (Fact.out : p.Prime).pos ?_).isAlgebraic
  rw [← AddChar.map_nsmul_eq_pow, show p • (1 : ZMod p) = 0 by simp, AddChar.map_zero_eq_one]
  exact isIntegral_one

private lemma number_field_image_is_algebraic {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ) (x : L) :
    IsAlgebraic ℚ (ι x) :=
  ((Algebra.IsIntegral.isIntegral (R := ℚ) x).map ι.toRatAlgHom).isAlgebraic

private lemma local_j_factor_is_algebraic {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomicIntegers p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomicIntegers p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : ModularExpansionData t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (τ₀ τ₁ : ℍ) (h0 : modularJ τ₁ ≠ 0)
    (h1728 : modularJ τ₁ ≠ 1728) (e : ℕ)
    (hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' τ₀ (ofComplex z)) τ₁ ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' τ₀ (ofComplex z)) τ₁)
    (H : ℂ → ℂ) (hH : ContinuousAt H τ₁)
    (hBalance : ∀ᶠ z in nhds (τ₁ : ℂ), R ψ τ₀ (ofComplex z) = (modularJ (ofComplex z) - modularJ τ₁) ^ e * H z)
    (ha₀ : IsAlgebraic ℚ (modularJ τ₀)) (ha₁ : IsAlgebraic ℚ (modularJ τ₁)) :
    IsAlgebraic ℚ (H τ₁) := by
  obtain ⟨Q, hQ, -, hσ⟩ := ModularExpansionData.exists_monic_galois_polynomial hR
  obtain ⟨φ, -, auxiliaryBlockCompatibility, hfac⟩ := hσ (RingEquiv.refl _)
  have hFactorialAux2 : ∀ z₁ z₂ : ℍ, Q.map (MvPolynomial.eval₂Hom (cyclotomicIntegers p).subtype
      ![modularJ z₁, modularJ z₂]) =
      ∏ ψ ∈ Finset.univ.filter (fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t),
        (X - C (R ψ z₁ z₂)) := by
    intro z₁ z₂
    simpa [auxiliaryBlockCompatibility rfl] using hfac z₁ z₂
  set K := algebraicClosure ℚ ℂ
  have hcyc : ∀ x ∈ cyclotomicIntegers p, x ∈ K := fun x hx =>
    (Subring.closure_le (t := K.toSubalgebra.toSubring)).2
      (by simpa [K, mem_algebraicClosure_iff] using std_add_char_one_is_algebraic p) hx
  let factorialBoundedForms : cyclotomicIntegers p →+* K := RingHom.codRestrict (cyclotomicIntegers p).subtype K
    fun x => hcyc x.1 x.2
  let σ : K →+* (⊤ : Subfield ℂ) := RingHom.codRestrict K.val.toRingHom ⊤
    fun _ => Subfield.mem_top _
  have hE : ∀ x ∈ cyclotomicIntegers p, x ∈ (⊤ : Subfield ℂ) := fun _ _ => Subfield.mem_top _
  let a₀ : K := ⟨modularJ τ₀, mem_algebraicClosure_iff.2 ha₀⟩
  let a₁ : K := ⟨modularJ τ₁, mem_algebraicClosure_iff.2 ha₁⟩
  have hRoot5 := (coeff_dvd_and_leading_value_is_root hR Q hQ hFactorialAux2 ψ hψ τ₀ τ₁ h0 h1728 e hle H hH hBalance ⊤ hE
    (σ a₀) (σ a₁) rfl rfl (Subfield.mem_top _)).2
  have hSliceIff : specializeFirstVariable (cyclotomicToSubfield p ⊤ hE) Q (σ a₀) = (specializeFirstVariable factorialBoundedForms Q a₀).map (mapRingHom σ) := by
    rw [map_specialize_first_variable]
    rfl
  rw [hSliceIff, ← map_normalized_specialization, IsRoot.def, eval_map] at hRoot5
  have hMon : (normalizedSpecialization2 (specializeFirstVariable factorialBoundedForms Q a₀) a₁ e).Monic :=
    normalized_specialization_monic (hQ.map _) a₁ e
  have hVal2 := congrArg (fun y : (⊤ : Subfield ℂ) => (y : ℂ)) hRoot5
  simp only [Subfield.coe_zero] at hVal2
  refine (IsIntegral.isAlgebraic ⟨_, hMon, ?_⟩).restrictScalars ℚ
  rw [← hVal2]
  change _ = (⊤ : Subfield ℂ).subtype (eval₂ σ _ _)
  rw [hom_eval₂]
  rfl

theorem exists_local_j_factor_order_le {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ) {p : ℕ}
    [Fact p.Prime] (hp : 10 ^ 40 ≤ p) (τ : Fin 2 → ℍ) (j : Fin 2 → L) (ξ : Fin 2 → Fin 3 → (Fin 2 → ZMod p) → L)
    (hτ : ∀ i, ι (j i) = modularJ (τ i) ∧ j i ≠ 0 ∧ j i ≠ 1728 ∧ ∀ k v, ι (ξ i k v) = frickeFunction k p v (τ i))
    {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomicIntegers p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomicIntegers p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : ModularExpansionData t N A r b β n m R)
    (hIntegral10 : analyticOrderDominance t R) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t)
    (hmo : IsIsogenyAvoiding ψ (τ 0) (τ 1)) :
    ∃ (e : ℕ) (H : ℂ → ℂ) (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra L M)
      (_ : FiniteDimensional L M) (_ : IsGalois L M) (κ : M →+* ℂ) (ζ : M)
      (W : WeierstrassCurve L) (P : CompatibleTorsionBasis L M W p κ ζ) (γ₀ : SL(2, ℤ)) (M' : Type)
      (_ : Field M') (_ : NumberField M') (_ : Algebra M M') (κ' : M' →+* ℂ) (ρ : M'),
      IsPrimitiveRoot ζ p ∧ κ.comp (algebraMap L M) = ι ∧ W.Δ ≠ 0 ∧ jInv2 W = j 0 ∧
      P.τ = γ₀ • τ 0 ∧ κ'.comp (algebraMap M M') = κ ∧
      (∀ c : ℕ, c = 0 ∨ c = 1728 → ContainsEllipticModularValues κ'.fieldRange p c) ∧
      κ' ρ = H (τ 1) ∧ ρ ≠ 0 ∧ AnalyticAt ℂ H (τ 1) ∧
      (∀ᶠ z in nhds ((τ 1 : ℍ) : ℂ),
        R ψ (τ 0) (ofComplex z) = (modularJ (ofComplex z) - modularJ (τ 1)) ^ e * H z) ∧
      (∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
        AnalyticAt ℂ (fun z => R ψ' (τ 0) (ofComplex z)) (τ 1) ∧
          (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' (τ 0) (ofComplex z)) (τ 1)) ∧
      e ≤ A / p := by
  have hp' : 1000 ≤ p := le_trans (by norm_num) hp
  have h0 : modularJ (τ 1) ≠ 0 := by
    rw [← (hτ 1).1]
    exact (map_ne_zero ι).2 (hτ 1).2.1
  have h1728 : modularJ (τ 1) ≠ 1728 := by
    rw [← (hτ 1).1, ← map_ofNat ι 1728]
    exact ι.injective.ne (hτ 1).2.2.1
  obtain ⟨e, H, hHLocal, hHNonneg, hBalance, hle, he⟩ :=
    exists_local_j_factor_with_order_bound hR hIntegral10 ψ hψ (τ 0) (τ 1) hmo h0 h1728
  obtain ⟨M, _, _, _, _, _, κ, ζ, W, P, γ₀, hκ, hζ, hΔ, hj, hP⟩ :=
    exists_galois_basis_of_prescribed_j ι p hp' (τ 0) (j 0) (hτ 0).1 (hτ 0).2.1 (hτ 0).2.2.1
  have hHeightAux22 : IsAlgebraic ℚ (H (τ 1)) := by
    refine local_j_factor_is_algebraic hR ψ hψ (τ 0) (τ 1) h0 h1728 e hle H hHLocal.continuousAt hBalance
      ?_ ?_
    · rw [← (hτ 0).1]
      exact number_field_image_is_algebraic ι (j 0)
    · rw [← (hτ 1).1]
      exact number_field_image_is_algebraic ι (j 1)
  have hW := modular_polynomial_facts
  obtain ⟨S₀, hSZeroAux4, hSZeroBound5, hSZero⟩ := cm_values_finite_algebraic hW.2.1 hW.2.2.1
    hW.2.2.2.2.2.1 modular_function_polynomial_in_j exists_esymm_polynomial_in_j2 lattice_j_eq_modular_j p
    (c := 0) (Or.inl rfl)
  obtain ⟨S₁, hSOneAux4, hSOneBound3, hS₁⟩ := cm_values_finite_algebraic hW.2.1 hW.2.2.1
    hW.2.2.2.2.2.1 modular_function_polynomial_in_j exists_esymm_polynomial_in_j2 lattice_j_eq_modular_j p
    (c := 1728) (Or.inr rfl)
  obtain ⟨M', _, _, _, κ', hκ', hS⟩ := exists_extension_embedding_covering κ
    (insert (H (τ 1)) (S₀ ∪ S₁)) ((hSZeroAux4.union hSOneAux4).insert _)
    (by
      rintro s (rfl | hs | hs)
      · exact hHeightAux22
      · exact hSZeroBound5 s hs
      · exact hSOneBound3 s hs)
  obtain ⟨ρ, hρ⟩ := hS (Set.mem_insert _ _)
  have hmem : ∀ s ∈ S₀ ∪ S₁, s ∈ κ'.fieldRange := fun s hs =>
    RingHom.mem_fieldRange.2 (hS (Set.mem_insert_of_mem _ hs))
  refine ⟨e, H, M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, κ, ζ,
    W, P, γ₀, M', inferInstance, inferInstance, inferInstance, κ', ρ, hζ, hκ, hΔ, hj, hP, hκ',
    ?_, hρ, ?_, hHLocal, hBalance, hle, he⟩
  · rintro c (rfl | rfl) γ k a b
    · exact ⟨hmem _ (Or.inl (hSZero γ k a b).1), hmem _ (Or.inl (hSZero γ k a b).2)⟩
    · exact ⟨hmem _ (Or.inr (hS₁ γ k a b).1), hmem _ (Or.inr (hS₁ γ k a b).2)⟩
  · rintro rfl
    exact hHNonneg (by rw [← hρ, map_zero])

end ArithmeticResults.DegreeTheory
