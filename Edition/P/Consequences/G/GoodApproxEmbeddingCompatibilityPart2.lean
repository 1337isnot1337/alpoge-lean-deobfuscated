/- Reading edition
Uses integral orbit polynomials and the orbit description of j to transport approximation
values and both j-invariants across complex embeddings while preserving the matrix
determinant.
-/

module
public import P.Consequences.G.GaloisImageAndModularApproximationBounds
public import P.Consequences.F.FrickeFunctionStatementsDuplicatePart2
public import P.Consequences.M.ModularOrbitMatchingByConjugationPart2
public import P.Consequences.M.ModularActionOnFourierExpansionIndicesPart2
public import P.Consequences.C.CyclotomicSubringAutomorphismLiftsPart3

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private theorem det_modular_reduction_eq_one3 {p : ℕ} (g : SL(2, ℤ)) :
    (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := (Int.castRingHom (ZMod p)).map_det g.1
  rw [g.2, map_one] at h
  exact h.symm

private theorem exists_lift_of_embedding_on_basis_values (hOrbitIntegral : orbitPolynomialIntegral) (hPolyInput4 : jIntegralExpansion) (hIndexJ : jSurjectiveOrbits)
    {p : ℕ} [Fact p.Prime] {A r : ℕ} {b : Fin r → ℍ → ℂ} {ι : Type}
    [Finite ι] [MulAction SL(2, ℤ) ι] (f : ι → ℍ → ℂ) (γ : ι → ℕ → cyclotomicIntegers p)
    (c : Fin r → ι) (hfc : ∀ i, f (c i) = b i) (hsurj : ∀ a, ∃ i, c i = a)
    (hExpansion41 : ∀ a, HasShiftedQExpansion p A (f a) fun k => (γ a k : ℂ))
    (hinv : ∀ (g : SL(2, ℤ)) a τ, f (g • a) (g • τ) = f a τ)
    (σ : cyclotomicIntegers p ≃+* cyclotomicIntegers p) (u : Equiv.Perm (Fin r)) (l : ι ≃ ι)
    (hl : ∀ a k, σ (γ a k) = γ (l a) k)
    (hlc : ∀ i, l (c i) = c (u i)) (E : Subfield ℂ) (hE : ∀ x ∈ cyclotomicIntegers p, x ∈ E)
    (s : E →+* ℂ) (hs : ∀ x (hx : x ∈ cyclotomicIntegers p), s ⟨x, hE x hx⟩ = σ ⟨x, hx⟩)
    (τ₀ : ℍ) (hb : ∀ i, b i τ₀ ∈ E) (hj : modularJ τ₀ ∈ E) :
    ∃ (τ' : ℍ) (g : SL(2, ℤ)), modularJ τ' = s ⟨modularJ τ₀, hj⟩ ∧
      ∀ i (h : b i (g⁻¹ • τ₀) ∈ E), s ⟨b i (g⁻¹ • τ₀), h⟩ = b (u i) τ' := by
  have := Fintype.ofFinite ι
  have hMemE : ∀ a, f a τ₀ ∈ E := by
    intro a
    obtain ⟨i, rfl⟩ := hsurj a
    rw [hfc]
    exact hb i
  obtain ⟨τ', hτ'⟩ := hIndexJ.1 (s ⟨modularJ τ₀, hj⟩)
  obtain ⟨g, hg⟩ :=
    exists_smul_matching_conjugate_values hOrbitIntegral hPolyInput4 f γ A hExpansion41 hinv σ l hl E hE s hs τ₀ τ' hMemE hj hτ'
  refine ⟨τ', g, hτ', fun i h => ?_⟩
  have e₁ : f (g • c i) τ₀ = b i (g⁻¹ • τ₀) := by
    rw [← hfc i, ← hinv g (c i) (g⁻¹ • τ₀), smul_inv_smul]
  rw [← hfc (u i), ← hlc, ← hg (c i)]
  exact congrArg s (Subtype.ext e₁.symm)

theorem ModularExpansionData.exists_conjugate_approximation_value (hOrbitIntegral : orbitPolynomialIntegral) (hPolyInput4 : jIntegralExpansion) (hIndexJ : jSurjectiveOrbits)
    {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomicIntegers p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomicIntegers p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} {L : Type} [Field L] (ι : L →+* ℂ)
    (hcyc : ∀ x ∈ cyclotomicIntegers p, x ∈ ι.fieldRange) (hL : ModularExpansionData t N A r b β n m R)
    (τ₁ τ₂ : ℍ) (hb : ∀ i, b i τ₁ ∈ ι.fieldRange ∧ b i τ₂ ∈ ι.fieldRange) (j₁ j₂ : L)
    (hj₁ : ι j₁ = modularJ τ₁) (hj₂ : ι j₂ = modularJ τ₂) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hψ : ψ.det = t) (ρ : L) (hρ : ι ρ = R ψ τ₁ τ₂) (σ : L →+* ℂ) :
    ∃ (ψ' : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ₁' τ₂' : ℍ), ψ'.det = t ∧ modularJ τ₁' = σ j₁ ∧
      modularJ τ₂' = σ j₂ ∧ σ ρ = R ψ' τ₁' τ₂' := by
  let s : ι.fieldRange →+* ℂ := σ.comp ι.rangeRestrictFieldEquiv.symm.toRingHom
  have hSEqSigma : ∀ (x : L) (h : ι x ∈ ι.fieldRange), s ⟨ι x, h⟩ = σ x := by
    intro x h
    change σ (ι.rangeRestrictFieldEquiv.symm ⟨ι x, h⟩) = σ x
    congr 1
    apply ι.injective
    exact RingHom.rangeRestrictFieldEquiv_apply_symm_apply ι _
  have hSEqSigmaOf : ∀ (x : L) (z : ℂ) (hz : z ∈ ι.fieldRange), ι x = z → s ⟨z, hz⟩ = σ x := by
    rintro x z hz rfl
    exact hSEqSigma x hz
  obtain ⟨sigmaExt, hSigmaRestrict⟩ := exists_cyclotomic_aut_of_embedding ι.fieldRange hcyc s
  obtain ⟨u, hu, hSlotAdd⟩ := hL.twist sigmaExt
  obtain ⟨ι', _, _, f, γ, c, hfc, -, hsurj, hExpansion41, hinv, hrel⟩ := hL.exists_equivariant_family_with_perm_lift
  obtain ⟨l, hl, hlc⟩ := hrel sigmaExt u hu
  have hJ1Mem : modularJ τ₁ ∈ ι.fieldRange := RingHom.mem_fieldRange.2 ⟨j₁, hj₁⟩
  have hJ2Mem : modularJ τ₂ ∈ ι.fieldRange := RingHom.mem_fieldRange.2 ⟨j₂, hj₂⟩
  obtain ⟨τ₁', g₁, hTau1Spec, hg₁⟩ := exists_lift_of_embedding_on_basis_values hOrbitIntegral hPolyInput4 hIndexJ f γ c hfc hsurj
    hExpansion41 hinv sigmaExt u l hl hlc ι.fieldRange hcyc s hSigmaRestrict τ₁ (fun i => (hb i).1) hJ1Mem
  obtain ⟨τ₂', g₂, hTau2Spec, hg₂⟩ := exists_lift_of_embedding_on_basis_values hOrbitIntegral hPolyInput4 hIndexJ f γ c hfc hsurj
    hExpansion41 hinv sigmaExt u l hl hlc ι.fieldRange hcyc s hSigmaRestrict τ₂ (fun i => (hb i).2) hJ2Mem
  have hψ₁ : (ψ * g₁.1.map ((↑) : ℤ → ZMod p)).det = t := by
    rw [det_mul, det_modular_reduction_eq_one3, hψ, mul_one]
  set psiAux := (g₂⁻¹).1.map ((↑) : ℤ → ZMod p) * (ψ * g₁.1.map ((↑) : ℤ → ZMod p)) with hPsiDef4
  have hψs : psiAux.det = t := by
    rw [hPsiDef4, det_mul, hψ₁, det_modular_reduction_eq_one3, one_mul]
  have hR : R ψ τ₁ τ₂ = R psiAux (g₁⁻¹ • τ₁) (g₂⁻¹ • τ₂) := by
    have e₁ := (hL.transport7 ψ g₁ 1 (g₁⁻¹ • τ₁) τ₂ hψ).2
    have e₂ := (hL.transport7 _ 1 g₂⁻¹ (g₁⁻¹ • τ₁) τ₂ hψ₁).1
    rw [smul_inv_smul] at e₁
    rw [e₁, ← e₂]
  obtain ⟨ψ', hPsiSpec, hψ'⟩ := hSlotAdd psiAux hψs
  refine ⟨ψ', τ₁', τ₂', hPsiSpec, ?_, ?_, ?_⟩
  · rw [hTau1Spec]
    exact hSEqSigmaOf j₁ _ hJ1Mem hj₁
  · rw [hTau2Spec]
    exact hSEqSigmaOf j₂ _ hJ2Mem hj₂
  have hbx : ∀ (g : SL(2, ℤ)) (τ : ℍ), (∀ i, b i τ ∈ ι.fieldRange) →
      ∀ i, b i (g⁻¹ • τ) ∈ ι.fieldRange := by
    intro g τ h i
    obtain ⟨i', hi'⟩ := hL.base12 g⁻¹ i
    rw [hi']
    exact h i'
  have hbFirst := hbx g₁ τ₁ fun i => (hb i).1
  have hbSecond := hbx g₂ τ₂ fun i => (hb i).2
  choose μ hμ using fun i i' => RingHom.mem_fieldRange.1 (hcyc _ (m psiAux i i').2)
  choose α₁ hα₁ using fun i => RingHom.mem_fieldRange.1 (hbFirst i)
  choose α₂ hα₂ using fun i => RingHom.mem_fieldRange.1 (hbSecond i)
  have key : (n : L) * ρ = ∑ i, ∑ i', μ i i' * α₁ i * α₂ i' := by
    apply ι.injective
    rw [map_mul, map_natCast, hρ, hR, hL.tensor psiAux _ _ hψs]
    simp only [map_sum, map_mul, hμ, hα₁, hα₂]
  have hMuSigma : ∀ i i', σ (μ i i') = sigmaExt (m psiAux i i') :=
    fun i i' => (hSEqSigmaOf _ _ (hcyc _ (m psiAux i i').2) (hμ i i')).symm.trans (hSigmaRestrict _ _)
  have hSigmaAlpha1 : ∀ i, σ (α₁ i) = b (u i) τ₁' :=
    fun i => (hSEqSigmaOf _ _ (hbFirst i) (hα₁ i)).symm.trans (hg₁ i _)
  have hSigmaAlpha2 : ∀ i, σ (α₂ i) = b (u i) τ₂' :=
    fun i => (hSEqSigmaOf _ _ (hbSecond i) (hα₂ i)).symm.trans (hg₂ i _)
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast hL.pos.2.ne'
  apply mul_left_cancel₀ hn
  rw [hψ' τ₁' τ₂', ← map_natCast σ n, ← map_mul, key]
  simp only [map_sum, map_mul, hMuSigma, hSigmaAlpha1, hSigmaAlpha2]

end ArithmeticResults
