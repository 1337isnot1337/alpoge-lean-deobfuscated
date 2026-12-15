/- Reading edition
Adjoining a root of a monic polynomial to a finite subfield of ℂ gives a larger finite
subfield whose degree grows by at most the polynomial degree, which feeds a bound of 24
times the base degree.
-/

module
public import P.Consequences.F.FixedAlgebraicElementsOfNumberFieldsPart2

@[expose] public section

namespace ArithmeticResults

open Module Polynomial IntermediateField

private lemma exists_field_extension_containing_root (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
    {x : ℂ} {p : E[X]} (hp : p.Monic) (hx : aeval x p = 0) :
    ∃ E' : IntermediateField ℚ ℂ, E ≤ E' ∧ x ∈ E' ∧ FiniteDimensional ℚ E' ∧
      finrank ℚ E' ≤ p.natDegree * finrank ℚ E := by
  have hint : IsIntegral E x := ⟨p, hp, by rwa [← aeval_def]⟩
  have : FiniteDimensional E E⟮x⟯ := adjoin.finiteDimensional hint
  have hfin : FiniteDimensional ℚ E⟮x⟯ := Module.Finite.trans E E⟮x⟯
  refine ⟨E⟮x⟯.restrictScalars ℚ, fun y hy ↦ ?_, ?_, hfin, ?_⟩
  · rw [mem_restrictScalars]
    exact IntermediateField.algebraMap_mem E⟮x⟯ (⟨y, hy⟩ : E)
  · rw [mem_restrictScalars]
    exact mem_adjoin_simple_self E x
  · change finrank ℚ E⟮x⟯ ≤ _
    have : Module.Free E E⟮x⟯ := Module.Free.of_divisionRing E E⟮x⟯
    rw [← Module.finrank_mul_finrank ℚ E E⟮x⟯, adjoin.finrank hint, mul_comm]
    gcongr
    exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero E x hp.ne_zero hx)

theorem exists_finite_extension_containing_period_data {F : Type} [Field F] [NumberField F] (σ : F →+* ℂ) {ω β₀ : ℂ}
    {t n : ℤ} (hOmegaSq : ω ^ 2 = t * ω - n) (hβ₀ : IsAlgebraic ℚ β₀)
    (h12 : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω → τ (β₀ ^ 12) = β₀ ^ 12) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ finrank ℚ K ≤ 24 * finrank ℚ F ∧
      (∀ x, σ x ∈ K) ∧ ω ∈ K ∧ β₀ ∈ K := by
  let φ := σ.toRatAlgHom
  let e := (AlgEquiv.ofInjectiveField φ).toLinearEquiv
  let K₀ : IntermediateField ℚ ℂ := φ.fieldRange
  have hσ : ∀ x, σ x ∈ K₀ := fun x ↦ ⟨x, rfl⟩
  have : FiniteDimensional ℚ K₀ := LinearEquiv.finiteDimensional e
  have hK₀ : finrank ℚ K₀ = finrank ℚ F := e.finrank_eq.symm
  obtain ⟨K₁, fieldInst, hKOneProp, hKOneAux, hK₁⟩ := exists_field_extension_containing_root K₀
    (p := X ^ 2 - C (t : K₀) * X + C (n : K₀)) (x := ω) (by monicity!)
    (by simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
        push_cast [IntermediateField.algebraMap_apply]
        linear_combination hOmegaSq)
  have hNatDegree : (X ^ 2 - C (t : K₀) * X + C (n : K₀)).natDegree = 2 := by compute_degree!
  rw [hNatDegree] at hK₁
  have : NumberField K₁ := ⟨⟩
  obtain ⟨c, hc⟩ := RingHom.mem_range.1 (mem_range_of_fixed_by_aut (algebraMap K₁ ℂ)
    (hβ₀.pow 12) fun τ hτ ↦ by
      have hfix : ∀ y ∈ K₁, τ y = y := fun y hy ↦ by
        simpa using congrArg (fun g : K₁ →+* ℂ ↦ g ⟨y, hy⟩) hτ
      refine h12 τ (RingHom.ext fun x ↦ hfix _ (fieldInst (hσ x))) (hfix ω hKOneProp))
  obtain ⟨K, h1, algebraInst, towerInst, hK⟩ := exists_field_extension_containing_root K₁
    (p := X ^ 12 - C c) (x := β₀) (monic_X_pow_sub_C c (by norm_num))
    (by simp [← hc])
  rw [natDegree_X_pow_sub_C] at hK
  refine ⟨K, towerInst, by omega, fun x ↦ h1 (fieldInst (hσ x)), h1 hKOneProp, algebraInst⟩

end ArithmeticResults
