/- Reading edition
Uses a weight addition lemma for products with weighted submodules to show denominator
powers times Frobenius lifts of homogeneous multipliers lie in the prescribed product of
ideal and weight space.
-/

module
public import P.Arithmetic.T.TaylorSpanAndHomogeneousAnnihilator

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.IsSplitGadget
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.SplitGadget

private theorem mul_mem_submodule_mul_weight_at_most_of_le {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι : Type}
    (M : Submodule K (UniformCoordPolynomial K n ι)) {k₁ κ k₂ : ℝ} (hk : k₁ + κ ≤ k₂) {x y : UniformCoordPolynomial K n ι}
    (hx : x ∈ M * weightAtMost p (fun _ : ι => n) K 1 k₁) (hy : y ∈ weightAtMost p (fun _ : ι => n) K 1 κ) :
    x * y ∈ M * weightAtMost p (fun _ : ι => n) K 1 k₂ := by
  have hle : M * weightAtMost p (fun _ : ι => n) K 1 k₁ * weightAtMost p (fun _ : ι => n) K 1 κ ≤
      M * weightAtMost p (fun _ : ι => n) K 1 k₂ := by
    rw [mul_assoc]
    refine Submodule.mul_le.2 fun m hm z hz => Submodule.mul_mem_mul hm ?_
    exact (Submodule.mul_le.2 fun u hu v hv =>
      mem_weightAtMost_iff.2 fun b hb => (mem_weightAtMost_iff.1 (mul_mem_weightAtMost hu hv) b hb).trans hk) hz
  exact hle (Submodule.mul_mem_mul hx hy)

end ArithmeticCore.UniformSelection.IsSplitGadget

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.SplitGadget in
theorem ArithmeticCore.UniformSelection.IsSplitGadget.homogeneous_multiplier_membership : ArithmeticCore.UniformSelection.IsSplitGadget.HomogeneousAnnihilatorExists := by
  intro s n k θ a κ hExists p _ hParamBound K _ _ _ α β _ _ den num σ _ _ e M E k₁ k₂ Q γ hn hcard hθ he hPAux hQNonneg hQ hγ hk hH
  classical
  have hInlInj : Function.Injective fun x : σ => (Sum.inl (e x) : α ⊕ β) := Sum.inl_injective.comp he
  have h1 : ∀ _ : σ, 1 ≤ n := fun _ => hn
  have hsum : ∑ _l : σ, (n - 1) ≤ s * (n - 1) := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hcard
  have hγ' : ((a + θ : ℕ) : ℝ) * γ ≤ (((a + θ) * k : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hγ (Nat.cast_nonneg _)
  obtain ⟨h₀, δ, hh₀, hhom, hδ, hAux⟩ := hExists p hParamBound K σ (fun _ => n) (Q ^ (a + θ)) ((a + θ : ℕ) * γ) h1 hsum
    (pow_ne_zero _ hQNonneg) (weightedHomog_pow_mem hQ _) hγ'
  have hMem : wittFrobeniusSubstitution p (fun _ : σ => n) K h₀ ∈ exactWeight p (fun _ : σ => n) K 1 δ := homogeneous_lift_exactWeight h1 hhom
  have hG := mem_span_derivative_products (weightedHomog_pow_mem hQ _) hMem hAux
  obtain ⟨s₀⟩ := ‹Nonempty σ›
  set B := wittFrobeniusSubstitution p (fun _ : σ => n) K (X s₀ ^ (κ - δ)) with hBDef
  have hB : B ∈ weightAtMost p (fun _ : σ => n) K 1 (κ - δ : ℕ) :=
    mem_weightAtMost_iff.2 fun b hb => (mem_exactWeight_iff.1 (homogeneous_lift_exactWeight h1 (isHomogeneous_X_pow s₀ (κ - δ))) b hb).le
  have hKappaEq : ((κ - δ : ℕ) : ℝ) + δ = κ := by rw [← Nat.cast_add, Nat.sub_add_cancel hδ]
  have hTwiceLe : (2 * ((s * (n - 1) : ℕ) : ℝ)) ≤ (θ : ℝ) - 1 := by
    have h2 : ((2 * (s * (n - 1)) + 1 : ℕ) : ℝ) ≤ θ := by
      exact_mod_cast (show 2 * (s * (n - 1)) + 1 ≤ θ by rw [← mul_assoc]; exact hθ)
    push_cast at h2 ⊢
    linarith
  let Φ : UniformCoordPolynomial K n σ →ₗ[K] UniformCoordPolynomial K n (α ⊕ β) :=
    (LinearMap.mulLeft K (denominatorFrobeniusPower p K n (β := β) den ^ E)).comp
      ((pull p K n fun x : σ => (Sum.inl (e x) : α ⊕ β)).toLinearMap.comp (LinearMap.mulLeft K B))
  have hΦ : Φ (wittFrobeniusSubstitution p (fun _ : σ => n) K h₀) ∈ M * weightAtMost p _ K 1 (k₂ : ℝ) := by
    refine (Submodule.span_le (p := (M * weightAtMost p _ K 1 (k₂ : ℝ)).comap Φ)).2 ?_ hG
    rintro x ⟨I, hI, A, hA, rfl⟩
    have hVLe : indexWeight p 1 I ≤ (θ : ℝ) - 1 := by
      push_cast at hI hTwiceLe ⊢
      linarith
    have hBA : B * A ∈ weightAtMost p (fun _ : σ => n) K 1 κ := by
      have := mul_mem_weightAtMost hB hA
      rwa [hKappaEq] at this
    have hPApply := (hPAux _ hInlInj).1 1 κ (B * A) hBA
    have hk' : (k₁ : ℝ) + κ ≤ k₂ := by exact_mod_cast hk
    have hmem := mul_mem_submodule_mul_weight_at_most_of_le M hk' (hH I hVLe) hPApply
    show Φ (D p K I (Q ^ (a + θ)) * A) ∈ M * weightAtMost p _ K 1 (k₂ : ℝ)
    simp only [Φ, LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply]
    convert hmem using 1
    rw [map_mul, map_mul, map_mul]
    ring
  refine ⟨X s₀ ^ (κ - δ) * h₀, mul_ne_zero (pow_ne_zero _ (X_ne_zero s₀)) hh₀, ?_, ?_⟩
  · have := (isHomogeneous_X_pow s₀ (κ - δ)).mul hhom
    rwa [Nat.sub_add_cancel hδ] at this
  · rw [← (hPAux _ hInlInj).2.2.2.1, map_mul]
    exact hΦ
