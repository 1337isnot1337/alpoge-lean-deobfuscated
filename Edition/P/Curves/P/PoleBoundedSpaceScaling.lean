/- Reading edition
The pole space of order m for ψ is finite dimensional. Each transcendental φ in it
satisfies [K : k(φ)] ≤ m [K : k(ψ)], with equality for φ = ψᵐ when m is positive.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace pole_space_finite_proof

open Module IntermediateField

theorem le_of_forall_nat_mul_le_add (a b c : ℤ) (h : ∀ l : ℕ, (l : ℤ) * a ≤ l * b + c) : a ≤ b := by
  by_contra hab
  rw [not_le] at hab
  have hl := h (c.toNat + 1)
  have hc : c ≤ (c.toNat : ℤ) := Int.self_le_toNat c
  push_cast at hl
  nlinarith

section
variable {k K : Type} [Field k] [PerfectField k] [Field K] [Algebra k K]

theorem max_one_pow {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (a : Γ) (m : ℕ) :
    max 1 (a ^ m) = (max 1 a) ^ m := by
  rcases le_total 1 a with h | h
  · rw [max_eq_right h, max_eq_right (one_le_pow₀ h)]
  · rw [max_eq_left h, one_pow, max_eq_left (pow_le_one₀ zero_le h)]

theorem mono (hIntegralClosure2 : IntegralClosureChartProperties) (hFunctionField3 : IsOneVariableFunctionField k K) {ψ : K} (hψ : Transcendental k ψ)
    {m M : ℕ} (h : m ≤ M) : polePowerSpace k ψ m ≤ polePowerSpace k ψ M := by
  have hs := (hIntegralClosure2 k K hFunctionField3 ψ hψ).2.2.2.1
  intro f hf
  rw [hs] at hf ⊢
  intro W hW
  exact (hf W hW).trans (pow_le_pow_right₀ (le_max_left _ _) h)

theorem comp (hIntegralClosure2 : IntegralClosureChartProperties) (hFunctionField3 : IsOneVariableFunctionField k K) {ψ φ : K} (hψ : Transcendental k ψ)
    (hφ : Transcendental k φ) {m : ℕ} (hm : φ ∈ polePowerSpace k ψ m) (l : ℕ) :
    polePowerSpace k φ l ≤ polePowerSpace k ψ (m * l) := by
  have hs := (hIntegralClosure2 k K hFunctionField3 ψ hψ).2.2.2.1
  have ht := (hIntegralClosure2 k K hFunctionField3 φ hφ).2.2.2.1
  rw [hs] at hm
  intro f hf
  rw [ht] at hf
  rw [hs]
  intro W hW
  refine (hf W hW).trans ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ zero_le (max_le (one_le_pow₀ (le_max_left _ _)) (hm W hW)) l

theorem poleBoundedSpace_pow (hIntegralClosure2 : IntegralClosureChartProperties) (hFunctionField3 : IsOneVariableFunctionField k K) {ψ : K} (hψ : Transcendental k ψ)
    {m : ℕ} (hm : 0 < m) (l : ℕ) : polePowerSpace k (ψ ^ m) l = polePowerSpace k ψ (m * l) := by
  have hs := (hIntegralClosure2 k K hFunctionField3 ψ hψ).2.2.2.1
  have ht := (hIntegralClosure2 k K hFunctionField3 (ψ ^ m) (hψ.pow hm)).2.2.2.1
  ext f
  rw [hs, ht]
  refine forall_congr' fun W => imp_congr_right fun _ => ?_
  rw [map_pow, max_one_pow, pow_mul]

theorem fin (e : FieldArithmeticInputs) (hsep : SeparatingDifferentialBasis) (hIntegralClosure2 : IntegralClosureChartProperties) (hFunctionField3 : IsOneVariableFunctionField k K) {ψ : K}
    (hψ : Transcendental k ψ) (m : ℕ) : FiniteDimensional k (polePowerSpace k ψ m) := by
  have : FiniteDimensional k⟮ψ⟯ K := (hsep k K hFunctionField3).1 ψ hψ
  obtain ⟨c, hc⟩ := e.slope k K ψ hψ this
  have hd : 0 < finrank k⟮ψ⟯ K := Module.finrank_pos
  set M := c.toNat + m + 1 with hM
  have h1 := hc M
  rw [abs_le] at h1
  have hc' : c ≤ (c.toNat : ℤ) := Int.self_le_toNat c
  have hpos : 0 < finrank k (polePowerSpace k ψ M) := by
    have hd' : (1 : ℤ) ≤ finrank k⟮ψ⟯ K := by exact_mod_cast hd
    have : (0 : ℤ) < finrank k (polePowerSpace k ψ M) := by
      push_cast [hM] at h1
      nlinarith
    exact_mod_cast this
  have := Module.finite_of_finrank_pos hpos
  exact Submodule.finiteDimensional_of_le (mono hIntegralClosure2 hFunctionField3 hψ (by omega : m ≤ M))

end

theorem poleDegreeBounds_holds : PoleDegreeBoundsOfStandardCharts := by
  intro e hsep hIntegralClosure2 k K _ _ _ _ hFunctionField3 ψ m hψ
  have hFinDim : FiniteDimensional k⟮ψ⟯ K := (hsep k K hFunctionField3).1 ψ hψ
  obtain ⟨c, hc⟩ := e.slope k K ψ hψ hFinDim
  refine ⟨fin e hsep hIntegralClosure2 hFunctionField3 hψ m, fun hm => ?_, fun φ hPhi hφ => ?_⟩
  · have hPowSep := hψ.pow hm
    have : FiniteDimensional k⟮ψ ^ m⟯ K := (hsep k K hFunctionField3).1 _ hPowSep
    obtain ⟨c', hc'⟩ := e.slope k K _ hPowSep this
    have key : ∀ l : ℕ, |((finrank k⟮ψ ^ m⟯ K : ℤ) - m * finrank k⟮ψ⟯ K) * l| ≤ c + c' := by
      intro l
      have h1 := hc (m * l)
      have h2 := hc' l
      rw [poleBoundedSpace_pow hIntegralClosure2 hFunctionField3 hψ hm l] at h2
      rw [abs_le] at h1 h2 ⊢
      push_cast at h1 h2
      constructor <;> nlinarith
    have a1 := le_of_forall_nat_mul_le_add (finrank k⟮ψ ^ m⟯ K) (m * finrank k⟮ψ⟯ K) (c + c')
      (fun l => by have := abs_le.mp (key l); nlinarith)
    have a2 := le_of_forall_nat_mul_le_add (m * finrank k⟮ψ⟯ K) (finrank k⟮ψ ^ m⟯ K) (c + c')
      (fun l => by have := abs_le.mp (key l); nlinarith)
    exact_mod_cast le_antisymm a1 a2
  · have : FiniteDimensional k⟮φ⟯ K := (hsep k K hFunctionField3).1 φ hφ
    obtain ⟨c', hc'⟩ := e.slope k K φ hφ this
    have a := le_of_forall_nat_mul_le_add (finrank k⟮φ⟯ K) (m * finrank k⟮ψ⟯ K) (c + c') (by
      intro l
      have := fin e hsep hIntegralClosure2 hFunctionField3 hψ (m * l)
      have h0 : finrank k (polePowerSpace k φ l) ≤ finrank k (polePowerSpace k ψ (m * l)) :=
        Submodule.finrank_mono (comp hIntegralClosure2 hFunctionField3 hψ hφ hPhi l)
      have hFinrankLe : (finrank k (polePowerSpace k φ l) : ℤ) ≤ finrank k (polePowerSpace k ψ (m * l)) := by
        exact_mod_cast h0
      have h1 := hc (m * l)
      have h2 := hc' l
      rw [abs_le] at h1 h2
      push_cast at h1 h2
      nlinarith)
    exact_mod_cast a

end pole_space_finite_proof

theorem pole_space_finite_proof : PoleDegreeBoundsOfStandardCharts := pole_space_finite_proof.poleDegreeBounds_holds

end ArithmeticCore.SmoothCurveData
