/- Reading edition
Shows that a split linear decomposition multiplies dimensions by the index count, and
deduces that volume scales by r when section dimensions scale by r uniformly.
-/

import P.GeometricBounds.T.TowerVolumeArgumentCore

noncomputable section

open Filter Set Module

namespace ArithmeticCore.MilnorWood2.Core.VolumeScaling

theorem dim_eq_card_mul_dim_of_split {Y K : Type} [Fintype K] (B S : Set (Y → ℂ))
    (T X' : K → (Y → ℂ) →ₗ[ℂ] (Y → ℂ)) (hT : ∀ k, ∀ f ∈ B, T k f ∈ S) (hX : ∀ k, ∀ g ∈ S, X' k g ∈ B)
    (hSeparates : ∀ f ∈ Submodule.span ℂ B, (∀ k, T k f = 0) → f = 0)
    (hInjective23 : ∀ g : K → Y → ℂ, (∀ k, g k ∈ Submodule.span ℂ S) → ∑ k, X' k (g k) = 0 → ∀ k, g k = 0) :
    dim B = Fintype.card K * dim S := by
  classical
  unfold dim
  set spanB := Submodule.span ℂ B
  set spanS := Submodule.span ℂ S
  have hTs : ∀ k, ∀ f ∈ spanB, T k f ∈ spanS := by
    intro k f hf
    have hle : spanB.map (T k) ≤ spanS := by
      rw [Submodule.map_span]
      exact Submodule.span_mono (by rintro _ ⟨g, hg, rfl⟩; exact hT k g hg)
    exact hle ⟨f, hf, rfl⟩
  have hXs : ∀ k, ∀ g ∈ spanS, X' k g ∈ spanB := by
    intro k g hg
    have hle : spanS.map (X' k) ≤ spanB := by
      rw [Submodule.map_span]
      exact Submodule.span_mono (by rintro _ ⟨f, hf, rfl⟩; exact hX k f hf)
    exact hle ⟨g, hg, rfl⟩
  let Φ : spanB →ₗ[ℂ] (K → spanS) := LinearMap.pi fun k => (T k).restrict (hTs k)
  let Ψ : (K → spanS) →ₗ[ℂ] spanB := ∑ k, ((X' k).restrict (hXs k)).comp (LinearMap.proj k)
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    apply Subtype.ext
    refine hSeparates f f.2 fun k => ?_
    have := congrArg Subtype.val (congrFun hf k)
    simpa [Φ] using this
  have hΨ : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    funext k
    apply Subtype.ext
    have h1 : ∑ k, X' k (g k) = 0 := by
      have := congrArg Subtype.val hg
      simpa [Ψ, Submodule.coe_sum] using this
    exact hInjective23 (fun k => g k) (fun k => (g k).2) h1 k
  rcases isEmpty_or_nonempty K with hK | ⟨⟨k₀⟩⟩
  · have : Subsingleton spanB := hΦ.subsingleton
    rw [Module.finrank_zero_of_subsingleton, Fintype.card_eq_zero, zero_mul]
  by_cases hfin : Module.Finite ℂ spanS
  · have finiteDim : Module.Finite ℂ spanB := FiniteDimensional.of_injective Φ hΦ
    have hpi : finrank ℂ (K → spanS) = Fintype.card K * finrank ℂ spanS := by
      rw [Module.finrank_pi_fintype]; simp
    apply le_antisymm
    · rw [← hpi]; exact LinearMap.finrank_le_finrank_of_injective hΦ
    · rw [← hpi]; exact LinearMap.finrank_le_finrank_of_injective hΨ
  · rw [Module.finrank_of_not_finite hfin, mul_zero]
    apply Module.finrank_of_not_finite
    intro hB
    apply hfin
    let ι : spanS →ₗ[ℂ] spanB := (X' k₀).restrict (hXs k₀)
    have hι : Function.Injective ι := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro g hg
      apply Subtype.ext
      have hg' : X' k₀ g = 0 := by simpa [ι] using congrArg Subtype.val hg
      have hmem : ∀ k, (Pi.single k₀ (g : Y → ℂ) : K → Y → ℂ) k ∈ spanS := by
        intro k
        by_cases hk : k = k₀
        · subst hk; simp
        · simp [hk]
      have hsum : ∑ k, X' k ((Pi.single k₀ (g : Y → ℂ) : K → Y → ℂ) k) = 0 := by
        rw [Finset.sum_eq_single k₀]
        · simpa using hg'
        · intro k _ hk; simp [hk]
        · simp
      simpa using hInjective23 _ hmem hsum k₀
    exact FiniteDimensional.of_injective ι hι

private lemma limsup_const_mul {c : ℝ} (hc : 0 ≤ c) (u : ℝ → ℝ) :
    limsup (fun s => c * u s) atTop = c * limsup u atTop := by
  rcases hc.eq_or_lt with rfl | hc
  · simp
  rw [Filter.limsup_eq, Filter.limsup_eq, ← smul_eq_mul, ← Real.sInf_smul_of_nonneg hc.le]
  congr 1
  ext a
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne', Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  constructor
  · intro h
    filter_upwards [h] with s hs
    rw [smul_eq_mul]
    rw [le_inv_mul_iff₀ hc]
    exact hs
  · intro h
    filter_upwards [h] with s hs
    rw [smul_eq_mul, le_inv_mul_iff₀ hc] at hs
    exact hs

theorem volume_eq_mul_of_dim_eq_mul {X : Type} [TopologicalSpace X] {n : ℕ} (V V₀ : BranchedDomain X n) (r : ℕ)
    (φ : X → ℝ) (h : ∀ s ε : ℝ, dim (V.bergmanSpaceWithPotential (s • (φ + ε • V.α))) = r * dim (V₀.bergmanSpaceWithPotential (s • (φ + ε • V₀.α)))) :
    V.volume3 φ = r * V₀.volume3 φ := by
  unfold BranchedDomain.volume3
  rw [Real.mul_iInf_of_nonneg (Nat.cast_nonneg r)]
  congr 1
  funext ε
  rw [← limsup_const_mul (Nat.cast_nonneg r)]
  congr 1
  funext s
  rw [h s ε]
  push_cast
  ring

end ArithmeticCore.MilnorWood2.Core.VolumeScaling
