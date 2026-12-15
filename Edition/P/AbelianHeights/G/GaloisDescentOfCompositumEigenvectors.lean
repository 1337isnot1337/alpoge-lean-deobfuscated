/- Reading edition
Combines automorphism lifting and fixed field descent to rescale a nonzero common
eigenvector by a nonzero scalar into the original field image.
-/

module
public import P.AbelianHeights.T.TopFormDescentAndHeightCriteria

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

variable {K L E E' : Type} [Field K] [Field L] [Algebra K L] [Field E] [Algebra K E] [Field E']
  [Algebra L E']

private theorem compositum_aut_ext {φ : E →+* E'}
    (hφ : IsCompositum2 (algebraMap K L) (algebraMap K E) (algebraMap L E') φ)
    {Γ Δ : E' ≃+* E'} (h₁ : ∀ x, Γ (φ x) = Δ (φ x))
    (h₂ : ∀ a : L, Γ (algebraMap L E' a) = Δ (algebraMap L E' a)) : Γ = Δ := by
  have hle : Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φ) ≤
      (Γ : E' →+* E').eqLocusField (Δ : E' →+* E') := by
    rw [Subfield.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨x, rfl⟩)
    · exact h₂ a
    · exact h₁ x
  rw [hφ.2.2] at hle
  ext y
  exact hle (Subfield.mem_top y)

private theorem exists_base_aut_of_compositum_aut [FiniteDimensional K L]
    {φ : E →+* E'}
    (hφ : IsCompositum2 (algebraMap K L) (algebraMap K E) (algebraMap L E') φ)
    {Γ : E' ≃+* E'} (hΓ : fixesImagePreservesScalars (L := L) φ Γ) :
    ∃ γ : L ≃ₐ[K] L, ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a) := by
  choose σ hσ using hΓ.2
  have inj := (algebraMap L E').injective
  let f : L →ₐ[K] L :=
    { toFun := σ
      map_one' := inj (by rw [hσ, map_one, map_one])
      map_mul' := fun x y => inj (by rw [hσ, map_mul, map_mul, map_mul, hσ, hσ])
      map_zero' := inj (by rw [hσ, map_zero, map_zero])
      map_add' := fun x y => inj (by rw [hσ, map_add, map_add, map_add, hσ, hσ])
      commutes' := fun k => inj (by
        have hk : φ (algebraMap K E k) = algebraMap L E' (algebraMap K L k) :=
          RingHom.congr_fun hφ.1 k
        change algebraMap L E' (σ (algebraMap K L k)) = _
        rw [hσ, ← hk, hΓ.1]) }
  refine ⟨AlgEquiv.ofBijective f (Algebra.IsAlgebraic.algHom_bijective f), fun a => ?_⟩
  exact (hσ a).symm

theorem eigenvector_descent_of_lift_and_fixed : eigenvectorDescentOfLiftAndFixedField := by
  intro hAux hLemma K L E E' _ _ _ _ _ _ _ _ _ φ hφ e he H
  choose Γ hGammaFix hCocycle2 using fun γ : L ≃ₐ[K] L => hAux K L E E' φ hφ γ
  have hconj : ∀ γ, fixesImagePreservesScalars (L := L) φ (Γ γ) := fun γ =>
    ⟨hGammaFix γ, fun a => ⟨γ a, (hCocycle2 γ a).symm⟩⟩
  choose κ hκ using fun γ => H (Γ γ) (hconj γ)
  have hKappaNe : ∀ γ, κ γ ≠ 0 := by
    intro γ h0
    have h := hκ γ
    rw [h0, map_zero, zero_mul, map_eq_zero_iff _ (Γ γ).injective] at h
    exact he h
  have hmul : ∀ γ δ, Γ (γ * δ) = (Γ δ).trans (Γ γ) := fun γ δ =>
    compositum_aut_ext hφ (fun x => by simp [hGammaFix])
      (fun a => by simp [hCocycle2, AlgEquiv.mul_apply])
  let f : (L ≃ₐ[K] L) → Lˣ := fun γ => Units.mk0 (κ γ) (hKappaNe γ)
  have hf : groupCohomology.IsMulCocycle₁ f := by
    intro γ δ
    apply Units.ext
    simp only [f, AlgEquiv.smul_units_def, Units.val_mul, Units.coe_map, Units.val_mk0,
      MonoidHom.coe_coe]
    apply (algebraMap L E').injective
    apply mul_right_cancel₀ he
    rw [← hκ, hmul, RingEquiv.trans_apply, hκ, map_mul, hCocycle2, hκ, map_mul, mul_assoc]
  obtain ⟨β, hβ⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f hf
  have hβ' : ∀ γ : L ≃ₐ[K] L, γ (β : L) = κ γ * β := by
    intro γ
    have h := congrArg Units.val (hβ γ)
    simp only [f, AlgEquiv.smul_units_def, Units.val_div_eq_div_val, Units.coe_map,
      MonoidHom.coe_coe, Units.val_mk0] at h
    rwa [div_eq_iff β.ne_zero] at h
  refine ⟨(β : L)⁻¹, inv_ne_zero β.ne_zero, hLemma K L E E' φ hφ _ ?_⟩
  intro Δ hΔ
  obtain ⟨γ, hγ⟩ := exists_base_aut_of_compositum_aut hφ hΔ
  have hDeltaEq : Δ = Γ γ :=
    compositum_aut_ext hφ (fun x => by rw [hΔ.1, hGammaFix]) (fun a => by rw [hγ, hCocycle2])
  subst hDeltaEq
  rw [map_mul, hCocycle2, hκ, map_inv₀, hβ', ← mul_assoc, ← map_mul]
  congr 2
  rw [mul_inv, mul_comm (κ γ)⁻¹, mul_assoc, inv_mul_cancel₀ (hKappaNe γ), mul_one]

end ArithmeticCore.AbelianHeights2
