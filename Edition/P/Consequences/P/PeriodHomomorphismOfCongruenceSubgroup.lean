/- Reading edition
Builds a homomorphism from a subgroup of SL2(ℤ) to ℂ/Λ from period differences, and shows
a bounded count of distinct periods forces a small annihilating multiple.
-/

module
public import P.Consequences.M.ModularTranslateAndPeriodClassBounds

@[expose] public section

namespace ArithmeticResults

open StatementData Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace PeriodModularSymbolBound

variable (Φ : ℍ → ℂ) (Γ : Subgroup SL(2, ℤ)) (Λ : Submodule ℤ ℂ)

noncomputable def periodHom
    (hconst : ∀ γ ∈ Γ, ∀ τ τ' : ℍ, Φ (γ • τ) - Φ τ = Φ (γ • τ') - Φ τ') :
    Additive Γ →+ ℂ ⧸ Λ :=
  AddMonoidHom.mk' (fun g => Λ.mkQ (Φ (((Additive.toMul g : Γ) : SL(2, ℤ)) • I) - Φ I))
    (fun g h => by
      have key := hconst _ (Additive.toMul g).2 (((Additive.toMul h : Γ) : SL(2, ℤ)) • I) I
      rw [← map_add]
      congr 1
      simp only [toMul_add, Subgroup.coe_mul, mul_smul]
      linear_combination key)

theorem periodHom_apply
    (hconst : ∀ γ ∈ Γ, ∀ τ τ' : ℍ, Φ (γ • τ) - Φ τ = Φ (γ • τ') - Φ τ') (g : Γ) :
    periodHom Φ Γ Λ hconst (Additive.ofMul g) = Λ.mkQ (Φ ((g : SL(2, ℤ)) • I) - Φ I) :=
  rfl

theorem exists_torsion_multiple_of_period
    (hconst : ∀ γ ∈ Γ, ∀ τ τ' : ℍ, Φ (γ • τ) - Φ τ = Φ (γ • τ') - Φ τ') (B : ℝ)
    (hCount : ∀ (t : ℕ) (δ : Fin t → SL(2, ℤ)), (∀ i, δ i ∈ Γ) →
      (∀ i j, Φ (δ i • I) - Φ (δ j • I) ∈ Λ → i = j) → (t : ℝ) ≤ B) :
    ∃ t : ℕ, 1 ≤ t ∧ (t : ℝ) ≤ B ∧ ∀ γ ∈ Γ, ∀ τ : ℍ, (t : ℂ) * (Φ (γ • τ) - Φ τ) ∈ Λ := by
  set χ := periodHom Φ Γ Λ hconst
  set H := χ.range
  have hfin : ∀ s : Finset (ℂ ⧸ Λ), (s : Set (ℂ ⧸ Λ)) ⊆ (H : Set (ℂ ⧸ Λ)) → (s.card : ℝ) ≤ B := by
    intro s hs
    have hpre : ∀ x : s, ∃ g : Γ, χ (Additive.ofMul g) = x := by
      intro x
      obtain ⟨g, hg⟩ := hs x.2
      exact ⟨Additive.toMul g, hg⟩
    choose g hg using hpre
    refine hCount s.card (fun i => (g (s.equivFin.symm i) : SL(2, ℤ))) (fun i => (g _).2) ?_
    intro i j hij
    have h0 : Λ.mkQ (Φ ((g (s.equivFin.symm i) : SL(2, ℤ)) • I) -
        Φ ((g (s.equivFin.symm j) : SL(2, ℤ)) • I)) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hij
    have hsub : χ (Additive.ofMul (g (s.equivFin.symm i))) -
        χ (Additive.ofMul (g (s.equivFin.symm j))) = 0 := by
      rw [periodHom_apply, periodHom_apply, ← map_sub, ← h0]
      congr 1
      ring
    rw [hg, hg, sub_eq_zero] at hsub
    exact s.equivFin.symm.injective (Subtype.ext hsub)
  have hFinite28 : (H : Set (ℂ ⧸ Λ)).Finite := by
    by_contra hinf
    obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (⌈B⌉₊ + 1)
    have h1 := hfin s hs
    rw [hcard] at h1
    push_cast at h1
    linarith [Nat.le_ceil B]
  have : Finite H := hFinite28.to_subtype
  refine ⟨Nat.card H, Nat.card_pos, ?_, ?_⟩
  · rw [show Nat.card H = Nat.card (H : Set (ℂ ⧸ Λ)) from rfl,
      Nat.card_eq_card_finite_toFinset hFinite28]
    exact hfin _ (by simp)
  · intro γ hγ τ
    rw [hconst γ hγ τ I, ← nsmul_eq_mul, ← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply,
      map_nsmul]
    have hmem : χ (Additive.ofMul ⟨γ, hγ⟩) ∈ H := AddMonoidHom.mem_range.mpr ⟨_, rfl⟩
    have hVanish2 := congrArg Subtype.val (card_nsmul_eq_zero' (G := H) (x := ⟨_, hmem⟩))
    rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero] at hVanish2
    exact hVanish2

end PeriodModularSymbolBound

theorem period_modular_symbol_bound : PeriodModularSymbolBound := by
  intro hClassBound2 hScaleExists hEichler2
  obtain ⟨C, hC⟩ := hClassBound2
  refine ⟨60 * C, ?_⟩
  intro W L M f a hΔ hL hM hIntegralScale hCoeffs2
  obtain ⟨m, hm1, hmLower, hm⟩ := hScaleExists W M f a hM hIntegralScale hCoeffs2
  have hconst := (hEichler2 M f a hM hCoeffs2).2.2.1
  obtain ⟨t, htLower, hSumLe2, ht⟩ := PeriodModularSymbolBound.exists_torsion_multiple_of_period (eichlerIntegral a) (Gamma1 M) L.lattice
    (fun γ hγ => hconst γ (Gamma1_in_Gamma0 M hγ)) (C * log (2 * M))
    (fun t δ hδ hinj => hC W L M M f a hΔ hL hM dvd_rfl hIntegralScale hCoeffs2 t δ hδ hinj)
  refine ⟨m * t, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_, ?_⟩
  · have hm' : (m : ℝ) ≤ 60 := by exact_mod_cast hmLower
    have hPos12 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    push_cast
    nlinarith
  · intro γ hγ τ
    obtain ⟨γ', hγ', h⟩ := hm γ hγ
    have key := ht γ' hγ' τ
    rw [← h] at key
    push_cast
    convert key using 1
    ring

end ArithmeticResults
