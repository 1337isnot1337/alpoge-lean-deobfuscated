/- Reading edition
Shows that weights of an element h with (ad h)³ = ad h take values in {−1, 0, 1} and
deduces that every root string through a nonzero root has length at most two.
-/

import Mathlib

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
noncomputable section
namespace PureShimura2.matrixSubring2
open LieAlgebra LieModule LieAlgebra.IsKilling

section
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L]
  {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]

theorem weight_eval_trichotomy (h : H) (h3 : ∀ y : L, ⁅(h : L), ⁅(h : L), ⁅(h : L), y⁆⁆⁆ = ⁅(h : L), y⁆)
    (γ : Weight ℂ H L) : γ h = -1 ∨ γ h = 0 ∨ γ h = 1 := by
  obtain ⟨x, hx, hx0⟩ := γ.exists_ne_zero
  have e := h3 x
  have hLie : ⁅(h : L), x⁆ = γ h • x := lie_eq_smul_of_mem_rootSpace (H := H) (α := γ) hx h
  simp only [hLie, lie_smul, smul_smul] at e
  have e1 := sub_eq_zero.mpr e
  rw [← sub_smul] at e1
  have e2 := (smul_eq_zero.mp e1).resolve_right hx0
  have hCubicZero : γ h * (γ h + 1) * (γ h - 1) = 0 := by linear_combination e2
  rcases mul_eq_zero.mp hCubicZero with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · exact Or.inr (Or.inl h2)
    · exact Or.inl (by linear_combination h2)
  · exact Or.inr (Or.inr (by linear_combination h1))

theorem zero_of_root_string_constraints (a b : ℂ) (ha : a = -1 ∨ a = 0 ∨ a = 1) (hb : b = -1 ∨ b = 0 ∨ b = 1)
    (h1 : 3 * a + b = -1 ∨ 3 * a + b = 0 ∨ 3 * a + b = 1)
    (h2 : 3 * a + 2 * b = -1 ∨ 3 * a + 2 * b = 0 ∨ 3 * a + 2 * b = 1) : a = 0 ∧ b = 0 := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> (try norm_num at h1) <;> (try norm_num at h2) <;> (try norm_num)

theorem mem_root_of_isNonZero (α : Weight ℂ H L) (hα : α.IsNonZero) : α ∈ H.root :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩

theorem chainLength_le_two (h : H) (h3 : ∀ y : L, ⁅(h : L), ⁅(h : L), ⁅(h : L), y⁆⁆⁆ = ⁅(h : L), y⁆)
    (hinj : ∀ z : L, (∀ y : L, ⁅z, ⁅(h : L), y⁆⁆ = 0) → z = 0)
    (α β : Weight ℂ H L) (hα : α.IsNonZero) : chainLength α β ≤ 2 := by
  by_contra hlt
  rw [not_le] at hlt
  have hChainLen : chainLength α (chainTop α β) = chainLength α β :=
    chainLength_of_eq_zsmul_add α β (chainTop α β) (chainTopCoeff α β : ℤ) (coe_chainTop α β)
  have hγt : chainTopCoeff α (chainTop α β) = 0 := by
    have := chainTopCoeff_of_eq_zsmul_add α β hα (chainTop α β) _ (coe_chainTop α β)
    omega
  have hChainTop : (chainTop α β) (coroot α) = (chainLength α β : ℂ) := by
    rw [apply_coroot_eq_cast' α (chainTop α β), hγt, hChainLen]
    push_cast; ring
  have hγ : (chainTop α β).IsNonZero := by
    intro hz
    have h0 : (chainTop α β) (coroot α) = 0 := congr_fun hz (coroot α)
    rw [h0] at hChainTop
    have : (chainLength α β : ℂ) = 0 := hChainTop.symm
    norm_cast at this
    omega
  let alphaRoot : H.root := ⟨α, mem_root_of_isNonZero α hα⟩
  let topRoot : H.root := ⟨chainTop α β, mem_root_of_isNonZero _ hγ⟩
  have e1 := (rootSystem H).algebraMap_pairingIn ℤ topRoot alphaRoot
  rw [rootSystem_pairing_apply, algebraMap_int_eq, eq_intCast] at e1
  have hpi : (rootSystem H).pairingIn ℤ topRoot alphaRoot = chainLength α β := by
    exact_mod_cast e1.trans hChainTop
  have hmem := (rootSystem H).pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed topRoot alphaRoot
  rw [hpi] at hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
  have hPairing : (rootSystem H).pairingIn ℤ topRoot alphaRoot = 3 := by rw [hpi]; omega
  letI : (rootSystem H).EmbeddedG2 := RootPairing.EmbeddedG2.ofPairingInThree (rootSystem H) topRoot alphaRoot hPairing
  have hRootVals : ∀ i : H.root, ((rootSystem H).root i) h = -1 ∨ ((rootSystem H).root i) h = 0 ∨
      ((rootSystem H).root i) h = 1 := fun i => weight_eval_trichotomy h h3 i.1
  have hCubicZero : ((rootSystem H).root (RootPairing.EmbeddedG2.threeShortAddLong (rootSystem H))) h =
      3 * ((rootSystem H).root (RootPairing.EmbeddedG2.short (rootSystem H))) h +
        ((rootSystem H).root (RootPairing.EmbeddedG2.long (rootSystem H))) h := by
    have := congrArg (fun f : Module.Dual ℂ H => f h)
      (RootPairing.EmbeddedG2.threeShortAddLongRoot_eq (rootSystem H))
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at this
    exact this
  have hRootVal : ((rootSystem H).root (RootPairing.EmbeddedG2.threeShortAddTwoLong (rootSystem H))) h =
      3 * ((rootSystem H).root (RootPairing.EmbeddedG2.short (rootSystem H))) h +
        2 * ((rootSystem H).root (RootPairing.EmbeddedG2.long (rootSystem H))) h := by
    have := congrArg (fun f : Module.Dual ℂ H => f h)
      (RootPairing.EmbeddedG2.threeShortAddTwoLongRoot_eq (rootSystem H))
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at this
    exact this
  have h1 := hRootVals (RootPairing.EmbeddedG2.threeShortAddLong (rootSystem H))
  have h2 := hRootVals (RootPairing.EmbeddedG2.threeShortAddTwoLong (rootSystem H))
  rw [hCubicZero] at h1
  rw [hRootVal] at h2
  obtain ⟨ha0, hRootZero⟩ := zero_of_root_string_constraints _ _ (hRootVals _) (hRootVals _) h1 h2
  have hSpanZero : ∀ x ∈ Submodule.span ℤ {RootPairing.EmbeddedG2.longRoot (rootSystem H),
      RootPairing.EmbeddedG2.shortRoot (rootSystem H)}, x h = 0 := by
    intro x hs
    induction hs using Submodule.span_induction with
    | mem y hy =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact hRootZero
      · exact ha0
    | zero => simp
    | add y w _ _ hy hw => simp [hy, hw]
    | smul n y _ hy => simp [hy]
  have hAllZero : ∀ x ∈ RootPairing.EmbeddedG2.allRoots (rootSystem H), x h = 0 := fun x hx =>
    hSpanZero x (RootPairing.EmbeddedG2.mem_span_of_mem_allRoots (rootSystem H) hx)
  have hAlphaZero : α h = 0 := ha0
  obtain ⟨z, hz, hzNeZero⟩ := α.exists_ne_zero
  apply hzNeZero
  apply hinj
  have key : ∀ (χ : H → ℂ), ∀ y ∈ genWeightSpace L χ, ⁅z, ⁅(h : L), y⁆⁆ = 0 := by
    intro χ y hy
    by_cases hχ : genWeightSpace L χ = ⊥
    · rw [hχ] at hy
      rw [(LieSubmodule.mem_bot y).mp hy]; simp
    let δ : Weight ℂ H L := ⟨χ, hχ⟩
    have hRootSmul : ⁅(h : L), y⁆ = χ h • y := lie_eq_smul_of_mem_rootSpace (H := H) (α := χ) hy h
    rw [hRootSmul, lie_smul]
    by_cases hNonzero26 : χ h = 0
    · rw [hNonzero26, zero_smul]
    have hδ : δ.IsNonZero := fun hz' => hNonzero26 (congr_fun hz' h)
    suffices hBracketZero : ⁅z, y⁆ = 0 by rw [hBracketZero, smul_zero]
    have hzy := lie_mem_genWeightSpace_of_mem_genWeightSpace hz hy
    by_cases hε : genWeightSpace L ((α : H → ℂ) + χ) = ⊥
    · rw [hε] at hzy; exact (LieSubmodule.mem_bot _).mp hzy
    exfalso
    let ε : Weight ℂ H L := ⟨(α : H → ℂ) + χ, hε⟩
    have hEpsNe : ε h ≠ 0 := by
      show (α : H → ℂ) h + χ h ≠ 0
      rw [hAlphaZero, zero_add]; exact hNonzero26
    have hε0 : ε.IsNonZero := fun hz' => hEpsNe (congr_fun hz' h)
    let deltaRoot : H.root := ⟨δ, mem_root_of_isNonZero δ hδ⟩
    let epsRoot : H.root := ⟨ε, mem_root_of_isNonZero ε hε0⟩
    have hnot : ∀ i : H.root, (i.1 : H → ℂ) h ≠ 0 →
        (rootSystem H).root i ∉ RootPairing.EmbeddedG2.allRoots (rootSystem H) :=
      fun i hi hm => hi (hAllZero _ hm)
    obtain ⟨⟨p1, -⟩, -⟩ := (RootPairing.EmbeddedG2.isOrthogonal_short_and_long (rootSystem H) (hnot deltaRoot hNonzero26))
    obtain ⟨⟨p2, -⟩, -⟩ := (RootPairing.EmbeddedG2.isOrthogonal_short_and_long (rootSystem H) (hnot epsRoot hEpsNe))
    have hDeltaZero : δ (coroot α) = 0 := p1
    have hEpsZero : ε (coroot α) = 0 := p2
    have hEpsSum : ε (coroot α) = α (coroot α) + δ (coroot α) := rfl
    rw [hEpsSum, hDeltaZero, root_apply_coroot hα] at hEpsZero
    norm_num at hEpsZero
  intro y
  have hy : y ∈ (⊤ : LieSubmodule ℂ H L) := LieSubmodule.mem_top y
  rw [← iSup_genWeightSpace_eq_top ℂ H L] at hy
  induction hy using LieSubmodule.iSup_induction' with
  | mem χ y hy => exact key χ y hy
  | zero => simp
  | add y₁ y₂ _ _ h₁ h₂ => rw [lie_add, lie_add, h₁, h₂, add_zero]

end

end PureShimura2.matrixSubring2
