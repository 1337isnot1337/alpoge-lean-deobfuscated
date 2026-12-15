/- Reading edition
Transports modular approximation through bounded disagreement, renaming, surjective
additive maps, invertible coordinate operations and their inverses, and restriction to a
subfamily.
-/

import P.Arithmetic.W.WittCoordinateLaws

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace ArithmeticCore.E.CoordIndex
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm

theorem prob_or_le_add2 (A B : SampleDomain → Prop) : prob (fun ω => A ω ∨ B ω) ≤ prob A + prob B := by
  show pairConsistencyIndicator.real {ω | A ω ∨ B ω} ≤ pairConsistencyIndicator.real {ω | A ω} + pairConsistencyIndicator.real {ω | B ω}
  exact (measureReal_mono (fun ω h => h : {ω | A ω ∨ B ω} ⊆ {ω | A ω} ∪ {ω | B ω})).trans
    (measureReal_union_le _ _)

theorem hComparison6 : modApproxTransferByDisagreement := by
  intro σ _ _ q _ Z Z' E p π h hDataZ
  refine ⟨h.1, ?_⟩
  refine (ModularEquidistribution.prob_mono (B := fun ω => (∃ α, E α ω ≠ (Z α ω : ZMod q)) ∨ ∃ α,
      Z α ω ≠ Z' α ω)
    fun ω hω => ?_).trans ((prob_or_le_add2 _ _).trans (add_le_add h.2 hDataZ))
  obtain ⟨α, hα⟩ := hω
  by_cases hz : Z α ω = Z' α ω
  · exact Or.inl ⟨α, by rw [hz]; exact hα⟩
  · exact Or.inr ⟨α, hz⟩

theorem hFib : modApproxRenaming := by
  intro σ _ _ q _ Z E p h hl g
  have hA : Loc fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q) :=
    (h.1.1.pair2 (PrimeCoordinates.Loc.stack hl)).comp
      (fun x : (σ → ZMod q) × (σ → ℤ) => ∃ α, x.1 α ≠ (x.2 α : ZMod q))
  exact ⟨h.1.rename2 g, (PrimeCoordinates.prob_rename g hA).le.trans h.2⟩

theorem hMain8 : modApproxSurjectiveAdditiveMap := by
  intro σ τ _ _ _ _ q _ Z E p Y Φ h hs hDataZ
  refine ⟨h.1.comp (PrimeCoordinates.uniform_fibers_surjective_add_hom Φ hs), ?_⟩
  refine (ModularEquidistribution.prob_mono fun ω hω => ?_).trans h.2
  by_contra hcon
  have e : (fun α => E α ω) = fun α => (Z α ω : ZMod q) :=
    funext fun α => by_contra fun hNonzero => hcon ⟨α, hNonzero⟩
  obtain ⟨β, hβ⟩ := hω
  exact hβ (congrFun ((congrArg Φ e).trans (hDataZ ω)) β)

theorem mod_approx_transvection : modApproxCoordinateUpdate := by
  intro σ _ _ q _ Z E p α γ β χ h hNonzero hu
  have hDataZ : ∀ ω, ModularEquidistribution.rowOp α γ (β : ZMod q) (χ : ZMod q) (fun δ => (Z δ ω : ZMod q)) =
      fun δ => (transvectionElem Z α γ β χ δ ω : ZMod q) := by
    intro ω
    funext δ
    by_cases hδ : δ = α
    · subst hδ
      simp [ModularEquidistribution.rowOp, transvectionElem]
    · simp [ModularEquidistribution.rowOp, transvectionElem, Function.update_apply, hδ]
  have H := hMain8 q Z E p (transvectionElem Z α γ β χ) _ h (ModularEquidistribution.rowOp_surjective hNonzero hu _) hDataZ
  have hE : (Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω) =
      fun δ ω => ModularEquidistribution.rowOp α γ (β : ZMod q) (χ : ZMod q) (fun δ' => E δ' ω) δ := by
    funext δ ω
    by_cases hδ : δ = α
    · subst hδ
      simp [ModularEquidistribution.rowOp]
    · simp [ModularEquidistribution.rowOp, Function.update_apply, hδ]
  rw [hE]
  exact H

theorem mod_approx_transvection_inverse : modApproxCoordinateUpdateInverse := by
  intro σ _ _ q _ Z E' p α γ β χ hNonzero hu h
  obtain ⟨b', hb'⟩ := hu.exists_right_inv
  have hbUnit : IsUnit b' := isUnit_iff_exists_inv.2 ⟨(β : ZMod q), by rw [mul_comm]; exact hb'⟩
  have hDataZ : ∀ ω, ModularEquidistribution.rowOp α γ b' (-(b' * (χ : ZMod q)))
      (fun δ => (transvectionElem Z α γ β χ δ ω : ZMod q)) =
      fun δ => (Z δ ω : ZMod q) := by
    intro ω
    funext δ
    by_cases hδ : δ = α
    · subst hδ
      simp [ModularEquidistribution.rowOp, transvectionElem, Function.update_apply, hNonzero.symm]
      linear_combination (Z δ ω : ZMod q) * hb'
    · simp [ModularEquidistribution.rowOp, transvectionElem, Function.update_apply, hδ]
  refine ⟨fun δ ω => ModularEquidistribution.rowOp α γ b' (-(b' * (χ : ZMod q))) (fun δ' => E' δ' ω) δ,
    hMain8 q (transvectionElem Z α γ β χ) E' p Z _ h (ModularEquidistribution.rowOp_surjective hNonzero hbUnit _) hDataZ, ?_⟩
  funext δ ω
  by_cases hδ : δ = α
  · subst hδ
    simp [ModularEquidistribution.rowOp, Function.update_apply, hNonzero.symm]
    linear_combination ((χ : ZMod q) * E' γ ω - E' δ ω) * hb'
  · simp [ModularEquidistribution.rowOp, Function.update_apply, hδ]

theorem mod_approx_restrict2 : modApproxRestriction := by
  intro σ τ _ _ _ _ q _ Z E p h e
  let Φ : (σ → ZMod q) →+ (τ → ZMod q) := AddMonoidHom.mk' (fun x => x ∘ e) fun _ _ => rfl
  have hs : Function.Surjective Φ := fun y =>
    ⟨Function.extend e y 0, funext fun t => e.injective.extend_apply y 0 t⟩
  exact hMain8 q Z E p (Z ∘ e) Φ h hs fun ω => rfl

end ArithmeticCore.E.CoordIndex
