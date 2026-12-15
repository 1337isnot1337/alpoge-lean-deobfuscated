/- Reading edition
Uses an evaluation functional to show pluriform powers are injective and vanish only at
zero, then proves independence of power ratios is preserved under base change to the
larger field.
-/

import P.Arithmetic.L.LocalRingsOfAffineCharts
import P.Arithmetic.P.PluriformProofDependencyGraph

noncomputable section

namespace ArithmeticCore.PluriformRegularity

open ArithmeticCore.V.SchemeSetting2

namespace independent_ratios_base_change

variable {L K : Type} [Field L] [CharZero L] [Field K] [Algebra L K]

theorem exists_linear_left_inverse_power (hD : DifferentialBasisAndEvaluation) (p m : ℕ) (τ : Fin p → K)
    (hτ : AlgebraicIndependent L τ) :
    ∃ ev : PluriForm2 L K p m →ₗ[K] K, ∀ f, ev (scaledWedgePower L m τ f) = f := by
  obtain ⟨D, hD1⟩ := (hD L K p).1 τ hτ
  obtain ⟨ev, hEval85⟩ := (hD L K p).2.2 m D
  refine ⟨ev, fun f => ?_⟩
  have h1 : jacobianDet7 D τ = 1 := by
    have : (Matrix.of fun a i => D a (τ i)) = 1 := by
      ext a i
      simp [hD1, Matrix.one_apply]
    simp [jacobianDet7, this]
  simp [scaledWedgePower, map_smul, hEval85, h1]

theorem power_inj (hD : DifferentialBasisAndEvaluation) {p m : ℕ} {τ : Fin p → K}
    (hτ : AlgebraicIndependent L τ) {f g : K} : scaledWedgePower L m τ f = scaledWedgePower L m τ g ↔ f = g := by
  obtain ⟨ev, hEval85⟩ := exists_linear_left_inverse_power hD p m τ hτ
  exact ⟨fun h => by simpa [hEval85] using congrArg ev h, fun h => h ▸ rfl⟩

theorem power_ne_zero_iff (hD : DifferentialBasisAndEvaluation) {p m : ℕ} {τ : Fin p → K}
    (hτ : AlgebraicIndependent L τ) {f : K} : scaledWedgePower L m τ f ≠ 0 ↔ f ≠ 0 := by
  have h0 : (0 : PluriForm2 L K p m) = scaledWedgePower L m τ 0 := by simp [scaledWedgePower]
  rw [h0, Ne, Ne, power_inj hD hτ]

omit [CharZero L] in
theorem smul_power_eq_power_mul {p m : ℕ} (τ : Fin p → K) (g f : K) :
    g • scaledWedgePower L m τ f = scaledWedgePower L m τ (g * f) := by
  simp [scaledWedgePower, smul_smul]

end independent_ratios_base_change

open independent_ratios_base_change in
theorem independent_ratios_base_change : RatiosBaseChangeStep := by
  intro hD L K _ _ _ _ E p m τ f hτ
  have hAlgIndep : AlgebraicIndependent L fun a => (τ a : K) :=
    hτ.map' (f := E.val) Subtype.val_injective
  constructor
  · rintro ⟨h0, g, hg, hgi⟩
    have hHeadNe3 : f 0 ≠ 0 := (power_ne_zero_iff hD hτ).1 h0
    have hrel : ∀ i, f i.succ = g i * f 0 := fun i => by
      rw [← power_inj hD hτ (m := m), ← smul_power_eq_power_mul]; exact hgi i
    refine ⟨(power_ne_zero_iff hD hAlgIndep).2 (by simpa using hHeadNe3), fun i => (g i : K),
      hg.map' (f := E.val) Subtype.val_injective, fun i => ?_⟩
    rw [smul_power_eq_power_mul, power_inj hD hAlgIndep, hrel i]
    simp
  · rintro ⟨h0, g, hg, hgi⟩
    have hHeadNe3 : (f 0 : K) ≠ 0 := (power_ne_zero_iff hD hAlgIndep).1 h0
    have hfZeroNe : f 0 ≠ 0 := fun h => hHeadNe3 (by simp [h])
    have hrel : ∀ i, (f i.succ : K) = g i * f 0 := fun i => by
      rw [← power_inj hD hAlgIndep (m := m), ← smul_power_eq_power_mul]; exact hgi i
    have hg' : (fun i => ((f i.succ / f 0 : E) : K)) = g := by
      funext i
      simp [hrel i, hHeadNe3]
    refine ⟨(power_ne_zero_iff hD hτ).2 hfZeroNe, fun i => f i.succ / f 0, ?_, fun i => ?_⟩
    · apply AlgebraicIndependent.of_comp E.val
      have hc : (E.val ∘ fun i => f i.succ / f 0) = g := hg'
      rw [hc]; exact hg
    · rw [smul_power_eq_power_mul, power_inj hD hτ, div_mul_cancel₀ _ hfZeroNe]

end ArithmeticCore.PluriformRegularity
