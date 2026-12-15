/- Reading edition
Expresses weighted combinations of logarithmic forms in normalized chart coordinates using
ordinary or logarithmic derivatives according to the chart’s designated indices.
-/

module
public import P.Consequences.L.LogCotangentSpecializationStatements
public import P.Consequences.L.LogFormSpecialisationContradiction

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.SimultaneousNonintegrality
open MvPolynomial

theorem weighted_forms_normalized_chart_eq {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (hρ : Homogeneous2 ρ) (ω : importedLogForms ρ) {E C : Type} [Field E] [CharZero E] [Field C] [CharZero C] [Algebra k E]
    [Algebra E C] [Algebra k C] [IsScalarTower k E C] {N p : ℕ} (n : Fin N → ℕ) (o : Fin N → Fin (r + 1))
    (y : Fin N × Fin (r + 1) → C) (lam : Fin p → Fin ω.g → E) (w : Derivation E C C → Fin p → C)
    (hy : ∀ j, 0 < n j ∧ ω.InChart2 (o j) (fun l => y (j, l)) ∧
      ∀ (D : Derivation E C C) i, ∑ a, lam i a • ω.value2 a (o j) (fun l => y (j, l)) D = n j • w D i)
    (K₀ : IntermediateField ℚ C) (hE : ∀ e : E, IsAlgebraic ℚ (algebraMap E C e))
    (h : Fin p → Derivation ℚ K₀ K₀ → K₀)
    (hDerivAgree : ∀ (Δ : Derivation E C C) (D : Derivation ℚ K₀ K₀), (∀ t : K₀, Δ (t : C) = (D t : C)) →
      ∀ i, w Δ i = (h i D : C))
    (j : Fin N) (b : Fin (r + 1)) (hb : y (j, b) ≠ 0) (hx : ∀ l, y (j, l) / y (j, b) ∈ K₀)
    (D : Derivation ℚ K₀ K₀) (i : Fin p) :
    (h i D : C) = (n j : C)⁻¹ * ∑ l, (∑ a, algebraMap E C (lam i a) *
      aeval (fun m => y (j, m) / y (j, b)) (ω.c a b l)) *
        (if l ∈ ω.Λ b then (D ⟨_, hx l⟩ : C) / (y (j, l) / y (j, b)) else (D ⟨_, hx l⟩ : C)) := by
  obtain ⟨Δ, hΔ⟩ := NoNumberFieldSpecialisation.exists_derivation_extension4 K₀ hE D
  have hn : (n j : C) ≠ 0 := Nat.cast_ne_zero.2 (hy j).1.ne'
  have h1 := (hy j).2.2 Δ i
  rw [nsmul_eq_mul] at h1
  have h2 : ∀ a, ω.value2 a (o j) (fun l => y (j, l)) Δ = ∑ l, aeval (fun m => y (j, m) / y (j, b)) (ω.c a b l) *
      (if l ∈ ω.Λ b then Δ (y (j, l) / y (j, b)) / (y (j, l) / y (j, b)) else Δ (y (j, l) / y (j, b))) := by
    intro a
    simpa [Derivation.coe_restrictScalars] using
      importedLogForms.value_eq_sum_chart_derivatives hρ (hy j).2.1 hb a (Δ.restrictScalars k)
  rw [eq_inv_mul_iff_mul_eq₀ hn, ← hDerivAgree Δ D hΔ i, ← h1]
  simp only [← hΔ, Algebra.smul_def, h2, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring

end ArithmeticResults.LogCotangent2.SimultaneousNonintegrality
