/- Reading edition
Shows that slashing a weight-two cusp form permutes its inverse coset translates and
preserves sums of any extended nonnegative real functional over them.
-/

module
public import P.Consequences.C.CuspFormMassAndPeriodBounds

@[expose] public section

namespace ArithmeticResults

open StatementData Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

theorem slash_inv_coset_rep_slash {M : ℕ} (f : CuspForm (Gamma0 M) 2) (σ : SL(2, ℤ) ⧸ Gamma0 M)
    (γ : SL(2, ℤ)) :
    ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ∣[(2 : ℤ)] γ = (f : ℍ → ℂ) ∣[(2 : ℤ)] ((γ⁻¹ • σ).out)⁻¹ := by
  have hσ : γ⁻¹ • σ = (QuotientGroup.mk (γ⁻¹ * σ.out) : SL(2, ℤ) ⧸ Gamma0 M) := by
    conv_lhs => rw [← QuotientGroup.out_eq' σ]
    rfl
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (Gamma0 M) (γ⁻¹ * σ.out)
  have hinv : (f : ℍ → ℂ) ∣[(2 : ℤ)] ((h : SL(2, ℤ))⁻¹) = f := by
    rw [ModularForm.SL_slash]
    exact SlashInvariantForm.slash_action_eqn f _ (Subgroup.mem_map_of_mem _ (inv_mem h.2))
  rw [hσ, hh, mul_inv_rev, mul_inv_rev, inv_inv, SlashAction.slash_mul, SlashAction.slash_mul, hinv]

theorem tsum_slash_inv_coset_rep_invariant {M : ℕ} (f : CuspForm (Gamma0 M) 2) (γ : SL(2, ℤ))
    (F : (ℍ → ℂ) → ℝ≥0∞) :
    ∑' σ : SL(2, ℤ) ⧸ Gamma0 M, F (((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ∣[(2 : ℤ)] γ) =
      ∑' σ : SL(2, ℤ) ⧸ Gamma0 M, F ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) := by
  simp_rw [slash_inv_coset_rep_slash]
  exact (MulAction.toPerm γ⁻¹ : Equiv.Perm (SL(2, ℤ) ⧸ Gamma0 M)).tsum_eq
    (fun σ ↦ F ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹))

end ArithmeticResults
