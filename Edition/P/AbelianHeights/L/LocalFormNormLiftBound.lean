/- Reading edition
Bounds a local form norm witness by the supremum norm of the form and uses a product
approximation argument to prove the assumed lifting bound.
-/

module
public import P.AbelianHeights.M.ModularHypothesisChainStatements

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
open scoped NNReal ENNReal

public theorem witness_le_localFormNorm {F : Type} [Field F] [Algebra AlgebraicNumbers3 F] {g : ℕ} {s : FinitePlace5} {φ : F} {x : Fin g → F}
    {v : Valuation F ℝ≥0} {t : ℝ≥0} (h : isFormNormAt s v (tripleForm AlgebraicNumbers3 φ x) t) : (t : ℝ≥0∞) ≤ localFormNorm s φ x :=
  le_iSup₂_of_le v t (le_iSup (fun _ : isFormNormAt s v (tripleForm AlgebraicNumbers3 φ x) t => (t : ℝ≥0∞)) h)

public theorem local_norm_lift_bound : primeExtensionNormStep := by
  intro lift E F _ _ _ _ _ _ s l g φ x σ hl hd hσ
  refine ENNReal.mul_le_of_forall_lt fun a ha b hb => ?_
  lift b to ℝ≥0 using hb.ne_top
  obtain ⟨v, t, ρ, hn, h₁, h₂, -⟩ := lift E F s l g φ x σ b hl hd hσ hb
  refine (mul_le_mul_left ha.le _).trans (le_trans ?_ (witness_le_localFormNorm hn))
  rw [← ENNReal.coe_mul, ENNReal.coe_le_coe, mul_comm]
  exact (mul_le_mul_right h₂ _).trans h₁

end ArithmeticCore.AbelianHeights2.Dual
