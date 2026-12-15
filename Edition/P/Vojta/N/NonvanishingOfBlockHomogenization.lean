/- Reading edition
Shows that homogenizing a nonzero boundary polynomial preserves nonvanishing and controls
its degree and coefficients to transfer exceptional relations to normalized systems.
-/

module
public import P.Vojta.E.ExplicitHeightBoundImplications
public import P.Vojta.G.GenericModelSpecializationByDenominators

public section

noncomputable section
namespace ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs
open MvPolynomial ArithmeticCore.V.CenteredGaussianCombinations ArithmeticCore.V.CenteredGaussianCombinations.ImportedModelPointExtension

variable {S : System} {lead : S.B → S.σ}

private def setLeadVariablesToOne (S : System) (lead : S.B → S.σ) (s : S.σ) : MvPolynomial S.σ ℤ :=
  if lead (S.β (.inl s)) = s then 1 else X s

private theorem homogenize_boundary_ne_zero (hl : S.IsCompatibleLead lead) {H : MvPolynomial (S.GridBoundary lead) ℤ}
    (hH : H ≠ 0) : blockHomogenize S lead (rename Subtype.val H) ≠ 0 := by
  intro h0
  have hy : ∀ s, setLeadVariablesToOne S lead (lead (S.β (.inl s))) = 1 := fun s => by
    simp [setLeadVariablesToOne, hl s]
  have key := aeval_block_homogenize_of_lead_eq_one (setLeadVariablesToOne S lead) hy (rename Subtype.val H)
  have hVal2 : (setLeadVariablesToOne S lead ∘ Subtype.val : S.GridBoundary lead → _) = X ∘ Subtype.val :=
    funext fun t => by simp [setLeadVariablesToOne, t.2]
  rw [h0, map_zero, aeval_rename, hVal2] at key
  refine hH (rename_injective _ Subtype.val_injective ?_)
  rw [map_zero, rename_eq_aeval]
  exact key.symm

private theorem total_degree_homogenize_le (p : MvPolynomial S.σ ℤ) :
    (blockHomogenize S lead p).totalDegree ≤ (Fintype.card S.σ + 1) * p.totalDegree := by
  refine (totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun α hα => (totalDegree_monomial_le _ _).trans ?_)
  change Finsupp.degree (α + blockDegreePadding S lead p.totalDegree α) ≤ _
  have hα : Finsupp.degree α ≤ p.totalDegree := le_totalDegree hα
  have hcard : (freeBlocks S).card ≤ Fintype.card S.σ := Finset.card_image_le
  rw [map_add, blockDegreePadding, map_sum]
  simp only [Finsupp.degree_single]
  calc _ ≤ p.totalDegree + ∑ _b ∈ freeBlocks S, p.totalDegree :=
        add_le_add hα (Finset.sum_le_sum fun _ _ => Nat.sub_le _ _)
    _ ≤ _ := by
      rw [Finset.sum_const, smul_eq_mul]
      nlinarith

private theorem nat_abs_coeff_homogenize_le_sum (p : MvPolynomial S.σ ℤ) (γ : S.σ →₀ ℕ) :
    ((blockHomogenize S lead p).coeff γ).natAbs ≤ ∑ α ∈ p.support, (p.coeff α).natAbs := by
  rw [blockHomogenize, coeff_sum]
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [coeff_monomial]
  split_ifs <;> simp

private theorem sum_nat_abs_coeff_rename_of_injective2 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (p : MvPolynomial σ ℤ) : ∑ α ∈ (rename f p).support, ((rename f p).coeff α).natAbs =
      ∑ α ∈ p.support, (p.coeff α).natAbs := by
  classical
  rw [support_rename_of_injective hf,
    Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun α _ => by rw [coeff_rename_mapDomain f hf]

private theorem add_two_pow_self_le_lift {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    (g + 2) ^ (g + 2) ≤ G' g := by
  have auxiliaryBlockCompatibility : id ≤ G := fun b =>
    (Nat.le_self_pow (by omega) b).trans ((Nat.pow_le_pow_left (by omega) _).trans (hG.1.2 b))
  calc (g + 2) ^ (g + 2) ≤ G g := hG.1.2 g
    _ ≤ G^[98] (G g) := Function.id_le_iterate_of_id_le auxiliaryBlockCompatibility 98 (G g)
    _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
    _ ≤ G' g := hG.2 g

theorem system_exceptional_of_boundary : SystemExceptionOfBoundaryException := by
  intro G G' hG S lead g hl hσ F _ x hx ⟨H, hHNonneg, hErrorBound, hHx⟩
  have hPowBound8 := add_two_pow_self_le_lift hG g
  refine ⟨blockHomogenize S lead (rename Subtype.val H), homogenize_boundary_ne_zero hl hHNonneg,
    ⟨⟨_, homogenizeWith_weighted_homogeneous hl _⟩, ?_, fun γ => ?_⟩, ?_⟩
  · calc _ ≤ (Fintype.card S.σ + 1) * (rename Subtype.val H).totalDegree :=
          total_degree_homogenize_le _
      _ ≤ (g + 2) * (g + 2) :=
        Nat.mul_le_mul (by omega) (((totalDegree_rename_le _ _).trans hErrorBound.1).trans (by omega))
      _ = (g + 2) ^ 2 := (sq _).symm
      _ ≤ _ := (Nat.pow_le_pow_right (by omega) (by omega)).trans hPowBound8
  · refine (nat_abs_coeff_homogenize_le_sum _ γ).trans ?_
    rw [sum_nat_abs_coeff_rename_of_injective2 Subtype.val_injective]
    calc _ ≤ 2 ^ g := hErrorBound.2
      _ ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := (Nat.pow_le_pow_right (by omega) (by omega)).trans hPowBound8
  · rw [aeval_block_homogenize_of_lead_eq_one _ (fun s => hx.2 s), aeval_rename]
    exact hHx

end ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs
