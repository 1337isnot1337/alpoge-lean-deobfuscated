/- Reading edition
Combines projection reduction, Gram–Schmidt length estimates and unitriangular reduction
to obtain a reduced lattice basis under primal and dual minimum bounds.
-/

import P.NumberFields.A.ArithmeticModelStatementsPart2
import P.NumberFields.I.IntegralBasisHouseBounds

namespace ArithmeticCore.NumberFields
open InnerProductSpace Module Submodule

theorem reduced_basis_of_gram_schmidt : ReducedBasisFromGramSchmidt := by
  intro hCompat9 upper lower _ E _ _ n b ρ ρ' hb hMin2 hDual
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨b, rfl, fun j => j.elim0, fun _ i => i.elim0⟩
  obtain ⟨b₁, hb₁, hSpan, hkz⟩ := hCompat9 E n b hb
  have hSpanEq8 : span ℝ (Set.range b₁) = span ℝ (Set.range b) := by
    rw [← span_span_of_tower ℤ ℝ (Set.range b₁), hSpan, span_span_of_tower]
  have hInd2 : ∀ k, ‖gramSchmidt ℝ b₁ k‖ ≤ n * ρ' :=
    upper E n b₁ ρ' hb₁ hkz fun y hy hy0 hy' => hDual y (hSpanEq8 ▸ hy) hy0 (hSpan ▸ hy')
  set Λ := Real.exp (Real.log n * (1 + Real.log n / 2))
  have hLambdaPos2 : 0 < Λ := Real.exp_pos _
  have h0 := gramSchmidt_def'' ℝ b₁ ⟨0, hn⟩
  rw [Finset.sum_eq_zero fun i hi => absurd (Fin.lt_def.1 (Finset.mem_Iio.1 hi)) (Nat.not_lt_zero _), add_zero] at h0
  have h1 : 1 ≤ ρ * ‖gramSchmidt ℝ b₁ ⟨0, hn⟩‖ := by
    rw [← h0]
    exact hMin2 _ (hSpan ▸ subset_span ⟨⟨0, hn⟩, rfl⟩) (hb₁.ne_zero _)
  have hρ : 0 < ρ := by
    by_contra h
    nlinarith [norm_nonneg (gramSchmidt ℝ b₁ ⟨0, hn⟩)]
  have hLow4 : ∀ k, 1 / (ρ * Λ) ≤ ‖gramSchmidt ℝ b₁ k‖ := by
    intro k
    have h2 := lower E n b₁ hb₁ hkz ⟨0, hn⟩ k (Fin.le_def.2 (Nat.zero_le _))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 hρ.le]
  obtain ⟨U, hU, hAction4, hCoord⟩ := exists_bounded_unitriangular_basis b₁ (by positivity) hInd2 hLow4
  set L := span ℤ (Set.range b₁)
  have hDataZ : LinearIndependent ℤ b₁ := hb₁.restrict_scalars' ℤ
  obtain ⟨ω, hω⟩ := exists_basis_lower_unitriangular L.subtype.toAddMonoidHom Subtype.val_injective
    (Basis.span hDataZ) b₁ hb₁ (by congr 2; funext i; exact (Basis.coe_span_apply hDataZ i).symm) U hU
  have hrows : (fun i => ∑ j, (U i j : ℝ) • b₁ j) = L.subtype ∘ ω := funext fun i => (hω i).symm
  refine ⟨fun i => ∑ j, (U i j : ℝ) • b₁ j, ?_, fun j => ?_, fun c i => ?_⟩
  · rw [hrows, Set.range_comp, ← map_span, ω.span_eq, map_subtype_top, hSpan]
  · calc ‖∑ k, (U j k : ℝ) • b₁ k‖ ≤ n * (n : ℝ) ^ Nat.clog 2 n * (n * ρ') := hAction4 j
      _ = (n : ℝ) ^ (Nat.clog 2 n + 2) * ρ' := by ring
  · calc |c i| ≤ n * (n : ℝ) ^ Nat.clog 2 n * ‖∑ k, c k • ∑ j, (U k j : ℝ) • b₁ j‖ / (1 / (ρ * Λ)) := hCoord c i
      _ = (n : ℝ) ^ (Nat.clog 2 n + 1) * Λ * ρ * ‖∑ k, c k • ∑ j, (U k j : ℝ) • b₁ j‖ := by
        field_simp
        ring

end ArithmeticCore.NumberFields
