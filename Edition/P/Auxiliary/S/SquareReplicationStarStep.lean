/- Reading edition
Defines the replicated square index and proves that a bounded equality expansion on
normalized endpoints passes to the next level with potential contracted roughly by (1 +
δ)/640.
-/

module

public import P.Auxiliary.B.BoundedEqualityExpansionTransforms
import P.Auxiliary.S.SquareStepSegmentProfileExpansion

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

abbrev BoundedIndex (D depth4 : Type) :=
  Σ q : ComplementaryIndex D depth4 ⊕ TaggedIndex D depth4, Fin (q.elim (fun _ => 640) fun _ => 1279)

open AuxiliaryTheory.SignedSumProduct.DecodeBudget.SquareStep in
theorem star (D depth4 : Type) [Fintype D] [Fintype depth4] (c : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c', ∀ (𝒜 : ExpansionContext) (X : Type) [Fintype X] (π : D → Equiv.Perm X) nR N K (B : ℕ) (Ψ : ℝ),
    𝒜.withinBounds → 𝒜.k < 𝒜.km →
    HasEqualityFactorization 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) →
    HasBoundedEqualityExpansion 𝒜 c nR N (fun (k : D × ExtendedLabel D depth4 × ExtendedLabel D depth4) b o => (normalize_permutation_endpoints π k.1 b o, cond b k.2.2 k.2.1)) K Ψ →
    c' * (K + 1) < 𝒜.z → card X * card (D × ExtendedLabel D depth4 × ExtendedLabel D depth4) * Ψ ≤ B ^ 2 → nR ≤ 𝒜.nb →
    c' * card X * 𝒜.Γ.budget c' ≤ 𝒜.nb →
    HasBoundedEqualityExpansion (𝒜.next 1) c' (nR + c' * card X * 𝒜.z) (N + c' * (B + card X))
      (fun (k : BoundedIndex D depth4) b => endpointPermutation π k.1 b)
      (c' * (K + 1)) ((1 + δ) * (Ψ / 640) + c' * card X + c' * (𝒜.z * 𝒜.σ₁)) := by
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = card (TaggedIndex D depth4) * (14 * c + 1400 + 2) + (14 * c + 1400) := ⟨_, rfl⟩
  obtain ⟨ε, hε0, hEpsilonSq⟩ : ∃ ε : ℝ, 0 < ε ∧ (1 + ε) ^ 2 = 1 + δ :=
    ⟨√(1 + δ) - 1, by simpa using Real.sqrt_lt_sqrt zero_le_one (by linarith : 1 < 1 + δ),
      by simpa using Real.sq_sqrt (by linarith : 0 ≤ 1 + δ)⟩
  obtain ⟨t, ht⟩ := exists_nat_ge (1 + δ + 2 * (1 + ε) * (1 + ε⁻¹))
  obtain ⟨c₂, hc₂⟩ := norm (ComplementaryIndex D depth4 ⊕ TaggedIndex D depth4) (Fin 5) convolveMatrix (by rintro (_ | _) <;> simp)
    (card (ComplementaryIndex D depth4) * (c₁ + 2) + card (ExtendedLabel D depth4 × ExtendedLabel D depth4) + card (TaggedIndex D depth4 × Fin 4) + 22 * c₁ + 7000)
    hε0
  obtain ⟨c', hc'⟩ : ∃ c', c' = 2 * c₂ + 40 + t * card (TaggedIndex D depth4) + 4 * card (TaggedIndex D depth4) + t +
    card (ExtendedLabel D depth4) + c := ⟨_, rfl⟩
  refine ⟨c', fun 𝒜 X _ π nR N K B Ψ ok hk hX hKBound hz hB hnR hnb => ?_⟩
  obtain ⟨R, Λ, _, _, cl, n, indexMap, V, hR, hV, hS, hO, hK, hΨ⟩ := hKBound
  obtain ⟨A, ⟨ψ, hψ, hPsiSpec⟩, hA⟩ := hX
  have h2K : 2 * (K + 1) ≤ c' * (K + 1) := Nat.mul_le_mul_right _ (by omega)
  have hKLtZ : K < 𝒜.z := by omega
  have hzs : 𝒜.z ≤ 𝒜.Γ.budget c' := (Nat.le_self_pow (by omega) _).trans pow_le_budget
  obtain ⟨V', hV', hS'⟩ := split_gadget_step ok hk hψ hV (fun _ _ _ => (hK ..).trans hKLtZ.le)
    (hR.trans hnR)
    (le_trans (by
      rw [Fintype.card_prod, mul_comm (card X)]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (budget_mono (by omega))) hnb)
    (le_trans (by
      rw [Fintype.card_prod _ (Fin _), Fintype.card_prod (TaggedIndex D depth4) X, Fintype.card_fin]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hzs) hnb) hS
  set bit := fun u b => (.inr (u, b) : R ⊕ ((TaggedIndex D depth4 × X) × Fin 𝒜.z) × (Bool ⊕ Unit))
  set n' := fun k o (ω : R ⊕ ((TaggedIndex D depth4 × X) × Fin 𝒜.z) × (Bool ⊕ Unit) → F) =>
    n k o fun r => ω (.inl r)
  have hRestrictedSpec : ∀ k o, IsCheapDecodable 𝒜.Γ c (n' k o) := fun k o => (hO k o).comp Sum.inl
  have hμ : ∀ o, IsCheapDecodable 𝒜.Γ c₁ (segmentProfile n' bit o) := fun o => by rw [hc₁]; exact segment_profile_cheap_decodable bit o hRestrictedSpec
  have ho : ∀ o, IsCheapDecodable 𝒜.Γ c₁ fun ω => opt (segmentProfile n' bit o ω) := fun o => (hμ o).map opt
  have hRestrictedLeK : ∀ k o ω, n' k o ω ≤ K := fun _ _ _ => hK ..
  have hr : ∀ ω o g row, (segmentProfile n' bit o ω g).2 row ≤ 8 * quarterMin (segmentProfile n' bit o ω g).1 := fun ω o g _ =>
    count_active_slot_le ((Nat.div_le_self _ _).trans ((min_le_left _ _).trans ((hRestrictedLeK _ o ω).trans hKLtZ.le)))
  have hScaledKLe : c₂ * (2 * K + 1) ≤ c' * (K + 1) := by
    nlinarith [Nat.mul_le_mul_right (K + 1) (show 2 * c₂ ≤ c' by omega)]
  have hNext := expand_linking_constraints (𝒜 := 𝒜.next 1) ho (by intros; rfl) (segment_consistency_expansion hA hPsiSpec hμ hRestrictedLeK
    (by show 2 * K ≤ 𝒜.z; omega) (fun ω h => coeffAbsSum2 (hΨ _ (growth_restrict_inl h)) hB) hS')
  refine (hc₂ (𝒜.next 1) X X _ _ (endpointPermutation π · ·)
    (fun q p o ω => rowSchedule π cl (n' · · ω) (segmentProfile n' bit · ω) (fun o => opt (segmentProfile n' bit o ω)) q p o)
    (2 * K) _ (3 * B) _ _ _ hV' (fun _ _ => Equiv.injective _)
    (fun q p o => (link_data_cheap_decodable (fun _ _ => (hRestrictedSpec ..).mono (by omega)) hμ ho q p o).mono (by omega))
    (hNext.mono (by omega) le_rfl) (fun q p o ω => rowCount_le (by intros; rfl) (hr ω) (hRestrictedLeK · · ω) q p o)
    (hScaledKLe.trans_lt hz)
    (fun ω h => (sum_rowCount_le (by intros; rfl) (hr ω)).trans
      (Nat.mul_le_mul_left 3 (coeffAbsSum2 (hΨ _ (growth_restrict_inl h)) hB)))
    (fun ω h => link_length_square_sum_le (bit := bit) hε0 (fun k o => (hRestrictedLeK k o ω).trans hKLtZ.le)
      (growth_inr_count_le h) (hΨ _ (growth_restrict_inl h)))).mono (by omega) ?_ ?_ hScaledKLe ?_
  · rw [Fintype.card_sum (α := R), Fintype.card_prod _ (Bool ⊕ Unit), Fintype.card_prod _ (Fin _),
      Fintype.card_prod (TaggedIndex D depth4) X, Fintype.card_fin, Fintype.card_sum, Fintype.card_bool,
      Fintype.card_unit]
    nlinarith [Nat.mul_le_mul_right (card X * 𝒜.z) (show 3 * card (TaggedIndex D depth4) ≤ c' by omega)]
  · nlinarith [Nat.mul_le_mul_right B (show 31 ≤ c' by omega),
      Nat.mul_le_mul_right (card X) (show 4 * card (TaggedIndex D depth4) ≤ c' by omega)]
  · have hw : (0 : ℝ) ≤ 𝒜.z * 𝒜.σ₁ := by positivity
    nlinarith [congrArg (· * (Ψ / 640 + card (TaggedIndex D depth4) * card X)) hEpsilonSq,
      mul_le_mul_of_nonneg_right
        (show 1 + δ ≤ t by linarith [show 0 ≤ 2 * (1 + ε) * (1 + ε⁻¹) by positivity])
        (by positivity : (0 : ℝ) ≤ card (TaggedIndex D depth4) * card X),
      mul_le_mul_of_nonneg_right (show 2 * (1 + ε) * (1 + ε⁻¹) ≤ t by linarith) hw,
      mul_le_mul_of_nonneg_right (show (c₂ : ℝ) + t * card (TaggedIndex D depth4) ≤ c' by
        exact_mod_cast (by omega : c₂ + t * card (TaggedIndex D depth4) ≤ c')) (Nat.cast_nonneg (card X)),
      mul_le_mul_of_nonneg_right (show (t : ℝ) ≤ c' by exact_mod_cast (by omega : t ≤ c')) hw]
end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
