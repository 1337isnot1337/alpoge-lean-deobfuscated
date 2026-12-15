/- Reading edition
Computes cardinalities of the replicated square index, proves real potential inequalities
for the square step, and combines them into a transfer with factors 1 − 1/40960 and 1/2.
-/

module

public import P.Auxiliary.T.TransferStepComposition
public import P.Auxiliary.S.StarSquareStep

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {hyp : GradedFunctionFamily → GadgetParams → ℕ → Prop} {D depth4 X : Type} [Fintype D] [Fintype depth4] [Fintype X]

lemma card_squareCoords : card (ExtendedLabel D depth4) = 2 * (card D * card D) + card depth4 := by simp

lemma card_replicated_add : card (replicatedSquareIndex D depth4) + card (TaggedIndex D depth4) = 640 * card (D × ExtendedLabel D depth4 × ExtendedLabel D depth4) ∧
    card (TaggedIndex D depth4) ≤ card (replicatedSquareIndex D depth4) := by
  have kinds : card (ResidualIndex D depth4) + (card (TaggedIndex D depth4) + card (TaggedIndex D depth4)) = card (D × ExtendedLabel D depth4 × ExtendedLabel D depth4) := by
    rw [← Fintype.card_of_bijective (index_partition_bijective (D := D) (depth4 := depth4)), Fintype.card_sum, Fintype.card_sum]
  have sum : card (replicatedSquareIndex D depth4) = card (ResidualIndex D depth4) * 640 + card (TaggedIndex D depth4) * 1279 := by
    simp only [Fintype.card_sigma, Fintype.card_fin, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      sum_const, card_univ, smul_eq_mul]
  omega

private lemma exists_two_pow_with_slack {d : ℕ} (hd : 0 < d) :
    ∃ a σ, 2 ^ a = 2 * (d * d) + σ ∧ 2 ^ a ≤ 8 * (d * d) ∧ 2 ^ a ≤ 2 * σ := by
  have low := Nat.lt_pow_succ_log_self one_lt_two (4 * (d * d))
  have high := Nat.pow_log_le_self 2 (x := 4 * (d * d)) (by positivity)
  refine ⟨Nat.log 2 (4 * (d * d)) + 1, 2 ^ (Nat.log 2 (4 * (d * d)) + 1) - 2 * (d * d), ?_, ?_, ?_⟩ <;> omega

section Count
variable (hMulLe33 : card (ExtendedLabel D depth4) ≤ 8 * (card D * card D)) (h2 : card (ExtendedLabel D depth4) ≤ 2 * card depth4)

include hMulLe33 in
lemma card_replicated_le_pow : 40960 * card (replicatedSquareIndex D depth4) ≤ (40960 * card D) ^ 5 := by
  have h := (Nat.le_add_right _ _).trans_eq (card_replicated_add (D := D) (depth4 := depth4)).1
  rw [Fintype.card_prod, Fintype.card_prod] at h
  calc 40960 * card (replicatedSquareIndex D depth4)
      ≤ 40960 * (640 * (card D * (8 * (card D * card D) * (8 * (card D * card D))))) := by
        refine Nat.mul_le_mul_left _ (h.trans ?_)
        gcongr
    _ = 40960 ^ 2 * card D ^ 5 := by ring
    _ ≤ 40960 ^ 5 * card D ^ 5 := by gcongr; norm_num
    _ = (40960 * card D) ^ 5 := (mul_pow ..).symm

include hMulLe33 h2 in
lemma card_replicated_le_real : (card (replicatedSquareIndex D depth4) : ℝ) ≤ (1 - 4 * 40960⁻¹) * 640 * card (D × ExtendedLabel D depth4 × ExtendedLabel D depth4) := by
  have part : card (D × ExtendedLabel D depth4 × ExtendedLabel D depth4) ≤ 16 * card (TaggedIndex D depth4) := by
    rw [Fintype.card_prod, Fintype.card_prod]
    calc card D * (card (ExtendedLabel D depth4) * card (ExtendedLabel D depth4)) ≤ card D * (8 * (card D * card D) * (2 * card depth4)) := by gcongr
      _ = 16 * card (TaggedIndex D depth4) := by simp only [Fintype.card_prod]; ring
  have hPartCast := (Nat.cast_le (α := ℝ)).2 part
  have sum := congrArg (Nat.cast (R := ℝ)) (card_replicated_add (D := D) (depth4 := depth4)).1
  push_cast at hPartCast sum
  linarith

end Count

private lemma levelIndex_replicated {level4 s : ℕ} {π : D → Equiv.Perm X} (h : LevelIndex level4 s π) :
    LevelIndex level4 s fun k : replicatedSquareIndex D depth4 => endpointPermutation π k.1 true * (endpointPermutation π k.1 false)⁻¹ := by
  obtain ⟨Y, _, e, hLe9, comm⟩ := h
  have hProjectionMem : ∀ l : ExtendedLabel D depth4, extendedKey π l ∈ fiberTranslationCentralizer e := by
    rintro (l | l)
    exacts [comm _, one_mem _]
  have hPairMem3 : ∀ (q : ResidualIndex D depth4 ⊕ TaggedIndex D depth4) b, endpointPermutation π q b ∈ fiberTranslationCentralizer e := by
    rintro (k | g) (_ | _)
    exacts [hProjectionMem _, mul_mem (hProjectionMem _) (comm _), comm _, comm _]
  exact ⟨Y, _, e, hLe9, fun k => mul_mem (hPairMem3 _ _) (inv_mem (hPairMem3 _ _))⟩

private lemma potential_rescale_le {x x' d L c : ℕ} {δ Ψ leftMap Φ realBound : ℝ} (hδ : 0 ≤ δ) (hx : x' ≤ realBound) (hΦ : x * d * Ψ ≤ Φ)
    (h : x' * L ^ 2 * leftMap ≤ (1 + δ) * x * Ψ + c * x' ^ 2) :
    x' * (d * (L * L) : ℕ) * leftMap ≤ (1 + δ) * Φ + (d * c : ℕ) * realBound ^ 2 :=
  calc x' * (d * (L * L) : ℕ) * leftMap = d * (x' * L ^ 2 * leftMap) := by push_cast; ring
    _ ≤ d * ((1 + δ) * x * Ψ + c * x' ^ 2) := by gcongr
    _ = (1 + δ) * (x * d * Ψ) + (d * c : ℕ) * x' ^ 2 := by push_cast;       ring
    _ ≤ (1 + δ) * Φ + (d * c : ℕ) * realBound ^ 2 := by gcongr

private lemma potential_le_sq {u B : ℕ} {δ Φ realBound : ℝ} (hDeltaNonneg : 0 ≤ δ) (hδ : δ ≤ 1) (hXNonneg3 : 0 ≤ realBound) (hX : realBound ≤ B)
    (hΦ : Φ ≤ B ^ 2) : (1 + δ) * Φ + u * realBound ^ 2 ≤ ((u + 2) * B : ℕ) ^ 2 :=
  calc (1 + δ) * Φ + u * realBound ^ 2 ≤ (1 + δ) * B ^ 2 + u * B ^ 2 := by gcongr
    _ ≤ (1 + 1 : ℝ) * B ^ 2 + u * B ^ 2 := by gcongr
    _ = (u + 2 : ℝ) * B ^ 2 := by ring
    _ ≤ (u + 2 : ℝ) ^ 2 * B ^ 2 := by
        gcongr
        exact le_self_pow₀ (by linarith [u.cast_nonneg (α := ℝ)]) two_ne_zero
    _ = ((u + 2) * B : ℕ) ^ 2 := by push_cast; ring

private lemma potential_contract_le {x A m u c t : ℕ} {δ y Ψ Φ realBound : ℝ} (hDeltaNonneg : 0 ≤ δ) (hδ : 4 * δ ≤ 1) (hΨ : 0 ≤ Ψ) (hΦ : 0 ≤ Φ)
    (hx : x ≤ realBound) (hy0 : 0 ≤ y) (hy : y ≤ realBound) (hm : m ≤ (1 - 4 * δ) * 640 * A) (ht : u + 2 * (m * c) ≤ t)
    (h : x * A * Ψ ≤ (1 + δ) * Φ + u * realBound ^ 2) :
    x * m * ((1 + δ) * (Ψ / 640) + c * x + c * y) ≤ (1 - δ) * Φ + t * realBound ^ 2 := by
  have hX : 0 ≤ realBound := hy0.trans hy
  have ht' : (u + 2 * (m * c) : ℝ) ≤ t := by exact_mod_cast ht
  have pos : 0 ≤ 1 - 4 * δ := by linarith
  have once : (1 - 4 * δ) * (1 + δ) ≤ 1 := by nlinarith
  have hDeltaProductLe : (1 - 4 * δ) * (1 + δ) * (1 + δ) ≤ 1 - δ := by nlinarith [mul_nonneg hDeltaNonneg (mul_nonneg hDeltaNonneg hDeltaNonneg)]
  have main : x * m * ((1 + δ) * (Ψ / 640)) ≤ (1 - δ) * Φ + u * realBound ^ 2 :=
    calc x * m * ((1 + δ) * (Ψ / 640)) ≤ x * ((1 - 4 * δ) * 640 * A) * ((1 + δ) * (Ψ / 640)) := by gcongr
      _ = (1 - 4 * δ) * (1 + δ) * (x * A * Ψ) := by ring
      _ ≤ (1 - 4 * δ) * (1 + δ) * ((1 + δ) * Φ + u * realBound ^ 2) := by gcongr
      _ = (1 - 4 * δ) * (1 + δ) * (1 + δ) * Φ + (1 - 4 * δ) * (1 + δ) * (u * realBound ^ 2) := by ring
      _ ≤ (1 - δ) * Φ + 1 * (u * realBound ^ 2) := by gcongr
      _ = (1 - δ) * Φ + u * realBound ^ 2 := by ring
  calc x * m * ((1 + δ) * (Ψ / 640) + c * x + c * y)
      = x * m * ((1 + δ) * (Ψ / 640)) + m * c * (x * x + x * y) := by ring
    _ ≤ (1 - δ) * Φ + u * realBound ^ 2 + m * c * (realBound * realBound + realBound * realBound) := by gcongr
    _ = (1 - δ) * Φ + (u + 2 * (m * c)) * realBound ^ 2 := by ring
    _ ≤ (1 - δ) * Φ + t * realBound ^ 2 := by gcongr

private lemma card_le_of_equiv_prod {X' C L : Type} [Fintype X'] [Fintype C] [Nonempty C] [Fintype L]
    (hL : 2 ≤ card L) (ε : X' × (C → L) ≃ X) : card X' * 2 ≤ card X := by
  rw [← Fintype.card_congr ε, Fintype.card_prod, Fintype.card_fun]
  exact Nat.mul_le_mul_left _ (hL.trans (Nat.le_self_pow Fintype.card_ne_zero _))

lemma exists_square_transfer (hh : ∀ 𝓕 p j, hyp 𝓕 p j → HasEqualityFactorization 𝓕 p j) {a : ℕ} (hL : card (ExtendedLabel D depth4) = 2 ^ a)
    (hL2 : 2 ≤ card (ExtendedLabel D depth4))
    (auxiliary_structure_of_components : (card (replicatedSquareIndex D depth4) : ℝ) ≤ (1 - 4 * 40960⁻¹) * 640 * card (D × ExtendedLabel D depth4 × ExtendedLabel D depth4)) (c : ℕ) :
    ∃ t f, transferStep hyp D (replicatedSquareIndex D depth4) 1 (1 - 40960⁻¹) (1 / 2) c t f := by
  have hδ : (0 : ℝ) < 40960⁻¹ := by norm_num
  have hCardTwoPow : card (BinaryVector a) = 2 ^ a := by simp
  obtain ⟨c₁, merge⟩ := transfer_expansion_along_lift D (BinaryVector a) (ExtendedLabel D depth4) (Fin (2 * card D + 1)) (by simp)
    (Fintype.equivOfCardEq (hCardTwoPow.trans hL.symm)) c hδ
  obtain ⟨c₂, cross⟩ := star D depth4 c₁ hδ
  obtain ⟨t, h₁, hConstSumLeT, hd, hWeightDiff, hCount⟩ : ∃ t, c₁ ≤ t ∧ c₁ * c₂ + c₂ ≤ t ∧ card D + 1 ≤ t ∧
      card D * c₁ + 2 * (card (replicatedSquareIndex D depth4) * c₂) ≤ t ∧ 6 + c₂ * (card D * c₁ + 3) ≤ t :=
    ⟨c₁ + (c₁ * c₂ + c₂) + (card D + 1) + (card D * c₁ + 2 * (card (replicatedSquareIndex D depth4) * c₂)) + (6 + c₂ * (card D * c₁ + 3)),
      by omega, by omega, by omega, by omega, by omega⟩
  refine ⟨t, Module.finrank (ZMod 2) (Fin (2 * card D + 1) → BinaryVector a),
    fun 𝒜 nR N K level4 s B realBound Φ ok hy hAuxBound2 sd hΦ H => ?_⟩
  have hX := H.state_weight_nonneg
  obtain ⟨X, _, _, π, Ψ, hPsi, sym, state, hStateAux⟩ := H
  obtain ⟨X', _, _, π', ε, v, lift, sym'⟩ := unfold sym (sd.levelBound_of_le (by omega))
  obtain ⟨leftMap, hMergeState, hMergeBound⟩ := merge 𝒜 X X' π π' ε v nR N K B Ψ lift state (sd.load_of_le h₁) (hStateAux.trans hΦ)
  have hTwiceCardXLe : (card X' : ℝ) * 2 ≤ realBound :=
    le_trans (by exact_mod_cast card_le_of_equiv_prod (hL2.trans_eq (hL.trans hCardTwoPow.symm)) ε) hPsi
  have hCardXPrimeLe : (card X' : ℝ) ≤ realBound := by linarith
  have hXB : card X' ≤ B := by exact_mod_cast hCardXPrimeLe.trans sd.nodes
  have hMergedEst := potential_rescale_le hδ.le hCardXPrimeLe hStateAux hMergeBound
  rw [← Fintype.card_prod, ← Fintype.card_prod] at hMergedEst
  have load : c₂ * (c₁ * (K + 1) + 1) ≤ t * (K + 1) := le_trans (by nlinarith) (Nat.mul_le_mul_right _ hConstSumLeT)
  have state₂ := cross 𝒜 X' π' nR _ _ ((card D * c₁ + 2) * B) leftMap ok (by omega)
    (hh _ _ _ (hy _ (Nat.le_add_right _ _) (by omega))) hMergeState (load.trans_lt sd.load)
    (hMergedEst.trans (potential_le_sq hδ.le (by norm_num) hX sd.nodes hΦ)) sd.index_le
    (sd.size_le_of_le (Nat.mul_le_mul (by omega) hXB) (by omega))
  have count : N + 6 * B + c₂ * ((card D * c₁ + 2) * B + card X') ≤ N + t * B :=
    calc N + 6 * B + c₂ * ((card D * c₁ + 2) * B + card X') ≤ N + 6 * B + c₂ * ((card D * c₁ + 2) * B + B) := by gcongr
      _ = N + (6 + c₂ * (card D * c₁ + 3)) * B := by ring
      _ ≤ N + t * B := by gcongr
  obtain ⟨Y, _, e, hLe9, comm⟩ := levelIndex_replicated (depth4 := depth4) sym'
  refine ⟨X', _, ‹_›, _, _, by linarith, ⟨Y, _, e, hLe9.trans (Nat.le_mul_of_pos_left _ (by omega)), comm⟩,
    (state₂.normalize_permutation_endpoints (.refl _)).mono (by omega) (by gcongr; omega) count load le_rfl, ?_⟩
  have hPhiNonneg : 0 ≤ Φ := le_trans (mul_nonneg (by positivity) state.nonneg2) hStateAux
  exact potential_contract_le hδ.le (by norm_num) hMergeState.nonneg2 hPhiNonneg hCardXPrimeLe (by positivity) (sd.active_bool_bit_count_le (by omega)) auxiliary_structure_of_components hWeightDiff hMergedEst

lemma exists_square_transfer_fin (hh : ∀ 𝓕 p j, hyp 𝓕 p j → HasEqualityFactorization 𝓕 p j) (D : Type) [Fintype D] (hD : 0 < card D) :
    ∃ σ, 0 < card (replicatedSquareIndex D (Fin σ)) ∧ 40960 * card (replicatedSquareIndex D (Fin σ)) ≤ (40960 * card D) ^ 5 ∧
      ∀ c, ∃ t f, transferStep hyp D (replicatedSquareIndex D (Fin σ)) 1 (1 - 40960⁻¹) (1 / 2) c t f := by
  obtain ⟨a, σ, ha, hMulLe33, h2⟩ := exists_two_pow_with_slack hD
  have hL : card (ExtendedLabel D (Fin σ)) = 2 ^ a := by rw [card_squareCoords, Fintype.card_fin, ha]
  have hDSqPos := Nat.mul_pos hD hD
  have hσ : 0 < σ := by omega
  refine ⟨σ, lt_of_lt_of_le ?_ card_replicated_add.2, card_replicated_le_pow (hL ▸ hMulLe33), exists_square_transfer hh hL (by omega)
    (card_replicated_le_real (hL ▸ hMulLe33) (by rwa [hL, Fintype.card_fin]))⟩
  simp only [Fintype.card_prod, Fintype.card_fin]
  positivity

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
