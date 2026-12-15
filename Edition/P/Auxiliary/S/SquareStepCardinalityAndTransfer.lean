/- Reading edition
Computes cardinalities of extended labels and the replicated square index, proves the size
bound (40960·|D|)^5, and combines potential estimates into a contracting transfer step
with factor 1 − 1/40960.
-/

module

public import P.Auxiliary.T.TransferStepBudgetComposition
public import P.Auxiliary.S.SquareReplicationStarStep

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

lemma card_squareCoords : card (ExtendedLabel D depth4) = 2 * (card D * card D) + card depth4 := by
  simp [ExtendedLabel]

lemma card_replicated_add : card (BoundedIndex D depth4) + card (TaggedIndex D depth4) = 640 * card (D × ExtendedLabel D depth4 × ExtendedLabel D depth4) ∧
    card (TaggedIndex D depth4) ≤ card (BoundedIndex D depth4) := by
  have h := Fintype.card_of_bijective (index_partition_bijective (D := D) (depth4 := depth4))
  rw [Fintype.card_sum, Fintype.card_sum] at h
  have e : card (BoundedIndex D depth4) = card (ComplementaryIndex D depth4) * 640 + card (TaggedIndex D depth4) * 1279 := by
    rw [Fintype.card_congr ((Equiv.sumSigmaDistrib fun q : ComplementaryIndex D depth4 ⊕ TaggedIndex D depth4 =>
      Fin (q.elim (fun _ => 640) fun _ => 1279)).trans
      ((Equiv.sigmaEquivProd (ComplementaryIndex D depth4) (Fin 640)).sumCongr
        (Equiv.sigmaEquivProd (TaggedIndex D depth4) (Fin 1279)))),
      Fintype.card_sum, Fintype.card_prod (ComplementaryIndex D depth4), Fintype.card_prod (TaggedIndex D depth4), Fintype.card_fin,
      Fintype.card_fin]
  omega

private lemma exists_two_pow_with_slack {d : ℕ} (hd : 0 < d) :
    ∃ a σ, 2 ^ a = 2 * (d * d) + σ ∧ 2 ^ a ≤ 8 * (d * d) ∧ 2 ^ a ≤ 2 * σ := by
  obtain ⟨q, hq⟩ : ∃ q, q = d * d := ⟨_, rfl⟩
  have hQPos : 0 < q := hq ▸ Nat.mul_pos hd hd
  have h1 : 4 * q < 2 ^ (Nat.log 2 (4 * q) + 1) := Nat.lt_pow_succ_log_self one_lt_two _
  have h2 := Nat.pow_log_le_self 2 (by omega : 4 * q ≠ 0)
  rw [pow_succ] at h1
  rw [← hq]
  refine ⟨Nat.log 2 (4 * q) + 1, 2 ^ Nat.log 2 (4 * q) * 2 - 2 * q, ?_⟩
  rw [pow_succ]
  omega

section Count
variable (hLabelCardLeEightSq : card (ExtendedLabel D depth4) ≤ 8 * (card D * card D)) (h2 : card (ExtendedLabel D depth4) ≤ 2 * card depth4)

include hLabelCardLeEightSq in
lemma card_replicated_le_pow : 40960 * card (BoundedIndex D depth4) ≤ (40960 * card D) ^ 5 := by
  have h := (card_replicated_add (D := D) (depth4 := depth4)).1
  have : card (BoundedIndex D depth4) ≤ 640 * card (D × ExtendedLabel D depth4 × ExtendedLabel D depth4) := by omega
  simp only [Fintype.card_prod] at this
  nlinarith [Nat.mul_le_mul_left (card D) (Nat.mul_le_mul hLabelCardLeEightSq hLabelCardLeEightSq), Nat.zero_le (card D ^ 5)]

include hLabelCardLeEightSq h2 in
lemma card_replicated_le_real :
    (card (BoundedIndex D depth4) : ℝ) ≤ (1 - 4 * 40960⁻¹) * 640 * card (D × ExtendedLabel D depth4 × ExtendedLabel D depth4) := by
  have h := (card_replicated_add (D := D) (depth4 := depth4)).1
  have hk : card (D × ExtendedLabel D depth4 × ExtendedLabel D depth4) ≤ 16 * card (TaggedIndex D depth4) := by
    simp only [Fintype.card_prod]
    nlinarith [Nat.mul_le_mul_left (card D) (Nat.mul_le_mul hLabelCardLeEightSq h2)]
  rify at h hk
  rw [show (1 - 4 * (40960 : ℝ)⁻¹) * 640 = 640 - 1 / 16 by norm_num]
  linarith

end Count

private lemma levelIndex_replicated {level4 s : ℕ} {π : D → Equiv.Perm X} (h : LevelIndex level4 s π) :
    LevelIndex level4 s fun k : BoundedIndex D depth4 => endpointPermutation π k.1 true * (endpointPermutation π k.1 false)⁻¹ := by
  obtain ⟨Y, _, e, hY, hπ⟩ := h
  have hProjectionMem : ∀ l : ExtendedLabel D depth4, extendedKey π l ∈ fiberTranslationCentralizer e := by
    rintro (l | l)
    exacts [hπ _, one_mem _]
  have hvs : ∀ (q : ComplementaryIndex D depth4 ⊕ TaggedIndex D depth4) b, endpointPermutation π q b ∈ fiberTranslationCentralizer e := by
    rintro (k | g) (_ | _)
    exacts [hProjectionMem _, mul_mem (hProjectionMem _) (hπ _), hπ _, hπ _]
  exact ⟨Y, _, e, hY, fun k => mul_mem (hvs _ _) (inv_mem (hvs _ _))⟩

private lemma potential_rescale_le {x x' d L c : ℕ} {δ Ψ leftMap2 Φ realBound : ℝ} (hδ : 0 ≤ δ) (hx : x' ≤ realBound)
    (hΦ : x * d * Ψ ≤ Φ) (h : x' * L ^ 2 * leftMap2 ≤ (1 + δ) * x * Ψ + c * x' ^ 2) :
    x' * (d * (L * L) : ℕ) * leftMap2 ≤ (1 + δ) * Φ + (d * c : ℕ) * realBound ^ 2 := by
  push_cast
  have hd : (0 : ℝ) ≤ d := d.cast_nonneg
  have h1 := mul_le_mul_of_nonneg_left h hd
  have h2 : (1 + δ) * (x * d * Ψ) ≤ (1 + δ) * Φ := mul_le_mul_of_nonneg_left hΦ (by linarith)
  have h3 : (x' : ℝ) ^ 2 ≤ realBound ^ 2 := pow_le_pow_left₀ x'.cast_nonneg hx 2
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hd c.cast_nonneg)
  linarith

private lemma potential_le_sq {u B : ℕ} {δ Φ realBound : ℝ} (hDeltaNonneg : 0 ≤ δ) (hδ : δ ≤ 1) (hCardNonneg6 : 0 ≤ realBound)
    (hX : realBound ≤ B) (hΦ : Φ ≤ B ^ 2) : (1 + δ) * Φ + u * realBound ^ 2 ≤ ((u + 2) * B : ℕ) ^ 2 := by
  push_cast
  have hB : (0 : ℝ) ≤ B := hCardNonneg6.trans hX
  have hu : (0 : ℝ) ≤ u := u.cast_nonneg
  have h1 : (1 + δ) * Φ ≤ 2 * B ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hΦ (by linarith : (0 : ℝ) ≤ 1 + δ),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - δ) (sq_nonneg (B : ℝ))]
  have h2 : (u : ℝ) * realBound ^ 2 ≤ u * B ^ 2 := by gcongr
  nlinarith [mul_nonneg (mul_nonneg hu (by linarith : (0 : ℝ) ≤ u + 3)) (sq_nonneg (B : ℝ)),
    sq_nonneg (B : ℝ)]

private lemma potential_contract_le {x A m u c t : ℕ} {δ y Ψ Φ realBound : ℝ} (hDeltaNonneg : 0 ≤ δ) (hδ : 4 * δ ≤ 1)
    (hΨ : 0 ≤ Ψ) (hΦ : 0 ≤ Φ) (hx : x ≤ realBound) (hy0 : 0 ≤ y) (hy : y ≤ realBound)
    (hm : m ≤ (1 - 4 * δ) * 640 * A) (ht : u + 2 * (m * c) ≤ t)
    (h : x * A * Ψ ≤ (1 + δ) * Φ + u * realBound ^ 2) :
    x * m * ((1 + δ) * (Ψ / 640) + c * x + c * y) ≤ (1 - δ) * Φ + t * realBound ^ 2 := by
  have hx0 : (0 : ℝ) ≤ x := x.cast_nonneg
  have hMCNonneg : (0 : ℝ) ≤ m * c := mul_nonneg m.cast_nonneg c.cast_nonneg
  have hu0 : (0 : ℝ) ≤ u := u.cast_nonneg
  have ht' : ((u + 2 * (m * c) : ℕ) : ℝ) ≤ t := by exact_mod_cast ht
  push_cast at ht'
  have e1 : (1 - 4 * δ) * (1 + δ) ≤ 1 := by nlinarith
  have e2 : (1 - 4 * δ) * (1 + δ) ^ 2 ≤ 1 - δ := by nlinarith [mul_nonneg hDeltaNonneg (mul_nonneg hDeltaNonneg hDeltaNonneg)]
  have s1 := mul_le_mul_of_nonneg_left hm (mul_nonneg hx0 hΨ)
  have s2 := mul_le_mul_of_nonneg_left h (by nlinarith : 0 ≤ (1 + δ) * (1 - 4 * δ))
  have hMulPhiBound := mul_le_mul_of_nonneg_right e2 hΦ
  have hMulUSqBound := mul_le_mul_of_nonneg_right e1 (mul_nonneg hu0 (sq_nonneg realBound))
  have hScaledSqLe := mul_le_mul_of_nonneg_left (mul_self_le_mul_self hx0 hx) hMCNonneg
  have hScaledProdLe := mul_le_mul_of_nonneg_left (mul_le_mul hx hy hy0 (hx0.trans hx)) hMCNonneg
  have hTMulSqLe := mul_le_mul_of_nonneg_right ht' (sq_nonneg realBound)
  have hOneAddDeltaMulLe := mul_le_mul_of_nonneg_left s1 (by linarith : (0 : ℝ) ≤ 1 + δ)
  linarith

private lemma card_le_of_equiv_prod {X' C L : Type} [Fintype X'] [Fintype C] [Nonempty C] [Fintype L]
    (hL : 2 ≤ card L) (ε : X' × (C → L) ≃ X) : card X' * 2 ≤ card X := by
  rw [← Fintype.card_congr ε, Fintype.card_prod, Fintype.card_fun]
  exact Nat.mul_le_mul_left _ (hL.trans (Nat.le_self_pow Fintype.card_ne_zero _))

lemma exists_square_transfer (hh : ∀ 𝓕 p j, hyp 𝓕 p j → HasEqualityFactorization 𝓕 p j) {a : ℕ} (hL : card (ExtendedLabel D depth4) = 2 ^ a)
    (hL2 : 2 ≤ card (ExtendedLabel D depth4))
    (auxiliary_structure_of_components : (card (BoundedIndex D depth4) : ℝ) ≤ (1 - 4 * 40960⁻¹) * 640 * card (D × ExtendedLabel D depth4 × ExtendedLabel D depth4)) (c : ℕ) :
    ∃ t f, transferStep hyp D (BoundedIndex D depth4) 1 (1 - 40960⁻¹) (1 / 2) c t f := by
  have hδ : (0 : ℝ) < 40960⁻¹ := by norm_num
  have hCardEq : card (BinaryVector a) = card (ExtendedLabel D depth4) := by rw [hL]; simp
  obtain ⟨c₁, h₁⟩ := transfer_expansion_along_lift D (BinaryVector a) (ExtendedLabel D depth4) (Fin (2 * card D + 1)) (by simp)
    (Fintype.equivOfCardEq hCardEq) c hδ
  obtain ⟨c₂, h₂⟩ := star D depth4 c₁ hδ
  obtain ⟨t, ht⟩ : ∃ t, t = c₁ + (c₁ * c₂ + c₂) + (card D + 1) +
    (card D * c₁ + 2 * (card (BoundedIndex D depth4) * c₂)) + (6 + c₂ * (card D * c₁ + 3)) := ⟨_, rfl⟩
  refine ⟨t, Module.finrank (ZMod 2) (Fin (2 * card D + 1) → BinaryVector a), ?_⟩
  rintro 𝒜 nR N K level4 s B realBound Φ ok hy hk sd hΦ ⟨X, _, _, π, Ψ, hSym, sym, hBezout, hDistancePotential⟩
  obtain ⟨X', _, _, π', ε, v, lift, sym'⟩ :=
    FiniteConstructions.unfold (F := Fin (2 * card D + 1) → BinaryVector a) sym (sd.levelBound_of_le (c := card D) (by omega))
  have hEpsilonEstimate := card_le_of_equiv_prod (by rwa [hCardEq]) ε
  have hCardNonneg6 : (0 : ℝ) ≤ card X := (card X).cast_nonneg
  have hX' : (card X' : ℝ) * 2 ≤ card X := by exact_mod_cast hEpsilonEstimate
  have hCardXPrimeLe : (card X' : ℝ) ≤ realBound := by linarith [(card X').cast_nonneg (α := ℝ)]
  have hCardXPrimeLeB : card X' ≤ B := by exact_mod_cast hCardXPrimeLe.trans sd.nodes
  have hNestedCostLe : c₂ * (c₁ * (K + 1) + 1) ≤ t * (K + 1) :=
    calc c₂ * (c₁ * (K + 1) + 1) ≤ (c₁ * c₂ + c₂) * (K + 1) := by nlinarith [Nat.zero_le (c₂ * K)]
      _ ≤ t * (K + 1) := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨leftMap2, ns', hLiftSpec⟩ :=
    h₁ 𝒜 X X' π π' ε v nR N K B Ψ lift hBezout (sd.load_of_le (by omega)) (hDistancePotential.trans hΦ)
  have hA : card (D × ExtendedLabel D depth4 × ExtendedLabel D depth4) = card D * (card (ExtendedLabel D depth4) * card (ExtendedLabel D depth4)) := by
    simp only [Fintype.card_prod]
  have hDeltaEstimate := potential_rescale_le (d := card D) hδ.le hCardXPrimeLe hDistancePotential hLiftSpec
  have tb := potential_le_sq (u := card D * c₁) hδ.le (by norm_num) (by linarith) sd.nodes hΦ
  have s₁ := h₂ 𝒜 X' π' nR (N + 6 * B) (c₁ * (K + 1)) ((card D * c₁ + 2) * B) leftMap2 ok (by omega)
    (hh _ _ _ (hy _ (by omega) (by omega))) ns' (lt_of_le_of_lt hNestedCostLe sd.load)
    (by rw [hA]; exact hDeltaEstimate.trans tb)
    sd.index_le (sd.size_le_of_le (Nat.mul_le_mul (by omega) hCardXPrimeLeB) (by omega))
  obtain ⟨Y, _, e, hY, hc⟩ := levelIndex_replicated (depth4 := depth4) sym'
  refine ⟨X', _, ‹_›, _, _, by linarith,
    ⟨Y, _, e, hY.trans (Nat.le_mul_of_pos_left _ (by omega)), hc⟩,
    (s₁.normalize_permutation_endpoints (Equiv.refl _)).mono (by omega) ?_ ?_ hNestedCostLe le_rfl, ?_⟩
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) hCardXPrimeLeB)) _
  · have h1 : c₂ * ((card D * c₁ + 2) * B + card X') ≤ c₂ * (card D * c₁ + 3) * B :=
      calc _ ≤ c₂ * ((card D * c₁ + 2) * B + B) := by gcongr
        _ = _ := by ring
    have h2 : (6 + c₂ * (card D * c₁ + 3)) * B ≤ t * B := Nat.mul_le_mul_right _ (by omega)
    have h3 : (6 + c₂ * (card D * c₁ + 3)) * B = 6 * B + c₂ * (card D * c₁ + 3) * B := by ring
    omega
  · exact potential_contract_le (u := card D * c₁) hδ.le (by norm_num) ns'.nonneg2
      (le_trans (mul_nonneg (by positivity) hBezout.nonneg2) hDistancePotential) hCardXPrimeLe (by positivity)
      (sd.active_bool_bit_count_le (by omega)) auxiliary_structure_of_components (by omega) (by rw [hA]; exact hDeltaEstimate)

lemma exists_square_transfer_fin (hh : ∀ 𝓕 p j, hyp 𝓕 p j → HasEqualityFactorization 𝓕 p j) (D : Type) [Fintype D]
    (hD : 0 < card D) :
    ∃ σ, 0 < card (BoundedIndex D (Fin σ)) ∧ 40960 * card (BoundedIndex D (Fin σ)) ≤ (40960 * card D) ^ 5 ∧
      ∀ c, ∃ t f, transferStep hyp D (BoundedIndex D (Fin σ)) 1 (1 - 40960⁻¹) (1 / 2) c t f := by
  obtain ⟨a, σ, h1, h2, h3⟩ := exists_two_pow_with_slack hD
  have hL : card (ExtendedLabel D (Fin σ)) = 2 ^ a := by rw [card_squareCoords, Fintype.card_fin, h1]
  have hLabelCardLeEightSq : card (ExtendedLabel D (Fin σ)) ≤ 8 * (card D * card D) := hL ▸ h2
  have h2' : card (ExtendedLabel D (Fin σ)) ≤ 2 * card (Fin σ) := by rw [hL, Fintype.card_fin]; exact h3
  have hL2 : 2 ≤ card (ExtendedLabel D (Fin σ)) := by
    have := Nat.mul_pos hD hD
    rw [card_squareCoords]; omega
  have hP : 0 < card (D × ExtendedLabel D (Fin σ) × ExtendedLabel D (Fin σ)) := by
    rw [Fintype.card_prod, Fintype.card_prod]
    exact Nat.mul_pos hD (Nat.mul_pos (by omega) (by omega))
  obtain ⟨h4, h5⟩ := card_replicated_add (D := D) (depth4 := Fin σ)
  exact ⟨σ, by omega, card_replicated_le_pow hLabelCardLeEightSq, fun c => exists_square_transfer hh hL hL2 (card_replicated_le_real hLabelCardLeEightSq h2') c⟩

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
