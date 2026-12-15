/- Reading edition
Builds products of coded, shifted base functions over dyadic blocks and derives bounds on
representation size, weighted norm, and coefficient support.
-/

module

public import P.Auxiliary.G.GraphSizeBoundsAndRankedSelection
public import P.Auxiliary.L.LocalCircuitsWithAdvice
import P.Auxiliary.S.ShiftedLookupGraphBounds

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
set_option maxRecDepth 8000
variable {l a n bitCount : ℕ} {𝓜 : BaseFamily l} (e : ∀ k, 𝓜.RelationInput k ↪ Fin a) (cd : 𝓜.squareCoords → Fin bitCount → F)
abbrev ShiftedBaseIndex (bitCount l a n : ℕ) := Fin bitCount ⊕ Fin a × Fin l ⊕ Fin a × Fin n
def selectedShiftedBase (baseSelection : Fin bitCount → F) (sh : Fin a × Fin l → F) (u : Fin a → LatticeExpression l) : LaurentPoly :=
  ∏ k, if baseSelection = cd k then 𝓜.base k fun r p => u (e k r) (p + fun i => sh (e k r, i)) else 1
def ConsistentWithZero {J T V : Type} [Zero T] [Zero V] (t : J → T) (v : J → V) : Prop :=
  ∀ j j' : Option J, j.elim 0 t = j'.elim 0 t → j.elim 0 v = j'.elim 0 v
lemma consistent_iff_exists_assignment {J A T V : Type} [Zero T] [Zero V] {c : Option A ↪ T} (hc : c none = 0) (t : J → Option A)
    (v : J → V) : ConsistentWithZero (fun j => c (t j)) v ↔
      ∃ w : A → V, (∀ i, (∀ j, t j ≠ some i) → w i = 0) ∧ ∀ j, v j = (t j).elim 0 w := by
  simp only [ConsistentWithZero, Option.forall, Option.elim_none, Option.elim_some, ← hc, c.injective.eq_iff]
  refine ⟨fun h => ⟨fun i => if h : ∃ j, t j = some i then v h.choose else 0,
    fun i hi => dif_neg (not_exists.2 hi), fun j => ?_⟩, fun ⟨w, _, h⟩ => ?_⟩
  · rcases ht : t j with _ | i
    · exact (h.2 j).1 ht
    · have : ∃ j, t j = some i := ⟨j, ht⟩
      rw [Option.elim_some, dif_pos this]
      exact (h.2 j).2 _ (ht.trans this.choose_spec.symm)
  · simp only [h]
    exact ⟨⟨fun _ => trivial, fun j e => by rw [← e]; rfl⟩, fun j => ⟨fun e => by rw [e]; rfl, fun j' e => by rw [e]⟩⟩

variable {StateSequenceIndex ShiftIndex : Type} [Fintype StateSequenceIndex] [Fintype ShiftIndex]
def consistentBlockSum (coefficients : StateSequenceIndex → ShiftedBaseIndex bitCount l a n → F) (down2 : ShiftIndex → Fin n → F) (w : ShiftIndex → LatticeExpression l) : LaurentPoly :=
  ∑ u : StateSequenceIndex × Fin a → LatticeExpression l, indicator2 (ConsistentWithZero (Sum.elim (fun j k => coefficients j.1 (.inr (.inr (j.2, k)))) down2) (Sum.elim u w)) *
    ∏ j, selectedShiftedBase e cd (fun k => coefficients j (.inl k)) (fun k => coefficients j (.inr (.inl k))) fun r => u (j, r)

private lemma shifted_base_cost_bound [Val] {ι : Type} {s : ℕ} (h : ∀ k, hasCubeInputSize s (𝓜.base k)) (baseSelection : Fin bitCount → ι)
    (sh : Fin a × Fin l → ι) (u : Fin a → BinaryVector l → ι) :
    hasSizeBound (card 𝓜.squareCoords + (card 𝓜.squareCoords * (5 * bitCount + 1) + (a * 2 ^ l +
      (a * (1000 * (2 ^ l + 2 ^ l) * (l + 1 + 1) * (l + 1 + 1) ^ 2) + card 𝓜.squareCoords * (10 * s))))) fun x =>
      selectedShiftedBase e cd (fun k => x (baseSelection k)) (fun k => x (sh k)) fun r p => x (u r p) := by
  have hCardEstimate := hasGraphSizeBound.assembleBits (g := fun (x : ι → F) k => indicator2 ((fun i => x (baseSelection i)) = cd k)) fun k => coordinate_equality_graph_size baseSelection (cd k)
  have args := hasGraphSizeBound.pi_family fun r => shifted_lookup_graph_size (ι := ι ⊕ 𝓜.squareCoords) (fun i => .inl (sh (r, i))) fun p => .inl (u r p)
  have ops := prod_uniform fun k => conditional_rule ((ι ⊕ 𝓜.squareCoords) ⊕ Fin a × BinaryVector l) _ _ _ (DependsOnOneCoord.coord3 (.inl (.inr k)))
    (reindex_vars (h k) fun p => .inr (e k p.1, p.2))
  refine (hCardEstimate.use (args.use ops)).mono (by simp) fun x => ?_
  simp only [selectedShiftedBase, Sum.elim_inl, Sum.elim_inr, indicator_eq_one_iff]

private lemma shifted_base_cost_le_pow [Val] {ι : Type} {s q : ℕ} (h : ∀ k, hasCubeInputSize s (𝓜.base k)) (baseSelection : Fin bitCount → ι)
    (sh : Fin a × Fin l → ι) (u : Fin a → BinaryVector l → ι) (h2 : card 𝓜.squareCoords + bitCount ≤ q) (h3 : a + 999 ≤ q)
    (hThousandLeQ : 1000 ≤ q) (h4 : l ≤ q) (h6 : 2 ^ l ≤ s) : hasSizeBound (s * q ^ 25) fun x =>
      selectedShiftedBase e cd (fun k => x (baseSelection k)) (fun k => x (sh k)) fun r p => x (u r p) := by
  refine of_size_le (shifted_base_cost_bound e cd h baseSelection sh u) ?_
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have hL : 0 < 2 ^ l := by positivity
  have hl : l + 1 + 1 ≤ q ^ 2 := by nlinarith
  have hk : 5 * bitCount + 1 ≤ q ^ 2 := by nlinarith
  have hCardEstimate : card 𝓜.squareCoords + card 𝓜.squareCoords * (5 * bitCount + 1) ≤ s * q ^ 5 :=
    le_trans (le_trans (by pb) (pow_mono_exponent (by omega))) (Nat.le_mul_of_pos_left _ (by omega))
  rw [← add_assoc]
  generalize 2 ^ l = L at *
  nb

private lemma block_sum_cost_bound [Val] {ι : Type} [Nonempty ι] {s σ q N : ℕ} (h : ∀ k, hasCubeInputSize s (𝓜.base k))
    (coefficients : StateSequenceIndex → ShiftedBaseIndex bitCount l a n → ι) (down2 : ShiftIndex → Fin n → ι) (w : ShiftIndex → BinaryVector l → ι) (hi : card StateSequenceIndex ≤ N) (ho : card ShiftIndex ≤ N)
    (hN : 1 ≤ N) (hσ : N * (a + 2) ≤ 2 ^ σ) (hσ' : σ + 1 ≤ q ^ 2) (h2 : card 𝓜.squareCoords + bitCount ≤ q) (h3 : a + 999 ≤ q)
    (hThousandLeQ : 1000 ≤ q) (h4 : l ≤ q) (h5 : n ≤ 2 ^ l) (h6 : 2 ^ l ≤ s) : hasSizeBound (N * (s * q ^ 50)) fun x =>
      consistentBlockSum e cd (fun j k => x (coefficients j k)) (fun j k => x (down2 j k)) fun j k => x (w j k) := by
  have hOptionCardLe : card (Option (StateSequenceIndex × Fin a ⊕ ShiftIndex)) ≤ N * (a + 2) := by simp; nlinarith
  have cons := consistency_rule (ι ⊕ (StateSequenceIndex × Fin a) × BinaryVector l) _ (Fin n) (BinaryVector l) σ
    (fun x j => j.elim 0 (Sum.elim (fun j k => x (.inl (coefficients j.1 (.inr (.inr (j.2, k)))))) fun j k => x (.inl (down2 j k))))
    (fun x j => j.elim 0 (Sum.elim (fun j p => x (.inr (j, p))) fun j p => x (.inl (w j p)))) (hOptionCardLe.trans hσ)
    (by rintro (_ | _ | _) _; exacts [DependsOnOneCoord.const _, DependsOnOneCoord.coord3 _, DependsOnOneCoord.coord3 _])
    (by rintro (_ | _ | _) _; exacts [DependsOnOneCoord.const _, DependsOnOneCoord.coord3 _, DependsOnOneCoord.coord3 _])
  have sumEmbed := prod_uniform fun j => shifted_base_cost_le_pow (ι := ι ⊕ (StateSequenceIndex × Fin a) × BinaryVector l) e cd h (fun k => .inl (coefficients j (.inl k)))
    (fun k => .inl (coefficients j (.inr (.inl k)))) (fun r p => .inr ((j, r), p)) h2 h3 hThousandLeQ h4 h6
  refine (sum_aux_vars (cons.mul sumEmbed)).mono ?_ fun x => by rw [consistentBlockSum, ← sum_uncurry]; rfl
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card]
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have hL : 0 < 2 ^ l := by positivity
  generalize 2 ^ l = L at *
  have hPowRefl := le_refl (s * q ^ 25)
  calc _ ≤ N * a * L + (1000 * (N * (a + 2)) * (n + L + 1) * (σ + 1) ^ 2 + N * (s * q ^ 25)) := by gcongr
    _ = N * (a * L + (1000 * (a + 2) * (n + L + 1) * (σ + 1) ^ 2 + s * q ^ 25)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by nb)

private lemma shifted_base_eq_one_or_base (hc : cd.Injective) (baseSelection sh u) :
    selectedShiftedBase e cd baseSelection sh u = 1 ∨ ∃ k x, selectedShiftedBase e cd baseSelection sh u = 𝓜.base k x := by
  by_cases h : ∃ k, baseSelection = cd k
  · obtain ⟨k, rfl⟩ := h
    exact .inr ⟨k, _, by simp only [selectedShiftedBase, hc.eq_iff, Fintype.prod_ite_eq]; rfl⟩
  · exact .inl (prod_eq_one fun k _ => ite_eq_right fun hk => h ⟨k, hk⟩)

private lemma block_sum_support_range {lo hi : ℕ} (hc : cd.Injective) (h : ∀ k x, VarsInRange lo hi (𝓜.base k x)) (coefficients : StateSequenceIndex → ShiftedBaseIndex bitCount l a n → F)
    (down2 : ShiftIndex → Fin n → F) (w : ShiftIndex → LatticeExpression l) : VarsInRange lo hi (consistentBlockSum e cd coefficients down2 w) := by
  refine VarsInRange.sum2 fun u _ => (IsSign.indicator2 _).f670928.mul (VarsInRange.abelianProd fun j _ => ?_)
  rcases shifted_base_eq_one_or_base e cd hc _ _ _ with h1 | ⟨k, x, h1⟩ <;> rw [h1]
  exacts [IsSign.one2.f670928, h k x]

private lemma block_sum_norm_le {D toExponent2 : ℕ} (hc : cd.Injective) (h : ∀ k x, norm2 D (𝓜.base k x) ≤ 2 ^ toExponent2)
    (coefficients : StateSequenceIndex → ShiftedBaseIndex bitCount l a n → F) (down2 : ShiftIndex → Fin n → F) (w : ShiftIndex → LatticeExpression l) :
    norm2 D (consistentBlockSum e cd coefficients down2 w) ≤ 2 ^ (card StateSequenceIndex * (a * 2 ^ l + toExponent2)) := by
  have hNormLeTwoPow : ∀ baseSelection sh u, norm2 D (selectedShiftedBase e cd baseSelection sh u) ≤ 2 ^ toExponent2 := fun baseSelection sh u => by
    rcases shifted_base_eq_one_or_base e cd hc baseSelection sh u with h1 | ⟨k, x, h1⟩ <;> rw [h1]
    exacts [norm_one3.trans_le (one_le_pow₀ one_le_two), h k x]
  have term : ∀ (p : Prop) (f : StateSequenceIndex → LaurentPoly), (∀ j, norm2 D (f j) ≤ 2 ^ toExponent2) →
      norm2 D (indicator2 p * ∏ j, f j) ≤ 2 ^ (card StateSequenceIndex * toExponent2) := fun p f hf =>
    calc _ ≤ norm2 D (indicator2 p) * norm2 D (∏ j, f j) := norm_mul_le2
      _ ≤ 1 * ∏ _j : StateSequenceIndex, (2 : ℝ) ^ toExponent2 := mul_le_mul (norm_indicator_le_one p)
          ((norm_prod_le _ _).trans (prod_le_prod₀ (fun j _ => normOf_nonneg _ _) fun j _ => hf j))
          (normOf_nonneg _ _) zero_le_one
      _ = _ := by simp [← pow_mul, mul_comm]
  refine (norm_sum_le2 _ _).trans ((sum_le_card_nsmul _ _ _ fun u _ => term _ _ fun j => hNormLeTwoPow _ _ _).trans_eq ?_)
  simp only [card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card, nsmul_eq_mul, ← pow_mul]
  push_cast
  rw [← pow_add]
  congr 1
  ring

private lemma block_sum_zero_eq_one (h0 : ∀ k, cd k ≠ 0) : consistentBlockSum e cd (0 : StateSequenceIndex → ShiftedBaseIndex bitCount l a n → F) (0 : ShiftIndex → Fin n → F) 0 = 1 := by
  have hAtZeroEqOne : ∀ sh u, selectedShiftedBase e cd (fun _ => 0) sh u = 1 := fun sh u =>
    prod_eq_one fun k _ => ite_eq_right fun hk => h0 k hk.symm
  have hZeroFamily : ∀ u : StateSequenceIndex × Fin a → LatticeExpression l, ConsistentWithZero (Sum.elim (fun (_ : StateSequenceIndex × Fin a) (_ : Fin n) => (0 : F)) (0 : ShiftIndex → Fin n → F))
      (Sum.elim u (0 : ShiftIndex → LatticeExpression l)) ↔ u = 0 := fun u => by
    refine ⟨fun H => funext fun j => H (some (.inl j)) none rfl, ?_⟩
    rintro rfl (_ | _ | _) (_ | _ | _) - <;> rfl
  simp only [consistentBlockSum, Pi.zero_apply, hAtZeroEqOne, hZeroFamily]
  exact (sum_indicator_eq_mul_right 0 _).trans prod_const_one

variable (J M γ : ℕ)
abbrev DyadicBlock := Σ j : Fin (J + 1), Fin (2 ^ (M - j))
abbrev DyadicOutputIndex := Σ p : DyadicBlock J M, Fin (2 ^ p.1.1 * 1)
abbrev TaggedExpansionIndex (bitCount l a : ℕ) := DyadicBlock J M × Bool × Fin (2 ^ J * γ + 1) × ShiftedBaseIndex bitCount l a J
end
noncomputable section
variable {l a bitCount : ℕ} {𝓜 : BaseFamily l} (e : ∀ k, 𝓜.RelationInput k ↪ Fin (a + 1)) (cd : 𝓜.squareCoords → Fin bitCount → F) (J M γ : ℕ)
def dyadicBlockProduct (x : TaggedExpansionIndex J M γ bitCount l (a + 1) ⊕ DyadicOutputIndex J M × BinaryVector l → F) : LaurentPoly :=
  ∏ p : DyadicBlock J M, consistentBlockSum e cd (fun (s : Fin (2 ^ p.1.1 * γ)) k => x (.inl (p, false, Fin.ofNat _ s, k)))
    (fun (s : Fin (2 ^ p.1.1 * 1)) k => x (.inl (p, true, Fin.ofNat _ s, .inr (.inr (0, k)))))
    fun s b => x (.inr (⟨p, s⟩, b))
variable {J M γ}
private lemma sum_dyadic_block_sizes (h : J ≤ M) (t : ℕ) : ∑ p : DyadicBlock J M, 2 ^ p.1.1 * t = (J + 1) * 2 ^ M * t := by
  have cls : ∀ j : Fin (J + 1), ∑ _p : Fin (2 ^ (M - j)), 2 ^ j.1 * t = 2 ^ M * t := fun j => by
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
  simp only [Fintype.sum_sigma, cls]
  simp [mul_assoc]
lemma dyadic_output_card (h : J ≤ M) : card (DyadicOutputIndex J M) = (J + 1) * 2 ^ M := by
  rw [Fintype.card_sigma]
  simpa only [Fintype.card_fin, mul_one] using sum_dyadic_block_sizes h 1
lemma dyadic_input_card_le (h : J ≤ M) :
    card (TaggedExpansionIndex J M γ bitCount l a) ≤ (J + 1) * 2 ^ M * (2 * (2 ^ J * γ + 1)) * (bitCount + a * (l + J)) := by
  have hBlockCardLe : card (DyadicBlock J M) ≤ card (DyadicOutputIndex J M) :=
    Fintype.card_le_of_injective (fun p => ⟨p, 0, by positivity⟩) fun _ _ h => congrArg Sigma.fst h
  rw [Fintype.card_prod, mul_assoc _ (2 * _), ← dyadic_output_card h]
  exact Nat.mul_le_mul hBlockCardLe (by simp [mul_assoc, mul_add a])
lemma dyadic_product_zero_eq_one (h0 : ∀ k, cd k ≠ 0) : dyadicBlockProduct e cd J M γ 0 = 1 := prod_eq_one fun p _ => block_sum_zero_eq_one e cd h0
theorem dyadic_product_cost_bound [Val] {s q : ℕ} (h : ∀ k, hasCubeInputSize s (𝓜.base k)) (hM : J ≤ M) (hγ : 1 ≤ γ) (h1 : 2 ^ J * γ ≤ 2 ^ l)
    (h2 : card 𝓜.squareCoords + bitCount ≤ q) (h3 : a + 1000 ≤ q) (h4 : l ≤ q) (h5 : J ≤ l) (h6 : 2 ^ l ≤ s) :
    hasSizeBound ((J + 1) * 2 ^ M * γ * (s * q ^ 50)) (dyadicBlockProduct e cd J M γ) := by
  have : Nonempty (TaggedExpansionIndex J M γ bitCount l (a + 1) ⊕ DyadicOutputIndex J M × BinaryVector l) :=
    ⟨.inr (⟨⟨0, 0, by positivity⟩, 0, by positivity⟩, 0)⟩
  have hJLeTwoPow : J ≤ 2 ^ l := h5.trans Nat.lt_two_pow_self.le
  have hBlockScaleLe : ∀ p : DyadicBlock J M, 2 ^ p.1.1 * γ * (a + 1 + 2) ≤ 2 ^ (l + q) := fun p => by
    have := Nat.mul_le_mul_right γ (two_pow_mono (by omega : p.1.1 ≤ J))
    have := Nat.lt_two_pow_self (n := q)
    rw [pow_add]
    exact Nat.mul_le_mul (by omega) (by omega)
  refine of_size_le (hasSizeBound.prod_sum_size fun p : DyadicBlock J M => block_sum_cost_bound e cd h (N := 2 ^ p.1.1 * γ) _ _ _ (by simp) (by simpa)
    (Nat.mul_pos (by positivity) hγ) (hBlockScaleLe p) (by nlinarith) h2 (by omega) (by omega) h4 hJLeTwoPow h6) ?_
  simp only [mul_assoc (2 ^ _) γ, sum_dyadic_block_sizes hM, mul_assoc _ γ, le_refl]
theorem dyadic_product_norm_and_support {D toExponent2 lo hi : ℕ} (hc : cd.Injective) (h : ∀ k x, norm2 D (𝓜.base k x) ≤ 2 ^ toExponent2 ∧ VarsInRange lo hi (𝓜.base k x))
    (hM : J ≤ M) (x) : norm2 D (dyadicBlockProduct e cd J M γ x) ≤ 2 ^ ((J + 1) * 2 ^ M * γ * ((a + 1) * 2 ^ l + toExponent2)) ∧
      VarsInRange lo hi (dyadicBlockProduct e cd J M γ x) := by
  refine ⟨(norm_prod_le _ _).trans ?_, VarsInRange.abelianProd fun p _ => block_sum_support_range e cd hc (fun k x => (h k x).2) _ _ _⟩
  refine (prod_le_prod₀ (fun p _ => normOf_nonneg _ _) fun p _ => block_sum_norm_le e cd hc (fun k x => (h k x).1) _ _ _).trans_eq ?_
  simp only [prod_pow_eq_pow_sum, Fintype.card_fin, mul_assoc (2 ^ _) γ, sum_dyadic_block_sizes hM, mul_assoc _ γ]

end
end AuxiliaryTheory.SignedSumProduct
