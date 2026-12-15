/- Reading edition
Defines step budgets, contraction transfer steps and composition constants, then proves
monotonicity, reflexivity and transitivity of transfer steps using arithmetic bounds on
loads, sizes and quadratic potentials.
-/

module

public import P.Auxiliary.B.BoundedEqualityExpansionTransforms

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {D D' D'' : Type} [Fintype D] [Fintype D'] [Fintype D'']
  {hyp : GradedFunctionFamily → GadgetParams → ℕ → Prop}

lemma HasPermutationExpansion.mono {𝒜 c nR N K level4 s realBound Φ c' nRUpper N' K' volBoundPrime xBoundPrime Φ'}
    (h : HasPermutationExpansion 𝒜 c D nR N K level4 s realBound Φ) (hc : c ≤ c') (hR : nR ≤ nRUpper) (hN : N ≤ N') (hK : K ≤ K')
    (hY : level4 ≤ volBoundPrime) (hX : realBound ≤ xBoundPrime) (hΦ : Φ ≤ Φ') :
    HasPermutationExpansion 𝒜 c' D nRUpper N' K' volBoundPrime s xBoundPrime Φ' := by
  obtain ⟨X, _, hn, π, Ψ, h1, ⟨Y, _, eq, hY', hs⟩, h3, h4⟩ := h
  exact ⟨X, _, hn, π, Ψ, h1.trans hX, ⟨Y, _, eq, hY'.trans hY, hs⟩, h3.mono hc hR hN hK le_rfl,
    h4.trans hΦ⟩

lemma HasPermutationExpansion.state_weight_nonneg {𝒜 c nR N K level4 s realBound Φ} (h : HasPermutationExpansion 𝒜 c D nR N K level4 s realBound Φ) : 0 ≤ realBound := by
  obtain ⟨X, _, _, π, Ψ, h1, -⟩ := h
  exact (Nat.cast_nonneg _).trans h1

lemma HasPermutationExpansion.up {𝒜 c q nR N K level4 s realBound Φ} (h : HasPermutationExpansion 𝒜 c D nR N K level4 s realBound Φ) (hK : K < 𝒜.z)
    (hq : 2 * c + 412 ≤ q) :
    HasPermutationExpansion (𝒜.up q) 0 D nR N K level4 s realBound Φ := by
  obtain ⟨X, _, hn, π, Ψ, h1, h2, h3, h4⟩ := h
  exact ⟨X, _, hn, π, Ψ, h1, h2, h3.up hK hq, h4⟩

lemma ExpansionContext.next_next (𝒜 : ExpansionContext) (e e' : ℕ) : (𝒜.next e).next e' = 𝒜.next (e + e') := by
  simp [add_assoc]

structure StepBudget (𝒜 : ExpansionContext) (c nR K level4 s B : ℕ) (realBound : ℝ) : Prop where
  load : c * (K + 1) < 𝒜.z
  hNodesLt : c * level4 < 2 ^ s
  nodes : realBound ≤ B
  index : nR + c * B * 𝒜.z ≤ 𝒜.nb
  size : c * B * 𝒜.Γ.budget c ≤ 𝒜.nb
  activeBoolBitCount : (c * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ realBound

def transferStep (hyp : GradedFunctionFamily → GadgetParams → ℕ → Prop) (D D' : Type) [Fintype D] [Fintype D'] (e : ℕ) (l w : ℝ)
    (c c' f : ℕ) : Prop :=
  ∀ (𝒜 : ExpansionContext) nR N K level4 s (B : ℕ) (realBound Φ : ℝ), 𝒜.withinBounds → 𝒜.satisfiesStageHypotheses hyp → 𝒜.k + e ≤ 𝒜.km →
    StepBudget 𝒜 c' nR K level4 s B realBound → Φ ≤ B ^ 2 → HasPermutationExpansion 𝒜 c D nR N K level4 (s + f) realBound Φ →
    HasPermutationExpansion (𝒜.next e) c' D' (nR + c' * B * 𝒜.z) (N + c' * B) (c' * (K + 1)) (c' * level4) s (w * realBound)
      (l * Φ + c' * realBound ^ 2)

lemma transfer_iff_forall_step {e l w} : SingleStepContraction hyp D D' e l w ↔ ∀ c, ∃ c' f, transferStep hyp D D' e l w c c' f := by
  constructor <;> intro h c <;> obtain ⟨c', f, h⟩ := h c <;>
    refine ⟨c', f, fun 𝒜 nR N K level4 s B realBound Φ h1 h2 h3 => ?_⟩
  · exact fun sd hΦ => h 𝒜 nR N K level4 s B realBound Φ h1 h2 h3 sd.1 sd.2 sd.3 hΦ sd.4 sd.5 sd.6
  · exact fun hBoundedPredsDefinable hExistsScalarsFormula hDeltaLe hΦ hFourCoordinateTensor hJacobianCertDefinable hBoundedEquivDefinable => h 𝒜 nR N K level4 s B realBound Φ h1 h2 h3 ⟨hBoundedPredsDefinable, hExistsScalarsFormula, hDeltaLe, hFourCoordinateTensor, hJacobianCertDefinable, hBoundedEquivDefinable⟩ hΦ

namespace StepBudget
variable {𝒜 : ExpansionContext} {t c nR K level4 s s' B : ℕ} {realBound : ℝ}

lemma load_of_le (h : StepBudget 𝒜 t nR K level4 s B realBound) (hc : c ≤ t) : c * (K + 1) < 𝒜.z :=
  (Nat.mul_le_mul_right _ hc).trans_lt h.load

lemma levelBound_of_le (h : StepBudget 𝒜 t nR K level4 s B realBound) (hc : c ≤ t) : c * level4 < 2 ^ s :=
  (Nat.mul_le_mul_right _ hc).trans_lt h.hNodesLt

lemma index_le (h : StepBudget 𝒜 t nR K level4 s B realBound) : nR ≤ 𝒜.nb :=
  (Nat.le_add_right _ _).trans h.index

lemma size_le_of_le (h : StepBudget 𝒜 t nR K level4 s B realBound) {n : ℕ} (hn : n ≤ t * B) (hc : c ≤ t) :
    n * 𝒜.Γ.budget c ≤ 𝒜.nb :=
  (Nat.mul_le_mul hn (budget_mono hc)).trans h.size

lemma weight_lower_of_le (h : StepBudget 𝒜 t nR K level4 s B realBound) (hc : c ≤ t) : (c * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ realBound :=
  le_trans (by exact_mod_cast Nat.mul_le_mul_right _ hc) h.activeBoolBitCount

lemma active_bool_bit_count_le (h : StepBudget 𝒜 t nR K level4 s B realBound) (ht : 1 ≤ t) : (𝒜.z * 𝒜.σ₁ : ℝ) ≤ realBound :=
  le_trans (by exact_mod_cast Nat.le_mul_of_pos_left (𝒜.z * 𝒜.σ₁) ht) h.activeBoolBitCount

lemma mono (h : StepBudget 𝒜 t nR K level4 s B realBound) (hc : c ≤ t) (hs : s ≤ s') :
    StepBudget 𝒜 c nR K level4 s' B realBound :=
  ⟨h.load_of_le hc, (h.levelBound_of_le hc).trans_le (Nat.pow_le_pow_right two_pos hs), h.nodes,
    le_trans (by gcongr) h.index,
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ hc) (budget_mono hc)).trans h.size,
    h.weight_lower_of_le hc⟩

end StepBudget

structure CompositionConstants (l l' w : ℝ) (a b m t : ℕ) : Prop where
  one_le : 1 ≤ m
  sum_le3 : l + a ≤ m
  auxiliary_structure_of_components : l' ≤ m
  load : a * b + b ≤ t
  count : a + b * m ≤ t
  total_le : a * m + b ≤ t
  activeBoolBitCount : b ≤ w * t

lemma exists_compositionConstants {l l' w : ℝ} (hl : 0 ≤ l) (hl' : 0 ≤ l') (hw : 0 < w) (a b : ℕ) :
    ∃ m t, CompositionConstants l l' w a b m t := by
  obtain ⟨m, hm⟩ := exists_nat_ge (l' + l + a + 1)
  obtain ⟨u, hu⟩ := exists_nat_ge (b / w)
  obtain ⟨t, ht⟩ : ∃ t, t = a * b + b + (a + b * m) + (a * m + b) + u := ⟨_, rfl⟩
  have ha : (0 : ℝ) ≤ a := a.cast_nonneg
  have hut : (u : ℝ) ≤ t := by exact_mod_cast (by omega : u ≤ t)
  rw [div_le_iff₀ hw] at hu
  exact ⟨m, t, by exact_mod_cast (by linarith : (1 : ℝ) ≤ m), by linarith, by linarith, by omega,
    by omega, by omega, by nlinarith⟩

namespace CompositionConstants
variable {l l' w : ℝ} {a b m t : ℕ} (h : CompositionConstants l l' w a b m t)
include h

lemma load_bound (K : ℕ) : b * (a * (K + 1) + 1) ≤ t * (K + 1) := by
  nlinarith [Nat.mul_le_mul_right (K + 1) h.load, Nat.zero_le (b * K)]

lemma level_mul_le (level4 : ℕ) : b * (a * level4) ≤ t * level4 := by
  calc b * (a * level4) = (a * b) * level4 := by ring
    _ ≤ t * level4 := Nat.mul_le_mul_right _ (by   have := h.load; omega)

lemma extended_state_factor_count_le (B : ℕ) : a * B + b * (m * B) ≤ t * B := by
  calc a * B + b * (m * B) = (a + b * m) * B := by ring
    _ ≤ t * B := Nat.mul_le_mul_right _ h.count

lemma index_le (nR B z : ℕ) : nR + a * B * z + b * (m * B) * z ≤ nR + t * B * z := by
  calc nR + a * B * z + b * (m * B) * z = nR + (a * B + b * (m * B)) * z := by ring
    _ ≤ nR + t * B * z := Nat.add_le_add_left (Nat.mul_le_mul_right z (h.extended_state_factor_count_le B)) nR

lemma homogeneous_vanish_of_generic {𝒜 : ExpansionContext} {nR K level4 s B : ℕ} {realBound : ℝ} (sd : StepBudget 𝒜 t nR K level4 s B realBound) (e : ℕ)
    (hw0 : 0 ≤ w) (hw : w ≤ 1) (hX : 0 ≤ realBound) :
    StepBudget (𝒜.next e) b (nR + a * B * 𝒜.z) (a * (K + 1)) (a * level4) s (m * B) (w * realBound) := by
  refine ⟨(h.load_bound K).trans_lt sd.load, (h.level_mul_le level4).trans_lt sd.hNodesLt,
    (mul_le_of_le_one_left hX hw).trans
      (sd.nodes.trans (by exact_mod_cast Nat.le_mul_of_pos_left B h.one_le)),
    (h.index_le nR B 𝒜.z).trans sd.index,
    sd.size_le_of_le (by have := h.extended_state_factor_count_le B; omega) (by have := h.load; omega), ?_⟩
  show ((b * (𝒜.z * 𝒜.σ₁) : ℕ) : ℝ) ≤ w * realBound
  have h1 := mul_le_mul_of_nonneg_left sd.activeBoolBitCount hw0
  have h2 := mul_le_mul_of_nonneg_right h.activeBoolBitCount (by positivity : (0 : ℝ) ≤ 𝒜.z * 𝒜.σ₁)
  push_cast at h1 ⊢
  linarith

lemma quadratic_cost_le {B : ℕ} {realBound Φ : ℝ} (hl : 0 ≤ l) (hCardNonneg6 : 0 ≤ realBound) (hX : realBound ≤ B) (hΦ : Φ ≤ B ^ 2) :
    l * Φ + a * realBound ^ 2 ≤ (m * B : ℕ) ^ 2 := by
  push_cast
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast h.one_le
  linarith [mul_le_mul_of_nonneg_left hΦ hl,
    mul_le_mul_of_nonneg_right h.sum_le3 (sq_nonneg (B : ℝ)),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hCardNonneg6 hX 2) a.cast_nonneg,
    mul_le_mul_of_nonneg_right (le_self_pow₀ hm two_ne_zero) (sq_nonneg (B : ℝ))]

lemma potential_compose_le {realBound Φ : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 1) (hX : 0 ≤ realBound) :
    l' * (l * Φ + a * realBound ^ 2) + b * (w * realBound) ^ 2 ≤ l' * l * Φ + t * realBound ^ 2 := by
  have hAMulMAddBLeT : ((a * m + b : ℕ) : ℝ) ≤ t := by exact_mod_cast h.total_le
  push_cast at hAMulMAddBLeT
  linarith [mul_le_mul_of_nonneg_right h.auxiliary_structure_of_components (by positivity : (0 : ℝ) ≤ a * realBound ^ 2),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hw0 hX) (mul_le_of_le_one_left hX hw) 2)
      b.cast_nonneg, mul_le_mul_of_nonneg_right hAMulMAddBLeT (sq_nonneg realBound)]

end CompositionConstants

lemma transferStep.refl2 (c : ℕ) : transferStep hyp D D 0 1 1 c (c + 1) 0 := by
  intro 𝒜 nR N K level4 s B realBound Φ _ _ _ _ _ hP
  exact hP.mono (Nat.le_succ c) (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    ((Nat.le_succ K).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos c)))
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos c)) (one_mul realBound).ge
    (by rw [one_mul]; exact le_add_of_nonneg_right (by positivity))

lemma transferStep.trans {e e' c a b m t f g : ℕ} {l l' w w' : ℝ} (h : transferStep hyp D D' e l w c a f)
    (h' : transferStep hyp D' D'' e' l' w' a b g) (hc : CompositionConstants l l' w a b m t) (hl : 0 ≤ l)
    (hw0 : 0 ≤ w) (hw : w ≤ 1) : transferStep hyp D D'' (e + e') (l' * l) (w' * w) c t (g + f) := by
  intro 𝒜 nR N K level4 s B realBound Φ hO hH hk sd hΦ hP
  have hCardNonneg6 := hP.state_weight_nonneg
  have h1 := h 𝒜 nR N K level4 (s + g) B realBound Φ hO hH (by omega) (sd.mono (by have := hc.count; omega)
    (Nat.le_add_right s g)) hΦ (by rwa [add_assoc])
  have h2 := h' (𝒜.next e) _ _ _ _ s (m * B) _ _ hO hH (by show 𝒜.k + e + e' ≤ 𝒜.km; omega)
    (hc.homogeneous_vanish_of_generic sd e hw0 hw hCardNonneg6) (hc.quadratic_cost_le hl hCardNonneg6 sd.nodes hΦ) h1
  rw [← ExpansionContext.next_next]
  exact h2.mono (by have := hc.load; omega) (hc.index_le nR B 𝒜.z)
    (by have := hc.extended_state_factor_count_le B; omega) (hc.load_bound K) (hc.level_mul_le level4) (mul_assoc _ _ _).symm.le
    (hc.potential_compose_le hw0 hw hCardNonneg6)

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
