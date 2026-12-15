/- Reading edition
Packs masked agreement data on four vertices into shared lookup and channel vectors using
reversible block orderings, proves the packed sum recovers the scheme polynomial, and
bounds the circuit size of each ring factor.
-/

module
public import P.Auxiliary.F.FourVertexSchemeTerms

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

namespace IndexBounds

def vertexMap : Fin 4 → Fin 4 := ![0, 2, 0, 1]
def channelSide : Fin 4 → Bool := ![false, false, true, true]
lemma channel_of_representative_side : ∀ s, sharedEdgeIndex (vertexMap s) (channelSide s) = s := by
  decide
lemma channel_side_eq : ∀ v b, channelSide (sharedEdgeIndex v b) = b := by
  decide

section FiniteIndices3
variable {J O : Type} [Fintype J] [Fintype O] {N N' : ℕ}
def matchesPackedMasks (ε : Bool → O ≃ Fin N) (m : Option Bool → J → F) (d : J → F) (L : Fin N' → F) (u : Bool → O → F) : Prop :=
  (∀ k, L k = valueAtRank (m none · = 1) d k) ∧ ∀ b j, u b j = valueAtRank (m (some b) · = 1) d (ε b j)

lemma sum_packed_matches_eq_agreement (ε : Bool → O ≃ Fin N) {m : Option Bool → J → F} (h0 : wt (m none) ≤ N')
    (h1 : ∀ b, wt (m (some b)) ≤ N) (d : Fin 4 → J → F) :
    ∑ L : Fin N' → F, ∑ u : Fin 4 → O → F, (indicator2 (∀ v, matchesPackedMasks ε m (d v) L fun b => u (sharedEdgeIndex v b)) : LaurentPoly) =
      indicator2 (maskedAgreement m d) := by
  rw [← Fintype.sum_prod_type']
  refine sum_indicator_unique (Q := fun p : (Fin N' → F) × (Fin 4 → O → F) =>
    ∀ v, matchesPackedMasks ε m (d v) p.1 fun b => p.2 (sharedEdgeIndex v b)) ?_ ?_
  · rintro ⟨L, u⟩ hS (_ | b) e he v v' hWitness
    · exact (packed_eq_iff_active_eq (Equiv.refl _) h0 _ _).1 (fun k => ((hS v).1 k).symm.trans ((hS v').1 k)) e he
    · change sharedEdgeIndex v b = sharedEdgeIndex v' b at hWitness
      refine (packed_eq_iff_active_eq (ε b) (h1 b) _ _).1 (fun j => ?_) e he
      have h := (hS v).2 b j
      have h' := (hS v').2 b j
      simp only [hWitness] at h
      exact h.symm.trans h'
  · intro hC
    refine ⟨(fun k => valueAtRank (m none · = 1) (d 0) k,
      fun s j => valueAtRank (m (some (channelSide s)) · = 1) (d (vertexMap s)) (ε (channelSide s) j)), fun v => ⟨fun k => ?_, fun b j => ?_⟩, ?_⟩
    · exact (packed_eq_iff_active_eq (Equiv.refl _) h0 _ _).2 (fun e he => hC none e he 0 v trivial) k
    · have hs := channel_of_representative_side (sharedEdgeIndex v b)
      simp only [channel_side_eq] at hs ⊢
      exact (packed_eq_iff_active_eq (ε b) (h1 b) _ _).2 (fun e he => hC (some b) e he _ v hs) j
    · rintro ⟨L, u⟩ hQ
      refine Prod.ext (funext fun k => (hQ 0).1 k) (funext fun s => funext fun j => ?_)
      have := (hQ (vertexMap s)).2 (channelSide s) j
      simpa only [channel_of_representative_side] using this

lemma sum_packed_products_eq_masked_sum (ε : Bool → O ≃ Fin N) {m : Option Bool → J → F} (h0 : wt (m none) ≤ N')
    (h1 : ∀ b, wt (m (some b)) ≤ N) (T : Fin 4 → (J → F) → LaurentPoly) :
    ∑ L : Fin N' → F, ∑ u : Fin 4 → O → F, ∏ v, ∑ d, indicator2 (matchesPackedMasks ε m d L fun b => u (sharedEdgeIndex v b)) * T v d =
      ∑ d : Fin 4 → J → F, indicator2 (maskedAgreement m d) * ∏ v, T v (d v) := by
  have e : ∀ (L : Fin N' → F) (u : Fin 4 → O → F),
      ∏ v, ∑ d, (indicator2 (matchesPackedMasks ε m d L fun b => u (sharedEdgeIndex v b)) : LaurentPoly) * T v d =
        ∑ d : Fin 4 → J → F, indicator2 (∀ v, matchesPackedMasks ε m (d v) L fun b => u (sharedEdgeIndex v b)) * ∏ v, T v (d v) := by
    intro L u
    rw [← sum_prod_pi]
    simp only [Finset.prod_mul_distrib, prod_boolIndicator]
  simp only [e]
  conv_lhs => enter [2, L]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← sum_packed_matches_eq_agreement ε h0 h1 d, Finset.sum_mul]
  exact Finset.sum_congr rfl fun L _ => (Finset.sum_mul ..).symm
end FiniteIndices3

def stageFactor (x w : ℕ) (b : Bool) : BlockCoordinate x w ≃ Fin (x * w) :=
  ((cond b Fin.revPerm (Equiv.refl _)).prodCongr (Equiv.refl _)).trans finProdFinEquiv
lemma stage_factor_false_val {x w : ℕ} (j : BlockCoordinate x w) : (stageFactor x w false j : ℕ) = j.2 + w * j.1 := rfl
lemma stage_factor_true_val {x w : ℕ} (j : BlockCoordinate x w) : (stageFactor x w true j : ℕ) = j.2 + w * (x - (j.1 + 1)) := rfl

def InThresholdInterval (w c P : ℕ) : Prop := P ≤ c * w ∧ c * w < P + w
lemma InThresholdInterval.unique3 {w c c' P : ℕ} (h : InThresholdInterval w c P) (h' : InThresholdInterval w c' P) : c = c' := by
  have key : ∀ {a b}, InThresholdInterval w a P → InThresholdInterval w b P → a ≤ b := fun ha hb => by
    have := ha.2; have := hb.1
    exact Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_right (a := w) (by rw [Nat.succ_mul]; omega))
  exact le_antisymm (key h h') (key h' h)
lemma sum_block_cutoff_indicator {w x P : ℕ} (hw : 0 < w) (h : P ≤ x * w) : ∑ c : Fin (x + 1), (indicator2 (InThresholdInterval w c P) : LaurentPoly) = 1 := by
  rw [sum_indicator_unique (p := True) (fun _ _ => trivial), boolIndicator_true]
  intro _
  have h1 := Nat.lt_div_mul_add (a := P + w - 1) hw
  have h2 := Nat.div_mul_le_self (P + w - 1) w
  have hc : InThresholdInterval w ((P + w - 1) / w) P := ⟨by omega, by omega⟩
  exact ⟨⟨_, (Nat.div_lt_iff_lt_mul hw).2 (by rw [add_mul, one_mul]; omega)⟩, hc,
    fun c h => Fin.ext (h.unique3 hc)⟩

namespace Scheme2
variable {E squareCoords Y StepIndex complementDigitSum : Type} [Fintype E] [Fintype StepIndex] [Fintype squareCoords] [Fintype complementDigitSum] (S : Scheme2 (complementDigitSum → F) E squareCoords Y)
  {x w N : ℕ} (i : ℕ) (Q : squareCoords → ℕ → Prop) (q : StepIndex × complementDigitSum ⊕ Fin N ↪ Fin w)

def maskedVertexSum (c : ℕ) (v : Fin 4) (cd : StepIndex → complementDigitSum → F) (L : Fin N → F) (y : StepIndex → Y → F) (u : Bool → BlockCoordinate (x + 1) w → F) :
    LaurentPoly := indicator2 (S.flagWeightsSatisfy Q cd ∧ InThresholdInterval w c (wt (S.combinedMask cd (some false)))) *
  ∑ d : StepIndex × E → F, indicator2 (matchesPackedMasks (stageFactor (x + 1) w) (S.combinedMask cd) d L u) * S.vertexProduct i v cd y d

def ring (e : StepIndex × Y → BlockCoordinate x w) (c : Fin (x + 1)) (v : Fin 4)
    (y : Fin w ⊕ BlockCoordinate x w ⊕ Bool × BlockCoordinate (x + 1) w → F) : LaurentPoly :=
  indicator2 (∀ k, (¬ ∃ a, q a = k) → y (.inl k) = 0) * S.maskedVertexSum i Q c v (fun b k => y (.inl (q (.inl (b, k)))))
    (fun k => y (.inl (q (.inr k)))) (fun b r => y (.inr (.inl (e (b, r))))) fun b j => y (.inr (.inr (b, j)))

variable {S i Q q} {e : StepIndex × Y → BlockCoordinate x w}
lemma ring_cutoff_unique {c c' v v' y y'} (h : S.ring i Q q e c v y ≠ 0) (h' : S.ring i Q q e c' v' y' ≠ 0)
    (hy : ∀ k, y (.inl k) = y' (.inl k)) : c = c' := by
  have hk : ∀ {c : Fin (x + 1)} {v : Fin 4} {y : Fin w ⊕ BlockCoordinate x w ⊕ Bool × BlockCoordinate (x + 1) w → F},
      S.ring i Q q e c v y ≠ 0 → InThresholdInterval w c (wt (S.combinedMask (fun b k => y (.inl (q (.inl (b, k))))) (some false))) :=
    fun h => (of_indicator_ne_zero (left_ne_zero_of_mul (right_ne_zero_of_mul h))).2
  have hc := hk h'
  simp only [← hy] at hc
  exact Fin.ext ((hk h).unique3 hc)

lemma ring_unused_coordinate_zero (hm : ∀ cd : StepIndex → complementDigitSum → F, wt (S.combinedMask cd (some false)) + wt (S.combinedMask cd (some true)) ≤ x * w) {c v y}
    (h : S.ring i Q q e c v y ≠ 0) (b j) (hj : j.1.1 < c.1 ↔ b = true) : y (.inr (.inr (b, j))) = 0 := by
  obtain ⟨-, hP⟩ := of_indicator_ne_zero (left_ne_zero_of_mul (right_ne_zero_of_mul h))
  obtain ⟨d, -, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul (right_ne_zero_of_mul h))
  refine ((of_indicator_ne_zero (left_ne_zero_of_mul hd)).2 b j).trans (packed_value_zero_of_weight_le ?_ _)
  have hx := hm (fun b k => y (.inl (q (.inl (b, k)))))
  have hc := c.2
  obtain ⟨hP1, hP2⟩ := hP
  cases b
  · rw [stage_factor_false_val]
    have h1 : c.1 * w ≤ w * j.1.1 := by
      rw [mul_comm]; exact Nat.mul_le_mul_left w (by simpa using hj)
    omega
  · rw [stage_factor_true_val]
    have hj' := hj.2 rfl
    have h1 : w * (x + 1 - c.1) ≤ w * (x + 1 - (j.1.1 + 1)) := Nat.mul_le_mul_left w (by omega)
    have h2 : w * (x + 1 - c.1) + c.1 * w = x * w + w := by
      rw [mul_comm c.1 w, ← mul_add, Nat.sub_add_cancel hc.le]; ring
    omega

lemma sum_ring_products_eq_generated (hw : 0 < w)
    (hm : ∀ cd : StepIndex → complementDigitSum → F, wt (S.combinedMask cd (some false)) + wt (S.combinedMask cd (some true)) ≤ x * w)
    (hN : ∀ cd : StepIndex → complementDigitSum → F, S.flagWeightsSatisfy Q cd → wt (S.combinedMask cd none) ≤ N) (X : Fin 4 × BlockCoordinate x w → F) :
    ∑ c, ∑ θ : Fin w → F, ∑ u : Fin 4 → BlockCoordinate (x + 1) w → F, ∏ v, S.ring i Q q e c v
      (Sum.elim θ (Sum.elim (fun j => X (v, j)) fun p => u (sharedEdgeIndex v p.1) p.2)) =
    S.evaluate i Q fun b v r => X (v, e (b, r)) := by
  have hp : ∀ (c : Fin (x + 1)) (θ : Fin w → F) (u : Fin 4 → BlockCoordinate (x + 1) w → F),
      ∏ v, S.ring i Q q e c v (Sum.elim θ (Sum.elim (fun j => X (v, j)) fun p => u (sharedEdgeIndex v p.1) p.2)) =
        indicator2 (∀ k, (¬ ∃ a, q a = k) → θ k = 0) *
          (indicator2 (S.flagWeightsSatisfy Q (fun b k => θ (q (.inl (b, k)))) ∧
              InThresholdInterval w c (wt (S.combinedMask (fun b k => θ (q (.inl (b, k)))) (some false)))) *
            ∏ v, ∑ d, indicator2 (matchesPackedMasks (stageFactor (x + 1) w)
              (S.combinedMask fun b k => θ (q (.inl (b, k)))) d (fun k => θ (q (.inr k))) fun b => u (sharedEdgeIndex v b)) *
                S.vertexProduct i v (fun b k => θ (q (.inl (b, k)))) (fun b r => X (v, e (b, r))) d) := by
    intro c θ u
    simp only [Scheme2.ring, Scheme2.maskedVertexSum, Sum.elim_inl, Sum.elim_inr, Finset.prod_mul_distrib, prod_boolIndicator, forall_const]
  have key : ∀ cd : StepIndex → complementDigitSum → F, ∑ L : Fin N → F, ∑ c : Fin (x + 1),
      indicator2 (S.flagWeightsSatisfy Q cd ∧ InThresholdInterval w c (wt (S.combinedMask cd (some false)))) *
        ∑ u : Fin 4 → BlockCoordinate (x + 1) w → F, ∏ v, ∑ d, indicator2 (matchesPackedMasks (stageFactor (x + 1) w) (S.combinedMask cd) d L
          fun b => u (sharedEdgeIndex v b)) * S.vertexProduct i v cd (fun b r => X (v, e (b, r))) d =
      indicator2 (S.flagWeightsSatisfy Q cd) * ∏ b, S.term i (cd b) fun v r => X (v, e (b, r)) := by
    intro cd
    by_cases hA : S.flagWeightsSatisfy Q cd
    · have hx : x * w ≤ (x + 1) * w := Nat.mul_le_mul_right w (Nat.le_succ x)
      have h1 : ∀ b, wt (S.combinedMask cd (some b)) ≤ (x + 1) * w := by
        have := hm cd
        rintro (_ | _) <;> omega
      rw [bool_indicator_of_true hA, one_mul, prod_terms_eq_sum_vertex_products, ← sum_packed_products_eq_masked_sum (stageFactor (x + 1) w) (hN cd hA) h1]
      refine Finset.sum_congr rfl fun L _ => ?_
      simp only [hA, true_and, ← Finset.sum_mul]
      rw [sum_block_cutoff_indicator hw ((Nat.le_add_right _ _).trans (hm cd)), one_mul]
    · simp only [hA, false_and, boolIndicator_false, zero_mul, Finset.sum_const_zero]
  rw [Scheme2.evaluate, ← (Equiv.curry StepIndex complementDigitSum F).sum_comp]
  simp only [hp, ← Finset.mul_sum]
  refine (Finset.sum_congr rfl fun (c : Fin (x + 1)) _ => sum_indicator_injective_extend (K := LaurentPoly) (0 : F) q q.injective fun a =>
    indicator2 (S.flagWeightsSatisfy Q (fun b k => a (.inl (b, k))) ∧ InThresholdInterval w c (wt (S.combinedMask (fun b k => a (.inl (b, k))) (some false)))) *
      ∑ u : Fin 4 → BlockCoordinate (x + 1) w → F, ∏ v, ∑ d, indicator2 (matchesPackedMasks (stageFactor (x + 1) w) (S.combinedMask fun b k => a (.inl (b, k))) d
        (fun k => a (.inr k)) fun b => u (sharedEdgeIndex v b)) *
          S.vertexProduct i v (fun b k => a (.inl (b, k))) (fun b r => X (v, e (b, r))) d).trans ?_
  rw [Finset.sum_comm, sum_sum_type_fun]
  exact Finset.sum_congr rfl fun cd _ => key (Function.curry cd)

lemma ring_size_bound [V : Val] (hS : S.LocallyRealizable V i) (hw : 0 < w) {σ Z : ℕ} (h1 : card StepIndex + 1 ≤ Z) (h2 : w ≤ Z)
    (h3 : card (StepIndex × E) + (x + 1) * w ≤ Z) (h4 : card (StepIndex × E) + N ≤ Z) (hσ : Z ≤ 2 ^ σ) (c v) :
    hasSizeBound (10 ^ 6 * (card squareCoords + 1) * Z * (σ + 2) ^ 3) (S.ring i Q q e c v) := by
  have : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
  have lit : ∀ {κ : Type} (k : κ), DependsOnOneCoord fun z : κ → F => z k := fun k => ⟨k, id, fun _ => rfl⟩
  have p1 := indicator_forall (J := Fin w) (s := 1)
    (p := fun k (y : Fin w ⊕ BlockCoordinate x w ⊕ Bool × BlockCoordinate (x + 1) w → F) => (¬ ∃ a, q a = k) → y (.inl k) = 0)
    fun k => have l := lit (Sum.inl k : Fin w ⊕ BlockCoordinate x w ⊕ Bool × BlockCoordinate (x + 1) w)
      atom_relation l l l fun a _ _ => (¬ ∃ a', q a' = k) → a = 0
  have p2 := indicator_and
    (flag_indicator_size_bound hS (cd := fun (y : Fin w ⊕ BlockCoordinate x w ⊕ Bool × BlockCoordinate (x + 1) w → F) b k => y (.inl (q (.inl (b, k)))))
      (fun b k => lit _) Q)
    (auxiliary_substitute_graph_table (hS.mask (some false))
      (cd := fun (y : Fin w ⊕ BlockCoordinate x w ⊕ Bool × BlockCoordinate (x + 1) w → F) b k => y (.inl (q (.inl (b, k)))))
      (fun b k => lit _)
      (auxiliary_weight_predicate (a := fun (z : (Fin w ⊕ BlockCoordinate x w ⊕ Bool × BlockCoordinate (x + 1) w) ⊕ StepIndex × E → F) p => z (.inr p))
        (fun p => lit _) (InThresholdInterval w c)))
  have hTable := auxiliary_substitute_graph_table (hS.mask none)
    (cd := fun (z : (Fin w ⊕ BlockCoordinate x w ⊕ Bool × BlockCoordinate (x + 1) w) ⊕ StepIndex × E → F) b k => z (.inl (.inl (q (.inl (b, k))))))
    (fun b k => lit _)
    (auxiliary_pack_active_values (Equiv.refl (Fin N)) (act := fun z' p => z' (.inr p)) (val := fun z' p => z' (.inl (.inr p)))
      (out := fun z' k => z' (.inl (.inl (.inl (q (.inr k)))))) (h4.trans hσ) (fun _ => lit _) (fun _ => lit _)
      fun _ => lit _)
  have hMaskFamily := indicator_forall (J := Bool) fun b => auxiliary_substitute_graph_table (hS.mask (some b))
    (cd := fun (z : (Fin w ⊕ BlockCoordinate x w ⊕ Bool × BlockCoordinate (x + 1) w) ⊕ StepIndex × E → F) b k => z (.inl (.inl (q (.inl (b, k))))))
    (fun b k => lit _)
    (auxiliary_pack_active_values (stageFactor (x + 1) w b) (act := fun z' p => z' (.inr p)) (val := fun z' p => z' (.inl (.inr p)))
      (out := fun z' j => z' (.inl (.inl (.inr (.inr (b, j)))))) (h3.trans hσ) (fun _ => lit _) (fun _ => lit _)
      fun _ => lit _)
  have hSubst := vertex_product_size_bound hS
    (cd := fun (z : (Fin w ⊕ BlockCoordinate x w ⊕ Bool × BlockCoordinate (x + 1) w) ⊕ StepIndex × E → F) b k => z (.inl (.inl (q (.inl (b, k))))))
    (fun b k => lit _) v (y := fun z b r => z (.inl (.inr (.inl (e (b, r)))))) (fun b k => lit _)
    (d := fun z p => z (.inr p)) fun _ => lit _
  refine hasSizeBound.mono (p1.mul (p2.mul (sum_aux_vars ((indicator_and hTable hMaskFamily).mul hSubst)))) ?_ fun _ => rfl
  simp only [Fintype.card_fin, Fintype.card_bool]
  have hT : 1 ≤ (σ + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
  clear p1 p2 hTable hMaskFamily hSubst
  generalize (σ + 2) ^ 3 = T at *
  have a1 := Nat.mul_le_mul_right T h4
  have a2 := Nat.mul_le_mul_right T h3
  have a3 : Z ≤ Z * T := Nat.le_mul_of_pos_right _ hT
  have hMulLe := Nat.mul_le_mul_left (card squareCoords + 1) (h1.trans a3)
  have hOneLeMul : 1 ≤ (x + 1) * w := Nat.mul_pos (Nat.succ_pos x) hw
  have hZeroLe := Nat.zero_le (card squareCoords * Z * T)
  linarith
end Scheme2
end IndexBounds
end
end AuxiliaryTheory.SignedSumProduct
