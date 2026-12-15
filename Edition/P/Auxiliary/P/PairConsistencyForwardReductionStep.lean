/- Reading edition
Combines a functional reduction lemma, a lifted reduction rule and arithmetic cost
estimates to produce one forward compression step for pair-consistency products across
dyadic weight classes.
-/

module
public import P.Auxiliary.B.BoxSimulationBudgetsAndReductions
public import P.Auxiliary.W.WeightClassCompressionByPushforward

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.PairCode
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.empty2

lemma eliminate_determined_variables {T s : ℕ} {ι B : Type} [Fintype B] {p : (BinaryVector T → ι ⊕ B → F) → Prop} {q : (BinaryVector T → ι → F) → Prop}
    (h : hasTranslationInvariantSize s fun x => indicator2 (p x)) (f : (BinaryVector T → ι → F) → BinaryVector T → B → F)
    (e : ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : hasTranslationInvariantSize (card B + s) fun x => indicator2 (q x) :=
  translated_mono_congr (translated_sum_aux h) le_rfl fun x => (Carry2.sum_indicator_eq_mul (f x) (e x)).symm

lemma reduction_of_lifted_witness {T s a : ℕ} {ι κ A : Type} [Fintype A] {f : (BinaryVector T → ι → F) → LaurentPoly} {g : (BinaryVector T → κ → F) → LaurentPoly}
    {P : (BinaryVector T → ι → F) → Prop} (U : (BinaryVector T → ι → F) → BinaryVector T → A → F) (hA : card A ≤ a)
    (hL : hasSizeWithAdvice s 0 fun x : BinaryVector T → ι ⊕ A → F =>
      indicator2 (P (fun h i => x h (.inl i)) ∧ (fun h i => x h (.inr i)) = U fun h i => x h (.inl i)))
    (r : (ι ⊕ A → F) → κ → F) (hr : ∀ k, DependsOnOneCoord (r · k)) (e : ∀ x, P x → f x = g fun h => r (Sum.elim (x h) (U x h))) :
    ExactReduction s 0 a (fun x => indicator2 (P x) * f x) g := by
  refine ⟨A, inferInstance, _, r, hA, hL, fun x => IsSign.indicator2 _, hr, fun x => ?_⟩
  show indicator2 (P x) * f x = ∑ u, indicator2 (P x ∧ u = U x) * g fun h => r (Sum.elim (x h) (u h))
  by_cases hP : P x
  · simp only [hP, true_and, sum_indicator_eq_mul_right]
    simp [indicator2, e x hP]
  · simp [hP, indicator2]

lemma combined_size_arith_bound {c d j W a t k T P q n : ℕ} (hq : q ≤ W) (hn : n ≤ c * (j + 1) * P * a) (hT : T ≤ a * (t + 1))
    (a0 : 0 < a) (P0 : 0 < P) :
    q * (1 + n * (2 + t)) + (q * (c * (j + 1) ^ 2 * P * a * (t + k + 1)) +
      d * (j + 1) ^ 4 * W * (n * (2 + t) + T + 1)) ≤
      (d + 1) * (3 * c + 2) * (j + 1) ^ 5 * P * W * a * (t + k + 1) := by
  set L := j + 1 with hL
  set u := P * a * (t + k + 1) with hu
  have L1 : 1 ≤ L := by omega
  have u1 : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hn' : n * (2 + t) ≤ 2 * c * L * u := by
    calc n * (2 + t) ≤ c * L * P * a * (2 * (t + k + 1)) := Nat.mul_le_mul hn (by omega)
      _ = 2 * c * L * u := by rw [hu]; ring
  have hT' : T ≤ L * u := by
    calc T ≤ a * (t + 1) := hT
      _ ≤ 1 * (P * a * (t + k + 1)) := by
        rw [one_mul, mul_assoc]; exact Nat.le_mul_of_pos_left _ P0 |>.trans' (Nat.mul_le_mul_left _ (by omega))
      _ ≤ L * u := Nat.mul_le_mul_right _ L1
  have hs : n * (2 + t) + T + 1 ≤ (2 * c + 2) * L * u := by nlinarith
  have hLLeFifth : L ≤ L ^ 5 := Nat.le_self_pow (by norm_num) _
  have L2 : L ^ 2 ≤ L ^ 5 := Nat.pow_le_pow_right L1 (by norm_num)
  have e1 : q * (1 + n * (2 + t)) ≤ W * ((1 + 2 * c) * L ^ 5 * u) := by
    apply Nat.mul_le_mul hq
    nlinarith [Nat.mul_le_mul_left (2 * c) (Nat.mul_le_mul hLLeFifth (le_refl u))]
  have e2 : q * (c * L ^ 2 * P * a * (t + k + 1)) ≤ W * (c * L ^ 5 * u) := by
    apply Nat.mul_le_mul hq
    rw [hu]; have := Nat.mul_le_mul_left c L2
    calc c * L ^ 2 * P * a * (t + k + 1) = c * L ^ 2 * (P * a * (t + k + 1)) := by ring
      _ ≤ c * L ^ 5 * (P * a * (t + k + 1)) := Nat.mul_le_mul_right _ this
  have hProductLeScaledW : d * L ^ 4 * W * (n * (2 + t) + T + 1) ≤ W * (d * (2 * c + 2) * L ^ 5 * u) := by
    calc d * L ^ 4 * W * (n * (2 + t) + T + 1) ≤ d * L ^ 4 * W * ((2 * c + 2) * L * u) := Nat.mul_le_mul_left _ hs
      _ = W * (d * (2 * c + 2) * L ^ 5 * u) := by ring
  calc _ ≤ W * ((1 + 2 * c) * L ^ 5 * u) + (W * (c * L ^ 5 * u) + W * (d * (2 * c + 2) * L ^ 5 * u)) :=
        Nat.add_le_add e1 (Nat.add_le_add e2 hProductLeScaledW)
    _ = ((1 + 3 * c) + d * (2 * c + 2)) * (L ^ 5 * W * u) := by ring
    _ ≤ (d + 1) * (3 * c + 2) * (L ^ 5 * W * u) := Nat.mul_le_mul_right _ (by nlinarith)
    _ = _ := by rw [hu]; ring

lemma pair_consistency_forward_step : ∃ c, ∀ (T W a j k κ : ℕ) (Q J CodeBit Kv : Type) [Fintype Q] [Fintype J] [Fintype CodeBit] [Fintype Kv],
    card Q ≤ W → card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 0 < a → κ ≤ j → 2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T →
    T ≤ a * (card CodeBit + card Kv + 1) →
    ∃ (Q₁ J₁ : Type) (_ : Fintype Q₁) (_ : Fintype J₁) (Good : (BinaryVector T × Q × J → F) → Prop)
      (Z : (BinaryVector T → Q × J × ComplexSubfield CodeBit Kv → F) → BinaryVector T → Q₁ × J₁ × ComplexSubfield CodeBit Kv → F),
      2 ^ κ * card Q₁ ≤ c * (j + 1) ^ 3 * W ∧ card J₁ ≤ c * (j + 1) * 2 ^ κ * a ∧
      (∀ S, wt S ≤ a * W * 2 ^ T → Good S) ∧
      (∀ x, Good (fun p => x p.1 (p.2.1, p.2.2, act2)) → flaggedConsistencyProduct (Z x) =
        ∏ g, ∏ q, if InThresholdInterval a κ (wt fun i => x g (q, i, act2)) then pairConsistencyIndicator fun p => x g (q, p) else 1) ∧
      hasTranslationInvariantSize (c * (j + 1) ^ 5 * 2 ^ j * W * a * (card CodeBit + card Kv + k + 1))
        fun x : BinaryVector T → Q × J × ComplexSubfield CodeBit Kv ⊕ Q₁ × J₁ × ComplexSubfield CodeBit Kv → F =>
          indicator2 (Good (fun p => x p.1 (.inl (p.2.1, p.2.2, act2))) ∧
            (fun g p => x g (.inr p)) = Z fun g p => x g (.inl p)) := by
  obtain ⟨c, hc⟩ := exists_weight_class_compression
  obtain ⟨d, hd⟩ := exists_bounded_masked_pushforward
  refine ⟨(d + 1) * (3 * c + 2), fun T W a j k κ Q J CodeBit Kv _ _ _ _ hQ hBound hak a0 hκ hAux hMulLe hT => ?_⟩
  obtain ⟨J₁, _, Y, hYSpec, y2, hYAux⟩ := hc a j k κ J CodeBit Kv hBound hak a0 hκ
  obtain ⟨Q₁, _, indexMap, ν, d1, d2, d3, hNuAux⟩ := hd T W j κ Q (J₁ × ComplexSubfield CodeBit Kv) hQ hκ hAux hMulLe
  have cd : c ≤ (d + 1) * (3 * c + 2) := by nlinarith
  have hDLeCombinedBound : d ≤ (d + 1) * (3 * c + 2) := by nlinarith
  let fl : (BinaryVector T → Q × J × ComplexSubfield CodeBit Kv → F) → BinaryVector T × Q → F :=
    fun x p => indicator2 (InThresholdInterval a κ (wt fun i => x p.1 (p.2, i, act2)))
  let Z : (BinaryVector T → Q × J × ComplexSubfield CodeBit Kv → F) → BinaryVector T → Q₁ × J₁ × ComplexSubfield CodeBit Kv → F :=
    fun x g p => maskedPushforward (fl x) (ν (fl x)) (fun r => Y (fun i => x r.1 (r.2, i)) p.2) (g, p.1)
  refine ⟨Q₁, J₁, inferInstance, inferInstance,
    fun S => indexMap fun p => indicator2 (InThresholdInterval a κ (wt fun i => S (p.1, p.2, i))), Z, ?_, ?_, ?_, ?_, ?_⟩
  · exact d1.trans (Nat.mul_le_mul_right W (Nat.mul_le_mul_right _ hDLeCombinedBound))
  · exact hYSpec.trans (Nat.mul_le_mul_right a (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cd)))
  · intro S hS
    apply d2
    have hb : Fintype.card (BinaryVector T) = 2 ^ T := by simp
    have hN : Fintype.card (BinaryVector T) * Fintype.card Q ≤ W * 2 ^ T := by
      rw [hb, Nat.mul_comm W]; exact Nat.mul_le_mul_left _ hQ
    have := weightClass_count_bound (κ := κ) a0 hN S (by rw [← Nat.mul_assoc]; exact hS)
    rwa [← Nat.mul_assoc] at this
  · intro x hG
    have hinj := d3 (fl x) hG
    have h0 : pairConsistencyIndicator (0 : J₁ × ComplexSubfield CodeBit Kv → F) = 1 := pairConsistency_eq_one_of_inactive fun i => by simp
    have key := prod_scatter_eq (P := BinaryVector T × Q₁) hinj (fun r => Y fun i => x r.1 (r.2, i)) pairConsistencyIndicator h0
    rw [Fintype.prod_prod_type, Fintype.prod_prod_type] at key
    refine key.trans (Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun q _ => ?_)
    by_cases hc' : InThresholdInterval a κ (wt fun i => x g (q, i, act2))
    · simp [fl, indicator2, hc', y2 (fun p => x g (q, p)) hc']
    · simp [fl, indicator2, hc']
  ·
    let sumMap : Q ⊕ (Q ⊕ Q₁) × (J₁ × ComplexSubfield CodeBit Kv) →
        (Q × J × ComplexSubfield CodeBit Kv ⊕ Q₁ × J₁ × ComplexSubfield CodeBit Kv) ⊕ Q × (Unit ⊕ J₁ × ComplexSubfield CodeBit Kv) :=
      Sum.elim (fun q => .inr (q, .inl ()))
        (fun p => Sum.elim (fun q => .inr (q, .inr p.2)) (fun q' => .inl (.inr (q', p.2))) p.1)
    have hA : hasTranslationInvariantSize (Fintype.card Q * (c * (j + 1) ^ 2 * 2 ^ j * a * (Fintype.card CodeBit + Fintype.card Kv + k + 1)))
        fun y : BinaryVector T → (Q × J × ComplexSubfield CodeBit Kv ⊕ Q₁ × J₁ × ComplexSubfield CodeBit Kv) ⊕ Q × (Unit ⊕ J₁ × ComplexSubfield CodeBit Kv) → F =>
          ∏ g, indicator2 (∀ q, (fun o => y g (.inr (q, o))) =
            Sum.elim (fun _ => indicator2 (InThresholdInterval a κ (wt fun i => y g (.inl (.inl (q, i, act2))))))
              (Y fun i => y g (.inl (.inl (q, i))))) :=
      translated_representation_laws.loc (indicator_forall (J := Q) fun q => reindex_vars hYAux (Sum.elim
        (fun i => (Sum.inl (Sum.inl (q, i)) : (Q × J × ComplexSubfield CodeBit Kv ⊕ Q₁ × J₁ × ComplexSubfield CodeBit Kv) ⊕ Q × (Unit ⊕ J₁ × ComplexSubfield CodeBit Kv)))
        (fun b => Sum.inr (q, b))))
    have hD : hasTranslationInvariantSize (d * (j + 1) ^ 4 * W * (Fintype.card (J₁ × ComplexSubfield CodeBit Kv) + T + 1))
        fun y : BinaryVector T → (Q × J × ComplexSubfield CodeBit Kv ⊕ Q₁ × J₁ × ComplexSubfield CodeBit Kv) ⊕ Q × (Unit ⊕ J₁ × ComplexSubfield CodeBit Kv) → F =>
          indicator2 (indexMap (fun p => y p.1 (sumMap (.inl p.2))) ∧ ∀ g q m, y g (sumMap (.inr (.inr q, m))) =
            maskedPushforward (fun p => y p.1 (sumMap (.inl p.2))) (ν fun p => y p.1 (sumMap (.inl p.2)))
              (fun p => y p.1 (sumMap (.inr (.inl p.2, m)))) (g, q)) :=
      translated_representation_laws.comp hNuAux (f := fun w o => w (sumMap o)) fun o => ⟨sumMap o, id, fun _ => rfl⟩
    have h := translated_mono_congr (translated_representation_laws.mul hA hD) le_rfl fun y => by rw [← indicator_forall_eq_prod, ← bool_indicator_and]
    refine translated_representation_laws.mono (eliminate_determined_variables h (fun x g slot4 => Sum.elim
      (fun _ => indicator2 (InThresholdInterval a κ (wt fun i => x g (.inl (slot4.1, i, act2))))) (Y fun i => x g (.inl (slot4.1, i))) slot4.2)
      fun x b => ⟨fun ⟨hA', hD'⟩ => ?_, fun ⟨hb, hG, hGAux⟩ => ?_⟩) ?_
    · have hb : b = fun g slot4 => Sum.elim
          (fun _ => indicator2 (InThresholdInterval a κ (wt fun i => x g (.inl (slot4.1, i, act2))))) (Y fun i => x g (.inl (slot4.1, i))) slot4.2 := by
        funext g slot4
        exact congrFun (hA' g slot4.1) slot4.2
      subst hb
      exact ⟨rfl, hD'.1, funext fun g => funext fun p => hD'.2 g p.1 p.2⟩
    · subst hb
      exact ⟨fun g q => funext fun o => by cases o <;> rfl, hG,
        fun g q m => congrFun (congrFun hGAux g) (q, m)⟩
    · have hn : Fintype.card J₁ ≤ c * (j + 1) * 2 ^ j * a :=
        hYSpec.trans (Nat.mul_le_mul_right a (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hκ)))
      have := combined_size_arith_bound (c := c) (d := d) (k := k) hQ hn hT a0 (by positivity)
      simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_unit, Fintype.card_bool]
      linarith

end
end AuxiliaryTheory.SignedSumProduct.PairCode
