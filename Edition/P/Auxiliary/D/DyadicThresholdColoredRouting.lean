/- Reading edition
Introduces dyadic thresholds with monotonicity and level selection, a balanced coloring
lemma and threshold-dependent gadget selection, and constructs bounded routings whose
color classes have load controlled by the active weight.
-/

module
public import P.Auxiliary.M.MaskedPushforwardSupportRouting
import P.Auxiliary.H.HashFamilyCollisionHalving
import P.Auxiliary.F.FamilySizeWithAdviceClosure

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
namespace AuxiliaryResults9

lemma exists_balanced_coloring (P D : Type) [Fintype P] [Fintype D] [Nonempty D] :
    ∃ col : P → D, ∀ d, card D * #{p | col p = d} ≤ card P + card D := by
  have hD : 0 < card D := Fintype.card_pos
  have hle : card P ≤ card (D × Fin (card P / card D + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin]; exact (Nat.lt_mul_div_succ _ hD).le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  refine ⟨fun p => (e p).1, fun d => ?_⟩
  have h1 : #{p | (e p).1 = d} ≤ card P / card D + 1 := by
    refine (Finset.card_le_card_of_injOn (t := (univ : Finset (Fin (card P / card D + 1))))
      (fun p => (e p).2) (fun _ _ => mem_univ _) ?_).trans (by simp)
    intro x hx y hy hxy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    exact e.injective (Prod.ext (hx.trans hy.symm) hxy)
  have h2 := Nat.mul_div_le (card P) (card D)
  have h3 := Nat.mul_le_mul_left (card D) h1
  rw [mul_add, mul_one] at h3
  show card D * #{p | (e p).1 = d} ≤ card P + card D
  omega

def dyadicThreshold (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | l + 1 => a * 2 ^ l + 1

lemma dyadic_threshold_monotone (a : ℕ) : Monotone (dyadicThreshold a) := by
  refine monotone_nat_of_le_succ fun n => ?_
  cases n with
  | zero => simp [dyadicThreshold]
  | succ l =>
    simp only [dyadicThreshold]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))) 1

lemma dyadic_scale_le_of_threshold_le {a n l : ℕ} (h : dyadicThreshold a l ≤ n) : a * 2 ^ l ≤ 2 * n + a := by
  cases l with
  | zero => simp
  | succ m =>
    simp only [dyadicThreshold] at h
    have : a * 2 ^ (m + 1) = 2 * (a * 2 ^ m) := by ring
    omega

lemma exists_edge_slope_lower_bound (a j n : ℕ) : ∃ l : Fin (j + 1), n ≤ 2 ^ j * a →
    ∀ m : Fin (j + 1), dyadicThreshold a m ≤ n ∧ n < dyadicThreshold a (m + 1) ↔ l = m := by
  by_cases hn : n ≤ 2 ^ j * a
  swap
  · exact ⟨0, fun h => absurd h hn⟩
  have hc : 2 ^ j * a = a * 2 ^ j := mul_comm _ _
  have hex : ∃ l, n < dyadicThreshold a (l + 1) := ⟨j, by simp only [dyadicThreshold]; omega⟩
  have hj : Nat.find hex ≤ j := Nat.find_min' hex (by simp only [dyadicThreshold]; omega)
  have hlo : dyadicThreshold a (Nat.find hex) ≤ n := by
    rcases h : Nat.find hex with _ | k
    · simp [dyadicThreshold]
    · exact not_lt.1 (Nat.find_min hex (show k < Nat.find hex by omega))
  refine ⟨⟨Nat.find hex, by omega⟩, fun _ m => ⟨fun ⟨h1, h2⟩ => ?_, ?_⟩⟩
  · have := (dyadic_threshold_monotone a).reflect_lt (lt_of_le_of_lt h1 (Nat.find_spec hex))
    have := Nat.find_min' hex h2
    ext; simp only; omega
  · rintro rfl
    exact ⟨hlo, Nat.find_spec hex⟩

variable [Val]

lemma auxiliary_if_weight_lt {ι J : Type} [Fintype J] {s s' w n : ℕ} {Φ Ψ : (ι → F) → LaurentPoly} (r : J → ι) (h : hasSizeBound s Φ) (h' : hasSizeBound s' Ψ)
    (hIndexJ : card J < 2 ^ w) (hn : n < 2 ^ w) :
    hasSizeBound (10 * s + 10 * s' + 2000 * (card J + w + 1)) fun x => if wt (fun j => x (r j)) < n then Φ x else Ψ x := by
  have : Nonempty (ι ⊕ Option (Fin w)) := ⟨.inr none⟩
  have hW : ∀ x : ι → F, wt (fun j => x (r j)) < 2 ^ w := fun x =>
    lt_of_le_of_lt (card_filter_le _ _) (by rwa [card_univ])
  have hIndep15 : ∀ q : ι ⊕ Option (Fin w), DependsOnOneCoord fun x : ι ⊕ Option (Fin w) → F => x q :=
    fun q => ⟨q, id, fun _ => rfl⟩
  have hconst : ∀ c : F, DependsOnOneCoord fun _ : ι ⊕ Option (Fin w) → F => c :=
    fun c => ⟨.inr none, fun _ => c, fun _ => rfl⟩
  have h1 := weight_count_circuit (J := J) (a := fun (x : ι ⊕ Option (Fin w) → F) j => x (.inl (r j)))
    (o := fun x i => x (.inr (some i)))
    (fun _ => hIndep15 _) (fun _ => hIndep15 _)
  have h2 := Carry2.binary_lt_with_carry w (a := fun (x : ι ⊕ Option (Fin w) → F) i => x (.inr (some i)))
    (b := fun _ => binaryDecode w n) (ci := fun _ => 0)
    (co := fun x => x (.inr none)) (fun _ => hIndep15 _) (fun _ => hconst _) (hconst 0) (hIndep15 _)
  have h3 := circuit_ite (b := fun x : ι ⊕ Option (Fin w) → F => x (.inr none)) (hIndep15 _) (reindex_vars h Sum.inl)
    (reindex_vars h' Sum.inl)
  refine hasSizeBound.mono (sum_aux_vars (B := Option (Fin w)) (hasSizeBound.mul (indicator_and h1 h2) h3))
    (by simp only [Fintype.card_option, Fintype.card_fin]; omega) fun x => ?_
  have hZeroNeOne : ¬ ((0 : F) = 1) := by decide
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_eq_single (fun o => o.elim (indicator2 (wt (fun j => x (r j)) < n)) (binaryDecode w (wt fun j => x (r j))))]
  · by_cases hc : wt (fun j => x (r j)) < n <;> simp [indicator2, hc, binaryEncode_binaryDecode (hW x), binaryEncode_binaryDecode hn, hZeroNeOne]
  · intro y _ hy
    simp only [indicator2]
    rw [ite_eq_right ?_, zero_mul]
    rintro ⟨e1, e2⟩
    apply hy
    funext o
    cases o with
    | none =>
      simp only [Option.elim, binaryEncode_binaryDecode hn, e1, hZeroNeOne, and_false, or_false] at e2 ⊢
      by_cases hc : wt (fun j => x (r j)) < n
      · simp only [indicator2, hc, ite_true]; exact e2.2 hc
      · simp only [indicator2, hc, ite_false]
        exact (zmod2_eq_zero_or_one (y none)).resolve_right fun e => hc (e2.1 e)
    | some i => exact congrFun (eq_binaryDecode_of_encode_eq e1) i
  · simp

theorem patchState : ∃ c, 0 < c ∧ ∀ (J Kv D : Type) [Fintype J] [Fintype Kv] [Fintype D] [Nonempty D] (j a k : ℕ),
    card J ≤ 2 ^ j * a → 2 ^ j * a ≤ 2 ^ k → card D ≤ a →
    ∃ (P : Type) (_ : Fintype P) (ν : (J → F) → J → P) (col : P → D), card P ≤ c * (j + 1) * (2 ^ j * a) ∧
      HasBoundedRouting (c * (j + 1) ^ 2 * (2 ^ j * a) * (card Kv + k + j + 1)) Kv (fun _ => True) ν ∧
      ∀ S d, card D * #{i | S i = 1 ∧ col (ν S i) = d} ≤ c * (j + 1) * (2 * wt S + a) := by
  obtain ⟨c, hc⟩ := localPairing
  refine ⟨210 * c + 88000, by omega, fun J Kv D _ _ _ _ j a k hIndexJ hk hD => ?_⟩
  have ha : 1 ≤ a := le_trans Fintype.card_pos hD
  have hPowMulLevelEq : ∀ l : Fin (j + 1), 2 ^ (j - l) * (a * 2 ^ (l : ℕ)) = 2 ^ j * a := fun l => by
    rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 l.2), mul_comm]
  have hLevelLeTop : ∀ l : Fin (j + 1), a * 2 ^ (l : ℕ) ≤ 2 ^ j * a := fun l => by
    rw [← hPowMulLevelEq l]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hl := fun l : Fin (j + 1) => hc J Kv (j - l) (a * 2 ^ (l : ℕ)) k (by rw [hPowMulLevelEq]; exact hIndexJ)
    (le_trans (hLevelLeTop l) hk)
  choose cover4 hFamily17 localIndex2 hcard hinj hpc using hl
  choose cl hClosed4 using fun l => exists_balanced_coloring (cover4 l) D
  choose sc hScaled8 using fun n => exists_edge_slope_lower_bound a j n
  have hwt : ∀ S : J → F, wt S ≤ 2 ^ j * a := fun S =>
    le_trans (card_filter_le _ _) (by rw [card_univ]; exact hIndexJ)
  have hScaleBracket : ∀ S : J → F, dyadicThreshold a (sc (wt S)) ≤ wt S ∧ wt S < dyadicThreshold a ((sc (wt S) : ℕ) + 1) :=
    fun S => (hScaled8 _ (hwt S) _).2 rfl
  have hWeightLeScale : ∀ S : J → F, wt S ≤ a * 2 ^ ((sc (wt S)) : ℕ) := fun S => by
    have := (hScaleBracket S).2; simp only [dyadicThreshold] at this; omega
  refine ⟨Σ l : Fin (j + 1), cover4 l, inferInstance, fun S i => ⟨sc (wt S), localIndex2 (sc (wt S)) S i⟩,
    fun q => cl q.1 q.2, ?card, ?injective2, ?exists_balanced_pair_coloring⟩
  case card =>
    rw [Fintype.card_sigma]
    have hg : ∑ l : Fin (j + 1), 2 ^ (l : ℕ) + 1 = 2 ^ (j + 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun l => 2 ^ l)]
      have := geom_sum_mul_add 1 (j + 1)
      norm_num at this
      exact this
    calc ∑ l, card (cover4 l) ≤ ∑ l : Fin (j + 1), c * (j + 1) * a * 2 ^ (l : ℕ) := by
          gcongr with l
          calc card (cover4 l) ≤ _ := hcard l
            _ ≤ c * (j + 1) * (a * 2 ^ (l : ℕ)) := by gcongr; omega
            _ = _ := by ring
      _ = c * (j + 1) * a * ∑ l : Fin (j + 1), 2 ^ (l : ℕ) := by rw [Finset.mul_sum]
      _ ≤ c * (j + 1) * a * 2 ^ (j + 1) := by gcongr; omega
      _ = 2 * c * ((j + 1) * (2 ^ j * a)) := by ring
      _ ≤ (210 * c + 88000) * (j + 1) * (2 ^ j * a) := by
          rw [mul_assoc (210 * c + 88000)]; exact Nat.mul_le_mul_right _ (by omega)
  case exists_balanced_pair_coloring =>
    intro S d
    show card D * #{i | S i = 1 ∧ cl (sc (wt S)) (localIndex2 (sc (wt S)) S i) = d} ≤ _
    have h1 : #{i | S i = 1 ∧ cl (sc (wt S)) (localIndex2 (sc (wt S)) S i) = d} ≤ #{p | cl (sc (wt S)) p = d} := by
      refine Finset.card_le_card_of_injOn (fun i => localIndex2 (sc (wt S)) S i) ?_ ?_
      · intro i hi
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
        exact hi.2
      · intro i hi i' hi' e
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi hi'
        exact hinj _ S (hWeightLeScale S) hi.1 hi'.1 e
    have h3 := dyadic_scale_le_of_threshold_le (hScaleBracket S).1
    calc card D * #{i | S i = 1 ∧ cl (sc (wt S)) (localIndex2 (sc (wt S)) S i) = d}
        ≤ card D * #{p | cl (sc (wt S)) p = d} := Nat.mul_le_mul_left _ h1
      _ ≤ card (cover4 (sc (wt S))) + card D := hClosed4 _ d
      _ ≤ c * (j - (sc (wt S) : ℕ) + 1) * (a * 2 ^ ((sc (wt S)) : ℕ)) + a := add_le_add (hcard _) hD
      _ ≤ c * (j + 1) * (2 * wt S + a) + (j + 1) * (2 * wt S + a) := by
          gcongr
          · omega
          · exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
      _ = (c + 1) * ((j + 1) * (2 * wt S + a)) := by ring
      _ ≤ (210 * c + 88000) * (j + 1) * (2 * wt S + a) := by
          rw [mul_assoc (210 * c + 88000)]; exact Nat.mul_le_mul_right _ (by omega)
  case injective2 =>
    refine ⟨fun S _ i hi i' hi' e => hinj _ S (hWeightLeScale S) hi hi' (eq_of_heq (Sigma.mk.inj_iff.1 e).2), ?_⟩
    set M := (j + 1) * (2 ^ j * a) * (card Kv + k + j + 1) with hM
    have hM1 : card J + k + 3 ≤ 4 * M := by
      have e0 : 1 ≤ 2 ^ j * a := le_trans ha (Nat.le_mul_of_pos_left _ (by positivity))
      have e1 : 2 ^ j * a ≤ 2 ^ j * a * (card Kv + k + j + 1) := Nat.le_mul_of_pos_right _ (by omega)
      have e2 : card Kv + k + j + 1 ≤ 2 ^ j * a * (card Kv + k + j + 1) := Nat.le_mul_of_pos_left _ (by omega)
      have hTopProductLeM : 2 ^ j * a * (card Kv + k + j + 1) ≤ M := by
        rw [hM, show (j + 1) * (2 ^ j * a) * (card Kv + k + j + 1) =
          (j + 1) * (2 ^ j * a * (card Kv + k + j + 1)) by ring]
        exact Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hIndep15 : ∀ q : J ⊕ (J ⊕ (Σ l : Fin (j + 1), cover4 l)) × Kv,
        DependsOnOneCoord fun x : J ⊕ (J ⊕ (Σ l : Fin (j + 1), cover4 l)) × Kv → F => x q := fun q => ⟨q, id, fun _ => rfl⟩
    have hLevelBound : ∀ l : Fin (j + 1), hasSizeBound (c * M) fun x : J ⊕ (J ⊕ (Σ l : Fin (j + 1), cover4 l)) × Kv → F =>
        indicator2 (∀ (p : cover4 l) (levelStepCount : Kv), x (.inr (.inr ⟨l, p⟩, levelStepCount)) = 0) := fun l => by
      refine of_size_le (indicator_forall fun p => indicator_forall fun levelStepCount => atom_relation (hIndep15 (.inr (.inr ⟨l, p⟩, levelStepCount)))
        (hIndep15 (.inr (.inr ⟨l, p⟩, levelStepCount))) (hIndep15 (.inr (.inr ⟨l, p⟩, levelStepCount))) (fun b _ _ => b = 0)) ?_
      calc card (cover4 l) * (card Kv * 1) ≤ c * (j + 1) * (2 ^ j * a) * (card Kv + k + j + 1) := by
            refine Nat.mul_le_mul ((hcard l).trans ?_) (by omega)
            exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (hLevelLeTop l)
        _ = c * M := by rw [hM]; ring
    have hF : ∀ l : Fin (j + 1), hasSizeBound (c * M) fun x : J ⊕ (J ⊕ (Σ l : Fin (j + 1), cover4 l)) × Kv → F =>
        indicator2 (wt (fun i => x (.inl i)) ≤ a * 2 ^ (l : ℕ) ∧ ∀ (p : cover4 l) (levelStepCount : Kv),
          x (.inr (.inr ⟨l, p⟩, levelStepCount)) = ∑ i, indicator2 (x (.inl i) = 1 ∧ localIndex2 l (fun i => x (.inl i)) i = p) *
            x (.inr (.inl i, levelStepCount))) := fun l => by
      refine of_size_le (reindex_vars (hpc l) (Sum.map id (Prod.map (Sum.map id (Sigma.mk l)) id))) ?_
      rw [hPowMulLevelEq l]
      calc c * (j - (l : ℕ) + 1) * (2 ^ j * a) * (card Kv + k + (j - (l : ℕ)) + 1)
          ≤ c * (j + 1) * (2 ^ j * a) * (card Kv + k + j + 1) := by gcongr <;> omega
        _ = c * M := by rw [hM]; ring
    have h4 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
    have h5 := Nat.one_le_two_pow (n := k)
    have hw1 : card J < 2 ^ (k + 2) := by omega
    have hLevelLtTwoPow : ∀ l : Fin (j + 1), dyadicThreshold a ((l : ℕ) + 1) < 2 ^ (k + 2) := fun l => by
      have := hLevelLeTop l; simp only [dyadicThreshold]; omega
    have hw0 : ∀ l : Fin (j + 1), dyadicThreshold a l < 2 ^ (k + 2) := fun l =>
      lt_of_le_of_lt (dyadic_threshold_monotone a (Nat.le_succ _)) (hLevelLtTwoPow l)
    have hT := fun l : Fin (j + 1) => of_size_le (auxiliary_if_weight_lt (w := k + 2) (n := dyadicThreshold a ((l : ℕ) + 1)) Sum.inl
      (auxiliary_if_weight_lt (w := k + 2) (n := dyadicThreshold a l) Sum.inl (hLevelBound l) (hF l) hw1 (hw0 l)) (hLevelBound l) hw1 (hLevelLtTwoPow l))
      (s' := (210 * c + 88000) * M) (by
        have e : (210 * c + 88000) * M = 210 * (c * M) + 88000 * M := by ring
        rw [e]; omega)
    refine hasSizeBound.mono (prod_uniform hT) (le_of_eq (by rw [Fintype.card_fin, hM]; ring)) fun x => ?_
    have hS := hScaleBracket (fun i => x (.inl i))
    refine (Finset.prod_congr rfl (g := fun l : Fin (j + 1) => (indicator2 (∀ (p : cover4 l) (levelStepCount : Kv),
        x (.inr (.inr ⟨l, p⟩, levelStepCount)) = maskedPushforward (fun i => x (.inl i))
          (fun i => (⟨sc (wt fun i => x (.inl i)), localIndex2 (sc (wt fun i => x (.inl i))) (fun i => x (.inl i)) i⟩ :
            Σ l : Fin (j + 1), cover4 l)) (fun i => x (.inr (.inl i, levelStepCount))) ⟨l, p⟩) : LaurentPoly)) fun l _ => ?_).trans ?_
    · by_cases hl : sc (wt fun i => x (.inl i)) = l
      · subst hl
        rw [ite_eq_left hS.2, ite_eq_right (not_lt.2 hS.1)]
        congr 1
        apply propext
        simp only [hWeightLeScale (fun i => x (.inl i)), true_and, maskedPushforward, Sigma.mk.inj_iff, heq_eq_eq]
      · have hz : ∀ (p : cover4 l) (levelStepCount : Kv), maskedPushforward (fun i => x (.inl i))
            (fun i => (⟨sc (wt fun i => x (.inl i)), localIndex2 (sc (wt fun i => x (.inl i))) (fun i => x (.inl i)) i⟩ :
              Σ l : Fin (j + 1), cover4 l)) (fun i => x (.inr (.inl i, levelStepCount))) ⟨l, p⟩ = 0 :=
          fun p levelStepCount => masked_pushforward_eq_zero fun i _ e => hl (congrArg Sigma.fst e)
        simp only [hz]
        by_cases h1 : wt (fun i => x (.inl i)) < dyadicThreshold a ((l : ℕ) + 1)
        · rw [ite_eq_left h1, ite_eq_left (not_le.1 fun h => hl ((hScaled8 _ (hwt _) l).1 ⟨h, h1⟩))]
        · rw [ite_eq_right h1]
    · rw [← indicator_forall_eq_prod]
      congr 1
      apply propext
      simp only [true_and, Sigma.forall]

end AuxiliaryResults9
end
end AuxiliaryTheory.SignedSumProduct
