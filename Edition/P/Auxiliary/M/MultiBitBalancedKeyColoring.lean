/- Reading edition
Iterates balanced bit colorings to produce η bits per element, constant on equal keys, so
each color pattern covers at most about a 2^−η fraction of every key class, with a quintic
size bound.
-/

module
public import P.Auxiliary.B.BalancedKeyBitColoring

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.LocalFactors
open Finset FiniteConstructions Classical
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.empty2

variable {J CodeBit Kg : Type} [Fintype J] [Fintype CodeBit] [Fintype Kg]

def appendPayload {L : Type} (c : J × ((Bool ⊕ CodeBit) ⊕ Kg) → F) (y : J × L → F) (p : J × ((Bool ⊕ CodeBit) ⊕ Kg ⊕ L)) : F :=
  p.2.elim (fun k => c (p.1, .inl k)) (Sum.elim (fun g => c (p.1, .inr g)) fun t => y (p.1, t))

lemma exists_balanced_key_coloring {σ : ℕ} (hIndexJ : card J ≤ 2 ^ σ) (η : ℕ) : ∃ col : (J × ((Bool ⊕ CodeBit) ⊕ Kg) → F) → J × Fin η → F,
    hasGraphSizeBound (η * (10 ^ 8 * card J * (card CodeBit + card Kg + η + σ + 1) ^ 3)) col ∧ ∀ c, hasOppositePairs (fun j k => c (j, .inl k)) →
      (∀ i j, sameActiveKey (fun j k => c (j, .inl k)) i j → ∀ t, col c (i, t) = col c (j, t)) ∧
      ∀ (γ : Kg → F) (m : Fin η → F) (ρ : F),
        2 ^ η * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t) ∧
          ∀ t, col c (j, t) = m t} <
        #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t} + 2 ^ η := by
  induction η with
  | zero =>
    refine ⟨fun _ p => p.2.elim0, ?_, fun c _ => ⟨fun _ _ _ t => t.elim0, fun γ m ρ => ?_⟩⟩
    · refine of_size_le (congr_fun2 (indicator_forall (s := 0) (p := fun (k : J × Fin 0)
        (_ : (J × ((Bool ⊕ CodeBit) ⊕ Kg)) ⊕ J × Fin 0 → F) => False) fun k => k.2.elim0) fun x => ?_) (by simp)
      congr 1
      exact propext ⟨fun _ k => k.2.elim0, fun _ => funext fun k => k.2.elim0⟩
    · simp
  | succ η ih =>
    obtain ⟨col, hcol, hc⟩ := ih
    obtain ⟨t, ht, hr⟩ := exists_balanced_key_labeling (CodeBit := CodeBit) (Kg := Kg ⊕ Fin η) hIndexJ
    refine ⟨fun c p => Fin.cons (α := fun _ => F) (t (appendPayload c (col c)) p.1) (fun s => col c (p.1, s)) p.2,
      ?_, fun c hc2 => ?_⟩
    ·
      have h1 := reindex_vars hcol (Sum.map id fun p : J × Fin η => (p.1, p.2.succ) :
        _ → (J × ((Bool ⊕ CodeBit) ⊕ Kg)) ⊕ J × Fin (η + 1))
      have h2 := reindex_vars ht (fun z : (J × ((Bool ⊕ CodeBit) ⊕ (Kg ⊕ Fin η))) ⊕ J =>
        (z.elim (fun p => p.2.elim (fun k => .inl (p.1, .inl k))
          (Sum.elim (fun g => .inl (p.1, .inr g)) fun s => .inr (p.1, s.succ))) fun j => .inr (j, 0) :
          (J × ((Bool ⊕ CodeBit) ⊕ Kg)) ⊕ J × Fin (η + 1)))
      refine of_size_le (congr_fun2 (indicator_and h1 h2) fun x => ?_) ?_
      · have hg : ∀ y : J × Fin η → F, (fun k => x (.inr (k.1, k.2.succ))) = y →
            (fun i => x (Sum.elim (fun p => p.2.elim (fun k => .inl (p.1, .inl k))
              (Sum.elim (fun g => .inl (p.1, .inr g)) fun s => .inr (p.1, s.succ))) (fun j => .inr (j, 0))
              (Sum.inl i))) = appendPayload (fun i => x (.inl i)) y := by
          rintro y rfl
          funext p
          rcases p with ⟨j, k | g | s⟩ <;> rfl
        congr 1
        apply propext
        simp only [Sum.map_inl, Sum.map_inr, id, Sum.elim_inr]
        constructor
        · intro h
          have h' : (fun k => x (.inr (k.1, k.2.succ))) = col fun i => x (.inl i) :=
            funext fun p => (congrFun h (p.1, p.2.succ)).trans (Fin.cons_succ _ _ _)
          refine ⟨h', ?_⟩
          rw [hg _ h']
          exact funext fun j => (congrFun h (j, 0)).trans (Fin.cons_zero _ _)
        · rintro ⟨h', h''⟩
          rw [hg _ h'] at h''
          funext ⟨j, s⟩
          refine Fin.cases ?_ (fun s => ?_) s
          · simp only [Fin.cons_zero]
            exact congrFun h'' j
          · simp only [Fin.cons_succ]
            exact congrFun h' (j, s)
      · simp only [Fintype.card_sum, Fintype.card_fin]
        calc η * (10 ^ 8 * card J * (card CodeBit + card Kg + η + σ + 1) ^ 3) +
              10 ^ 8 * card J * (card CodeBit + (card Kg + η) + σ + 1) ^ 3
            = (η + 1) * (10 ^ 8 * card J * (card CodeBit + card Kg + η + σ + 1) ^ 3) := by ring
          _ ≤ _ := by gcongr; all_goals omega
    · obtain ⟨hm, hh⟩ := hc c hc2
      obtain ⟨hm', hh'⟩ := hr (appendPayload c (col c)) hc2
      refine ⟨fun i j hij s => ?_, fun γ m ρ => ?_⟩
      · refine Fin.cases ?_ (fun s => ?_) s
        · simp only [Fin.cons_zero]
          exact hm' i j hij
        · simp only [Fin.cons_succ]
          exact hm i j hij s
      · have spec := hh' (Sum.elim γ fun s => m s.succ) ρ (m 0)
        have ih := hh γ (fun s => m s.succ) ρ
        have e1 : #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t) ∧
            ∀ s, Fin.cons (α := fun _ => F) (t (appendPayload c (col c)) j) (fun s => col c (j, s)) s = m s} =
            #{j | (appendPayload c (col c) (j, .inl (.inl true)) = 1 ∧ appendPayload c (col c) (j, .inl (.inl false)) = ρ ∧
              ∀ k, appendPayload c (col c) (j, .inr k) = Sum.elim γ (fun s => m s.succ) k) ∧
              t (appendPayload c (col c)) j = m 0} := by
          congr 1
          ext j
          simp only [mem_filter, mem_univ, true_and, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
            Sum.forall, appendPayload, Sum.elim_inl, Sum.elim_inr]
          tauto
        have e2 : #{j | appendPayload c (col c) (j, .inl (.inl true)) = 1 ∧ appendPayload c (col c) (j, .inl (.inl false)) = ρ ∧
              ∀ k, appendPayload c (col c) (j, .inr k) = Sum.elim γ (fun s => m s.succ) k} =
            #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t) ∧
              ∀ s, col c (j, s) = m s.succ} := by
          congr 1
          ext j
          simp only [mem_filter, mem_univ, true_and, Sum.forall, appendPayload, Sum.elim_inl, Sum.elim_inr]
          tauto
        beta_reduce
        rw [e1, pow_succ]
        have := Nat.mul_le_mul_left (2 ^ η) spec
        rw [e2] at this
        nlinarith

lemma coloring_size_le_quintic {n k σ η : ℕ} (hη : η ≤ σ) :
    η * (10 ^ 8 * n * (k + η + σ + 1) ^ 3) ≤ 10 ^ 12 * n * (k + σ + 1) ^ 5 := by
  set β := k + σ + 1 with hβ
  have h1 : η ≤ β := by omega
  have h2 : k + η + σ + 1 ≤ 2 * β := by omega
  have h3 : 1 ≤ β := by omega
  calc η * (10 ^ 8 * n * (k + η + σ + 1) ^ 3) ≤ β * (10 ^ 8 * n * (2 * β) ^ 3) := by gcongr
    _ = 8 * 10 ^ 8 * (n * β ^ 4) := by ring
    _ ≤ 10 ^ 12 * (n * β ^ 4 * β) := Nat.mul_le_mul (by norm_num) (Nat.le_mul_of_pos_right _ h3)
    _ = 10 ^ 12 * n * β ^ 5 := by ring

end
end AuxiliaryTheory.SignedSumProduct.LocalFactors
