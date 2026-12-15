/- Reading edition
Defines the constant one tensor and proves restriction facts for diagonal indicators,
pushforwards and binomial expansions of tensor powers of sums. Also shows a linearly
bounded sequence has nonpositive slope.
-/

module

public import P.Auxiliary.D.DominationOfRationalTensorsPart2

@[expose] public section

open Finset

namespace AuxiliaryTheory.RationalPoint2

variable {V V' : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

def one2 (V : Type) : (V → Unit) → ℚ := fun _ => 1

omit [Fintype V] [DecidableEq V] in
theorem one_ne_zero' : one2 V ≠ 0 :=
  fun h => by simpa [one2] using congrFun h fun _ => ()

theorem restricts_diagonal_of_sum_prod [Nonempty V] {A : Type} [Fintype A] [DecidableEq A]
    {S : (∀ v, X v) → ℚ}
    (α : A → ∀ v, X v → ℚ) (h : ∀ z, S z = ∑ a, ∏ v, α a v (z v)) :
    RatRestricts S (diagonalIndicator (A := A) (univ : Finset V)) := by
  rw [show S = ∑ a, fun x => ∏ v, α a v (x v) from
    funext fun z => by simp [h, Finset.sum_apply]]
  exact (RatRestricts.sum2 (T := one2 V) fun a => RatRestricts.prod_coeff_dominated (α a) one_ne_zero').trans
    (RatRestricts.sub' (fun _ x => x.1) fun z => by simp [tensor2, one2])

theorem push_bool_diagonal_restricts [Nonempty V] [Fintype V'] [DecidableEq V'] (h : V → V') :
    RatRestricts (push h (diagonalIndicator (A := Bool) (univ : Finset V)))
      (diagonalIndicator (A := Bool) (univ : Finset V')) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  haveI : Nonempty V' := ⟨h v₀⟩
  refine restricts_diagonal_of_sum_prod (fun b v' x => if ∀ v, h v = v' → x v = b then 1 else 0) fun z => ?_
  have key : ∀ b, (∀ v' v, h v = v' → z v' v = b) ↔ ∀ v, z (h v) v = b :=
    fun b => ⟨fun H v => H _ v rfl, fun H v' v hvEq => hvEq ▸ H v⟩
  simp only [push, diagonalIndicator, Fintype.prod_boole, key, mem_univ, true_implies]
  rw [sum_eq_single (z (h v₀) v₀) (fun b _ hb => if_neg fun H => hb (H v₀).symm) (by simp)]
  exact if_congr ⟨fun H v => H v v₀, fun H u v => (H u).trans (H v).symm⟩ rfl rfl

theorem subset_prod_restricts_tensorPow (S T : (∀ v, X v) → ℚ) {n k : ℕ} (s : Finset (Fin n)) (hs : s.card = k) :
    RatRestricts (fun z : ∀ v, Fin n → X v =>
            (∏ i ∈ s, S fun v => z v i) * ∏ i ∈ sᶜ, T fun v => z v i)
      (tensor2 (scale2 k S) (scale2 (n - k) T)) := by
  let indexSet := (Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans hs)).symm
  let indexCompl := (Fintype.equivFinOfCardEq ((Fintype.card_coe sᶜ).trans
    (by rw [card_compl, Fintype.card_fin, hs]))).symm
  refine RatRestricts.sub' (fun v x => (fun j => x (indexSet j), fun j => x (indexCompl j))) fun z => ?_
  simp only [tensor2, scale2]
  rw [← prod_coe_sort s, ← prod_coe_sort sᶜ]
  congr 1 <;> exact (Equiv.prod_comp _ _).symm

theorem exists_tensorPow_add_expansion [Nonempty V] (S T : (∀ v, X v) → ℚ) (n : ℕ) :
    ∃ W : ℕ → (∀ v, Fin n → X v) → ℚ, scale2 n (S + T) = ∑ k ∈ range (n + 1), W k ∧ ∀ k,
      RatRestricts (W k) (tensor2 (diagonalIndicator (A := powersetCard k (univ : Finset (Fin n))) univ)
        (tensor2 (scale2 k S) (scale2 (n - k) T))) := by
  refine ⟨fun k => ∑ t : powersetCard k (univ : Finset (Fin n)), fun z =>
    (∏ i ∈ t.1, S fun v => z v i) * ∏ i ∈ t.1ᶜ, T fun v => z v i, ?_, fun k =>
    RatRestricts.sum2 fun t => subset_prod_restricts_tensorPow S T t.1 (mem_powersetCard.1 t.2).2⟩
  funext z
  simp only [scale2, Pi.add_apply, Finset.sum_apply, prod_add, sum_powerset, card_univ,
    Fintype.card_fin, compl_eq_univ_sdiff]
  exact sum_congr rfl fun k _ => (sum_coe_sort _ _).symm

omit [Fintype V] in
theorem diagonalIndicator_pair {A : Type} [DecidableEq A] (u v : V) (z : V → A) :
    diagonalIndicator {u, v} z = if z u = z v then 1 else 0 := by
  by_cases h : z u = z v
  · simp [diagonalIndicator, h]
  · simp [diagonalIndicator, h, Ne.symm h]

omit [Fintype V] in
theorem edgeDiagonal_eq_bigTensor {E : Type} [Fintype E] [DecidableEq E] (en : E → Bool → V) (A : E → Type)
    [∀ e, DecidableEq (A e)] :
    edgeDiagonal en A =
      bigTensor (X := fun e _ => A e) fun e => diagonalIndicator (A := A e) {en e false, en e true} := by
  funext z; simp only [edgeDiagonal, bigTensor, diagonalIndicator_pair, Fintype.prod_boole]

theorem nonpos_of_forall_nat_mul_le {a c : ℝ} (h : ∀ n : ℕ, n * a ≤ c) : a ≤ 0 := by
  by_contra ha
  obtain ⟨n, hn⟩ := exists_nat_gt (c / a)
  exact (h n).not_gt ((div_lt_iff₀ (not_le.1 ha)).1 hn)

end AuxiliaryTheory.RationalPoint2
