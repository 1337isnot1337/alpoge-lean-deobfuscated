/- Reading edition
Proves a swap-associativity restriction for block sums, iterates comparison inequalities
over replicated blocks, and bounds a point insertion by squared spread penalties, yielding
an explicit exponential amplification inequality.
-/

module

public import P.Auxiliary.C.CollapsedTensorSpreadPenaltyPart3
public import P.Auxiliary.B.BlockReplicationExponentCalculusPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.BlockCalculus.Condition
variable {H : LabelSpace} {K : Type} [Fintype K] {F : Flat} {h s G R c : ℝ}

private def sumAssocSwap {α β γ : Type} : α ⊕ β ⊕ γ → β ⊕ α ⊕ γ
  | .inl a => .inr (.inl a) | .inr (.inl b) => .inl b | .inr (.inr c) => .inr (.inr c)

omit [Fintype K] in
theorem add_left_comm_restricts (A B C : Condition H K) : (A ⊞ B ⊞ C).RatRestricts (B ⊞ A ⊞ C) := by
  refine RatRestricts.of_maps sumAssocSwap sumAssocSwap ?_ ?_ <;> rintro (_ | _ | _) <;> (try rintro (_ | _ | _)) <;>
    first | rfl | exact le_rfl

theorem Le.iterate {A B C : Condition H K} (h₁ : Le F h s G c (A ⊞ C) (B ⊞ C)) (hc : 0 ≤ c)
    (hG : 0 < G) (n : ℕ) :
    Le F h s G (c ^ n) (replicate2 (Fin n) A ⊞ C) (replicate2 (Fin n) B ⊞ C) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ((RatRestricts.of_maps (A := replicate2 (Fin 0) A) (B := replicate2 (Fin 0) B) (fun a => a.1.elim0)
      (fun b => b.1.elim0) (fun a => a.1.elim0) fun a => a.1.elim0).add_right2 C).le hG
  | succ n ih =>
    have hn := pow_nonneg hc n
    have hm : 0 ≤ c ^ n * c := mul_nonneg hn hc
    have e := finSuccEquiv n
    have L := ((ih.add_left2 A hn hG).trans_restricts (add_left_comm_restricts _ _ _) hn hG).trans
      (h₁.add_left2 (replicate2 (Fin n) B) hc hG) hn
    rw [pow_succ]
    refine ((replicate_restricts_of_injective A e e.injective).add_right2 C).trans_le2
      (((replicate_option_restricts_add A).add_right2 C).trans_le2 ((add_assoc_restricts _ _ _).trans_le2 ?_ hG) hG) hG
    exact (((L.trans_restricts (add_left_comm_restricts _ _ _) hm hG).trans_restricts (add_assoc_symm_restricts _ _ _) hm hG).trans_restricts
      ((add_restricts_replicate_option (J := Fin n) B).add_right2 C) hm hG).trans_restricts
      ((replicate_restricts_of_injective B e.symm e.symm.injective).add_right2 C) hm hG

variable [Nonempty K] {Y : Condition H K} {ι : Type} [Fintype ι] {J : ι → Y.O} {g : ℝ}

theorem le_pointInsertion (k₀ : K) (hY : (leftBlankBlock H K).RatRestricts Y)
    (hg : Y.ex F h h h ≤ (Y.sub2 J).ex F h h h + Real.exp (g / h))
    (hG : 0 < G) (hh : 0 < h) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    Le F h s G (spreadPenalty R G ^ 2) (leftBlankBlock H K ⊞ (Y.sub2 J).liftIndex K)
      ((Y.sub2 J ⊞ (point2 H k₀ g).liftIndex K) ⊞ (Y.sub2 J).liftIndex K) := by
  have hP : (Y.toTensor3 h h).T ≠ 0 := fun h0 => by
    obtain ⟨P, Q, hT, -⟩ := hY
    have h1 : ∀ a b, Y.T a b k₀ H.blank = 0 := fun a b =>
      congrFun h0 (CellSide.assemble2 a b k₀ H.blank)
    simpa [leftBlankBlock, h1] using hT k₀ () k₀ H.blank
  have hExLeSubBoxEx : Y.ex F h h h ≤ (Y.sub2 J ⊞ point2 H k₀ g).ex F h h h := by
    have := add_ex_le_ex_add F (s := h) (Y.sub2 J) (point2 H k₀ g) hh le_rfl
    rw [ex_pointToModel_eq F k₀ g hh] at this
    linarith
  have hp : (0 : ℝ) ≤ 1 * spreadPenalty R G ^ 2 := by positivity
  rw [← one_mul (spreadPenalty R G ^ 2)]
  exact (hY.add_right2 _).trans_le2 ((((((sum_lift_sub_le_lift_sum_sub Y J hG).trans
    ((le_liftIndex_of_ex_le F hP hExLeSubBoxEx hG hh hR hd).add_right2 (Y.sub2 J) (sq_nonneg _)
    hG) zero_le_one).trans_restricts ((liftIndex_add_restricts _ _).add_right2 _) hp hG).trans_restricts (add_comm_restricts _ _) hp
    hG).trans_restricts (add_left_comm_restricts _ _ _) hp hG).trans_restricts (add_comm_restricts _ _) hp hG) hG

theorem scaledGermValuation (hY : (leftBlankBlock H K).RatRestricts Y)
    (hg : Y.ex F h h h ≤ (Y.sub2 J).ex F h h h + Real.exp (g / h))
    (hh : 0 < h) (hs : h ≤ s) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) (hG : s + Real.pi * R ≤ G)
    (n : ℕ) :
    Real.exp (h * Real.log (n + 1) / G) * Real.exp (s * Real.log (Fintype.card K) / G) ≤
      (spreadPenalty R G ^ 2) ^ (n + 1) *
      (Real.exp (h * Real.log (n + 1) / G) *
        ((Y.sub2 J).ex F h s G +
          Real.exp (g / G) * Real.exp ((s - h) * Real.log (Fintype.card K) / G)) +
        2 * ((Y.sub2 J).ex F h h G * Real.exp ((s - h) * Real.log (Fintype.card K) / G))) := by
  obtain ⟨k₀⟩ := ‹Nonempty K›
  have hGPos : 0 < G := by linarith [mul_nonneg Real.pi_pos.le hR]
  have hV := (H.spread_stageFactor_le hh.le hs hR hd).trans hG
  set D := (Y.sub2 J).liftIndex K
  have L := (le_pointInsertion (s := s) k₀ hY hg hGPos hh hR hd).iterate (sq_nonneg _) hGPos (n + 1) D
  have c0 := ex_replicate_eq F (leftBlankBlock H K) (J := Fin (n + 1)) (s := s) hGPos hh.le
  set cp := replicate2 (Fin (n + 1)) (Y.sub2 J ⊞ (point2 H k₀ g).liftIndex K)
  have c1 := ex_replicate_eq F (Y.sub2 J ⊞ (point2 H k₀ g).liftIndex K) (J := Fin (n + 1)) (s := s) hGPos hh.le
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at c0 c1
  have hModelBound := ex_lift_le F (K := K) (point2 H k₀ g) hGPos hs
  rw [ex_pointToModel_eq F k₀ g hGPos] at hModelBound
  have hScaledSumBound := mul_le_mul_of_nonneg_left
    ((ex_add_le F (Y.sub2 J) _ hGPos hV).trans (add_le_add le_rfl hModelBound))
    (Real.exp_pos (h * Real.log (n + 1) / G)).le
  calc _ ≤ (replicate2 (Fin (n + 1)) (leftBlankBlock H K)).ex F h s G := by
          rw [c0]
          exact mul_le_mul_of_nonneg_left (exp_le_ex_intervalModel F hGPos (hh.le.trans hs)) (by positivity)
    _ ≤ ((replicate2 (Fin (n + 1)) (leftBlankBlock H K) ⊞ D) ⊞ D).ex F h s G :=
          ((ratRestricts_trans _ D).ex_le F hGPos).trans ((ratRestricts_trans _ D).ex_le F hGPos)
    _ ≤ _ := L
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
          linarith [ex_add_le F (cp ⊞ D) D hGPos hV, ex_add_le F cp D hGPos hV,
            ex_lift_le F (K := K) (Y.sub2 J) hGPos hs]) (pow_nonneg (sq_nonneg _) _)

end AuxiliaryTheory.PlanarValuation.BlockCalculus.Condition
