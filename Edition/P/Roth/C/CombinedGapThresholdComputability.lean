/- Reading edition
Constructs a combined threshold from gap bounds and two finite suprema over factorial
degree ranges and proves its computability when its component bounds are computable.
-/

import P.Roth.L.LinearRecurrencePositivityDefs
import P.Roth.L.LinearRecurrenceZeroBoundConstants

namespace ArithmeticCore.Roth2.Positivity2

open ArithmeticCore.Roth2.Subspace2

def factorialGapBound (k B : ℕ) : ℕ := expHeightBound k.factorial (B + 1)

def supAuxGapBound (A : ℕ → ℕ → ℕ → ℕ → ℕ) (k B : ℕ) : ℕ :=
  (Finset.range (k + 1)).sup fun n => (Finset.range (k.factorial + 1)).sup fun d =>
    A n k d (2 * factorialGapBound k B * (B + 1))

def supCoeffBound (C : ℕ → ℕ → ℕ) (k : ℕ) : ℕ :=
  (Finset.range (k * (k + 2) + 1)).sup fun N => (Finset.range (k.factorial + 1)).sup fun d => C N d

def gapCombinationFactor (k B : ℕ) : ℕ :=
  k * ((k + 1) * (B + 1)) ^ (k.factorial + 1) * (4 * factorialGapBound k B) ^ (k * (k.factorial + 1)) *
    (k * (k.factorial + 1)).factorial

def combinedGapThreshold (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (k B : ℕ) : ℕ :=
  supAuxGapBound A k B * (1 + (k + 1) * (B + 1) + supCoeffBound C k * (B + 2)) +
    4 * factorialGapBound k B * gapCombinationFactor k B + B + 4

section Computable

variable {α : Type*} [Primcodable α]

private theorem primrec_nat_pow5 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a p => p.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp only [ih, pow_succ]

private theorem primrec_nat_factorial2 : Primrec Nat.factorial := by
  refine (Primrec.nat_rec' (f := id) (g := fun _ : ℕ => 1) (h := fun _ p => (p.1 + 1) * p.2)
    Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.snd.comp Primrec.snd))).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [id, Nat.factorial_succ] at ih ⊢; rw [ih]

private theorem computable_nat_add3 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_nat_mul3 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_nat_pow3 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  primrec_nat_pow5.to_comp.comp hf hg

private theorem computable_factorial3 {f : α → ℕ} (hf : Computable f) :
    Computable fun a => (f a).factorial :=
  primrec_nat_factorial2.to_comp.comp hf

private theorem computable_finset_range_sup2 {N : α → ℕ} {F : α → ℕ → ℕ} (hN : Computable N)
    (hF : Computable fun p : α × ℕ => F p.1 p.2) :
    Computable fun a => (Finset.range (N a)).sup (F a) := by
  refine (Computable.nat_rec (h := fun a p => max (F a p.1) p.2) hN (.const 0)
    (Primrec.nat_max.to_comp.comp
      (hF.comp (Computable.pair .fst (Computable.fst.comp .snd)))
      (Computable.snd.comp .snd))).of_eq fun a => ?_
  generalize N a = m
  induction m with
  | zero => rfl
  | succ m ih => rw [Finset.range_add_one, Finset.sup_insert, ← ih]

private theorem computable_factorial_gap_bound {k B : α → ℕ} (hk : Computable k) (hB : Computable B) :
    Computable fun a => factorialGapBound (k a) (B a) := by
  unfold factorialGapBound expHeightBound
  exact computable_nat_mul3 (.const 2) (computable_nat_pow3 (.const 3)
    (computable_nat_mul3 (computable_factorial3 hk) (computable_nat_add3
      (computable_nat_mul3 (.const 4) (computable_nat_add3 hB (.const 1))) (.const 1))))

end Computable

theorem computable_combined_gap_threshold {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ} {B : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) (hB : Computable₂ B) :
    Computable₂ fun k H => combinedGapThreshold A C k (B k H) := by
  have hk : Computable fun p : ℕ × ℕ => p.1 := .fst
  have hB' : Computable fun p : ℕ × ℕ => B p.1 p.2 := hB
  have hG := computable_factorial_gap_bound hk hB'
  have hComputableAB : Computable fun p : ℕ × ℕ => supAuxGapBound A p.1 (B p.1 p.2) := by
    unfold supAuxGapBound
    refine computable_finset_range_sup2 (computable_nat_add3 hk (.const 1)) ?_
    refine computable_finset_range_sup2 (computable_nat_add3 (computable_factorial3 (hk.comp .fst)) (.const 1)) ?_
    exact hA.comp ((Computable.snd.comp .fst).pair ((hk.comp (Computable.fst.comp .fst)).pair
      (Computable.snd.pair (computable_nat_mul3 (computable_nat_mul3 (.const 2)
        (hG.comp (Computable.fst.comp .fst))) (computable_nat_add3 (hB'.comp
          (Computable.fst.comp .fst)) (.const 1))))))
  have hComputableC : Computable fun p : ℕ × ℕ => supCoeffBound C p.1 := by
    unfold supCoeffBound
    refine computable_finset_range_sup2 (computable_nat_add3 (computable_nat_mul3 hk (computable_nat_add3 hk (.const 2)))
      (.const 1)) ?_
    refine computable_finset_range_sup2 (computable_nat_add3 (computable_factorial3 (hk.comp .fst)) (.const 1)) ?_
    exact hC.comp ((Computable.snd.comp .fst).pair .snd)
  have hE : Computable fun p : ℕ × ℕ => p.1 * (p.1.factorial + 1) :=
    computable_nat_mul3 hk (computable_nat_add3 (computable_factorial3 hk) (.const 1))
  have hP : Computable fun p : ℕ × ℕ => gapCombinationFactor p.1 (B p.1 p.2) := by
    unfold gapCombinationFactor
    exact computable_nat_mul3 (computable_nat_mul3 (computable_nat_mul3 hk (computable_nat_pow3
      (computable_nat_mul3 (computable_nat_add3 hk (.const 1)) (computable_nat_add3 hB' (.const 1)))
      (computable_nat_add3 (computable_factorial3 hk) (.const 1))))
      (computable_nat_pow3 (computable_nat_mul3 (.const 4) hG) hE)) (computable_factorial3 hE)
  unfold combinedGapThreshold
  exact computable_nat_add3 (computable_nat_add3 (computable_nat_add3 (computable_nat_mul3 hComputableAB
    (computable_nat_add3 (computable_nat_add3 (.const 1) (computable_nat_mul3 (computable_nat_add3 hk (.const 1))
      (computable_nat_add3 hB' (.const 1)))) (computable_nat_mul3 hComputableC (computable_nat_add3 hB' (.const 2)))))
    (computable_nat_mul3 (computable_nat_mul3 (.const 4) hG) hP)) hB') (.const 4)

end ArithmeticCore.Roth2.Positivity2
