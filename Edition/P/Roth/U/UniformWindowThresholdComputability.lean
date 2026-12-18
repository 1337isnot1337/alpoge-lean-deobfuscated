/- Reading edition
Defines uniform window and threshold bounds as suprema over bounded dimension and
degree ranges. The threshold bound also takes a maximum with N k H and adds 1. Their
computability is proved assuming B is computable, and N as well for the threshold,
using computable arithmetic and auxiliary helper bounds. Warning: hBound137 names
inner supremum computability in both theorems, with different summand functions.
-/

import P.Roth.N.NegativeValueInBoundedWindow

noncomputable section

namespace ArithmeticCore.Roth2.Positivity2

open ArithmeticCore.Roth2.Subspace2

def uniformWindowBound (B : ℕ → ℕ → ℕ) (k H : ℕ) : ℕ :=
  (Finset.range (k + 1)).sup fun n => (Finset.range (k.factorial + 1)).sup fun d =>
    negativeWindowLength n d (2 * B k H)

def uniformThresholdBound (B N : ℕ → ℕ → ℕ) (k H : ℕ) : ℕ :=
  max (N k H) ((Finset.range (k + 1)).sup (fun n => (Finset.range (k.factorial + 1)).sup fun d =>
    negativeDepthDenominator n d (2 * B k H) * k * k * 3 ^ (d * (2 * B k H))) + 1)

variable {α : Type*} [Primcodable α]

private theorem primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a p => p.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp only [ih, pow_succ]

private theorem primrec_nat_factorial : Primrec Nat.factorial := by
  refine (Primrec.nat_rec' (f := id) (g := fun _ : ℕ => 1) (h := fun _ p => (p.1 + 1) * p.2)
    Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.snd.comp Primrec.snd))).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [id, Nat.factorial_succ] at ih ⊢; rw [ih]

private theorem computable_nat_add2 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_nat_mul2 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_nat_pow2 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  primrec_nat_pow.to_comp.comp hf hg

private theorem computable_nat_factorial {f : α → ℕ} (hf : Computable f) :
    Computable fun a => (f a).factorial :=
  primrec_nat_factorial.to_comp.comp hf

private theorem computable_finset_range_sup {N : α → ℕ} {F : α → ℕ → ℕ} (hN : Computable N)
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

private theorem computable_local_degree {d : α → ℕ} (hd : Computable d) :
    Computable fun a => degreeConstant (d a) := by
  unfold degreeConstant
  exact computable_nat_mul2 (computable_nat_mul2 (.const 4) (computable_nat_pow2 hd (.const 2)))
    (computable_nat_pow2 (computable_nat_add2 (computable_nat_pow2 (.const 2)
      (computable_nat_add2 hd (.const 2))) (.const 1)) (computable_nat_add2 hd (.const 1)))

private theorem computable_rel_bound {n d h : α → ℕ} (hn : Computable n)
    (hd : Computable d) (hh : Computable h) :
    Computable fun a => boxSizeBound (n a) (d a) (h a) := by
  have hL := computable_local_degree hd
  unfold boxSizeBound
  exact computable_nat_add2 (computable_nat_pow2 (computable_nat_add2 (computable_nat_add2 (computable_nat_mul2
    (computable_nat_mul2 hn hh) hL) (computable_nat_mul2 (.const 2) hn)) (.const 2)) hn)
    (.const 1)

private theorem computable_partition_bound {n b : α → ℕ} (hn : Computable n)
    (hb : Computable b) :
    Computable fun a => factorialPowBound (n a) (b a) := by
  unfold factorialPowBound
  exact computable_nat_mul2 (computable_nat_factorial hn) (computable_nat_pow2 (computable_nat_add2 hb (.const 1)) hn)

private theorem computable_step_scale_bound {n k : α → ℕ} (hn : Computable n) (hk : Computable k) :
    Computable fun a => gridScale2 (n a) (k a) := by
  unfold gridScale2
  exact computable_nat_mul2 (computable_nat_mul2 (.const 16)
    (computable_nat_pow2 (computable_nat_add2 hn (.const 1)) (.const 2)))
    (computable_nat_pow2 hk (.const 4))

private theorem computable_inner_window_bound {n k κ : α → ℕ} (hn : Computable n)
    (hk : Computable k) (hκ : Computable κ) :
    Computable fun a => pigeonholeBound (n a) (k a) (κ a) := by
  have hR := computable_step_scale_bound hn hk
  unfold pigeonholeBound
  exact computable_nat_add2 (computable_nat_mul2 (computable_nat_mul2 (.const 4) hκ)
    (computable_nat_pow2 (computable_nat_add2 (computable_nat_mul2 (.const 2) hR) (.const 1)) hn))
    (.const 1)

private theorem computable_side_bound {s D : α → ℕ} (hs : Computable s) (hD : Computable D) :
    Computable fun a => exponentRange (s a) (D a) := by
  unfold exponentRange
  exact computable_nat_add2 (computable_nat_mul2 (computable_nat_mul2 (.const 2) hs) hD) (.const 1)

private theorem computable_total_bound {s D : α → ℕ} (hs : Computable s)
    (hD : Computable D) :
    Computable fun a => monomialCountBound (s a) (D a) := by
  unfold monomialCountBound
  exact computable_nat_mul2 (computable_nat_add2 (computable_nat_mul2 hs (computable_nat_add2 (computable_nat_add2
    (computable_nat_mul2 (computable_nat_mul2 (.const 2) hs) hD) (computable_nat_mul2 (.const 2) hD))
    (.const 1))) (.const 1)) (computable_nat_add2 hs (.const 1))

private theorem computable_box_bound {s m D h : α → ℕ} (hs : Computable s) (hm : Computable m)
    (hD : Computable D) (hh : Computable h) :
    Computable fun a => coeffHeightBound (s a) (m a) (D a) (h a) := by
  have hT := computable_total_bound hs hD
  unfold coeffHeightBound
  exact computable_nat_mul2 hm (computable_nat_add2 (computable_nat_add2 (computable_nat_mul2
    (computable_nat_pow2 (computable_nat_add2 hm (.const 1)) hT)
    (computable_nat_add2 (computable_nat_mul2 hT (computable_nat_add2 (computable_nat_add2 hh hD) (.const 1)))
      (.const 1))) hh) (.const 1))

private theorem computable_det_aux {N T h : α → ℕ} (hN : Computable N) (hT : Computable T)
    (hh : Computable h) : Computable fun a => determinantHeightBound (N a) (T a) (h a) := by
  unfold determinantHeightBound
  exact computable_nat_mul2 (computable_nat_mul2 (computable_nat_factorial hN)
    (computable_nat_pow2 (computable_nat_add2 hT (.const 2)) hN))
    (computable_nat_add2 (computable_nat_mul2 hN hh) (.const 1))

private theorem computable_det_bound {d s m D h : α → ℕ} (hd : Computable d)
    (hs : Computable s) (hm : Computable m) (hD : Computable D) (hh : Computable h) :
    Computable fun a => nonvanishingDepth (d a) (s a) (m a) (D a) (h a) := by
  have hB := computable_side_bound hs hD
  have hN : Computable fun a => (2 * exponentRange (s a) (D a)) ^ s a :=
    computable_nat_pow2 (computable_nat_mul2 (.const 2) hB) hs
  have hBound := computable_det_aux hN (computable_total_bound hs hD)
    (computable_box_bound hs hm hD hh)
  unfold nonvanishingDepth
  exact computable_nat_mul2 (computable_nat_add2 hN (.const 1)) (computable_nat_pow2 (.const 3)
    (computable_nat_mul2 (computable_nat_mul2 (.const 2) hd) hBound))

private theorem computable_torsion_bound {d : α → ℕ} (hd : Computable d) :
    Computable fun a => torsionBound2 (d a) := by
  unfold torsionBound2
  exact computable_nat_pow2 (computable_nat_mul2 (.const 2) hd) (computable_nat_add2 hd (.const 1))

private theorem computable_window_bound {n d h : α → ℕ} (hn : Computable n)
    (hd : Computable d) (hh : Computable h) :
    Computable fun a => negativeWindowLength (n a) (d a) (h a) := by
  have hL := computable_torsion_bound hd
  have hν : Computable fun a => 2 * h a * torsionBound2 (d a) :=
    computable_nat_mul2 (computable_nat_mul2 (.const 2) hh) hL
  have hc : Computable fun a => 2 * h a + 2 * h a * torsionBound2 (d a) + 2 :=
    computable_nat_add2 (computable_nat_add2 (computable_nat_mul2 (.const 2) hh) hν) (.const 2)
  have hδ := computable_det_bound hd hn (computable_nat_mul2 (.const 2) hn)
    (computable_partition_bound hn (computable_rel_bound hn hd hν)) hc
  have hk : Computable fun a => 4 * n a * 3 ^ (d a * (2 * h a + 2 * h a * torsionBound2 (d a) + 2)) *
      nonvanishingDepth (d a) (n a) (2 * n a)
        (factorialPowBound (n a) (boxSizeBound (n a) (d a) (2 * h a * torsionBound2 (d a))))
        (2 * h a + 2 * h a * torsionBound2 (d a) + 2) + 1 :=
    computable_nat_add2 (computable_nat_mul2 (computable_nat_mul2 (computable_nat_mul2 (.const 4) hn)
      (computable_nat_pow2 (.const 3) (computable_nat_mul2 hd hc))) hδ) (.const 1)
  have hR := computable_step_scale_bound hn hk
  have hW := computable_inner_window_bound hn hk (computable_nat_pow2 (.const 3)
    (computable_nat_mul2 hd (computable_nat_add2 (computable_nat_mul2 (computable_nat_mul2 hn hR) hν)
      (.const 1))))
  unfold negativeWindowLength
  exact computable_nat_mul2 (computable_nat_mul2 (.const 2) hL) (computable_nat_add2 hW (.const 2))

private theorem computable_threshold_factor {n d h : α → ℕ} (hn : Computable n)
    (hd : Computable d) (hh : Computable h) :
    Computable fun a => negativeDepthDenominator (n a) (d a) (h a) := by
  have hL := computable_torsion_bound hd
  have hν : Computable fun a => 2 * h a * torsionBound2 (d a) :=
    computable_nat_mul2 (computable_nat_mul2 (.const 2) hh) hL
  have hc : Computable fun a => 2 * h a + 2 * h a * torsionBound2 (d a) + 2 :=
    computable_nat_add2 (computable_nat_add2 (computable_nat_mul2 (.const 2) hh) hν) (.const 2)
  have hδ := computable_det_bound hd hn (computable_nat_mul2 (.const 2) hn)
    (computable_partition_bound hn (computable_rel_bound hn hd hν)) hc
  unfold negativeDepthDenominator
  exact computable_nat_mul2 (computable_nat_mul2 (.const 4) hδ) (computable_nat_pow2 (.const 3) (computable_nat_mul2 hd hh))

theorem computable_uniform_window_bound {B : ℕ → ℕ → ℕ} (hB : Computable₂ B) :
    Computable₂ (uniformWindowBound B) := by
  have hh : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => 2 * B q.1.1.1 q.1.1.2 :=
    computable_nat_mul2 (.const 2) (hB.comp (Computable.fst.comp (Computable.fst.comp .fst))
      (Computable.snd.comp (Computable.fst.comp .fst)))
  have hBound137 : Computable fun p : (ℕ × ℕ) × ℕ => (Finset.range (p.1.1.factorial + 1)).sup
      fun d => negativeWindowLength p.2 d (2 * B p.1.1 p.1.2) :=
    computable_finset_range_sup (N := fun p : (ℕ × ℕ) × ℕ => p.1.1.factorial + 1)
      (F := fun p d => negativeWindowLength p.2 d (2 * B p.1.1 p.1.2))
      (computable_nat_add2 (computable_nat_factorial (Computable.fst.comp .fst)) (.const 1))
      (computable_window_bound (Computable.snd.comp .fst) .snd hh)
  exact computable_finset_range_sup (N := fun p : ℕ × ℕ => p.1 + 1)
    (F := fun p n => (Finset.range (p.1.factorial + 1)).sup fun d =>
      negativeWindowLength n d (2 * B p.1 p.2))
    (computable_nat_add2 .fst (.const 1)) hBound137

theorem computable_uniform_threshold_bound {B N : ℕ → ℕ → ℕ} (hB : Computable₂ B) (hN : Computable₂ N) :
    Computable₂ (uniformThresholdBound B N) := by
  have hh : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => 2 * B q.1.1.1 q.1.1.2 :=
    computable_nat_mul2 (.const 2) (hB.comp (Computable.fst.comp (Computable.fst.comp .fst))
      (Computable.snd.comp (Computable.fst.comp .fst)))
  have hk : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.1 :=
    Computable.fst.comp (Computable.fst.comp .fst)
  have hComp : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
      negativeDepthDenominator q.1.2 q.2 (2 * B q.1.1.1 q.1.1.2) * q.1.1.1 * q.1.1.1 *
        3 ^ (q.2 * (2 * B q.1.1.1 q.1.1.2)) :=
    computable_nat_mul2 (computable_nat_mul2 (computable_nat_mul2
      (computable_threshold_factor (Computable.snd.comp .fst) .snd hh) hk) hk)
      (computable_nat_pow2 (.const 3) (computable_nat_mul2 .snd hh))
  have hBound137 : Computable fun p : (ℕ × ℕ) × ℕ => (Finset.range (p.1.1.factorial + 1)).sup
      fun d => negativeDepthDenominator p.2 d (2 * B p.1.1 p.1.2) * p.1.1 * p.1.1 *
        3 ^ (d * (2 * B p.1.1 p.1.2)) :=
    computable_finset_range_sup (N := fun p : (ℕ × ℕ) × ℕ => p.1.1.factorial + 1)
      (F := fun p d => negativeDepthDenominator p.2 d (2 * B p.1.1 p.1.2) * p.1.1 * p.1.1 *
        3 ^ (d * (2 * B p.1.1 p.1.2)))
      (computable_nat_add2 (computable_nat_factorial (Computable.fst.comp .fst)) (.const 1)) hComp
  have hout : Computable fun p : ℕ × ℕ => (Finset.range (p.1 + 1)).sup fun n =>
      (Finset.range (p.1.factorial + 1)).sup fun d =>
        negativeDepthDenominator n d (2 * B p.1 p.2) * p.1 * p.1 * 3 ^ (d * (2 * B p.1 p.2)) :=
    computable_finset_range_sup (N := fun p : ℕ × ℕ => p.1 + 1)
      (F := fun p n => (Finset.range (p.1.factorial + 1)).sup fun d =>
        negativeDepthDenominator n d (2 * B p.1 p.2) * p.1 * p.1 * 3 ^ (d * (2 * B p.1 p.2)))
      (computable_nat_add2 .fst (.const 1)) hBound137
  exact Primrec.nat_max.to_comp.comp hN (computable_nat_add2 hout (.const 1))

end ArithmeticCore.Roth2.Positivity2
