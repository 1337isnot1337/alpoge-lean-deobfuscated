/- Reading edition
Defines a supremum cutoff bound over dimensions below `k + 1` and degrees below
`k.factorial + 1`, and an effective bound that takes the maximum with `N k H` and adds
one. The uniform bound is computable outright. The effective bound is computable when
`B` and `N` are. Several private helper names state the wrong bound: `computable_rel_bound`
proves computability of `boxSizeBound`, `computable_partition_bound` of
`factorialPowBound`, `computable_side_bound` of `exponentRange`, `computable_total_bound`
of `monomialCountBound`, `computable_box_bound` of `coeffHeightBound`, and
`computable_cutoff_bound` of `eliminationRootBound`.
-/

import P.Roth.T.TorusEliminationNonvanishing

noncomputable section

namespace ArithmeticCore.Roth2.Positivity2

open ArithmeticCore.Roth2.Subspace2

def uniformCutoffBound (k b : ℕ) : ℕ :=
  (Finset.range (k + 1)).sup fun n => (Finset.range (k.factorial + 1)).sup fun d =>
    eliminationRootBound d n (2 * n)
      (factorialPowBound n (boxSizeBound n d (2 * (2 * b) * torsionBound2 d))) k
      (2 * (2 * b) + 2 * (2 * b) * torsionBound2 d + 2)

def effectiveCutoffBound (B N : ℕ → ℕ → ℕ) (k H : ℕ) : ℕ :=
  max (N k H) (uniformCutoffBound k (B k H) + 1)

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

private theorem computable_torsion_bound {d : α → ℕ} (hd : Computable d) :
    Computable fun a => torsionBound2 (d a) := by
  unfold torsionBound2
  exact computable_nat_pow2 (computable_nat_mul2 (.const 2) hd) (computable_nat_add2 hd (.const 1))

private theorem computable_evaluation_height_bound {E h n : α → ℕ} (hE : Computable E) (hh : Computable h)
    (hn : Computable n) : Computable fun a => evaluationHeightBound (E a) (h a) (n a) := by
  unfold evaluationHeightBound
  exact computable_nat_mul2 (computable_nat_add2 hE (.const 1))
    (computable_nat_add2 (computable_nat_add2 hh (computable_nat_mul2 hE hn)) (.const 1))

private theorem computable_interpolation_height_bound {n H : α → ℕ} (hn : Computable n)
    (hH : Computable H) : Computable fun a => interpolationHeightBound (n a) (H a) := by
  unfold interpolationHeightBound
  exact computable_nat_mul2 (computable_nat_add2 hn (.const 1))
    (computable_nat_add2 (computable_nat_add2 (computable_nat_add2 hH
      (computable_nat_mul2 (computable_nat_add2 hn (.const 1)) hn))
      (computable_nat_mul2 (computable_nat_pow2 (.const 3) (computable_nat_add2 hn (.const 1)))
        (computable_nat_add2 hn (.const 1)))) (.const 1))

private theorem computable_interp_eval_bound {s D E : α → ℕ} (hs : Computable s)
    (hD : Computable D) (hE : Computable E) :
    Computable fun a => eliminationDegree2 (s a) (D a) (E a) := by
  unfold eliminationDegree2
  exact computable_nat_mul2 (computable_nat_pow2 (computable_nat_mul2 (.const 2) (computable_side_bound hs hD)) hs)
    (computable_nat_mul2 (computable_nat_add2 (computable_total_bound hs hD) (.const 1)) hE)

private theorem computable_cutoff_bound {d s m D E h : α → ℕ} (hd : Computable d)
    (hs : Computable s) (hm : Computable m) (hD : Computable D) (hE : Computable E)
    (hh : Computable h) :
    Computable fun a => eliminationRootBound (d a) (s a) (m a) (D a) (E a) (h a) := by
  have hn := computable_interp_eval_bound hs hD hE
  have hH : Computable fun a => eliminationHeight (s a) (m a) (D a) (E a) (h a) := by
    unfold eliminationHeight
    exact computable_interpolation_height_bound hn (computable_det_aux
      (computable_nat_pow2 (computable_nat_mul2 (.const 2) (computable_side_bound hs hD)) hs)
      (computable_total_bound hs hD)
      (computable_box_bound hs hm hD (computable_evaluation_height_bound hE hh hn)))
  unfold eliminationRootBound
  exact computable_nat_mul2 (computable_nat_add2 hn (.const 1))
    (computable_nat_pow2 (.const 3) (computable_nat_mul2 (computable_nat_mul2 (.const 2) hd) hH))

private theorem computable_cutoff_term : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
    eliminationRootBound q.2 q.1.2 (2 * q.1.2)
      (factorialPowBound q.1.2 (boxSizeBound q.1.2 q.2 (2 * (2 * q.1.1.2) * torsionBound2 q.2)))
      q.1.1.1 (2 * (2 * q.1.1.2) + 2 * (2 * q.1.1.2) * torsionBound2 q.2 + 2) := by
  have hk : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.1 :=
    Computable.fst.comp (Computable.fst.comp .fst)
  have hb : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => 2 * (2 * q.1.1.2) :=
    computable_nat_mul2 (.const 2) (computable_nat_mul2 (.const 2)
      (Computable.snd.comp (Computable.fst.comp .fst)))
  have hn : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.2 := Computable.snd.comp .fst
  have hd : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.2 := .snd
  have hT : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => torsionBound2 q.2 := computable_torsion_bound hd
  have hTorsionProductComputable : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => 2 * (2 * q.1.1.2) * torsionBound2 q.2 :=
    computable_nat_mul2 hb hT
  have h2n : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => 2 * q.1.2 := computable_nat_mul2 (.const 2) hn
  have hD : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
      factorialPowBound q.1.2 (boxSizeBound q.1.2 q.2 (2 * (2 * q.1.1.2) * torsionBound2 q.2)) :=
    computable_partition_bound hn (computable_rel_bound hn hd hTorsionProductComputable)
  have hh : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
      2 * (2 * q.1.1.2) + 2 * (2 * q.1.1.2) * torsionBound2 q.2 + 2 :=
    computable_nat_add2 (computable_nat_add2 hb hTorsionProductComputable) (.const 2)
  exact computable_cutoff_bound hd hn h2n hD hk hh

private theorem computable_uniform_cutoff_bound : Computable₂ uniformCutoffBound := by
  have hInnerSupComputable : Computable fun q : (ℕ × ℕ) × ℕ => (Finset.range (q.1.1.factorial + 1)).sup fun d =>
      eliminationRootBound d q.2 (2 * q.2)
        (factorialPowBound q.2 (boxSizeBound q.2 d (2 * (2 * q.1.2) * torsionBound2 d))) q.1.1
        (2 * (2 * q.1.2) + 2 * (2 * q.1.2) * torsionBound2 d + 2) :=
    computable_finset_range_sup (N := fun q : (ℕ × ℕ) × ℕ => q.1.1.factorial + 1)
      (F := fun q d => eliminationRootBound d q.2 (2 * q.2)
        (factorialPowBound q.2 (boxSizeBound q.2 d (2 * (2 * q.1.2) * torsionBound2 d))) q.1.1
        (2 * (2 * q.1.2) + 2 * (2 * q.1.2) * torsionBound2 d + 2))
      (computable_nat_add2 (computable_nat_factorial (Computable.fst.comp .fst)) (.const 1))
      computable_cutoff_term
  exact computable_finset_range_sup (N := fun p : ℕ × ℕ => p.1 + 1)
    (F := fun p n => (Finset.range (p.1.factorial + 1)).sup fun d =>
      eliminationRootBound d n (2 * n)
        (factorialPowBound n (boxSizeBound n d (2 * (2 * p.2) * torsionBound2 d))) p.1
        (2 * (2 * p.2) + 2 * (2 * p.2) * torsionBound2 d + 2))
    (computable_nat_add2 .fst (.const 1)) hInnerSupComputable

theorem computable_effective_cutoff_bound {B N : ℕ → ℕ → ℕ} (hB : Computable₂ B) (hN : Computable₂ N) :
    Computable₂ (effectiveCutoffBound B N) :=
  Primrec.nat_max.to_comp.comp hN
    (computable_nat_add2 (computable_uniform_cutoff_bound.comp .fst hB) (.const 1))

end ArithmeticCore.Roth2.Positivity2
