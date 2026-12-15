/- Reading edition
Uses the filtration by Witt truncation kernels to express a higher coordinate of
polynomial evaluation through partial derivatives and evaluation on translated inputs.
-/

import P.ExplicitBounds.F.FilteredPolynomialTaylorRemainder
import Q.AdditionalResults.T.TeichmullerScalingAndFilteredWitt

noncomputable section

namespace ArithBounds

open MvPolynomial WittAuxiliary WittVector

section vanishing

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem mem_ker_truncate_of_le {m n : ℕ} (hmn : m ≤ n) {x : WittVector p S}
    (hx : x ∈ RingHom.ker (truncate (p := p) (R := S) n)) :
    x ∈ RingHom.ker (truncate (p := p) (R := S) m) := by
  rw [mem_ker_truncate] at hx ⊢
  exact fun i hi => hx i (hi.trans_le hmn)

private theorem mul_mem_ker_truncate {n : ℕ} (x : WittVector p S) {y : WittVector p S}
    (hy : y ∈ RingHom.ker (truncate (p := p) (R := S) n)) :
    (x + y).coeff n = x.coeff n + y.coeff n := by
  classical
  rw [mem_ker_truncate] at hy
  have coeff_select (P : ℕ → Prop) [DecidablePred P] (v : WittVector p S) (l : ℕ) :
      (select P v).coeff l = if P l then v.coeff l else 0 := by
    simp [select]
  have hHighPartCoeffZero : ∀ l < n, (select (fun l => ¬l < n) x).coeff l = 0 := fun l hl => by
    simp [coeff_select, hl]
  have hSelectAux := EquivariantBasisChanges.add_coeff_of_low_zero hHighPartCoeffZero hy
  have hdisj (l : ℕ) : (select (· < n) x).coeff l = 0 ∨
      (select (fun l => ¬l < n) x + y).coeff l = 0 := by
    by_cases hl : l < n
    · exact Or.inr (hSelectAux.1 l hl)
    · exact Or.inl (by simp [coeff_select, hl])
  have hsplit : x + y = select (· < n) x + (select (fun l => ¬l < n) x + y) := by
    rw [← add_assoc, select_add_select_not]
  rw [hsplit, coeff_add_of_disjoint n _ _ hdisj, hSelectAux.2]
  simp [coeff_select]

private theorem sum_mem_ker_truncate {ι : Type} (s : Finset ι) {n : ℕ}
    (f : ι → WittVector p S) (hf : ∀ i ∈ s, f i ∈ RingHom.ker (truncate (p := p) (R := S) n)) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      mul_mem_ker_truncate _ (Ideal.sum_mem _ fun k hk => hf k (by simp [hk])),
      ih fun k hk => hf k (by simp [hk])]

variable [CharP S p]

private theorem mul_mem_ker_truncate_succ {n : ℕ} (z : WittVector p S) {w : WittVector p S}
    (hw : w ∈ RingHom.ker (truncate (p := p) (R := S) n)) :
    (z * w).coeff n = z.coeff 0 ^ p ^ n * w.coeff n := by
  rw [mem_ker_truncate] at hw
  have hmul := iterate_verschiebung_mul_coeff z (w.shift n) 0 n
  rw [Function.iterate_zero, id, pow_zero, pow_one, zero_add, ← eq_iterate_verschiebung hw,
    shift_coeff, add_zero] at hmul
  exact hmul

private theorem mul_mem_ker_truncate_add {m n : ℕ} {x y : WittVector p S}
    (hx : x ∈ RingHom.ker (truncate (p := p) (R := S) m))
    (hy : y ∈ RingHom.ker (truncate (p := p) (R := S) n)) :
    x * y ∈ RingHom.ker (truncate (p := p) (R := S) (m + n)) := by
  rw [mem_ker_truncate] at hx hy ⊢
  rw [eq_iterate_verschiebung hx, eq_iterate_verschiebung hy, iterate_verschiebung_mul]
  exact fun i hi => iterate_verschiebung_coeff_eq_zero _ hi

variable (p S) in
private def wittTruncationFiltration : Filtration2 (WittVector p S) where
  F x := (RingHom.ker (truncate (p := p) (R := S) (-x).toNat)).toAddSubgroup
  one := (mem_ker_truncate _ _).2 fun _ hi => by simp at hi
  mul {x y _ _} ha hb := mem_ker_truncate_of_le (by omega) (mul_mem_ker_truncate_add ha hb)

private theorem mem_witt_truncation_filtration_zero (x : WittVector p S) :
    x ∈ (wittTruncationFiltration p S).F 0 :=
  (mem_ker_truncate _ _).2 fun _ hi => by simp at hi

private theorem witt_truncation_filtration_monotone : Monotone (wittTruncationFiltration p S).F :=
  fun _ _ hxy _ hw => mem_ker_truncate_of_le (p := p) (by omega) hw

end vanishing

theorem witt_eval_coeff_succ_expansion (p : ℕ) [Fact p.Prime] {Λ S σ : Type} [CommRing Λ] [CommRing S]
    [CharP S p] [Fintype σ] (c : Λ →+* WittVector p S) (a : σ → WittVector p S)
    (P : MvPolynomial σ Λ) (j : ℕ) :
    (eval₂ c a P).coeff (j + 1) =
      ∑ i, (eval₂ c a (pderiv i P)).coeff 0 ^ p ^ (j + 1) * (a i).coeff (j + 1) +
        (eval₂ c (fun i => EquivariantBasisChanges.translateWitt j (a i)) P).coeff (j + 1) := by
  set I := fun n => RingHom.ker (truncate (p := p) (R := S) n)
  set t : σ → WittVector p S := fun i => EquivariantBasisChanges.translateWitt j (a i)
  set h : σ → WittVector p S := fun i => a i - t i with hh
  have haEqAdd (i : σ) : a i = t i + h i := (add_sub_cancel _ _).symm
  have hI (i : σ) : h i ∈ I (j + 1) := by
    simp only [I, hh, t, mem_ker_truncate, ← le_coeff_eq_iff_le_sub_coeff_eq_zero]
    intro l hl
    simp [EquivariantBasisChanges.translateWitt, Nat.lt_succ_iff.1 hl]
  have hcoeff (i : σ) : (h i).coeff (j + 1) = (a i).coeff (j + 1) := by
    conv_rhs => rw [haEqAdd i, mul_mem_ker_truncate _ (hI i)]
    simp [t, EquivariantBasisChanges.translateWitt]
  have hEvalCoeffZeroEq (Q : MvPolynomial σ Λ) : (eval₂ c t Q).coeff 0 = (eval₂ c a Q).coeff 0 := by
    refine truncate_eq_iff_coeff.1 ?_ 0 j.zero_le
    rw [hom_eval₂, hom_eval₂]
    congr 1
    funext i
    exact EquivariantBasisChanges.truncate_truncWitt j (a i)
  set R := eval₂ c a P - eval₂ c t P - ∑ i, eval₂ c t (pderiv i P) * h i with hR
  have hRI : R ∈ I (j + 2) := by
    have hT := (filtered_eval_and_taylor_remainder c (wittTruncationFiltration p S) 0 (j + 1)
      P.totalDegree t h P witt_truncation_filtration_monotone (fun _ => mem_witt_truncation_filtration_zero _)
      (fun i => ⟨mem_witt_truncation_filtration_zero _, hI i⟩) le_rfl).2
    rw [show t + h = a from funext fun i => (haEqAdd i).symm] at hT
    exact mem_ker_truncate_of_le (by omega) hT
  have hsum : ∀ i ∈ Finset.univ, eval₂ c t (pderiv i P) * h i ∈ I (j + 1) :=
    fun i _ => Ideal.mul_mem_left _ _ (hI i)
  rw [show eval₂ c a P = eval₂ c t P + ((∑ i, eval₂ c t (pderiv i P) * h i) + R) by rw [hR]; ring,
    mul_mem_ker_truncate _ (Ideal.add_mem _ (Ideal.sum_mem _ hsum)
      (mem_ker_truncate_of_le (by omega) hRI)),
    mul_mem_ker_truncate _ (mem_ker_truncate_of_le (by omega) hRI),
    (mem_ker_truncate _ _).1 hRI (j + 1) (by omega), add_zero, add_comm,
    sum_mem_ker_truncate _ _ hsum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_mem_ker_truncate_succ _ (hI i), hEvalCoeffZeroEq, hcoeff]

end ArithBounds
