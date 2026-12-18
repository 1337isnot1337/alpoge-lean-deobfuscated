/- Reading edition
Expresses partition entropy as the entropy of a quotient map on block configurations, and
proves antitonicity, vanishing at the top relation, rigidity under equal entropy,
additivity for disjoint blocks and block enlargement invariance.
-/

module
public import P.Auxiliary.R.RowMixingAndBlockAgreementRelations
public import P.Auxiliary.F.FiniteUniformEntropyInequalities

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PartitionEntropy
open PartitionPathRenaming

section Finite
variable {A B α β : Type*} [Fintype A] [Fintype B]

private theorem fiber_prob_pos (f : A → α) (a : A) : 0 < FiniteEntropy.prob fun u => f u = f a := by
  unfold FiniteEntropy.prob
  exact div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨a, by simp⟩))
    (Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩))

private theorem prob_prod_and (p : A → Prop) (q : B → Prop) :
    FiniteEntropy.prob (fun z : A × B => p z.1 ∧ q z.2) = FiniteEntropy.prob p * FiniteEntropy.prob q := by
  classical
  unfold FiniteEntropy.prob
  rw [div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul, ← Fintype.card_prod,
    ← Finset.card_product]
  congr 3
  ext z
  simp

theorem entropy_prod_eq_add [Nonempty A] [Nonempty B] (f : A → α) (g : B → β) :
    FiniteEntropy.H (fun z : A × B => (f z.1, g z.2)) = FiniteEntropy.H f + FiniteEntropy.H g := by
  classical
  have hTrueOnAEqOne : FiniteEntropy.prob (fun _ : A => True) = 1 := by unfold FiniteEntropy.prob; simp
  have hTrueOnBEqOne : FiniteEntropy.prob (fun _ : B => True) = 1 := by unfold FiniteEntropy.prob; simp
  have h1 : ∀ a, FiniteEntropy.prob (fun z : A × B => f z.1 = a) = FiniteEntropy.prob (f · = a) := fun a => by
    simpa [hTrueOnBEqOne] using prob_prod_and (f · = a) fun _ : B => True
  have h2 : ∀ b, FiniteEntropy.prob (fun z : A × B => g z.2 = b) = FiniteEntropy.prob (g · = b) := fun b => by
    simpa [hTrueOnAEqOne] using prob_prod_and (fun _ : A => True) (g · = b)
  rw [FiniteEntropy.joint_entropy_eq_add_of_independent fun a b => by rw [prob_prod_and (f · = a) (g · = b), h1, h2]]
  unfold FiniteEntropy.H
  simp only [h1, h2]
  congr 2 <;> ext <;> simp

theorem determined_of_entropy_le {f : A → α} {g : A → β} (h : ∀ a a', f a = f a' → g a = g a')
    (e : FiniteEntropy.H f ≤ FiniteEntropy.H g) {a a' : A} (hg : g a = g a') : f a = f a' := by
  classical
  have hl : ∀ u ∈ Finset.univ,
      -Real.log (FiniteEntropy.prob fun v => g v = g u) ≤ -Real.log (FiniteEntropy.prob fun v => f v = f u) :=
    fun u _ => neg_le_neg (Real.log_le_log (fiber_prob_pos f u) (by
      unfold FiniteEntropy.prob
      refine div_le_div_of_nonneg_right
        (Nat.cast_le.2 (Finset.card_le_card fun v hWitness => ?_)) (by simp)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hWitness ⊢
      exact h v u hWitness))
  have hc : (0 : ℝ) < Fintype.card A := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩)
  rw [FiniteEntropy.entropy_eq_average_neg_log, FiniteEntropy.entropy_eq_average_neg_log, div_le_div_iff_of_pos_right hc] at e
  have hp := (Finset.sum_eq_sum_iff_of_le hl).1 (le_antisymm (Finset.sum_le_sum hl) e) a (by simp)
  have hq := Real.log_injOn_pos (fiber_prob_pos g a) (fiber_prob_pos f a) (neg_inj.1 hp)
  unfold FiniteEntropy.prob at hq
  rw [div_left_inj' hc.ne', Nat.cast_inj] at hq
  have hs := Finset.eq_of_subset_of_card_le (fun v hWitness => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hWitness ⊢
    exact h v a hWitness) hq.le
  rw [Finset.ext_iff] at hs
  simpa [eq_comm] using (hs a').2 (by simpa using hg.symm)

end Finite

set_option linter.unusedSectionVars false
variable {N : Type} [SizedIndex N] [DecidableEq N] {I I' : Finset N} {Y Y' : ConfigPartition N}

private theorem iff_of_agreeOn {Z : ConfigPartition N} {J : Finset N} (hDataZ : Z.DependsOnlyOn J) {x x' y y' : Config N}
    (hx : agreeOn J x x') (hy : agreeOn J y y') : Z x y ↔ Z x' y' :=
  ⟨fun q => Z.trans' (Z.symm' (hDataZ hx)) (Z.trans' q (hDataZ hy)),
    fun q => Z.trans' (hDataZ hx) (Z.trans' q (Z.symm' (hDataZ hy)))⟩

theorem agree_on_extend (I : Finset N) (ω : Config N) : agreeOn I (extend2 I fun n => ω n) ω :=
  funext fun n => by simp [extend2]

theorem entropy_eq_quotient_entropy (I : Finset N) (Y : ConfigPartition N) :
    partitionEntropy I Y =
      FiniteEntropy.H fun a : (n : I) → Fin (SizedIndex.size (n : N)) => Quotient.mk Y (extend2 I a) := by
  classical
  rw [FiniteEntropy.entropy_eq_average_neg_log, partitionEntropy, Finset.expect_eq_sum_div_card, Finset.card_univ]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.dens, FiniteEntropy.prob]
  push_cast
  congr 5
  ext b
  simp [Quotient.eq, Setoid.comm' Y]

theorem entropy_antitone (I : Finset N) (h : Y ≤ Y') : partitionEntropy I Y' ≤ partitionEntropy I Y := by
  rw [entropy_eq_quotient_entropy, entropy_eq_quotient_entropy]
  exact FiniteEntropy.entropy_le_of_determined fun a b e => Quotient.eq.2 (h (Quotient.eq.1 e))

theorem entropy_top (I : Finset N) : partitionEntropy I (⊤ : ConfigPartition N) = 0 := by
  simp [partitionEntropy]

theorem eq_of_le_of_entropy_le (hY : Y.DependsOnlyOn I) (h : Y ≤ Y') (e : partitionEntropy I Y ≤ partitionEntropy I Y') : Y = Y' := by
  rw [entropy_eq_quotient_entropy, entropy_eq_quotient_entropy] at e
  refine Setoid.ext fun x y => ⟨fun q => h q, fun q => ?_⟩
  have hx := hY (agree_on_extend I x)
  have hy := hY (agree_on_extend I y)
  have k := determined_of_entropy_le (fun a b q => Quotient.eq.2 (h (Quotient.eq.1 q))) e
    (Quotient.eq.2 (Y'.trans' (h hx) (Y'.trans' q (Y'.symm' (h hy)))))
  exact Y.trans' (Y.symm' hx) (Y.trans' (Quotient.eq.1 k) hy)

theorem entropy_inf_of_disjoint_support (hd : Disjoint I I') (hY : Y.DependsOnlyOn I) (hY' : Y'.DependsOnlyOn I') :
    partitionEntropy (I ∪ I') (Y ⊓ Y') = partitionEntropy I Y + partitionEntropy I' Y' := by
  let e := Equiv.piFinsetUnion (fun n : N => Fin (SizedIndex.size n)) hd
  rw [entropy_eq_quotient_entropy, entropy_eq_quotient_entropy, entropy_eq_quotient_entropy, ← entropy_prod_eq_add,
    ← FiniteEntropy.entropy_comp_equiv e fun c => Quotient.mk (Y ⊓ Y') (extend2 (I ∪ I') c)]
  refine FiniteEntropy.entropy_eq_of_same_fibers fun z z' => ?_
  have l : ∀ z, agreeOn I (extend2 I z.1) (extend2 (I ∪ I') (e z)) := fun ⟨a, b⟩ =>
    funext fun n => by simp [e, extend2, Equiv.piFinsetUnion_left]
  have r : ∀ z, agreeOn I' (extend2 I' z.2) (extend2 (I ∪ I') (e z)) := fun ⟨a, b⟩ =>
    funext fun n => by simp [e, extend2, Equiv.piFinsetUnion_right]
  simp only [Function.comp_apply, Prod.mk.injEq, Quotient.eq]
  exact and_congr (iff_of_agreeOn hY (l z) (l z')) (iff_of_agreeOn hY' (r z) (r z'))

theorem entropy_eq_of_support_subset (h : I ⊆ I') (hY : Y.DependsOnlyOn I) : partitionEntropy I' Y = partitionEntropy I Y := by
  have := entropy_inf_of_disjoint_support Finset.disjoint_sdiff hY (le_top : agreeOn (I' \ I) ≤ ⊤)
  rwa [Finset.union_sdiff_of_subset h, inf_top_eq, entropy_top, add_zero] at this

end AuxiliaryTheory.PartitionEntropy
