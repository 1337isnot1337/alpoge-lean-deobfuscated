/- Reading edition
Proves a log-growth absorption lemma, additivity of trivially graded valuations on tensor
products, a max-plus-diagonal bound for sums, a Boolean counting map, and product formulas
for contracted tensor powers.
-/

module

public import P.Auxiliary.G.GradedValuationBasicProperties

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.GradedValuationTheory
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable (ψ : GradedValuation P B G)

theorem le_of_nat_mul_le_add_log {a b C : ℝ} (D : ℕ) (hC : 0 ≤ C)
    (h : ∀ n : ℕ, n * a ≤ n * b + C * Real.log (D * n + 1 : ℕ)) :
    a ≤ b := by
  have hL : Tendsto (fun n : ℕ => C * Real.log (D + 1) / n + C * (Real.log n / n)) atTop
      (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (C * Real.log (D + 1))).add
      ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop).const_mul C)
  refine sub_nonpos.1 (ge_of_tendsto hL (eventually_atTop.2 ⟨1, fun n hn => ?_⟩))
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn : (0 : ℝ) < n := by linarith
  have hl : Real.log (D * n + 1 : ℕ) ≤ Real.log (D + 1) + Real.log n := by
    rw [← Real.log_mul (by positivity : (D + 1 : ℝ) ≠ 0) hn.ne']
    exact Real.log_le_log (by positivity) (by push_cast; nlinarith)
  rw [← mul_div_assoc, ← add_div, le_div_iff₀ hn]
  nlinarith [h n, mul_le_mul_of_nonneg_left hl hC]

theorem val_trivialGrading_tensor {Y : V → Type} [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0)
    (hT : T ≠ 0) (y : V → P) :
    ψ.val (StructuralData.trivialGrading B (tensor2 S T)) y = ψ.val (StructuralData.trivialGrading B S) y + ψ.val (StructuralData.trivialGrading B T) y := by
  rw [← ψ.mul y (trivialGrading_ne_zero_iff.2 hS) (trivialGrading_ne_zero_iff.2 hT)]
  exact val_eq_of_mutual_local_restrictions ψ (LocallyRestricts.reindex_pullback (Equiv.prodPUnit _).symm (fun _ => ((), ())) (g := id)
    (fun v _ _ h => h v rfl) fun _ _ _ => rfl) (LocallyRestricts.reindex_pullback (Equiv.prodPUnit _) (fun _ => ())
    (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)

theorem val_trivialGrading_bigTensor {n : ℕ} {T : Fin n → (∀ v, X v) → ℚ} (h : ∀ i, T i ≠ 0) (y : V → P) :
    ψ.val (StructuralData.trivialGrading B (bigTensor (X := fun _ => X) T)) y = ∑ i, ψ.val (StructuralData.trivialGrading B (T i)) y := by
  rw [← val_gradedBigTensor ψ _ (fun i => trivialGrading_ne_zero_iff.2 (h i))]
  exact val_eq_of_mutual_local_restrictions ψ (LocallyRestricts.reindex_pullback (.ofUnique _ _) (fun _ _ => ()) (g := id) (fun v _ _ h => h v rfl)
    fun _ _ _ => rfl) (LocallyRestricts.reindex_pullback (.ofUnique _ _) (fun _ => ()) (g := id) (fun v _ _ h => h v rfl)
    fun _ _ _ => rfl)

def trueCount {n : ℕ} (σ : Fin n → Bool) : Fin (n + 1) :=
  ⟨Fintype.card {i // σ i = true},
    Nat.lt_succ_of_le ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n))⟩

theorem exists_perm_of_eq_true_count {n : ℕ} {σ τ : Fin n → Bool} (h : trueCount σ = trueCount τ) :
    ∃ e : Fin n ≃ Fin n, ∀ i, σ (e i) = τ i := by
  have hc : ∀ c, Fintype.card {i // τ i = c} = Fintype.card {i // σ i = c} := by
    rintro (_ | _)
    · simpa using Fintype.card_compl_eq_card_compl (τ · = true) (σ · = true)
        (congrArg Fin.val h).symm
    · exact (congrArg Fin.val h).symm
  exact ⟨.ofFiberEquiv fun c => Fintype.equivOfCardEq (hc c), Equiv.ofFiberEquiv_map _⟩

theorem val_trivialGrading_add_le (hG : 0 < G) {S T : (∀ v, X v) → ℚ} (y : V → P) (hS : S ≠ 0) (hT : T ≠ 0)
    (h : S + T ≠ 0) :
    ψ.val (StructuralData.trivialGrading B (S + T)) y ≤ max (ψ.val (StructuralData.trivialGrading B S) y) (ψ.val (StructuralData.trivialGrading B T) y) +
      ψ.val (StructuralData.trivialGrading B (diagonalIndicator (A := Bool) (univ : Finset V))) y := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have h1 : ∀ {X : V → Type} [∀ v, Fintype (X v)] (R : (∀ v, X v) → ℚ),
        ψ.val (StructuralData.trivialGrading B R) y = 0 := fun R => ψ.preservesRelation2 R y fun u => isEmptyElim u
    simp [h1]
  refine le_of_nat_mul_le_add_log 1 hG.le fun n => ?_
  set m := max (ψ.val (StructuralData.trivialGrading B S) y) (ψ.val (StructuralData.trivialGrading B T) y)
  set t := fun σ : Fin n → Bool => bigTensor (X := fun _ => X) fun i => cond (σ i) S T
  have hc : ∀ σ : Fin n → Bool, ∀ i, cond (σ i) S T ≠ 0 := fun σ i => by
    cases σ i; exacts [hT, hS]
  set U := fun k : Fin (n + 1) => ∑ σ : {σ // trueCount σ = k}, t σ.1
  have hu := val_trivialGrading_bigTensor ψ (fun _ : Fin n => diagonal_ne_zero (A := Bool) univ) y
  have hk : ∀ k : Fin (n + 1), StructuralData.trivialGrading B (U k) ≠ 0 →
      ψ.val (StructuralData.trivialGrading B (U k)) y ≤
        n * m + n * ψ.val (StructuralData.trivialGrading B (diagonalIndicator (A := Bool) univ)) y := by
    intro k hk
    rcases isEmpty_or_nonempty {σ // trueCount σ = k} with _ | hNonzero
    · exact (hk ((congrArg (StructuralData.trivialGrading B) (Fintype.sum_empty _)).trans trivialGrading_zero)).elim
    obtain ⟨σ₀⟩ := id hNonzero
    have hr : AuxiliaryTheory.RatRestricts (U k) (tensor2 (diagonalIndicator (A := {σ // trueCount σ = k}) univ) (t σ₀.1)) :=
      RatRestricts.sum2 fun σ => by
        obtain ⟨e, he⟩ := exists_perm_of_eq_true_count (σ₀.2.trans σ.2.symm)
        refine RatRestricts.sub' (fun v a j => a (e.symm j)) fun z => ?_
        simp only [t, bigTensor]
        refine Eq.trans ?_ (e.prod_comp _)
        simp [he]
    calc _ ≤ _ := val_mono2 ψ (LocallyRestricts.trivialGrading_of_ratRestricts hr)
      _ = _ := val_trivialGrading_tensor ψ (diagonal_ne_zero _) (bigTensor_ne_zero (hc σ₀.1)) y
      _ ≤ ψ.val (StructuralData.trivialGrading B (scale2 n (diagonalIndicator (A := Bool) univ))) y + n * m := by
        refine add_le_add ((val_mono2 ψ (LocallyRestricts.trivialGrading_of_ratRestricts ((diagonal_le_of_card_le univ
          (Fintype.card_subtype_le _)).upper_companion))).trans
          (val_mono2 ψ (LocallyRestricts.trivialGrading_of_ratRestricts (tensorPow_diagonal univ n).2.upper_companion))) ?_
        rw [val_trivialGrading_bigTensor ψ (hc σ₀.1)]
        refine (sum_le_sum fun i _ => (?_ : _ ≤ m)).trans (by simp)
        cases (σ₀ : Fin n → Bool) i
        exacts [le_max_right _ _, le_max_left _ _]
      _ = _ := by rw [tensorPow_eq_bigTensor, hu]; simp [add_comm]
  have hF : StructuralData.trivialGrading B (bigTensor (X := fun _ => X) fun _ : Fin n => S + T) =
      ∑ k, StructuralData.trivialGrading B (U k) := by
    funext z w x
    simp only [StructuralData.trivialGrading, Finset.sum_apply, U]
    rw [Fintype.sum_fiberwise trueCount fun σ => t σ x]
    simp only [t, bigTensor]
    exact (prod_congr rfl fun i _ => by simp [Fintype.sum_bool]).trans
      (Fintype.prod_sum fun i c => cond c S T fun v => x v i)
  have := val_sum_le_log_card ψ hG _ y hk (by rw [← hF]; exact trivialGrading_ne_zero_iff.2 (bigTensor_ne_zero fun _ => h))
  rw [← hF, val_trivialGrading_bigTensor ψ fun _ => h] at this
  simp at this
  push_cast [one_mul]
  nlinarith

theorem exists_tensorValuation_of_point (hG : 0 < G) : ∃ F : TensorValuation P, ψ.ExtendsTensorValuation F id id :=
  ⟨{ val := fun x => ψ.val (StructuralData.trivialGrading B x.T) x.y
     zero := ψ.zero
     mono := fun _ _ _ h _ => val_mono2 ψ (LocallyRestricts.trivialGrading_of_ratRestricts h)
     mul := fun _ _ y hS hT => val_trivialGrading_tensor ψ hS hT y
     push := fun h _ y hT => ψ.push h y (trivialGrading_ne_zero_iff.2 hT)
     add := fun _ _ => val_trivialGrading_add_le ψ hG
     preservesRelation2 := ψ.preservesRelation2 }, fun _ _ => rfl⟩

omit [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem eval_tensorPow_eq_prod (T : StructuralData B Z W V X) (m ν : ℕ)
    (u : Fin m → B → (Fin ν → Z) → Fin ν → W) (θ : Fin m → B → (Fin ν → Z) → ℚ)
    (hθ : ∀ s b z, θ s b z = 0 ∨ θ s b z = 1) :
    ∃ u' θ', (∀ b z, θ' b z = 0 ∨ θ' b z = 1) ∧ ∀ x : ∀ v, Fin (m * ν) → X v,
      (T.scale2 (m * ν)).weightedContraction u' θ' x =
        ∏ s, (T.scale2 ν).weightedContraction (u s) (θ s) fun v i => x v (finProdFinEquiv (s, i)) := by
  set e := @finProdFinEquiv m ν
  refine ⟨fun b z k => u (e.symm k).1 b (fun i => z (e ((e.symm k).1, i))) (e.symm k).2,
    fun b z => ∏ s, θ s b fun i => z (e (s, i)), fun b z => ?_, fun x => ?_⟩
  · exact prod_induction _ (fun a => a = 0 ∨ a = 1) (fun a b ha hb => by
      rcases ha with rfl | rfl <;> simpa) (.inr rfl) fun s _ => hθ _ _ _
  simp only [StructuralData.weightedContraction, StructuralData.scale2, Fintype.prod_sum]
  refine Fintype.sum_equiv ⟨fun z s b i => z b (e (s, i)),
    fun z b k => z (e.symm k).1 b (e.symm k).2,
    fun z => by simp, fun z => by simp⟩ _ _ fun z => ?_
  rw [prod_mul_distrib]
  congr 1
  · exact prod_comm
  · rw [← e.prod_comp, ← univ_product_univ, prod_product]
    simp

end AuxiliaryTheory.PlanarValuation.GradedValuationTheory
