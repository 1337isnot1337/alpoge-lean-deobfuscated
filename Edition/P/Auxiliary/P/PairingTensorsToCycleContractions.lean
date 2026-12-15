/- Reading edition
Expands tensor powers of sums of pairings and identifies their signed local applications
with four-cycle contractions by separating the two pairing types.
-/

module

public import P.Auxiliary.F.FourCycleSignTableApproximation
public import P.Auxiliary.A.AsymptoticRestrictionMonotone

@[expose] public section

open Finset

namespace AuxiliaryTheory.FourPointObstruction.FourCycleApproximation

variable {Q X A B : Type}

def input_bound_double_exp [DecidableEq Q] (a b c d : Fin 4) (x : Fin 4 → Q) : ℚ := if x a = x b ∧ x c = x d then 1 else 0

def propSplitEquiv [DecidableEq Q] : Bool → (Fin 4 → Q) → ℚ
  | true => input_bound_double_exp 0 1 2 3
  | false => input_bound_double_exp 0 3 1 2

section
variable [Fintype Q] [DecidableEq Q]

omit [Fintype Q] in
theorem pairing_indicator_integral (a b c d : Fin 4) : Integral (input_bound_double_exp (Q := Q) a b c d) := fun x => by
  unfold input_bound_double_exp
  split_ifs
  exacts [⟨1, by simp⟩, ⟨0, by simp⟩]

theorem pairing_valuation_of_split_labels [Nonempty Q] (F : TensorValuation (Fin 4)) {a b c d : Fin 4} (r : Fin 4 → Bool)
    (hr : r a = true ∧ r b = true ∧ r c = false ∧ r d = false) :
    F.val (mkLabeled (input_bound_double_exp (Q := Q) a b c d) id) = (F.d a b + F.d c d) * Real.log (Fintype.card Q) := by
  have h : Equivalent (input_bound_double_exp (Q := Q) a b c d) (tensor2 (diagonalIndicator (A := Q) {a, b}) (diagonalIndicator (A := Q) {c, d})) := by
    have hu : ∀ (u v : Fin 4) (x : Fin 4 → Q), diagonalIndicator {u, v} x = if x u = x v then 1 else 0 := fun u v x => by
      by_cases h : x u = x v <;> simp [diagonalIndicator, h]
    refine ⟨IntRestricts.sub' (fun _ x => (x, x)) fun x => ?_, IntRestricts.sub' (fun v x => cond (r v) x.1 x.2) fun x => ?_⟩ <;>
      simp only [input_bound_double_exp, tensor2, hu, hr, ite_zero_mul_ite_zero, mul_one, Bool.cond_true, Bool.cond_false]
  rw [F.congr h, F.mul _ _ _ (diagonal_ne_zero _) (diagonal_ne_zero _), F.val_uniform_pair, F.val_uniform_pair, add_mul]
  rfl

theorem cross_pairing_asymp_restricts [Nonempty Q] {O : GrowthClass} (h : ¬ FourPointViolation O) :
    AsympRestricts O (input_bound_double_exp (Q := Q) 0 2 1 3) (sigmaTensor (propSplitEquiv (Q := Q))) := by
  have hSplitNeZero : propSplitEquiv (Q := Q) true ≠ 0 := Function.ne_iff.2 ⟨fun _ => Classical.arbitrary Q, by simp [propSplitEquiv, input_bound_double_exp]⟩
  refine AsympRestricts.eventually_restricts_tensorPow (Integral.sigmaTensor fun i => by cases i <;> exact pairing_indicator_integral _ _ _ _)
    ((IntRestricts.le_sigma_component _ true).upper_companion.ne_zero_of_ne_zero hSplitNeZero) fun F hF => ?_
  have h4 : F.d 0 2 + F.d 1 3 ≤ max (F.d 0 1 + F.d 2 3) (F.d 0 3 + F.d 1 2) := not_lt.1 fun h' => h ⟨F, hF, h'⟩
  have hLogCardNonneg := Real.log_natCast_nonneg (Fintype.card Q)
  rw [pairing_valuation_of_split_labels F ![true, false, true, false] (by decide)]
  rcases le_max_iff.1 h4 with h4 | h4
  · refine le_trans ?_ (F.val_le_pi _ id true)
    rw [propSplitEquiv, pairing_valuation_of_split_labels F ![true, true, false, false] (by decide)]
    gcongr
  · refine le_trans ?_ (F.val_le_pi _ id false)
    rw [propSplitEquiv, pairing_valuation_of_split_labels F ![true, false, false, true] (by decide)]
    gcongr

end

theorem local_apply_tensor_pow_sigma {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] {X : V → Type}
    [∀ v, Fintype (X v)] {W : ι → V → Type} [∀ i v, Fintype (W i v)] {l : ℕ}
    (A : ∀ v, X v → (Fin l → Σ i, W i v) → ℚ) (T : ∀ i, (∀ v, W i v) → ℚ) :
    localApply A (scale2 l (sigmaTensor T)) =
      ∑ ω : Fin l → ι, localApply (fun v x y => A v x fun k => ⟨ω k, y k⟩) (bigTensor fun k => T (ω k)) := by
  have h : scale2 l (sigmaTensor T) = ∑ ω : Fin l → ι, bigTensor fun k => sigmaComponent T (ω k) := funext fun z => by
    simp only [scale2, bigTensor, sigmaTensor_eq_sum_components, Finset.sum_apply, Fintype.prod_sum]
  rw [h, localApply_sum]
  refine sum_congr rfl fun ω _ => ?_
  rw [localApply_reindex (Y := fun v => ∀ k, W (ω k) v) A (fun v y k => ⟨ω k, y k⟩)]
  · simp only [bigTensor, sigmaComponent_mk]
    rfl
  · exact fun v y y' h => funext fun k => sigma_mk_injective (β := fun i => W i v) (congrFun h k)
  · intro z hz v
    choose y hy using fun k => mem_range_of_sigmaComponent_ne_zero (prod_ne_zero_iff.1 hz k (mem_univ k)) v
    exact ⟨y, funext hy⟩

def ring [DecidableEq A] [DecidableEq B] (z : Fin 4 → A × B) : ℚ :=
  input_bound_double_exp 0 1 2 3 (fun v => (z v).1) * input_bound_double_exp 0 3 1 2 fun v => (z v).2

theorem signed_local_apply_ring [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (T : Fin 4 → X → A × B → SignType)
    (x : Fin 4 → X) : signedLocalApply (X := fun _ => X) T ring x = cycleContraction (fun v x i k => T v x (i, k)) x := by
  rw [signedLocalApply, localApply_eq_sum_range _ _ x
    (fun w : A × A × B × B => ![(w.1, w.2.2.1), (w.1, w.2.2.2), (w.2.1, w.2.2.2), (w.2.1, w.2.2.1)])]
  · simp [cycleContraction, Fintype.sum_prod_type, Fin.prod_univ_four, ring, input_bound_double_exp]
  · intro w w' h
    have h0 := congrFun h 0
    have h2 := congrFun h 2
    simp_all [Prod.ext_iff]
  · intro z _ hz
    refine ⟨((z 0).1, (z 2).1, (z 0).2, (z 2).2), funext fun v => ?_⟩
    simp only [ring, input_bound_double_exp, ite_zero_mul_ite_zero, ne_eq, ite_eq_right_iff, not_forall] at hz
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, -⟩ := hz
    fin_cases v <;> simp [Prod.ext_iff, *]

variable [Fintype Q] [DecidableEq Q] {l L : ℕ}

omit [Fintype Q] in
theorem big_tensor_pairings_eq_ring (ω : Fin l → Bool) (z : Fin 4 → Fin l → Q) :
    bigTensor (X := fun _ _ => Q) (fun k => propSplitEquiv (ω k)) z =
      ring fun v => Equiv.piEquivPiSubtypeProd (fun k => ω k = true) (fun _ => Q) (z v) := by
  have h : ∀ {K : Type} [Fintype K] [DecidableEq K] (a b c d : Fin 4) (y : Fin 4 → K → Q),
      input_bound_double_exp a b c d y = ∏ k, input_bound_double_exp a b c d fun v => y v k := fun a b c d y => by
    simp only [input_bound_double_exp, prod_ite_zero, mem_univ, forall_const, prod_const_one, funext_iff, forall_and]
  rw [bigTensor, ring, h, h, ← Fintype.prod_subtype_mul_prod_subtype fun k => ω k = true]
  congr 1 <;> refine Fintype.prod_congr _ _ fun k => ?_
  · rw [k.2]
    rfl
  · rw [Bool.eq_false_iff.2 k.2]
    rfl

theorem exists_cycle_contraction_of_pairings (hQ : Fintype.card Q = 2 ^ L) (ω : Fin l → Bool)
    (T : Fin 4 → X → (Fin l → Q) → SignType) : ∃ f, IsCycleContraction (L * l) f ∧ ∀ x,
      signedLocalApply (X := fun _ => X) T (bigTensor (X := fun _ _ => Q) fun k => propSplitEquiv (ω k)) x = f x := by
  set e := Equiv.piEquivPiSubtypeProd (fun k => ω k = true) fun _ => Q with he
  refine ⟨cycleContraction fun v x i k => T v x (e.symm (i, k)), is_cycle_contraction_of_card_le _
    (p := L * Fintype.card {k // ω k = true}) (q := L * Fintype.card {k // ¬ω k = true}) ?_ ?_ ?_, fun x => ?_⟩
  · rw [← mul_add, Fintype.card_subtype_compl, Nat.add_sub_cancel' (Fintype.card_subtype_le _), Fintype.card_fin]
  · rw [Fintype.card_fun, hQ, pow_mul]
  · rw [Fintype.card_fun, hQ, pow_mul]
  · rw [← signed_local_apply_ring fun v x w => T v x (e.symm w)]
    exact Fintype.sum_equiv (Equiv.piCongrRight fun _ => e) _ _ fun z => by
      simp only [big_tensor_pairings_eq_ring, ← he, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.symm_apply_apply]
      rfl

theorem cycle_approx_of_signed_dyadic_approx (hQ : Fintype.card Q = 2 ^ L) {θ acc : ℝ} {J : ℕ}
    (h : SignedDyadicApprox θ acc J (scale2 l (input_bound_double_exp (Q := Q) 0 2 1 3)) (scale2 l (sigmaTensor (propSplitEquiv (Q := Q))))) :
    HasCycleApproximation (Fin l → Q) (L * l) (J * 2 ^ l) θ acc := by
  obtain ⟨T, e, Z, h⟩ := h
  choose f hf hVal2 using fun (j : Fin J) (ω : Fin l → Bool) =>
    exists_cycle_contraction_of_pairings hQ ω fun v x y => T j v x fun k => ⟨ω k, y k⟩
  refine ⟨Fin J × (Fin l → Bool), inferInstance, fun i => f i.1 i.2, fun i => e i.1, Z, by simp,
    fun i => hf _ _, fun x => ?_⟩
  have hc : scale2 l (input_bound_double_exp (Q := Q) 0 2 1 3) x = exists_low_rank_identity_split x := by
    simp only [scale2, input_bound_double_exp, exists_low_rank_identity_split, prod_ite_zero, mem_univ, forall_const, prod_const_one, funext_iff, forall_and]
    split_ifs <;> simp
  have hs : ∀ j, signedLocalApply (T j) (scale2 l (sigmaTensor (propSplitEquiv (Q := Q)))) x = ∑ ω, (f j ω x : ℚ) := fun j => by
    rw [signedLocalApply, local_apply_tensor_pow_sigma, Finset.sum_apply]
    exact sum_congr rfl fun ω _ => hVal2 j ω x
  simpa only [hc, hs, Fintype.sum_prod_type, Rat.cast_sum, Rat.cast_intCast, sum_div] using h x

end AuxiliaryTheory.FourPointObstruction.FourCycleApproximation
