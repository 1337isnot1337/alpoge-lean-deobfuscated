/- Reading edition
Defines pairing indicators on four points and studies tensor powers of the two pairing
patterns. Expands local applications into sums over pattern choices and realizes signed
contractions as four-cycle contractions of size L·l.
-/

module

public import P.Auxiliary.F.FourCycleContractionApproximation
public import P.Auxiliary.A.AsymptoticRestrictionValuationCriterion

@[expose] public section

open Finset

namespace AuxiliaryTheory.ProductExpansion.CycleContraction

variable {Q X A B : Type}

def input_bound_double_exp [DecidableEq Q] (a b c d : Fin 4) (x : Fin 4 → Q) : ℚ :=
  if x a = x b ∧ x c = x d then 1 else 0

def propSplitEquiv [DecidableEq Q] : Bool → (Fin 4 → Q) → ℚ
  | true => input_bound_double_exp 0 1 2 3
  | false => input_bound_double_exp 0 3 1 2

section
variable [Fintype Q] [DecidableEq Q]

omit [Fintype Q] in
theorem pairing_indicator_integral (a b c d : Fin 4) : Integral (input_bound_double_exp (Q := Q) a b c d) := fun x => by
  unfold input_bound_double_exp; split_ifs
  exacts [⟨1, by simp⟩, ⟨0, by simp⟩]

theorem pairing_valuation_of_split_labels [Nonempty Q] (F : TensorValuation (Fin 4)) {a b c d : Fin 4} (r : Fin 4 → Bool)
    (hr : r a = true ∧ r b = true ∧ r c = false ∧ r d = false) :
    F.val (mkLabeled (input_bound_double_exp (Q := Q) a b c d) id) = (F.d a b + F.d c d) * Real.log (Fintype.card Q) := by
  have hE : Equivalent (input_bound_double_exp (Q := Q) a b c d)
      (tensor2 (diagonalIndicator (A := Q) {a, b}) (diagonalIndicator (A := Q) {c, d})) :=
    ⟨IntRestricts.sub' (fun _ x => (x, x)) fun x => by grind [input_bound_double_exp, tensor2, diagonalIndicator],
      IntRestricts.sub' (fun v z => cond (r v) z.1 z.2) fun z => by grind [input_bound_double_exp, tensor2, diagonalIndicator]⟩
  rw [F.congr hE, F.mul _ _ _ (diagonal_ne_zero _) (diagonal_ne_zero _), F.val_uniform_pair, F.val_uniform_pair,
    add_mul]
  rfl

theorem cross_pairing_asymp_restricts [Nonempty Q] {O : GrowthClass} (h : ¬ FourPointViolation O) :
    AsympRestricts O (input_bound_double_exp (Q := Q) 0 2 1 3) (sigmaTensor (propSplitEquiv (Q := Q))) := by
  obtain ⟨q⟩ := ‹Nonempty Q›
  have hs : propSplitEquiv (Q := Q) true ≠ 0 := fun h => by simpa [propSplitEquiv, input_bound_double_exp] using congrFun h fun _ => q
  refine AsympRestricts.eventually_restricts_tensorPow (Integral.sigmaTensor fun i => by cases i <;> exact pairing_indicator_integral (Q := Q) _ _ _ _)
    ((IntRestricts.le_sigma_component (propSplitEquiv (Q := Q)) true).upper_companion.ne_zero_of_ne_zero hs) fun F hF => ?_
  have hle := not_lt.1 fun hlt => h ⟨F, hF, hlt⟩
  have hLogCardNonneg : 0 ≤ Real.log (Fintype.card Q) := Real.log_natCast_nonneg _
  rw [pairing_valuation_of_split_labels F ![true, false, true, false] (by decide)]
  rcases le_max_iff.1 hle with h1 | h1
  · exact (mul_le_mul_of_nonneg_right h1 hLogCardNonneg).trans
      ((pairing_valuation_of_split_labels F ![true, true, false, false] (by decide)).symm.trans_le
        (F.val_le_pi propSplitEquiv id true))
  · exact (mul_le_mul_of_nonneg_right h1 hLogCardNonneg).trans
      ((pairing_valuation_of_split_labels F ![true, false, false, true] (by decide)).symm.trans_le
        (F.val_le_pi propSplitEquiv id false))

end

theorem local_apply_tensor_pow_sigma {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    {X : V → Type} [∀ v, Fintype (X v)] {W : ι → V → Type} [∀ i v, Fintype (W i v)] {l : ℕ}
    (A : ∀ v, X v → (Fin l → Σ i, W i v) → ℚ) (T : ∀ i, (∀ v, W i v) → ℚ) :
    localApply A (scale2 l (sigmaTensor T)) =
      ∑ ω : Fin l → ι, localApply (fun v x y => A v x fun k => ⟨ω k, y k⟩) (bigTensor fun k => T (ω k)) := by
  have hTensorPowEq : scale2 l (sigmaTensor T) =
      ∑ ω : Fin l → ι, bigTensor (X := fun _ v => Σ i, W i v) fun k => sigmaComponent T (ω k) := by
    funext z
    simp only [scale2, bigTensor, sigmaTensor_eq_sum_components, Finset.sum_apply]
    exact Fintype.prod_sum _
  rw [hTensorPowEq, localApply_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [localApply_reindex A (fun v (y : ∀ k, W (ω k) v) k => (⟨ω k, y k⟩ : Σ i, W i v))
    (fun v y y' hy => funext fun k => by simpa using congrFun hy k) fun z hz v => ?_]
  · simp only [bigTensor, sigmaComponent_mk]; rfl
  · rw [bigTensor, Finset.prod_ne_zero_iff] at hz
    choose y hy using fun k => mem_range_of_sigmaComponent_ne_zero (hz k (Finset.mem_univ _)) v
    exact ⟨y, funext hy⟩

def ring [DecidableEq A] [DecidableEq B] (z : Fin 4 → A × B) : ℚ :=
  input_bound_double_exp 0 1 2 3 (fun v => (z v).1) * input_bound_double_exp 0 3 1 2 fun v => (z v).2

theorem signed_local_apply_ring [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (T : Fin 4 → X → A × B → SignType) (x : Fin 4 → X) :
    signedLocalApply (X := fun _ => X) T ring x = cycleContraction (fun v x i k => T v x (i, k)) x := by
  rw [signedLocalApply, localApply_eq_sum_range _ _ x
    (fun p : A × A × B × B => ![(p.1, p.2.2.1), (p.1, p.2.2.2), (p.2.1, p.2.2.2), (p.2.1, p.2.2.1)])
    (fun p p' h => ?_) fun y _ hy => ?_]
  · simp [ring, input_bound_double_exp, cycleContraction, Fintype.sum_prod_type, Fin.prod_univ_four, mul_assoc]
  · simp_all [funext_iff, Fin.forall_fin_succ, Prod.ext_iff]
  · exact ⟨((y 0).1, (y 2).1, (y 0).2, (y 1).2), by
      simp_all [ring, input_bound_double_exp, funext_iff, Fin.forall_fin_succ, Prod.ext_iff]⟩

variable [Fintype Q] [DecidableEq Q] {l L : ℕ}

omit [Fintype Q] in
private theorem prod_four_point_eq {K : Type} [Fintype K] (a b c d : Fin 4) (z : Fin 4 → K → Q) :
    ∏ k, input_bound_double_exp a b c d (fun v => z v k) = input_bound_double_exp (Q := K → Q) a b c d z := by
  simp [input_bound_double_exp, Finset.prod_ite_zero, funext_iff, forall_and]

omit [Fintype Q] in
theorem big_tensor_pairings_eq_ring (ω : Fin l → Bool) (z : Fin 4 → Fin l → Q) :
    bigTensor (X := fun _ _ => Q) (fun k => propSplitEquiv (ω k)) z =
      ring fun v => Equiv.piEquivPiSubtypeProd (fun k => ω k = true) (fun _ => Q) (z v) := by
  rw [bigTensor, ← Fintype.prod_subtype_mul_prod_subtype (fun k => ω k = true)]
  simp only [ring, Equiv.piEquivPiSubtypeProd_apply, ← prod_four_point_eq]
  congr 1 <;> refine Finset.prod_congr rfl fun k _ => ?_
  · simp only [k.2, propSplitEquiv]
  · simp only [Bool.eq_false_iff.2 k.2, propSplitEquiv]

theorem exists_cycle_contraction_of_pairings (hQ : Fintype.card Q = 2 ^ L) (ω : Fin l → Bool)
    (T : Fin 4 → X → (Fin l → Q) → SignType) : ∃ f, IsCycleContraction (L * l) f ∧ ∀ x,
      signedLocalApply (X := fun _ => X) T (bigTensor (X := fun _ _ => Q) fun k => propSplitEquiv (ω k)) x = f x := by
  set e := Equiv.piEquivPiSubtypeProd (fun k => ω k = true) (fun _ : Fin l => Q)
  refine ⟨cycleContraction fun v x i k => T v x (e.symm (i, k)),
    is_cycle_contraction_of_card_le _ (p := L * Fintype.card {k // ω k = true})
      (q := L * Fintype.card {k // ¬ω k = true}) ?_ (by simp [hQ, ← pow_mul])
      (by simp [hQ, ← pow_mul]), fun x => ?_⟩
  · rw [← mul_add, Fintype.card_subtype_compl, Fintype.card_fin,
      Nat.add_sub_cancel' (by simpa using Fintype.card_subtype_le fun k => ω k = true)]
  · rw [← signed_local_apply_ring (fun v x w => T v x (e.symm w)) x]
    simp only [signedLocalApply, localApply]
    refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => e) _ _ fun y => ?_
    simp only [Equiv.piCongrRight_apply, Pi.map_apply, Equiv.symm_apply_apply, big_tensor_pairings_eq_ring] <;> rfl

theorem cycle_approx_of_signed_dyadic_approx (hQ : Fintype.card Q = 2 ^ L) {θ acc : ℝ} {J : ℕ}
    (h : SignedDyadicApprox θ acc J (scale2 l (input_bound_double_exp (Q := Q) 0 2 1 3)) (scale2 l (sigmaTensor (propSplitEquiv (Q := Q))))) :
    HasCycleApproximation (Fin l → Q) (L * l) (J * 2 ^ l) θ acc := by
  obtain ⟨A, hh, Z, hA⟩ := h
  choose f hf hfx using fun p : Fin J × (Fin l → Bool) =>
    exists_cycle_contraction_of_pairings (X := Fin l → Q) hQ p.2 fun v x y => A p.1 v x fun k => ⟨p.2 k, y k⟩
  refine ⟨Fin J × (Fin l → Bool), inferInstance, f, fun p => hh p.1, Z, by simp, hf, fun x => ?_⟩
  have hS : ((scale2 l (input_bound_double_exp (Q := Q) 0 2 1 3) x : ℚ) : ℝ) = (fourCycleIndicator x : ℝ) := by
    rw [scale2, prod_four_point_eq]
    simp only [input_bound_double_exp, fourCycleIndicator]; split_ifs <;> simp_all
  have hT : ∀ j, signedLocalApply (A j) (scale2 l (sigmaTensor (propSplitEquiv (Q := Q)))) x = ∑ ω, (f (j, ω) x : ℚ) :=
    fun j => by
    rw [signedLocalApply, local_apply_tensor_pow_sigma, Finset.sum_apply]
    exact Finset.sum_congr rfl fun ω _ => hfx (j, ω) x
  simpa [hS, hT, Fintype.sum_prod_type, Finset.sum_div] using hA x

end AuxiliaryTheory.ProductExpansion.CycleContraction
