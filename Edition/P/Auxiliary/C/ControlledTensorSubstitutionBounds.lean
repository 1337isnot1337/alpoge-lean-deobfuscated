/- Reading edition
For G > 0, R ≥ 0 and nonzero Y m positioned within R, bounds attachFamily ex F G by
eval3 F shifts times exp (π R log |M| / G), applied to matrixBlock and matrixPair.
-/

module

public import P.Auxiliary.M.MatrixBlockProductLocalizations
public import P.Auxiliary.C.CompatibilityTensorExtension

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.ControlledTensorSubstitution
open WeightedTensorFamily
open Flat (halfSupportIntegral)
variable {A B M ι κ : Type} [Fintype M] [Fintype ι] [Fintype κ] (F : Flat) {s G R : ℝ}

theorem ex_substitution_le (a : WeightedTensor) (v₀ : a.V) (c : a.X v₀ → M) [Nonempty M] (Y : M → WeightedTensor) (hY : ∀ m, (Y m).T ≠ 0)
    (hR : 0 ≤ R) (hq : ∀ m v, dist ((Y m).y v) (a.y v₀) ≤ R) (hG : 0 < G) : (a.attachFamily v₀ c Y).ex F G ≤
      (a.addWeightAt v₀ fun x => (Y (c x)).eval3 F).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) := by
  classical
  have h := WeightedTensor.ex_attach_le_ex_add_weight_mul F a {v₀} (Function.update (β := fun v => a.X v → M) (fun _ _ => Classical.arbitrary M) v₀ c)
    (fun x _ u hu v hWitness => by rw [mem_singleton.1 hu, mem_singleton.1 hWitness]) (mem_singleton_self v₀) Y hY hG
  rw [Function.update_self] at h
  have h₁ : halfSupportIntegral (Sum.elim (fun v : ({v₀} : Finset a.V) => a.y v) fun p : Σ m, (Y m).V => (Y p.1).y p.2) ≤
      Real.pi * R := by
    refine (halfSupport_le_of_close _ (fun _ => a.y v₀) hR ?_).trans_eq (by rw [halfSupport_const, zero_add])
    rintro (⟨v, hWitness⟩ | p)
    · simpa [mem_singleton.1 hWitness] using hR
    · exact hq p.1 p.2
  have h₂ := halfSupport_nonneg fun v : ({v₀} : Finset a.V) => a.y v
  have h₃ := WeightedTensor.ex_nonneg F G (a.addWeightAt v₀ fun x => (Y (c x)).eval3 F)
  have h₄ := Real.log_natCast_nonneg (Fintype.card M)
  refine h.trans ?_
  gcongr
  linarith

open Classical in
def auxiliaryBlockCompatibility (Y : M → WeightedTensor) : WeightedTensorFamily M where
  L := Σ m, (Y m).V
  X p := Option ((Y p.1).X p.2)
  T m := WeightedTensor.embedBranch (X := fun m => (Y m).X) m (Y m).T
  d p := (Y p.1).y p.2
  wt p o := o.elim 0 ((Y p.1).wt p.2)
  w0 := 0

def auxiliaryBlockEncoding (Y : M → WeightedTensor) (m : M) (y : ∀ v, (Y m).X v) : ∀ p, (auxiliaryBlockCompatibility Y).X p :=
  fun p => copyIndex (fun m => unitTensorFamily (Y m)) m y (some p)

theorem auxiliary_block_tensor_eq_sum (Y : M → WeightedTensor) (m : M) (z) : (auxiliaryBlockCompatibility Y).T m z = ∑ y, ratIndicator (z = auxiliaryBlockEncoding Y m y) * (Y m).T y := by
  have h := matrix_block_tensor_expansion (fun m => unitTensorFamily (Y m)) (m, ()) fun | none => m | some p => z p
  refine (Eq.symm (h.symm.trans (ite_eq_left rfl))).trans ?_
  refine sum_congr rfl fun y _ => congrArg (ratIndicator · * _) (propext ⟨fun h => funext fun p => congrFun h (some p), ?_⟩)
  rintro rfl
  exact funext fun o => by cases o <;> rfl

theorem upper_stack_auxiliary_block (Y : M → WeightedTensor) (m : M) (y) : (Y m).w0 + (auxiliaryBlockCompatibility Y).totalWeight (auxiliaryBlockEncoding Y m y) = (Y m).totalWeight y := by
  refine Eq.trans ?_ (totalWeight_copyIndex (a := fun m => unitTensorFamily (Y m)) y)
  refine (add_assoc ..).symm.trans (congrArg (· + (0 : ℝ)) (Eq.symm ?_))
  exact Fintype.sum_option fun o => (matrixBlock fun m => unitTensorFamily (Y m)).wt o (copyIndex _ m y o)

theorem matrix_block_upper_stack_up (a : ι → WeightedTensorFamily A) (g : ι → ℝ) (z) :
    (matrixBlock fun i => (a i).up (g i)).totalWeight z = (matrixBlock a).totalWeight z + g (z none) := by
  refine (add_zero _).trans ((Fintype.sum_option fun o => (matrixBlock fun i => (a i).up (g i)).wt o (z o)).trans (Eq.symm ?_))
  refine (congrArg (· + g (z none)) ((add_zero _).trans (Fintype.sum_option fun o => (matrixBlock a).wt o (z o)))).trans ?_
  exact add_right_comm ..

variable (a : ι → WeightedTensorFamily A) (c : ι → M) (Y : M → WeightedTensor)

def controlledBlockCompatibility : WeightedTensorFamily (ι × A) := ((matrixBlock fun i => (a i).up (Y (c i)).w0).mul (auxiliaryBlockCompatibility Y)).comap2 fun ω => (ω, c ω.1)

theorem block_tensor_loc_controlled (hc : ∀ i j, (Y (c j)).V → c j = c i → j = i) :
    (matrixBlock fun i => extendByTensor (a i) (Y (c i))).Loc (controlledBlockCompatibility a c Y) := by
  refine matrixBlock_loc_of_recovery (e := controlledBlockCompatibility a c Y)
    (fun i y => Sum.rec (copyIndex a i fun l => y (.inl l)) (auxiliaryBlockEncoding Y (c i) fun v => y (.inr v))) (fun ω x => ?_)
    (fun i y => ?_) (fun x => fun | none => x (.inl none) | some ⟨i, .inl l⟩ => x (.inl (some ⟨i, l⟩))
                                  | some ⟨i, .inr v⟩ => x (.inr ⟨c i, v⟩)) ?_
    fun i y => (eq_copy_index_iff _).2 ⟨rfl, ?_, ?_⟩
  · refine (congrArg₂ (· * ·) (matrix_block_tensor_expansion a ω fun l => x (.inl l)) (auxiliary_block_tensor_eq_sum Y (c ω.1) fun l => x (.inr l))).trans
      ((sum_mul_sum_index_functions (X := (extendByTensor (a ω.1) (Y (c ω.1))).X) _ _).symm.trans (sum_congr rfl fun y _ => ?_))
    refine (mul_mul_mul_comm ..).trans (congrArg (· * _) ((rat_indicator_and ..).symm.trans (congrArg ratIndicator (propext ?_))))
    refine ⟨fun h => funext ?_, ?_⟩
    · rintro (l | l)
      exacts [congrFun h.1 l, congrFun h.2 l]
    · rintro rfl
      exact ⟨rfl, rfl⟩
  · refine Eq.ge ((totalWeight_mul (matrixBlock fun i => (a i).up (Y (c i)).w0) (auxiliaryBlockCompatibility Y) _).trans ?_)
    refine (congrArg (· + _) (matrix_block_upper_stack_up a (fun i => (Y (c i)).w0) (copyIndex a i fun l => y (.inl l)))).trans ?_
    exact (add_assoc ..).trans ((congrArg₂ (· + ·) (totalWeight_copyIndex _) (upper_stack_auxiliary_block ..)).trans (totalWeight_extendByTensor ..).symm)
  · rintro (_ | ⟨i, l | v⟩) x x' h
    exacts [h (.inl none) rfl, h (.inl (some ⟨i, l⟩)) rfl, h (.inr ⟨c i, v⟩) rfl]
  · rintro j (l | v) hj
    exacts [copy_index_ne _ hj l, copy_index_ne (a := fun m => unitTensorFamily (Y m)) _ (mt (hc i j v) hj) v]
  · rintro (l | v)
    exacts [copy_index_same _ l, copy_index_same (a := fun m => unitTensorFamily (Y m)) _ v]

variable [Fintype A] [Fintype B]

theorem controlled_contract_reaches_attach (t : WeightedTensorFamily B) (k : B → ι × A → ℚ) :
    (contract2 s t (controlledBlockCompatibility a c Y) k).Reaches ((contract2 s t (matrixBlock a) k).attachFamily (.inr none) c Y) := by
  refine WeightedTensor.Reaches.of_local_factorization (fun | .inl (.inl l) => .inl l | .inl (.inr l) => .inr (.inl l) | .inr p => .inr (.inr p)) ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun z => ?_) fun z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rw [prod_const_one, one_mul]
    refine Eq.symm ((sum_mul ..).trans (sum_congr rfl fun β _ => (sum_mul ..).trans (sum_congr rfl fun α _ => ?_)))
    refine (mul_assoc ..).trans (congrArg _ ?_)
    by_cases h : z (.inr (.inl none)) = α.1
    · exact congrArg (fun i => _ * (auxiliaryBlockCompatibility Y).T (c i) fun p => z (.inr (.inr p))) h
    · have h0 := matrix_block_tensor_zero_of_tag_ne (a := a) (z := fun l => z (.inr (.inl l))) h
      exact (mul_eq_zero_of_left h0 _).trans (mul_eq_zero_of_left h0 _).symm
  · refine ((kernel_pair_totalWeight ..).trans (Eq.symm ((StackedPowers.weight_attach ..).trans ((congrArg (· + _) (kernel_pair_totalWeight ..)).trans ?_)))).le
    refine (add_assoc ..).trans (congrArg _ (Eq.symm ((totalWeight_mul _ (auxiliaryBlockCompatibility Y) _).trans ?_)))
    refine (congrArg (· + _) (matrix_block_upper_stack_up a (fun i => (Y (c i)).w0) _)).trans ((add_assoc ..).trans ?_)
    exact congrArg _ (congrArg _ (add_zero _))

theorem ex_block_tensor_le_shifted [Nonempty M] (t : WeightedTensorFamily B) (k : B → ι × A → ℚ) (hc : ∀ i j, (Y (c j)).V → c j = c i → j = i)
    (hY : ∀ m, (Y m).T ≠ 0) (hR : 0 ≤ R) (hq : ∀ m v, ‖(Y m).y v‖ ≤ R) (hG : 0 < G) :
    (contract2 s t (matrixBlock fun i => extendByTensor (a i) (Y (c i))) k).ex F G ≤
      (contract2 s t (matrixBlock fun i => (a i).up ((Y (c i)).eval3 F)) k).ex F G *
        Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) := by
  refine (((kernel_pair_forward_of_loc (Loc.refl2 t) (block_tensor_loc_controlled a c Y hc) k).reaches.trans (controlled_contract_reaches_attach a c Y t k)).ex_le F hG).trans
    ((ex_substitution_le F (contract2 s t (matrixBlock a) k) (.inr none) c Y hY hR
      (fun m v => (dist_zero_right _).trans_le (hq m v)) hG).trans
      (mul_le_mul_of_nonneg_right (WeightedTensor.Reaches.ex_le F ?_ hG) (Real.exp_pos _).le))
  refine WeightedTensor.Reaches.of_local_factorization id (fun _ => rfl) (fun _ _ => 1) (fun _ => id) (fun z => ?_) fun z _ => ?_
  · rw [prod_const_one, one_mul]
    rfl
  · refine ((StackedPowers.weight_addVertexWeight ..).trans ((congrArg (· + _) (kernel_pair_totalWeight ..)).trans ((add_assoc ..).trans ?_))).le
    exact Eq.symm ((kernel_pair_totalWeight ..).trans (congrArg _ (matrix_block_upper_stack_up a (fun i => (Y (c i)).eval3 F) _)))

private def unitTensor : WeightedTensor := { WeightedTensor.diagonalTensor Unit (Empty.elim : Empty → EuclideanPlane) with T := fun _ => 1 }

private theorem reaches_extendByTensor_unit (e : WeightedTensorFamily A) : e.Reaches (extendByTensor e unitTensor) := by
  refine Reaches.of_local_factorization (Sum.elim id Empty.elim) (Sum.rec (fun _ => rfl) fun v => v.elim)
    (fun l => Or.inr ⟨.inl l, rfl⟩) (fun _ _ => 1) (Sum.rec (fun _ => id) fun v => v.elim) (fun ω z => ?_)
    fun ω z _ => ?_
  · rw [prod_const_one, one_mul]
    exact (mul_one _).symm
  · exact Eq.ge ((totalWeight_extendByTensor ..).trans ((congrArg _ ((add_zero _).trans sum_const_zero)).trans (add_zero _)))

omit [Fintype A] in
private theorem up_up (e : WeightedTensorFamily A) (c c' : ℝ) : (e.up c).up c' = e.up (c + c') :=
  congrArg (fun w => { e with w0 := w }) (add_assoc ..)

theorem ex_matrix_pair_replace_row_le {r r' : WeightedTensorFamily A} {Y : WeightedTensor} (h : r'.Reaches (extendByTensor r Y)) (hY : Y.T ≠ 0) (hR : 0 ≤ R)
    (hq : ∀ v, ‖Y.y v‖ ≤ R) (hG : 0 < G) (w : ℝ) (b : κ → WeightedTensorFamily A) (a : ι → WeightedTensorFamily A) (m : Matrix (Option κ) ι ℚ) :
    (matrixPair s (fun o => o.elim (r'.up w) b) a m).ex F G ≤
      (matrixPair s (fun o => o.elim (r.up (w + Y.eval3 F)) b) a m).ex F G * Real.exp (Real.pi * R * Real.log 2 / G) := by
  have h1 : unitTensor.T ≠ 0 := Function.ne_iff.2 ⟨fun _ => (), one_ne_zero⟩
  have h2 : unitTensor.eval3 F = 0 := StackedPowers.value_of_isEmpty F ⟨Empty.elim⟩ h1
  have key := ex_block_tensor_le_shifted F (s := -s) (fun o : Option κ => o.elim (r.up w) b) Option.isSome
    (fun μ => cond μ unitTensor Y) (matrixBlock a) (fun α β => ratIndicator (β.2 = α.2) * m β.1 α.1) ?_ ?_ hR ?_ hG
  · rw [← kernel_pair_ex_swap, ← kernel_pair_ex_swap, Fintype.card_bool, Nat.cast_ofNat] at key
    rw [matrixPair_eq_pairing_up, matrixPair_eq_pairing_up, WeightedTensor.ex_up, WeightedTensor.ex_up, mul_assoc]
    refine mul_le_mul_of_nonneg_left (((kernel_pair_mono (matrix_block_mono2 ?_) (Reaches.refl2 _) _).ex_le F hG).trans (key.trans
      (mul_le_mul_of_nonneg_right ((kernel_pair_mono (matrix_block_mono2 ?_) (Reaches.refl2 _) _).ex_le F hG) (Real.exp_pos _).le)))
      (Real.exp_pos _).le
    · rintro (_ | k)
      exacts [up_extendByTensor r Y w ▸ h.up le_rfl, reaches_extendByTensor_unit _]
    · rintro (_ | k)
      · exact up_up r w _ ▸ Reaches.refl2 _
      · simpa [WeightedTensorFamily.up, h2] using Reaches.refl2 (b k)
  · rintro (_ | i) (_ | j) v hWitness
    exacts [rfl, v.elim, absurd hWitness Bool.false_ne_true, v.elim]
  · rintro (_ | _)
    exacts [hY, h1]
  · rintro (_ | _) v
    exacts [hq v, v.elim]

end AuxiliaryTheory.PlanarValuation.ControlledTensorSubstitution
