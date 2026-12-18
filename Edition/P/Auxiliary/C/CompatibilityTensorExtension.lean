/- Reading edition
Extends a family by a tensor, shows that pair2 at s + s′ reaches a product of paired
tensors, and realizes evalAtBasis by a nonzero tensor with the same radius bound R ≥ 0.
-/

module

public import P.Auxiliary.P.PairingProductFactorization

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.ControlledTensorSubstitution
open WeightedTensorFamily
variable {A B : Type} (F : Flat) {R : ℝ}

def unitTensorFamily (Y : WeightedTensor) : WeightedTensorFamily Unit := { L := Y.V, X := Y.X, T := fun _ => Y.T, d := Y.y, wt := Y.wt, w0 := Y.w0 }

def extendByTensor (e : WeightedTensorFamily A) (Y : WeightedTensor) : WeightedTensorFamily A := (e.mul (unitTensorFamily Y)).comap2 (·, ())

theorem totalWeight_extendByTensor (e : WeightedTensorFamily A) (Y : WeightedTensor) (z) :
    (extendByTensor e Y).totalWeight z = e.totalWeight (fun l => z (.inl l)) + Y.totalWeight fun v => z (.inr v) := totalWeight_mul e (unitTensorFamily Y) z

theorem up_extendByTensor (e : WeightedTensorFamily A) (Y : WeightedTensor) (c : ℝ) : (extendByTensor e Y).up c = extendByTensor (e.up c) Y :=
  congrArg (fun w => { extendByTensor e Y with w0 := w }) (add_right_comm ..)

variable [Fintype A] [Fintype B]

theorem extendByTensor_mul_rel (e : WeightedTensorFamily A) (Y : WeightedTensor) (f : WeightedTensorFamily B) : ((extendByTensor e Y).mul f).Reaches (extendByTensor (e.mul f) Y) := by
  refine Reaches.of_local_factorization (fun | .inl (.inl l) => .inl (.inl l) | .inl (.inr l) => .inr l | .inr v => .inl (.inr v)) ?_ ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun ω z => ?_) fun ω z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rintro ((l | l) | l)
    exacts [Or.inr ⟨.inl (.inl l), rfl⟩, Or.inr ⟨.inr l, rfl⟩, Or.inr ⟨.inl (.inr l), rfl⟩]
  · rw [prod_const_one, one_mul]
    exact mul_right_comm ..
  · refine ((totalWeight_mul ..).trans ((congrArg (· + _) (totalWeight_extendByTensor ..)).trans ((add_right_comm ..).trans ?_))).le
    exact Eq.symm ((totalWeight_extendByTensor ..).trans (congrArg (· + _) (totalWeight_mul ..)))

theorem mul_extendByTensor_rel (f : WeightedTensorFamily B) (e : WeightedTensorFamily A) (Y : WeightedTensor) : (f.mul (extendByTensor e Y)).Reaches (extendByTensor (f.mul e) Y) := by
  refine Reaches.of_local_factorization (fun | .inl (.inl l) => .inl l | .inl (.inr l) => .inr (.inl l) | .inr v => .inr (.inr v)) ?_ ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun ω z => ?_) fun ω z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rintro (l | l | l)
    exacts [Or.inr ⟨.inl (.inl l), rfl⟩, Or.inr ⟨.inl (.inr l), rfl⟩, Or.inr ⟨.inr l, rfl⟩]
  · rw [prod_const_one, one_mul]
    exact (mul_assoc ..).symm
  · refine ((totalWeight_mul ..).trans ((congrArg (_ + ·) (totalWeight_extendByTensor ..)).trans ((add_assoc ..).symm.trans ?_))).le
    exact Eq.symm ((totalWeight_extendByTensor ..).trans (congrArg (· + _) (totalWeight_mul ..)))

theorem extendByTensor_mono {e e' : WeightedTensorFamily A} (h : e.Reaches e') (Y : WeightedTensor) : (extendByTensor e Y).Reaches (extendByTensor e' Y) :=
  (h.mul (Reaches.refl2 _)).comap2 _

theorem pairing_extendByTensor_rel (s : ℝ) (t : WeightedTensorFamily B) (Y : WeightedTensor) (u : WeightedTensorFamily A) (k : B → A → ℚ) :
    (contract2 s (extendByTensor t Y) u k).Reaches ((contract2 s t u k).mul (Y.shift !₂[0, s])) := by
  refine WeightedTensor.Reaches.of_local_factorization (fun | .inl (.inl l) => .inl (.inl l) | .inl (.inr l) => .inr l | .inr v => .inl (.inr v)) ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun z => ?_) fun z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rw [prod_const_one, one_mul]
    refine Eq.symm ((sum_mul ..).trans (sum_congr rfl fun β _ => (sum_mul ..).trans (sum_congr rfl fun α _ => ?_)))
    exact (mul_right_comm ..).trans (congrArg (· * _) (mul_assoc ..))
  · refine ((kernel_pair_totalWeight ..).trans ((congrArg (· + _) (totalWeight_extendByTensor ..)).trans ((add_right_comm ..).trans ?_))).le
    exact Eq.symm ((StackedPowers.totalWeight_mul ..).trans (congrArg (· + _) (kernel_pair_totalWeight ..)))

theorem basis_tensor_apply (ω : A) (z) : (basis2 A).T ω z = ratIndicator (z () = ω) := (ite_eq_rat_indicator_mul 1).trans (mul_one _)

theorem totalWeight_basis_eq_zero (z) : (basis2 A).totalWeight z = 0 := (add_zero _).trans sum_const_zero

theorem pairing_identity_tensor (s : ℝ) (τ : WeightedTensorFamily A) (z) : (contract2 s τ (basis2 A) fun β α => ratIndicator (β = α)).T z =
    τ.T (z (.inr ())) fun l => z (.inl l) := by
  refine (sum_congr rfl fun β _ => (sum_congr rfl fun α _ => mul_assoc ..).trans (sum_indicator_eq_mul_rev β _)).trans ?_
  exact (sum_congr rfl fun β _ => (congrArg _ (basis_tensor_apply ..)).trans (mul_comm ..)).trans (sum_indicator_eq_mul_rev ..)

theorem shift_loc_identity_extension (s : ℝ) (τ : WeightedTensorFamily A) :
    (τ.shift !₂[0, s]).Loc (extendByTensor (basis2 A) (contract2 s τ (basis2 A) fun β α => ratIndicator (β = α))) := by
  refine Loc.of_finite_expansion (P := fun _ => A × ∀ l, τ.X l)
    (fun ω p => Sum.rec (fun _ => ω) (Sum.rec p.2 fun _ => p.1)) (fun _ p => τ.T p.1 p.2) (fun ω x => ?_)
    (K := fun x x' => ratIndicator ((x' (.inr (.inr ())) : A) = x' (.inl ())) * ratIndicator ((fun l => x' (.inr (.inl l))) = x))
    (mul_mem_local_kernel_monoid (DependsOnLabel.mem_localKernelMonoid (z := 0) fun _ _ _ _ _ h => by rw [h (.inr (.inr ())) rfl, h (.inl ()) rfl])
      (indicator_mem_of_local_forall (τ.shift !₂[0, s]).d (fun l x x' => x' (.inr (.inl l)) = x l)
        (fun l _ _ _ _ h h' => by simp only [h l rfl, h' (.inr (.inl l)) rfl]) fun _ _ => funext_iff))
    (fun ω x => ?_) fun ω x p _ h => ?_
  · refine (congrArg₂ (· * ·) (basis_tensor_apply ω fun l => x (.inl l)) (pairing_identity_tensor s τ fun l => x (.inr l))).trans ?_
    refine (congrArg _ (sum_indicator_eq_mul2 (J := A × ∀ l, τ.X l) (x (.inr (.inr ())), fun l => x (.inr (.inl l)))
      fun p => τ.T p.1 p.2).symm).trans ((mul_sum ..).trans (sum_congr rfl fun p _ => (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((rat_indicator_and ..).symm.trans (congrArg ratIndicator (propext ⟨fun h => funext ?_, ?_⟩)))
    · obtain ⟨rfl, rfl⟩ := h
      rintro (l | l | l) <;> rfl
    · rintro rfl
      exact ⟨rfl, rfl⟩
  · refine (sum_indicator_eq_mul2 (J := A × ∀ l, τ.X l) (ω, x) fun p => τ.T p.1 p.2).symm.trans (sum_congr rfl fun p _ => ?_)
    exact congrArg (· * _) ((congrArg ratIndicator (propext Prod.ext_iff)).trans (rat_indicator_and ..))
  · obtain rfl : p.2 = x := rat_indicator_ne_zero_iff.1 (right_ne_zero_of_mul h)
    refine Eq.ge ((totalWeight_extendByTensor ..).trans ((congrArg₂ (· + ·) (totalWeight_basis_eq_zero _) (kernel_pair_totalWeight ..)).trans ?_))
    exact (zero_add _).trans ((congrArg _ (totalWeight_basis_eq_zero _)).trans (add_zero _))

theorem pair_add_reaches_product (s s' : ℝ) (t u : WeightedTensorFamily A) :
    (pair2 (s + s') t u).Reaches ((pair2 s (basis2 A) u).mul ((pair2 s' t (basis2 A)).shift !₂[0, s])) := by
  have h₁ (k) : contract2 (s + s') t u k = contract2 s (t.shift !₂[0, s']) u k := by
    refine congrArg (fun y => (contract2 s t u k).withGeometry y (contract2 s t u k).wt (contract2 s t u k).w0) (funext ?_)
    rintro (l | l)
    · change t.d l + !₂[0, s + s'] = t.d l + !₂[0, s'] + !₂[0, s]
      ext i
      fin_cases i <;> simp [add_assoc, add_comm]
    · rfl
  have h₂ (a b : WeightedTensor) (c c' : ℝ) (p : EuclideanPlane) : (a.up c).mul ((b.up c').shift p) = (a.mul (b.shift p)).up (c + c') :=
    congrArg (fun w => { a.mul (b.shift p) with w0 := w }) (add_add_add_comm ..)
  rw [pair_eq_shifted_diagonal, pair_eq_shifted_diagonal, pair_eq_shifted_diagonal, h₁, h₂, add_mul, neg_add]
  exact ((kernel_pair_forward_of_loc (shift_loc_identity_extension s' t) (Loc.refl2 u) _).reaches.trans (pairing_extendByTensor_rel ..)).up _

theorem exists_bounded_tensor_same_eval (τ : WeightedTensorFamily A) (hR : 0 ≤ R) (hτ : ∀ l, ‖τ.d l‖ ≤ R) : ∃ Y : WeightedTensor, Y.T ≠ 0 ∧ Y.eval3 F = τ.evalAtBasis F ∧
    (∀ v, ‖Y.y v‖ ≤ R) ∧ τ.Reaches (extendByTensor (basis2 A) Y) := by
  have h0 : (!₂[0, 0] : EuclideanPlane) = 0 := by
    ext i
    fin_cases i <;> rfl
  by_cases h : (contract2 0 τ (basis2 A) fun β α => ratIndicator (β = α)).T = 0
  ·
    have hTZero (ω x) : τ.T ω x = 0 := (pairing_identity_tensor 0 τ (Sum.rec x fun _ => ω)).symm.trans (congrFun h _)
    refine ⟨(WeightedTensor.diagonalTensor Unit τ.d).up (τ.evalAtBasis F), Function.ne_iff.2 ⟨fun _ => (), ?_⟩, ?_, hτ,
      Loc.reaches ⟨_, const_mem_local_kernel_monoid 0, fun ω x => ?_, fun _ _ _ _ h => absurd rfl h⟩ fun l => Or.inr ⟨.inr l, rfl⟩⟩
    · exact (ite_eq_left fun _ _ => rfl).trans_ne one_ne_zero
    · simp [WeightedTensor.value_up, WeightedTensor.value_diagonal]
    · simp [hTZero]
  · have e := shift_loc_identity_extension 0 τ
    rw [show τ.shift !₂[0, 0] = τ by simp only [WeightedTensorFamily.shift, h0, add_zero]] at e
    refine ⟨_, h, ?_, ?_, e.reaches fun l => Or.inr ⟨.inr (.inl l), ?_⟩⟩
    · rw [WeightedTensorFamily.evalAtBasis, pair_eq_shifted_diagonal, WeightedTensor.value_up, zero_mul, neg_zero, add_zero]
    · rintro (l | l)
      · exact (congrArg norm ((congrArg _ h0).trans (add_zero _))).trans_le (hτ l)
      · exact norm_zero.trans_le hR
    · exact (congrArg _ h0).trans (add_zero _)

end AuxiliaryTheory.PlanarValuation.ControlledTensorSubstitution
