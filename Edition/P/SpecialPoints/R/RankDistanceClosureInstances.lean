/- Reading edition
Develops instances showing bounded algebraic complexity is preserved by projections,
submatrices, sums, products, scalar actions, traces, determinants and matrix operations,
with explicit level increments.
-/

import P.SpecialPoints.I.IteratedScalesAndCoordinateBounds

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.K
open Finset AlgebraicHeight Matrix P
variable {s : Sc} {i j k l n : ℕ} {K α β γ δ σ τ υ ι E : Type} [Field K] [FiniteCoords K α] [FiniteCoords K β] [FiniteCoords K γ] [FiniteCoords K δ] [FiniteCoords K E]

theorem bracket2 (s : Sc) (n : ℕ) {f : α → β} {j : ℕ} [h : polyQbar K s f j] (l : j ≤ n := by first | decide | omega) : ArithmeticCompatibleForms K (s.affineLineGrading n) f :=
  mono h.p.h (s.up l)
theorem degreeBlock (s : Sc) (n : ℕ) {b : β} {j : ℕ} [h : polyQbar K s (fun _ : Unit => b) j] (l : j ≤ n := by first | decide | omega) :
    hasBoundedCoords K (s.affineLineGrading n) b := fun x =>
  let ⟨P, p, e⟩ := bracket2 s n (h := h) l x
  (congrArg _ ((e ()).trans ((congrArg _ (MvPolynomial.eq_C_of_isEmpty (σ := Empty) P)).trans (MvPolynomial.eval_C _)))).mpr (p.2 0)
instance polyQbar.of_dist_le2 {f : α → β} [h : Place2 K s f i] : polyQbar K s f i := ⟨h⟩
namespace Place2
theorem up {f : α → β} (h : Place2 K s f i) (l : i ≤ j := by omega) : Place2 K s f j := ⟨h.c.trans (s.up l), mono h.h (s.up l)⟩
theorem of_dist_le2 {f : α → β} [levelPowerOperator s (lexKey K α) i] {R : ℕ} (h : ArithmeticCompatibleForms K R f) [levelPowerOperator s R j] : Place2 K s f (max i j) := ⟨le_affineLineGrading_of_le s _ _, mono h (le_affineLineGrading_of_le s _ _)⟩
theorem hxPolar {f : α → β} (c : lexKey K α ≤ s.affineLineGrading i) (h : ArithmeticCompatibleForms K (scale2^[k] (s.affineLineGrading i)) f) (l : k ≤ 99 := by omega) : Place2 K s f (i + 1) :=
  ⟨c.trans s.up, mono h (s.intStep i k l)⟩
theorem isFormula_congr {f g : α → β} (h : Place2 K s f i) (e : ∀ a, g a = f a) : Place2 K s g i := funext e ▸ h
theorem comp {g : β → γ} (h : Place2 K s g i) (α : Type) [FiniteCoords K α] (f : α → β) (j : ℕ) [h' : polyQbar K s f j] :
    Place2 K s (fun a => g (f a)) (max i j + 1) := hxPolar h'.p.up.c (P.comp h'.p.up.c h.up.c (eq_zero_of_zsmul_eq_zero (s.exists_model_with_given_periods _)) h'.p.up.h h.up.h)
section
variable [Fintype σ] [Fintype τ]
local instance (priority := 20) stack {f : α → σ → β} [levelPowerOperator s (lexKey K α) i] [h : ∀ x, Place2 K s (fun a => f a x) j] : Place2 K s f (max i j) :=
  ⟨le_affineLineGrading_of_le s _ _, fun y => (h y.1).up.h y.2⟩
instance (priority := 30) map_mem2 {f : α → σ → β} {x : σ} [h : Place2 K s f i] : Place2 K s (fun a => f a x) i := ⟨h.c, fun y => h.h (x, y)⟩
instance (priority := 30) row {f : α → Matrix σ τ β} {x : σ} [h : Place2 K s f i] : Place2 K s (fun a => (f a x : τ → β)) i :=
  ⟨h.c, fun y => h.h (x, y)⟩
theorem partitionEntropy {f : α → Matrix σ τ β} (h : Place2 K s f i) (x y) : Place2 K s (fun a => f a x y) i := ⟨h.c, fun z => h.h (x, y, z)⟩
theorem matrixSubring {f : α → Matrix σ τ β} (c : lexKey K α ≤ s.affineLineGrading i) (h : ∀ x y, Place2 K s (fun a => f a x y) i) : Place2 K s f i :=
  ⟨c, fun y => (h y.1 y.2.1).h y.2.2⟩
local instance of' {f : α → σ → τ → β} [h : Place2 K s f i] : Place2 K s (fun a => Matrix.of (f a)) i := ⟨h.c, h.h⟩
instance translateWitt {f : α → Matrix σ τ β} [h : Place2 K s f i] : Place2 K s (fun a => (f a)ᵀ) i := matrixSubring h.c fun x y => h.partitionEntropy y x
instance submatrix3 {σ' τ' : Type} [Fintype σ'] [Fintype τ'] {f : α → Matrix σ τ β} {p : σ' → σ} {q : τ' → τ} [h : Place2 K s f i] :
    Place2 K s (fun a => (f a).submatrix p q) i := matrixSubring h.c fun x y => h.partitionEntropy (p x) (q y)
local instance composeLeft {f : α → σ → β} {p : τ → σ} [h : Place2 K s f i] : Place2 K s (fun a => f a ∘ p) i := ⟨h.c, fun y => h.h (p y.1, y.2)⟩
local instance elim {_ : Fintype (σ ⊕ τ)} {f : α → σ → β} {g : α → τ → β} [h : Place2 K s f i] [h' : Place2 K s g j] :
    Place2 K s (fun a => Sum.elim (f a) (g a)) (max i j) :=
  ⟨h.up.c, fun | (.inl x, y) => h.up.h (x, y) | (.inr x, y) => h'.up.h (x, y)⟩
instance squareZeroMap {f : α → Matrix σ τ β} {g : β → γ} [h' : Place2 K s g j] [h : Place2 K s f i] : Place2 K s (fun a => (f a).map g) (max j i + 1) :=
  matrixSubring h.up.c fun x y => h'.comp α (fun a => f a x y) i
end
instance toPaired {f : α → β × γ} [h : Place2 K s f i] : Place2 K s (fun a => (f a).1) i := ⟨h.c, fun y => h.h (.inl y)⟩
instance snd {f : α → β × γ} [h : Place2 K s f i] : Place2 K s (fun a => (f a).2) i := ⟨h.c, fun y => h.h (.inr y)⟩
local instance mk' {f : α → β} {g : α → γ} [h : Place2 K s f i] [h' : Place2 K s g j] : Place2 K s (fun a => (f a, g a)) (max i j) :=
  ⟨h.up.c, Sum.rec h.up.h h'.up.h⟩
local instance ite3 {p : Prop} {_ : Decidable p} {f g : α → β} [h : Place2 K s f i] [h' : Place2 K s g j] :
    Place2 K s (fun a => if p then f a else g a) (max i j) := by split_ifs; exacts [h.up, h'.up]
instance (priority := 2000) id' [h : levelPowerOperator s (lexKey K α) i] : Place2 K s (fun a : α => a) i := ⟨h.le, identity_bound (eq_zero_of_zsmul_eq_zero (s.exists_model_with_given_periods i))⟩
instance idFun [h : levelPowerOperator s (lexKey K α) i] : Place2 K s (id : α → α) i := id'
instance prodFst [h : levelPowerOperator s (lexKey K (α × β)) i] : Place2 K s (Prod.fst : α × β → α) i := toPaired (h := id')
instance prodSnd [h : levelPowerOperator s (lexKey K (α × β)) i] : Place2 K s (Prod.snd : α × β → β) i := snd (h := id')
instance (priority := 2000) const {b : β} [h : smallCols K s b j] [levelPowerOperator s (lexKey K α) i] : Place2 K s (fun _ : α => b) (max i j) := ⟨le_affineLineGrading_of_le s _ _, constantLift h.up⟩
theorem comp₂ {g : β → γ → δ} (h : Place2 K s (fun p : β × γ => g p.1 p.2) i) (α : Type) [FiniteCoords K α] (f : α → β) (f' : α → γ) (j k : ℕ)
    [u : polyQbar K s f j] [v : polyQbar K s f' k] : Place2 K s (fun a => g (f a) (f' a)) (max i (max j k) + 1) :=
  h.comp α (fun a => (f a, f' a)) _ (h' := ⟨mk' (h := u.p) (h' := v.p)⟩)
section
variable [AddCommGroup β] [v : IsScaledLinearChange K β] {f g : α → β}
theorem sum' {t : Finset ι} {f : ι → α → β} (c : lexKey K α ≤ s.affineLineGrading i) (u : t.card ≤ s.affineLineGrading i) (h : ∀ x ∈ t, Place2 K s (f x) i) :
    Place2 K s (fun a => ∑ x ∈ t, f x a) (i + 1) := hxPolar c (of_coordinate_bounds fun y => by
  simpa only [← Finset.sum_apply, ← fun a => show FiniteCoords.e _ = ∑ x ∈ t, FiniteCoords.e (f x a) from map_sum (AddMonoidHom.mk' _ v.add) _ t] using
    P.sum2 u fun x m => co (h x m).h y)
local instance sum2 {t : Finset ι} {f : α → ι → β} [levelPowerOperator s (lexKey K α) i] [levelPowerOperator s t.card k] [h : ∀ x, Place2 K s (fun a => f a x) j] :
    Place2 K s (fun a => t.sum (f a)) (max i (max k j) + 1) := sum' (le_affineLineGrading_of_le s _ _) (le_affineLineGrading_of_le s _ _) fun x _ => (h x).up
variable [h : Place2 K s f i] [h' : Place2 K s g j]
local instance add : Place2 K s (fun a => f a + g a) (max i j + 1) := (sum' (t := univ) (f := fun b a => cond b (f a) (g a)) h.up.c (eq_zero_of_zsmul_eq_zero (s.exists_model_with_given_periods _) (k := 2))
  fun | true, _ => h.up | false, _ => h'.up).isFormula_congr fun _ => by simp
omit h' in
local instance neg2 : Place2 K s (fun a => -f a) (i + 1) := hxPolar (k := 8) h.c (of_coordinate_bounds fun y => (congrArg _ (funext fun a => (congrFun (map_neg (AddMonoidHom.mk' _ v.add) _) y).trans
  (by simp))).mpr (P.abelianProd (t := univ) (f := fun b a => cond b (FiniteCoords.e (K := K) (f a) y) ((-1 : ℤ) : K)) h.c (eq_zero_of_zsmul_eq_zero (s.exists_model_with_given_periods i) (k := 2))
    fun | true, _ => co h.h y | false, _ => constantLift fun _ => of_int_cast_abs_le (by simpa using eq_zero_of_zsmul_eq_zero (s.exists_model_with_given_periods i) (k := 1)) (eq_zero_of_zsmul_eq_zero (s.exists_model_with_given_periods i))))
local instance sub2 : Place2 K s (fun a => f a - g a) (max i (j + 1) + 1) := (add (g := fun a => -g a)).isFormula_congr fun _ => sub_eq_add_neg _ _
end
variable [CommRing E] [r : generatedSubalgebra K E]
theorem finset_prod5 {t : Finset ι} {f : ι → α → E} (c : lexKey K α ≤ s.affineLineGrading i) (u : t.card ≤ s.affineLineGrading i) (h : ∀ x ∈ t, Place2 K s (f x) i) :
    Place2 K s (fun a => ∏ x ∈ t, f x a) (i + 1) := hxPolar c (r.prod (s.exists_model_with_given_periods i) c u fun x m => (h x m).h)
instance abelianProd {t : Finset ι} {f : α → ι → E} [levelPowerOperator s (lexKey K α) i] [levelPowerOperator s t.card k] [h : ∀ x, Place2 K s (fun a => f a x) j] :
    Place2 K s (fun a => t.prod (f a)) (max i (max k j) + 1) := finset_prod5 (le_affineLineGrading_of_le s _ _) (le_affineLineGrading_of_le s _ _) fun x _ => (h x).up
instance mul {f g : α → E} [h : Place2 K s f i] [h' : Place2 K s g j] : Place2 K s (fun a => f a * g a) (max i j + 1) :=
  (finset_prod5 (t := univ) (f := fun b a => cond b (f a) (g a)) h.up.c (eq_zero_of_zsmul_eq_zero (s.exists_model_with_given_periods _) (k := 2)) fun | true, _ => h.up | false, _ => h'.up).isFormula_congr
    fun _ => by simp
instance pow {f : α → E} [h : Place2 K s f i] [levelPowerOperator s n j] : Place2 K s (fun a => f a ^ n) (max i j + 1) :=
  (finset_prod5 (t := range n) (f := fun _ => f) h.up.c (le_affineLineGrading_of_le s _ _) fun _ _ => h.up).isFormula_congr fun _ => by simp
instance isBetweenAt_of_affine {E : Type} [FiniteCoords K E] [Field E] [generatedSubalgebra K E] {f : α → E} {c : E} [smallCols K s c j] [h : Place2 K s f i] :
    Place2 K s (fun a => f a / c) (max i (max i (j + 1)) + 1) :=
  have : levelPowerOperator s (lexKey K α) i := ⟨h.c⟩
  mul.isFormula_congr fun _ => div_eq_mul_inv _ _
section
variable [Fintype σ] [Fintype τ] [Fintype υ] [levelPowerOperator s (Fintype.card τ) k]
local instance ofReal_dotProduct {f g : α → τ → E} [h : Place2 K s f i] [Place2 K s g j] : Place2 K s (fun a => f a ⬝ᵥ g a) (max k (max i j + 1) + 1) :=
  sum' h.up.c (le_affineLineGrading_of_le s (Fintype.card τ) _) fun _ _ => mul.up
local instance modularAction {f : α → Matrix σ τ E} {g : α → τ → E} [h : Place2 K s f i] [Place2 K s g j] :
    Place2 K s (fun a => f a *ᵥ g a) (max k (max i j + 1) + 1) := ⟨h.up.c, fun y => (ofReal_dotProduct (h := row (h := h))).h y.2⟩
local instance vecMul2 {f : α → τ → E} {g : α → Matrix τ σ E} [h : Place2 K s f i] [Place2 K s g j] :
    Place2 K s (fun a => f a ᵥ* g a) (max k (max j i + 1) + 1) := modularAction.isFormula_congr fun _ => (mulVec_transpose _ _).symm
instance matrix_mul2 {f : α → Matrix σ τ E} {g : α → Matrix τ υ E} [h : Place2 K s f i] [h' : Place2 K s g j] :
    Place2 K s (fun a => f a * g a) (max k (max i j + 1) + 1) := matrixSubring h.up.c fun x y => ofReal_dotProduct (f := fun a => f a x) (g := fun a => (g a)ᵀ y)
instance transfer_bound {f : α → Matrix τ τ E} [h : Place2 K s f i] : Place2 K s (fun a => (f a).trace) (max k i + 1) :=
  sum' h.up.c (le_affineLineGrading_of_le s (Fintype.card τ) _) fun _ _ => (map_mem2 (h := row (h := h))).up
variable [DecidableEq τ]
instance matrixMul {f g : α → Matrix τ τ E} [Place2 K s f i] [Place2 K s g j] :
    Place2 K s (fun a => @HMul.hMul _ _ _ instHMul (f a) (g a)) (max k (max i j + 1) + 1) := matrix_mul2
instance exists_lattice_matrix_factorization {f : α → Matrix τ τ E} [Place2 K s f i] : Place2 K s (fun a => f a ^ 2) (max k (max i i + 1) + 1) := matrix_mul2.isFormula_congr fun _ => pow_two _
instance ResidueVector {f : α → Matrix τ τ E} [Place2 K s f i] : Place2 K s (fun a => f a ^ 3) (max k (max i (max k (max i i + 1) + 1) + 1) + 1) :=
  matrix_mul2.isFormula_congr fun _ => pow_three _
instance det {f : α → Matrix τ τ E} [h : Place2 K s f i] : Place2 K s (fun a => (f a).det) (max k i + 3) :=
  have : levelPowerOperator s (lexKey K α) i := ⟨h.c⟩
  (sum' h.up.c (Fintype.card_perm.trans_le (le_affineLineGrading_of_le s _ _)) fun p _ =>
    have : levelPowerOperator s (Equiv.Perm.sign p : ℤ).natAbs 0 := ⟨(Int.units_natAbs _).trans_le (eq_zero_of_zsmul_eq_zero s.hundred_le_lam)⟩
    mul.up).isFormula_congr fun _ => det_apply' _
omit [levelPowerOperator s (Fintype.card τ) k]
local instance degree4 {f : α → τ → E} [h : Place2 K s f i] : Place2 K s (fun a => diagonal (f a)) i :=
  have : levelPowerOperator s (lexKey K α) i := ⟨h.c⟩
  matrixSubring h.c fun _ _ => ite3.up
instance _root_.PureShimuraBounds2.K.smallCols.matrixOne : smallCols K s (1 : Matrix τ τ E) 1 := ⟨fun y => by
  change flagWeightsSatisfy _ (FiniteCoords.e (if y.1 = y.2.1 then (1 : E) else 0) y.2.2)
  split_ifs; exacts [smallCols.one2.al _, smallCols.topPath.up (by omega) _]⟩
instance _root_.PureShimuraBounds2.K.smallCols.sum_single_mul_eq {x : τ} : smallCols K s (Pi.single x 1 : τ → E) 1 :=
  (funext fun _ => one_eq_pi_single : (1 : Matrix τ τ E) x = Pi.single x 1) ▸ smallCols.row (h := smallCols.matrixOne)
end
end Place2
variable (K E β) in
class BoundedSMul [SMul E β] : Prop where
  h : ∀ {α : Type} [FiniteCoords K α] {s i} {f : α → E} {g : α → β}, Place2 K s f i → Place2 K s g i → Place2 K s (fun a => f a • g a) (i + 1)
section
variable [SMul E β] [SMul E γ] [u : BoundedSMul K β E] [v : BoundedSMul K γ E] [Fintype σ] [Fintype τ]
instance : BoundedSMul K (σ → β) E := ⟨fun h h' => ⟨h.up.c, fun y => (u.h h (.map_mem2 (h := h'))).h y.2⟩⟩
instance : BoundedSMul K (Matrix σ τ β) E := inferInstanceAs (BoundedSMul K (σ → τ → β) E)
instance : BoundedSMul K (β × γ) E := ⟨fun h h' => ⟨h.up.c, Sum.rec (u.h h (.toPaired (h := h'))).h (v.h h (.snd (h := h'))).h⟩⟩
local instance Place2.smul {f : α → E} {g : α → β} [h : Place2 K s f i] [h' : Place2 K s g j] : Place2 K s (fun a => f a • g a) (max i j + 1) := u.h h.up h'.up
end
instance [CommRing E] [generatedSubalgebra K E] : BoundedSMul K E E := ⟨fun h h' => (Place2.mul (h := h) (h' := h')).up⟩

namespace polyQbar
variable [Fintype σ] [Fintype τ]
instance (priority := 20) stack {f : α → σ → β} [levelPowerOperator s (lexKey K α) i] [h : ∀ x, polyQbar K s (fun a => f a x) j] : polyQbar K s f (max i j) :=
  ⟨.stack (h := fun x => (h x).p)⟩
instance (priority := 20) mk' {f : α → β} {g : α → γ} [h : polyQbar K s f i] [h' : polyQbar K s g j] : polyQbar K s (fun a => (f a, g a)) (max i j) :=
  ⟨.mk' (h := h.p) (h' := h'.p)⟩
instance of' {f : α → σ → τ → β} [h : polyQbar K s f i] : Place2 K s (fun a => Matrix.of (f a)) i := .of' (h := h.p)
instance composeLeft {f : α → σ → β} {p : τ → σ} [h : polyQbar K s f i] : Place2 K s (fun a => f a ∘ p) i := .composeLeft (h := h.p)
instance elim {_ : Fintype (σ ⊕ τ)} {f : α → σ → β} {g : α → τ → β} [h : polyQbar K s f i] [h' : polyQbar K s g j] :
    Place2 K s (fun a => Sum.elim (f a) (g a)) (max i j) := .elim (h := h.p) (h' := h'.p)
section
variable {f g : α → β} [h : polyQbar K s f i] [h' : polyQbar K s g j]
instance ite3 {p : Prop} {_ : Decidable p} : Place2 K s (fun a => if p then f a else g a) (max i j) := .ite3 (h := h.p) (h' := h'.p)
instance smul [SMul E β] [BoundedSMul K β E] {c : α → E} [Place2 K s c k] : Place2 K s (fun a => c a • g a) (max k j + 1) := .smul (h' := h'.p)
variable [AddCommGroup β] [IsScaledLinearChange K β]
instance add : Place2 K s (fun a => f a + g a) (max i j + 1) := .add (h := h.p) (h' := h'.p)
instance sub2 : Place2 K s (fun a => f a - g a) (max i (j + 1) + 1) := .sub2 (h := h.p) (h' := h'.p)
instance neg2 : Place2 K s (fun a => -f a) (i + 1) := .neg2 (h := h.p)
instance sum2 {t : Finset ι} {f : α → ι → β} [levelPowerOperator s (lexKey K α) i] [levelPowerOperator s t.card k] [h : ∀ x, polyQbar K s (fun a => f a x) j] :
    Place2 K s (fun a => t.sum (f a)) (max i (max k j) + 1) := .sum2 (h := fun x => (h x).p)
end
variable [CommRing E] [generatedSubalgebra K E] {f g : α → τ → E} [h : polyQbar K s f i] [h' : polyQbar K s g j]
instance degree4 [DecidableEq τ] : Place2 K s (fun a => diagonal (f a)) i := .degree4 (h := h.p)
variable [levelPowerOperator s (Fintype.card τ) k]
instance ofReal_dotProduct : Place2 K s (fun a => f a ⬝ᵥ g a) (max k (max i j + 1) + 1) := have := h'.p; .ofReal_dotProduct (h := h.p)
instance modularAction {M : α → Matrix σ τ E} [Place2 K s M l] : Place2 K s (fun a => M a *ᵥ g a) (max k (max l j + 1) + 1) := have := h'.p; .modularAction
instance vecMul2 {M : α → Matrix τ σ E} [Place2 K s M l] : Place2 K s (fun a => f a ᵥ* M a) (max k (max l i + 1) + 1) := .vecMul2 (h := h.p)
end polyQbar
end PureShimuraBounds2.K
