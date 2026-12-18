/- Reading edition
Shows that real and imaginary parts, complex conjugation, squared norms, real embedding
and conjugate transposes preserve bounded real complexity, and converts complex complexity
bounds to real ones.
-/

import P.SpecialPoints.R.RankDistanceClosureInstances

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.K
open Finset AlgebraicHeight Matrix P
variable {s : Sc} {i j k l n : ℕ} {K α β γ δ σ τ υ ι E : Type} [Field K] [FiniteCoords K α] [FiniteCoords K β] [FiniteCoords K γ] [FiniteCoords K δ] [FiniteCoords K E]

namespace Place2
open Complex
variable {α : Type} [FiniteCoords ℝ α] {f : α → ℂ} {g g' : α → ℝ} [h : Place2 ℝ s f i]
instance withTensor : Place2 ℝ s (fun a => (f a).re) i := ⟨h.c, co h.h (0 : Fin 2)⟩
instance endoRange : Place2 ℝ s (fun a => (f a).im) i := ⟨h.c, co h.h (1 : Fin 2)⟩
omit h in
theorem complex_mk [h : Place2 ℝ s g i] [h' : Place2 ℝ s g' j] : Place2 ℝ s (fun a => (⟨g a, g' a⟩ : ℂ)) (max i j) :=
  ⟨h.up.c, of_coordinate_bounds (Fin.forall_fin_two.2 ⟨h.up.h, h'.up.h⟩)⟩
omit h in
instance ofRealComp [h : Place2 ℝ s g i] : Place2 ℝ s (fun a => (g a : ℂ)) i := have : levelPowerOperator s (lexKey ℝ α) i := ⟨h.c⟩; (complex_mk (g' := fun _ => 0)).up
instance exists_strict_deriv_equiv : Place2 ℝ s (fun a => star (f a)) (i + 1) := (complex_mk (g := fun a => (f a).re) (g' := fun a => -(f a).im)).up
instance powAct : Place2 ℝ s (fun a => starRingEnd ℂ (f a)) (i + 1) := exists_strict_deriv_equiv
instance normSq2 : Place2 ℝ s (fun a => normSq (f a)) (i + 2) :=
  (add (h := mul (h := withTensor) (h' := withTensor)) (h' := mul (h := endoRange) (h' := endoRange))).up.isFormula_congr fun _ => normSq_apply _
instance (priority := 1100) norm2 : Place2 ℝ s (fun a => ‖f a‖ ^ 2) (i + 2) := normSq2.isFormula_congr fun _ => (normSq_eq_norm_sq _).symm
omit h
instance complexRe : Place2 ℝ s Complex.re 0 := withTensor (h := id')
instance complexIm : Place2 ℝ s Complex.im 0 := endoRange (h := id')
instance ofRealMap : Place2 ℝ s ofReal 0 := ofRealComp (h := id')
instance starMap : Place2 ℝ s (star : ℂ → ℂ) 1 := exists_strict_deriv_equiv (h := id')
variable [Fintype σ] [Fintype τ]
instance starPi {f : α → σ → ℂ} [h : polyQbar ℝ s f i] : Place2 ℝ s (fun a => star (f a)) (i + 1) :=
  ⟨h.p.up.c, fun y => (exists_strict_deriv_equiv (h := map_mem2 (h := h.p))).h y.2⟩
instance height_bound_of_offdiag {f : α → Matrix σ τ ℂ} [h : Place2 ℝ s f i] : Place2 ℝ s (fun a => (f a)ᴴ) (i + 1) :=
  matrixSubring h.up.c fun x y => exists_strict_deriv_equiv (h := h.partitionEntropy y x)
instance : BoundedSMul ℝ ℂ ℝ := ⟨fun h h' => (mul (h := ofRealComp (h := h)) (h' := h')).up.isFormula_congr fun _ => real_smul⟩
theorem realPeriodCoords {β : Type} [FiniteCoords ℂ α] [FiniteCoords ℂ β] [FiniteCoords ℝ β] [ComplexRealCoordsCompat α] [ComplexRealCoordsCompat β] {f : α → β} (h : Place2 ℂ s f i) [levelPowerOperator s (lexKey ℝ α) j] : Place2 ℝ s f (max i j + 1) :=
  hxPolar (le_affineLineGrading_of_le s _ _) (P.realPeriodCoords (s.exists_model_with_given_periods _) h.up.c (le_affineLineGrading_of_le s _ _) h.up.h)
end Place2

end PureShimuraBounds2.K
