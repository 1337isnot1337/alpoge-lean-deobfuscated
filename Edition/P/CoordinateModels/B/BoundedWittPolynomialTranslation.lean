/- Reading edition
Constructs a graded space of bounded Witt polynomial coefficients stable under twisted
translation, using uniqueness of evaluation and recovery of coefficients from values.
-/

module

public import P.CoordinateModels.W.WeightedSimplexAndWittCounts
import P.CoordinateModels.P.ProjectorBlocksAndShiftedCoefficients

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
open FiniteRankModel SubmoduleModel

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {M : FiniteRankModel.{0} (PrimeFieldClosure2 p)} {c : ℕ}

def BoundedWittIndex (p : ℕ) (j s : B → ℕ) : Type := {I : WittPolynomials.WittMultiIndex (slotLengths j) // ∀ β, WittPolynomials.slotDegree p I β ≤ s β}
instance (j s : B → ℕ) : Fintype (BoundedWittIndex p j s) := (finite_slotDegree_bounded_indices p (Fact.out : p.Prime).pos j s).fintype
def evalBounded {s : B → ℕ} (ξ : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p)) (x : BoundedWittIndex p j s → M.toSubmoduleModel.W) : M.toSubmoduleModel.W :=
  ∑ I, WittPolynomials.ev (PrimeFieldClosure2 p) (slotLengths j) ξ (MvPolynomial.monomial I.1 1) • x I
theorem coeffs_eq_zero_of_eval_eq_zero {V : Type} [AddCommGroup V] [Module (PrimeFieldClosure2 p) V] (x : WittPolynomials.WittMultiIndex (slotLengths j) →₀ V)
    (h : ∀ ξ : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p), (x.sum fun I v => WittPolynomials.ev (PrimeFieldClosure2 p) (slotLengths j) ξ (MvPolynomial.monomial I 1) • v) = 0) :
    x = 0 := ProjectorBlocks.ext_of_eval_coeffs_eq (p := p) fun ξ => (h ξ).trans (map_zero _).symm
theorem coeff_mem_span_evaluations {V : Type} [AddCommGroup V] [Module (PrimeFieldClosure2 p) V] (x : WittPolynomials.WittMultiIndex (slotLengths j) →₀ V) (J : WittPolynomials.WittMultiIndex (slotLengths j)) :
    x J ∈ Submodule.span (PrimeFieldClosure2 p) (Set.range fun ξ : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p) =>
      x.sum fun I v => WittPolynomials.ev (PrimeFieldClosure2 p) (slotLengths j) ξ (MvPolynomial.monomial I 1) • v) :=
  ProjectorBlocks.map_coeff_mem_of_eval_mem (p := p) LinearMap.id (fun ξ => Submodule.subset_span (Set.mem_range_self ξ)) J
private def ext {s : B → ℕ} (x : BoundedWittIndex p j s → M.toSubmoduleModel.W) : WittPolynomials.WittMultiIndex (slotLengths j) →₀ M.toSubmoduleModel.W := ∑ I, Finsupp.single I.1 (x I)
private theorem eval_ext_eq_evalBounded {s : B → ℕ} (ξ : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p)) (x : BoundedWittIndex p j s → M.toSubmoduleModel.W) : ProjectorBlocks.evalCoeffs ξ (ext x) = evalBounded ξ x := by
  simp only [ext, evalBounded, map_sum, ProjectorBlocks.eval_coeffs_single]
private theorem ext_apply_bounded {s : B → ℕ} (x : BoundedWittIndex p j s → M.toSubmoduleModel.W) (I : BoundedWittIndex p j s) : ext x I.1 = x I := by
  rw [ext, Finsupp.finsetSum_apply, Finset.sum_eq_single I, Finsupp.single_eq_same]
  · exact fun I' _ hI' => Finsupp.single_eq_of_ne fun e => hI' (Subtype.ext e.symm)
  · exact fun h => absurd (Finset.mem_univ I) h
private theorem ext_eq_zero_of_out_of_bounds {s : B → ℕ} (x : BoundedWittIndex p j s → M.toSubmoduleModel.W) {I : WittPolynomials.WittMultiIndex (slotLengths j)}
    (hI : ¬ ∀ β, WittPolynomials.slotDegree p I β ≤ s β) : ext x I = 0 := by
  rw [ext, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun I' _ => Finsupp.single_eq_of_ne fun e => hI (e ▸ I'.2)
theorem eq_zero_of_evalBounded_eq_zero {s : B → ℕ} {x : BoundedWittIndex p j s → M.toSubmoduleModel.W} (h : ∀ ξ : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p), evalBounded ξ x = 0) : x = 0 := by
  have h0 : ext x = 0 := coeffs_eq_zero_of_eval_eq_zero _ fun ξ => (eval_ext_eq_evalBounded ξ x).trans (h ξ)
  funext I
  rw [← ext_apply_bounded x I, h0]
  rfl
open Classical in
def IntervalDimensionModel.degreeProjectionMatrix (w : IntervalDimensionModel M j c) (s d : B → ℕ) : Matrix (BoundedWittIndex p j s) (BoundedWittIndex p j s) M.toSubmoduleModel.endomorphismAlgebra :=
  Matrix.diagonal fun I => w.G.setProj {h | ∀ β, h β * p ^ j β + s β = d β + WittPolynomials.slotDegree p I.1 β}

structure GradedTranslationSpace (w : IntervalDimensionModel M j c) (s : B → ℕ) where
  𝕄 : M.Sub (BoundedWittIndex p j fun β => s β + c * p ^ j β)
  τ : WittPolynomials.WittMultiIndex (slotLengths j) →₀ Matrix (BoundedWittIndex p j fun β => s β + c * p ^ j β) (BoundedWittIndex p j fun β => s β + c * p ^ j β) M.toSubmoduleModel.endomorphismAlgebra
  base : ∀ x, (∀ I, ¬ (∀ β, WittPolynomials.slotDegree p I.1 β ≤ s β) → x I = 0) → x ∈ 𝕄.1
  translation_invariant : ∀ J, 𝕄.mapEndMatrix (τ J) ≤ 𝕄
  zero : ∀ x ∈ 𝕄.1, endMatrixAction (τ 0) x = x
  val : ∀ x ∈ 𝕄.1, ∀ ξ ε : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p),
    evalBounded ξ (τ.sum fun J t => WittPolynomials.ev (PrimeFieldClosure2 p) (slotLengths j) ε (MvPolynomial.monomial J 1) • endMatrixAction t x) =
      ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (evalBounded (ξ + ε) x)
  degree_invariant : ∀ d, 𝕄.mapEndMatrix (w.degreeProjectionMatrix _ d) ≤ 𝕄
  hom : ∀ x ∈ 𝕄.1, ∀ J d, endMatrixAction (τ J) (endMatrixAction (w.degreeProjectionMatrix _ d) x) = endMatrixAction (w.degreeProjectionMatrix _ (d + WittPolynomials.slotDegree p J)) (endMatrixAction (τ J) x)

section Proof
open ProjectorBlocks
variable (w : IntervalDimensionModel M j c) {b : B → ℕ}

private theorem diagonal_matrix_apply {_ : DecidableEq (BoundedWittIndex p j b)} (f : BoundedWittIndex p j b → M.toSubmoduleModel.endomorphismAlgebra) (x : BoundedWittIndex p j b → M.toSubmoduleModel.W)
    (I : BoundedWittIndex p j b) : endMatrixAction (Matrix.diagonal f) x I = (f I).1 (x I) := by
  rw [endMatrixAction_apply, Finset.sum_eq_single I (fun I' _ h => by simp [Matrix.diagonal_apply_ne' _ h]) (by simp),
    Matrix.diagonal_apply_eq]
private theorem degree_matrix_apply (d : B → ℕ) (x : BoundedWittIndex p j b → M.toSubmoduleModel.W) (I : BoundedWittIndex p j b) : endMatrixAction (w.degreeProjectionMatrix b d) x I =
    (w.G.setProj {h | ∀ β, h β * p ^ j β + b β = d β + WittPolynomials.slotDegree p I.1 β}).1 (x I) := by
  rw [IntervalDimensionModel.degreeProjectionMatrix, diagonal_matrix_apply]

private def matrixActionAt (x : BoundedWittIndex p j b → M.toSubmoduleModel.W) :
    Matrix (BoundedWittIndex p j b) (BoundedWittIndex p j b) M.toSubmoduleModel.endomorphismAlgebra →ₗ[PrimeFieldClosure2 p] (BoundedWittIndex p j b → M.toSubmoduleModel.W) where
  toFun t := endMatrixAction t x
  map_add' t t' := by
    funext I
    simp [endMatrixAction_apply, Finset.sum_add_distrib]
  map_smul' r t := by
    funext I
    simp [endMatrixAction_apply, Finset.smul_sum]

variable (b) in
open Classical in
private def coefficientMatrices : WittPolynomials.WittMultiIndex (slotLengths j) →₀ Matrix (BoundedWittIndex p j b) (BoundedWittIndex p j b) M.toSubmoduleModel.endomorphismAlgebra :=
  Finsupp.onFinset (Finset.univ.biUnion fun I : BoundedWittIndex p j b => (shiftedCoeffTable w I.1).support)
    (fun J => Matrix.of fun I' I => shiftedCoeffTable w I.1 J I'.1) fun J h => by
      by_contra hIndexJ
      refine h (Matrix.ext fun I' I => ?_)
      have : shiftedCoeffTable w I.1 J = 0 := by
        by_contra hNonzero
        exact hIndexJ (Finset.mem_biUnion.2 ⟨I, Finset.mem_univ I, Finsupp.mem_support_iff.2 hNonzero⟩)
      rw [Matrix.of_apply, this]
      rfl
private theorem tau_entry (J : WittPolynomials.WittMultiIndex (slotLengths j)) (I' I : BoundedWittIndex p j b) : coefficientMatrices w b J I' I = shiftedCoeffTable w I.1 J I'.1 := rfl

private def translationOperator (ε : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p)) : Module.End (PrimeFieldClosure2 p) (BoundedWittIndex p j b → M.toSubmoduleModel.W) := endMatrixAction (evalCoeffs ε (coefficientMatrices w b))

private theorem translation_eq_sum_tau (ε : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p)) (x : BoundedWittIndex p j b → M.toSubmoduleModel.W) : translationOperator w ε x =
    (coefficientMatrices w b).sum fun J t => WittPolynomials.ev (PrimeFieldClosure2 p) (slotLengths j) ε (MvPolynomial.monomial J 1) • endMatrixAction t x := by
  change matrixActionAt x (evalCoeffs ε (coefficientMatrices w b)) = _
  rw [eval_coeffs_eq_sum, map_finsuppSum]
  simp only [map_smul]
  rfl

private def applyEndomorphism (v : M.toSubmoduleModel.W) : M.toSubmoduleModel.endomorphismAlgebra →ₗ[PrimeFieldClosure2 p] M.toSubmoduleModel.W :=
  LinearMap.applyₗ v ∘ₗ M.toSubmoduleModel.endomorphismAlgebra.val.toLinearMap

private def translatedCoefficients (ε : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p)) (y : BoundedWittIndex p j b → M.toSubmoduleModel.W) : WittPolynomials.WittMultiIndex (slotLengths j) →₀ M.toSubmoduleModel.W :=
  ∑ I, Finsupp.mapRange (applyEndomorphism (y I)) (map_zero _) (evalCoeffs ε (shiftedCoeffTable w I.1))

private theorem translated_coeffs_apply (ε : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p)) (y : BoundedWittIndex p j b → M.toSubmoduleModel.W) (I' : WittPolynomials.WittMultiIndex (slotLengths j)) :
    translatedCoefficients w ε y I' = ∑ I, (evalCoeffs ε (shiftedCoeffTable w I.1) I').1 (y I) := by
  rw [translatedCoefficients, Finsupp.finsetSum_apply]
  rfl

private theorem eval_translated_coeffs (ξ ε : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p)) (y : BoundedWittIndex p j b → M.toSubmoduleModel.W) :
    evalCoeffs ξ (translatedCoefficients w ε y) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (evalBounded (ξ + ε) y) := by
  simp only [translatedCoefficients, evalBounded, map_sum, ← map_eval_coeffs, eval_eval_shift_coeff_eq, map_smul]
  rfl

private theorem translation_apply_eq_coeff (ε : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p)) (y : BoundedWittIndex p j b → M.toSubmoduleModel.W) (I' : BoundedWittIndex p j b) :
    translationOperator w ε y I' = translatedCoefficients w ε y I'.1 := by
  rw [translated_coeffs_apply, translationOperator, endMatrixAction_apply]
  refine Finset.sum_congr rfl fun I _ => ?_
  have e : Matrix.entryLinearMap (PrimeFieldClosure2 p) M.toSubmoduleModel.endomorphismAlgebra I' I (evalCoeffs ε (coefficientMatrices w b)) =
      Finsupp.lapply (R := PrimeFieldClosure2 p) I'.1 (evalCoeffs ε (shiftedCoeffTable w I.1)) := by
    rw [map_eval_coeffs, map_eval_coeffs]
    exact congrArg (evalCoeffs ε) (Finsupp.ext fun J => tau_entry w J I' I)
  exact congrArg (fun a : M.toSubmoduleModel.endomorphismAlgebra => a.1 (y I)) e

private theorem translation_eq_of_eval {ε : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p)} {y z : BoundedWittIndex p j b → M.toSubmoduleModel.W}
    (h : ∀ ξ, evalBounded ξ z = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (evalBounded (ξ + ε) y)) : translationOperator w ε y = z := by
  have e : translatedCoefficients w ε y = ext z := ext_of_eval_coeffs_eq (p := p) fun ξ => by rw [eval_translated_coeffs, eval_ext_eq_evalBounded, h]
  funext I'
  rw [translation_apply_eq_coeff, e, ext_apply_bounded]

private theorem translation_zero (y : BoundedWittIndex p j b → M.toSubmoduleModel.W) : translationOperator w 0 y = y :=
  translation_eq_of_eval w fun ξ => by rw [add_zero, inv_mul_cancel]; rfl

private theorem tau_zero_apply (y : BoundedWittIndex p j b → M.toSubmoduleModel.W) : endMatrixAction (coefficientMatrices w b 0) y = y := by
  rw [← eval_coeffs_zero (p := p) (K := PrimeFieldClosure2 p) (coefficientMatrices w b)]
  exact translation_zero w y

private theorem evalBounded_add (ξ : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p)) (x y : BoundedWittIndex p j b → M.toSubmoduleModel.W) : evalBounded ξ (x + y) = evalBounded ξ x + evalBounded ξ y := by
  simp only [evalBounded, Pi.add_apply, smul_add, Finset.sum_add_distrib]
private theorem evalBounded_smul (ξ : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p)) (r : PrimeFieldClosure2 p) (x : BoundedWittIndex p j b → M.toSubmoduleModel.W) :
    evalBounded ξ (r • x) = r • evalBounded ξ x := by
  simp only [evalBounded, Pi.smul_apply, Finset.smul_sum, smul_comm r]

variable (b) in
private def translationCompatibleSubmodule : Submodule (PrimeFieldClosure2 p) (BoundedWittIndex p j b → M.toSubmoduleModel.W) where
  carrier := {y | ∀ ξ ε, evalBounded ξ (translationOperator w ε y) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (evalBounded (ξ + ε) y)}
  add_mem' hx hy ξ ε := by rw [map_add, evalBounded_add, evalBounded_add, map_add, hx, hy]
  zero_mem' ξ ε := by simp [evalBounded]
  smul_mem' r x hx ξ ε := by rw [map_smul, evalBounded_smul, evalBounded_smul, map_smul, hx]

private theorem translation_comp_of_compatible {y : BoundedWittIndex p j b → M.toSubmoduleModel.W} (hy : y ∈ translationCompatibleSubmodule w b) (ε ε' : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p)) :
    translationOperator w ε' (translationOperator w ε y) = translationOperator w (ε' + ε) y := by
  refine translation_eq_of_eval w fun ξ => ?_
  rw [hy, hy, add_assoc, ← Module.End.mul_apply, ← MulMemClass.coe_mul, ← Units.val_mul, mul_assoc,
    mul_inv_cancel_left]

private theorem translation_mem_compatible {y : BoundedWittIndex p j b → M.toSubmoduleModel.W} (hy : y ∈ translationCompatibleSubmodule w b) (ε : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p)) :
    translationOperator w ε y ∈ translationCompatibleSubmodule w b := fun ξ ε' => by
  rw [translation_comp_of_compatible w hy, hy, hy, add_assoc, ← Module.End.mul_apply, ← MulMemClass.coe_mul, ← Units.val_mul, mul_assoc,
    mul_inv_cancel_left]

private theorem tau_mem_of_translation_mem {N : Submodule (PrimeFieldClosure2 p) (BoundedWittIndex p j b → M.toSubmoduleModel.W)} {y : BoundedWittIndex p j b → M.toSubmoduleModel.W}
    (h : ∀ ε, translationOperator w ε y ∈ N) (J : WittPolynomials.WittMultiIndex (slotLengths j)) : endMatrixAction (coefficientMatrices w b J) y ∈ N := map_coeff_mem_of_eval_mem (p := p) (matrixActionAt y) h J

private theorem translation_mem_of_tau_mem {N : Submodule (PrimeFieldClosure2 p) (BoundedWittIndex p j b → M.toSubmoduleModel.W)} {y : BoundedWittIndex p j b → M.toSubmoduleModel.W}
    (h : ∀ J, endMatrixAction (coefficientMatrices w b J) y ∈ N) (ε : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p)) : translationOperator w ε y ∈ N := map_eval_coeffs_mem (matrixActionAt y) h ε

private theorem compatible_of_small_support {s : B → ℕ} (hb : ∀ β, s β + c * p ^ j β ≤ b β) {y : BoundedWittIndex p j b → M.toSubmoduleModel.W}
    (hy : ∀ I, ¬ (∀ β, WittPolynomials.slotDegree p I.1 β ≤ s β) → y I = 0) : y ∈ translationCompatibleSubmodule w b := fun ξ ε => by
  rw [← eval_translated_coeffs, ← eval_ext_eq_evalBounded]
  congr 1
  ext I'
  by_cases hI' : ∀ β, WittPolynomials.slotDegree p I' β ≤ b β
  · exact (ext_apply_bounded _ ⟨I', hI'⟩).trans (translation_apply_eq_coeff w ε y ⟨I', hI'⟩)
  rw [ext_eq_zero_of_out_of_bounds _ hI', translated_coeffs_apply]
  refine (Finset.sum_eq_zero fun I _ => ?_).symm
  by_cases hI : ∀ β, WittPolynomials.slotDegree p I.1 β ≤ s β
  · obtain ⟨β, hβ⟩ := not_forall.1 hI'
    have hlt : WittPolynomials.slotDegree p I.1 β + c * p ^ j β < WittPolynomials.slotDegree p I' β := by have := hI β; have := hb β; omega
    have h0 : evalCoeffs ε (shiftedCoeffTable w I.1) I' = 0 :=
      map_eval_coeffs_mem (N := ⊥) (Finsupp.lapply (R := PrimeFieldClosure2 p) I') (fun J => shift_coeff_eq_zero_of_slot_gap w hlt J) ε
    rw [h0]
    rfl
  · rw [hy I hI, map_zero]

open Classical in
private theorem degree_projection_tau_apply (J : WittPolynomials.WittMultiIndex (slotLengths j)) (d : B → ℕ) (x : BoundedWittIndex p j b → M.toSubmoduleModel.W) :
    endMatrixAction (w.degreeProjectionMatrix b d) (endMatrixAction (coefficientMatrices w b J) x) = endMatrixAction (coefficientMatrices w b J) fun I =>
      (w.G.setProj {h | ∀ β, h β * p ^ j β + WittPolynomials.slotDegree p J β + b β = d β + WittPolynomials.slotDegree p I.1 β}).1 (x I) := by
  funext I'
  rw [degree_matrix_apply, endMatrixAction_apply, endMatrixAction_apply, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← MulMemClass.coe_mul, ← MulMemClass.coe_mul, tau_entry]
  refine congrArg (fun a : M.toSubmoduleModel.endomorphismAlgebra => a.1 (x I)) (mul_set_proj_comm_of_blocks w.G fun h' h hNonzero => forall_congr' fun β => ?_).symm
  have := slot_degree_balance_of_block_ne_zero w hNonzero β
  omega

open Classical in
private def small (M : FiniteRankModel.{0} (PrimeFieldClosure2 p)) (s b : B → ℕ) : M.Sub (BoundedWittIndex p j b) :=
  Sub.mapEndMatrix (Matrix.diagonal fun I : BoundedWittIndex p j b => if ∀ β, WittPolynomials.slotDegree p I.1 β ≤ s β then 1 else 0) ⊤

private theorem mem_small_iff {s : B → ℕ} {x : BoundedWittIndex p j b → M.toSubmoduleModel.W} :
    x ∈ (small M s b).1 ↔ ∀ I, ¬ (∀ β, WittPolynomials.slotDegree p I.1 β ≤ s β) → x I = 0 := by
  constructor
  · rintro ⟨y, -, rfl⟩ I hI
    rw [diagonal_matrix_apply, ite_eq_right hI]
    rfl
  · refine fun h => ⟨x, trivial, funext fun I => ?_⟩
    rw [diagonal_matrix_apply]
    split_ifs with hI
    · rfl
    · exact (h I hI).symm

variable (b) in
private def coefficientImageSup (s : B → ℕ) : M.Sub (BoundedWittIndex p j b) :=
  (coefficientMatrices w b).support.sup fun J => (small M s b).mapEndMatrix (coefficientMatrices w b J)

private theorem tau_apply_mem_generated {s : B → ℕ} {x : BoundedWittIndex p j b → M.toSubmoduleModel.W} (hx : x ∈ (small M s b).1)
    (J : WittPolynomials.WittMultiIndex (slotLengths j)) : endMatrixAction (coefficientMatrices w b J) x ∈ (coefficientImageSup w b s).1 := by
  by_cases hIndexJ : J ∈ (coefficientMatrices w b).support
  · exact Finset.le_sup (f := fun J => (small M s b).mapEndMatrix (coefficientMatrices w b J)) hIndexJ ⟨x, hx, rfl⟩
  · change matrixActionAt x (coefficientMatrices w b J) ∈ _
    rw [Finsupp.notMem_support_iff.1 hIndexJ, map_zero]
    exact zero_mem _

private theorem generated_le_of_tau_apply_mem {s : B → ℕ} {N : Submodule (PrimeFieldClosure2 p) (BoundedWittIndex p j b → M.toSubmoduleModel.W)}
    (h : ∀ x ∈ (small M s b).1, ∀ J, endMatrixAction (coefficientMatrices w b J) x ∈ N) : (coefficientImageSup w b s).1 ≤ N := by
  refine Finset.sup_induction (p := fun A : M.Sub (BoundedWittIndex p j b) => A.1 ≤ N) bot_le
    (fun _ hA _ hA' => sup_le hA hA') fun J _ => ?_
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx J
end Proof

theorem exists_gradedTranslationSpace (w : IntervalDimensionModel M j c) (s : B → ℕ) : Nonempty (GradedTranslationSpace w s) := by
  have hSmallSubset : ∀ x ∈ (small M s fun β => s β + c * p ^ j β).1, x ∈ translationCompatibleSubmodule w _ := fun x hx =>
    compatible_of_small_support w (fun _ => le_rfl) (mem_small_iff.1 hx)
  refine ⟨⟨coefficientImageSup w _ s, coefficientMatrices w _, fun x hx => ?_, fun J => ?_, fun x _ => tau_zero_apply w x, fun x hx ξ ε => ?_,
    fun d => ?_, fun x _ J d => ?_⟩⟩
  · rw [← tau_zero_apply w x]
    exact tau_apply_mem_generated w (mem_small_iff.2 hx) 0
  · refine Submodule.map_le_iff_le_comap.2 (generated_le_of_tau_apply_mem w fun x hx => tau_mem_of_translation_mem w fun ε => ?_)
    refine tau_mem_of_translation_mem w (fun ε' => ?_) J
    rw [translation_comp_of_compatible w (hSmallSubset x hx)]
    exact translation_mem_of_tau_mem w (tau_apply_mem_generated w hx) _
  · rw [← translation_eq_sum_tau]
    exact generated_le_of_tau_apply_mem w (fun x hx => tau_mem_of_translation_mem w (translation_mem_compatible w (hSmallSubset x hx))) hx ξ ε
  · refine Submodule.map_le_iff_le_comap.2 (generated_le_of_tau_apply_mem w fun x hx J => ?_)
    rw [Submodule.mem_comap, degree_projection_tau_apply]
    exact tau_apply_mem_generated w (mem_small_iff.2 fun I hI => by rw [mem_small_iff.1 hx I hI, map_zero]) J
  · rw [degree_projection_tau_apply]
    congr 1
    funext I
    rw [degree_matrix_apply]
    congr 3
    ext h
    refine forall_congr' fun β => ?_
    rw [Pi.add_apply]
    omega

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
