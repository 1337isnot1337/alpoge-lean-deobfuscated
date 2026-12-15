/- Reading edition
Tracks matrix families whose entries are polynomials of bounded total degree, closes them
under constants, differences and products, and encodes a commutation condition by
degree-four polynomial linear equations.
-/

import P.Siegel.T.ThetaDefinabilityImpliesCounting
import P.Siegel.S.SymmetricCoordinatesAndMatrixCalculus

set_option autoImplicit false
noncomputable section
namespace GrowthBounds.C
open Siegel2 Siegel2.AnalyticUniformization Siegel2.Count2 Siegel2.Count2.flagWeightsSatisfy Matrix MvPolynomial Filter Topology
variable {g : ℕ}

def extendedDegree (n : ℕ) (A : Point3 g → Matrix (DoubleFin g) (DoubleFin g) ℂ) : Prop :=
  ∀ i j, ∃ P : MvPolynomial (archimedeanSum g) ℂ, P.totalDegree ≤ n ∧ ∀ z, A z i j = eval z P

theorem extendedDegree.extendedDegree_const (n : ℕ) (A : Matrix (DoubleFin g) (DoubleFin g) ℂ) : extendedDegree n fun _ : Point3 g => A := fun i j => ⟨C (A i j), by simp, by simp⟩

theorem extendedDegree.sub2 {n : ℕ} {A B : Point3 g → Matrix (DoubleFin g) (DoubleFin g) ℂ} (h : extendedDegree n A) (h' : extendedDegree n B) : extendedDegree n fun z => A z - B z :=
  fun i j => by
    obtain ⟨P, a, b⟩ := h i j
    obtain ⟨Q, c, d⟩ := h' i j
    exact ⟨P - Q, (totalDegree_sub _ _).trans (max_le a c), fun z => by simp [b, d]⟩

theorem extendedDegree.mul {n m : ℕ} {A B : Point3 g → Matrix (DoubleFin g) (DoubleFin g) ℂ} (h : extendedDegree n A) (h' : extendedDegree m B) :
    extendedDegree (n + m) fun z => A z * B z := fun i j => by
  choose P a b using h i
  choose Q c d using fun k => h' k j
  exact ⟨∑ k, P k * Q k, totalDegree_finsetSum_le fun k _ => (totalDegree_mul _ _).trans (add_le_add (a k) (c k)),
    fun z => by simp [Matrix.mul_apply, b, d]⟩

theorem polyEntries_degree_one_of_sym : extendedDegree 1 fun z : Point3 g => periodMatrix3 (sym z) := by
  rintro (i | i) (j | j)
  exacts [⟨C ((1 : CoordinateFamily g) i j), by simp, by simp [periodMatrix3]⟩, ⟨-X (stepIndex i j), by simp, by simp [periodMatrix3, sym_apply_eq_coord]⟩,
    ⟨0, by simp, by simp [periodMatrix3]⟩, ⟨0, by simp, by simp [periodMatrix3]⟩]

theorem extendedDegree.residue_zero_iff_exists_nsmul {A Y B : Point3 g → Matrix (DoubleFin g) (DoubleFin g) ℂ} (h1 : extendedDegree 1 A) (h2 : extendedDegree 2 Y) (h3 : extendedDegree 1 B) (k : DoubleFin g × DoubleFin g) :
    ∃ c : TensorIndex2 g → MvPolynomial (archimedeanSum g) ℂ, (∀ e, (c e).totalDegree ≤ 4) ∧
      ∀ d z, (A z * tensorApply2 d (Y z) * B z) k.1 k.2 = ∑ e, d e * eval z (c e) := by
  choose P a b using h1
  choose Q c d using h2
  choose R e f using h3
  refine ⟨fun u => P k.1 u.1.1 * Q u.2.1 u.2.2 * R u.1.2 k.2, fun u => (totalDegree_mul _ _).trans (add_le_add
    ((totalDegree_mul _ _).trans (add_le_add (a _ _) (c _ _))) (e _ _)), fun w z => ?_⟩
  have : ∀ i j, tensorApply2 w (Y z) i j = ∑ q : DoubleFin g × DoubleFin g, w ((i, j), q) * Y z q.1 q.2 := fun _ _ => rfl
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
  simp only [Matrix.mul_apply, this, Finset.mul_sum, Finset.sum_mul, map_mul, ← b, ← d, ← f]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem exists_quartic_equations_for_closure : ∃ c : TensorIndex2 g ⊕ TensorIndex2 g ⊕ TensorIndex2 g → TensorIndex2 g → MvPolynomial (archimedeanSum g) ℂ, (∀ l e, (c l e).totalDegree ≤ 4) ∧
    ∀ d z, (∀ l, ∑ e, d e * eval z (c l e) = 0) ↔ PrimeFieldClosure2 (tensorApply2 d) (periodMatrix3 (sym z)) := by
  have a1 := polyEntries_degree_one_of_sym (g := g)
  have a2 := (extendedDegree.extendedDegree_const 1 1).sub2 a1
  choose hRPos6 d0 h0 using fun k : TensorIndex2 g => a1.residue_zero_iff_exists_nsmul ((extendedDegree.extendedDegree_const 2 (single k.1.1 k.1.2 1)).sub2
    ((a1.mul (extendedDegree.extendedDegree_const 0 (single k.1.1 k.1.2 1))).mul a2)) a2 k.2
  choose liftElem d1 h1 using fun k : TensorIndex2 g => a1.residue_zero_iff_exists_nsmul ((a2.mul (extendedDegree.extendedDegree_const 0 (single k.1.1 k.1.2 1))).mul a1) (extendedDegree.extendedDegree_const 1 1) k.2
  choose hVolumeBound d2 h2 using fun k : TensorIndex2 g => (extendedDegree.extendedDegree_const 1 1).residue_zero_iff_exists_nsmul ((a2.mul (extendedDegree.extendedDegree_const 0 (single k.1.1 k.1.2 1))).mul a1) a2 k.2
  refine ⟨Sum.elim hRPos6 (Sum.elim liftElem hVolumeBound), by rintro (l | l | l); exacts [d0 l, d1 l, d2 l], fun d z => ?_⟩
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, ← h0, ← h1, ← h2, Matrix.mul_one, Matrix.one_mul]
  rw [corner_invariant_iff_offDiagonal_zero _ _ (blockProjector_mul_blockProjector _ _)]
  generalize periodMatrix3 (sym z) = U
  refine ⟨fun h => matrix_induction _ (fun Y Y' a b => ?_) (fun a Y b => ?_) (by simp) fun q =>
    ⟨Matrix.ext fun i j => h.1 (q, i, j), Matrix.ext fun i j => h.2.1 (q, i, j), Matrix.ext fun i j => h.2.2 (q, i, j)⟩,
    fun h => ⟨fun k => congrFun₂ (h _).1 _ _, fun k => congrFun₂ (h _).2.1 _ _, fun k => congrFun₂ (h _).2.2 _ _⟩⟩
  · rw [show Y + Y' - U * (Y + Y') * (1 - U) = (Y - U * Y * (1 - U)) + (Y' - U * Y' * (1 - U)) by noncomm_ring]
    simp only [map_add, mul_add, add_mul, a.1, a.2.1, a.2.2, b.1, b.2.1, b.2.2, add_zero, and_self]
  · simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub, map_smul, b.1, b.2.1, b.2.2, smul_zero, and_self]

end GrowthBounds.C
