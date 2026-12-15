/- Reading edition
Defines coefficient vectors of polynomials times a fixed vector and shows that membership
in vertex subspaces persists after multiplying by linear forms and their powers and
products.
-/

module
public import P.AuxiliaryBounds.J.JointVertexSubspaceDimension
public import P.ZeroEstimates.L.LinearFactorProductsAndSlotIndependence

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field.ExpansionMatrix.SylvesterBlock
open AuxiliaryTheory Polynomial
open ZeroEstimates.SlotMatrix (coeff_zero_linearPoly_mul coeff_succ_linearPoly_mul natDegree_linearPoly_pow_le natDegree_prod_linearPoly_pow_le)

section Vec
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L}

def coeffVector6 (e : ℕ) (Q : L[X]) (y : h.W.M.W) : Fin e → h.W.M.W := fun r => Q.coeff r • y

theorem coeffVector_linear_mul (p : L × L) {Q : L[X]} {e : ℕ} (hQ : Q.natDegree < e) (y : h.W.M.W) :
    coeffVector6 (e + 1) (linearPoly p * Q) y = act2 h.W.M.W (LocalModels.shiftMatrix p.1 p.2 e) (coeffVector6 e Q y) := by
  funext ⟨r, hr⟩
  rw [shift_matrix_action_apply]
  rcases r with _ | r
  · have he : 0 < e := by omega
    simp [coeffVector6, mul_smul, linearPoly, he]
  · by_cases hr1 : r + 1 < e
    · simp [coeffVector6, coeff_succ_linearPoly_mul, add_smul, mul_smul, hr1]
    · simp [coeffVector6, coeff_succ_linearPoly_mul, mul_smul, hr1,
        coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < r + 1)]

theorem coeffVector_one (y : h.W.M.W) : coeffVector6 1 (1 : L[X]) y = fun _ => y := by
  funext r
  fin_cases r
  simp [coeffVector6]

variable {k : ℕ} (E : h.ExpansionData k) (w : Fin k)

theorem coeffVector_mem_congr {e₁ e₂ : ℕ} (hee : e₁ = e₂) {Q : L[X]} {y : h.W.M.W} {b : ℤ} :
    coeffVector6 e₁ Q y ∈ (vertexSymPowSub E w b e₁).1 ↔ coeffVector6 e₂ Q y ∈ (vertexSymPowSub E w b e₂).1 := by
  subst hee
  rfl

theorem coeffVector_one_mem {y : h.W.M.W} {a : ℤ} (hy : (fun _ : Unit => y) ∈ ((E.z w).step (a : ℝ)).1) :
    coeffVector6 1 (1 : L[X]) y ∈ (vertexSymPowSub E w a 1).1 := by
  rw [coeffVector_one, vertexSymPowSub, symPow_one_eq_one, SubmoduleModel.Sub.map_one2, LocalModels.mem_sigmaTensor_iff]
  intro j
  fin_cases j
  simpa using hy

theorem coeffVector_linear_mul_mem {e : ℕ} {Q : L[X]} (hQ : Q.natDegree < e) {y : h.W.M.W} {b : ℤ}
    (hx : coeffVector6 e Q y ∈ (vertexSymPowSub E w b e).1) (p : L × L) :
    coeffVector6 (e + 1) (linearPoly p * Q) y ∈ (vertexSymPowSub E w b (e + 1)).1 := by
  rw [coeffVector_linear_mul p hQ]
  exact SubmoduleModel.Sub.le_iff_pointwise.1 (map_shiftMatrix_vertexSymPowSub_le E w b e p.1 p.2) (SubmoduleModel.Sub.mem_map2.2 ⟨_, hx, rfl⟩)

theorem coeffVector_first_mul_mem_succ {e : ℕ} {Q : L[X]} (hQ : Q.natDegree < e) {y : h.W.M.W} {b : ℤ}
    (hx : coeffVector6 e Q y ∈ (vertexSymPowSub E w b e).1) :
    coeffVector6 (e + 1) (linearPoly (E.g w 0 0, E.g w 0 1) * Q) y ∈ (vertexSymPowSub E w (b + 1) (e + 1)).1 := by
  rw [coeffVector_linear_mul _ hQ]
  rw [← comap_shiftMatrix_vertexSymPowSub E w b e] at hx
  exact SubmoduleModel.Sub.mem_comap2.1 hx

theorem coeffVector_pow_mul_mem {e : ℕ} {Q : L[X]} (hQ : Q.natDegree < e) {y : h.W.M.W} {b : ℤ}
    (hx : coeffVector6 e Q y ∈ (vertexSymPowSub E w b e).1) (p : L × L) (j : ℕ) :
    coeffVector6 (e + j) (linearPoly p ^ j * Q) y ∈ (vertexSymPowSub E w b (e + j)).1 := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    have hd : (linearPoly p ^ j * Q).natDegree < e + j :=
      (natDegree_mul_le.trans (Nat.add_le_add (natDegree_linearPoly_pow_le p j) le_rfl)).trans_lt (by omega)
    rw [pow_succ, mul_comm (linearPoly p ^ j) (linearPoly p), mul_assoc, ← Nat.add_assoc]
    exact coeffVector_linear_mul_mem E w hd ih p

theorem coeffVector_first_pow_mul_mem {e : ℕ} {Q : L[X]} (hQ : Q.natDegree < e) {y : h.W.M.W} {b : ℤ}
    (hx : coeffVector6 e Q y ∈ (vertexSymPowSub E w b e).1) (j : ℕ) :
    coeffVector6 (e + j) (linearPoly (E.g w 0 0, E.g w 0 1) ^ j * Q) y ∈ (vertexSymPowSub E w (b + j) (e + j)).1 := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    have hd : (linearPoly (E.g w 0 0, E.g w 0 1) ^ j * Q).natDegree < e + j :=
      (natDegree_mul_le.trans (Nat.add_le_add (natDegree_linearPoly_pow_le _ j) le_rfl)).trans_lt (by omega)
    rw [pow_succ, mul_comm (linearPoly _ ^ j) (linearPoly _), mul_assoc, ← Nat.add_assoc]
    have := coeffVector_first_mul_mem_succ E w hd ih
    push_cast
    rwa [← add_assoc]

theorem coeffVector_prod_pow_mul_mem {e : ℕ} {Q : L[X]} (hQ : Q.natDegree < e) {y : h.W.M.W} {b : ℤ}
    (hx : coeffVector6 e Q y ∈ (vertexSymPowSub E w b e).1) (S : Finset (Fin k)) (q : Fin k → L × L) (f : Fin k → ℕ) :
    coeffVector6 (e + ∑ u ∈ S, f u) ((∏ u ∈ S, linearPoly (q u) ^ f u) * Q) y ∈ (vertexSymPowSub E w b (e + ∑ u ∈ S, f u)).1 := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, one_mul]
    exact (coeffVector_mem_congr E w (by simp)).2 hx
  | insert a S ha ih =>
    have hd : ((∏ u ∈ S, linearPoly (q u) ^ f u) * Q).natDegree < e + ∑ u ∈ S, f u :=
      (natDegree_mul_le.trans (Nat.add_le_add (natDegree_prod_linearPoly_pow_le S q f) le_rfl)).trans_lt (by omega)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_assoc]
    exact (coeffVector_mem_congr E w (by omega)).1 (coeffVector_pow_mul_mem E w hd ih (q a) (f a))

end Vec

end ZeroEstimates.Field.ExpansionMatrix.SylvesterBlock
