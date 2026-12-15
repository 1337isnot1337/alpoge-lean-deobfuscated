/- Reading edition
Restricts tangent equations to dependent coordinates and characterises uniqueness by a
nonzero Jacobian determinant to transfer regularity against specialisation.
-/

module
public import P.Vojta.E.EffectiveFieldReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Field
open MvPolynomial

namespace JacobianStatement

variable {ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)

def dependentJacobianDet2 (ρ : ι → MvPolynomial ι ℤ) : MvPolynomial ι ℤ :=
  (Matrix.of fun i l : {i // i ∉ T} => pderiv l.1 (ρ i.1)).det

theorem aeval_jacobian_eq_det {F : Type} [Field F] (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) :
    aeval x (dependentJacobianDet2 T ρ) =
      (Matrix.of fun i l : {i // i ∉ T} => aeval x (pderiv l.1 (ρ i.1))).det := by
  rw [dependentJacobianDet2, AlgHom.map_det]
  rfl

theorem sum_eq_sum_compl_of_zero_on {F : Type} [Field F] (v a : ι → F) (hWitness : ∀ l ∈ T, v l = 0) :
    ∑ l, v l * a l = ∑ l : {l // l ∉ T}, v l.1 * a l.1 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T) fun l => v l * a l]
  simp [hWitness _ (Subtype.prop _)]

theorem tangent_unique_iff_jacobian_ne_zero {F : Type} [Field F] (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) :
    (∀ v : ι → F, (∀ l ∈ T, v l = 0) → (∀ i ∉ T, ∑ l, v l * aeval x (pderiv l (ρ i)) = 0) → v = 0) ↔
      aeval x (dependentJacobianDet2 T ρ) ≠ 0 := by
  rw [aeval_jacobian_eq_det]
  set M := Matrix.of fun i l : {i // i ∉ T} => aeval x (pderiv l.1 (ρ i.1)) with hM
  constructor
  · intro h hDetNeZero34
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hDetNeZero34
    let v : ι → F := fun l => if hl : l ∈ T then 0 else u ⟨l, hl⟩
    have hVanish83 : ∀ l ∈ T, v l = 0 := fun l hl => by simp [v, hl]
    have hWitness := h v hVanish83 fun i hi => by
      rw [sum_eq_sum_compl_of_zero_on T v _ hVanish83]
      have := congrFun hu ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, hM, Matrix.of_apply, Pi.zero_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [v, l.2, mul_comm]
    apply hu0
    funext l
    have := congrFun hWitness l.1
    simpa [v, l.2] using this
  · intro hDetNeZero34 v hVanish83 hWitness
    have hu : M.mulVec (fun l : {l // l ∉ T} => v l.1) = 0 := by
      funext i
      have := hWitness i.1 i.2
      rw [sum_eq_sum_compl_of_zero_on T v _ hVanish83] at this
      simp only [Matrix.mulVec, dotProduct, hM, Matrix.of_apply, Pi.zero_apply]
      rw [← this]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    have hu0 := Matrix.eq_zero_of_mulVec_eq_zero hDetNeZero34 hu
    funext l
    by_cases hl : l ∈ T
    · exact hVanish83 l hl
    · simpa using congrFun hu0 ⟨l, hl⟩

end JacobianStatement

open JacobianStatement in
theorem regularity_of_specialisation : JacobianStatement := by
  intro ι K F _ _ _ T ρ w x hwx hw hx
  classical
  refine ⟨hw, (tangent_unique_iff_jacobian_ne_zero T ρ w).mpr fun h => ?_⟩
  exact (tangent_unique_iff_jacobian_ne_zero T ρ x).mp hx.2 (hwx _ h)

end ArithmeticCore.V.Vojta.Field
