/- Reading edition
Uses a dual span covering constant and the positivity of 2M0(2g) to derive the assumed
uniform bound in the period lattice setting.
-/

module
public import P.AbelianHeights.R.ReductionStepStatementsPart2
public import P.AbelianHeights.L.LinearDisjointnessAndTranslation

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2
open Dual
open scoped NNReal ENNReal
open Matrix IntermediateField

public theorem period_lattice_height_bound : ProductFormExistenceStep := by
  intro K hS hP _ g M hM τ he hτ E _ _ x hx hg
  obtain ⟨M₀, pos, hω⟩ := K.dual_span_cover
  have hR : 0 < 2 * M₀ (g + g) := Nat.mul_pos two_pos (pos _)
  have hW := hS g τ hτ
  obtain ⟨Ψ, _, _, x', hx'⟩ := K.dual_height_consequence _ _ hR _ (even_two_mul _) hW
  obtain ⟨φ, y, sp⟩ := hω _ _ hR _ (even_two_mul _) hW Ψ x' hx' (by omega) (dvd_mul_left _ _)
  obtain ⟨Θ, hΘ⟩ := K.dual_joint_assembly g M hM τ he hτ E x hx
  have M' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have M'' : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  let T : (Fin 2 → Fin g → ℂ) ≃ₗ[ℂ] Fin (g + g) → ℂ := (LinearEquiv.finTwoArrow ℂ _).trans
    (((LinearEquiv.sumArrowLequivProdArrow _ _ ℂ ℂ).symm.trans (LinearEquiv.funCongrLeft ℂ ℂ finSumFinEquiv.symm)).trans
      (LinearEquiv.smulOfNeZero ℂ _ _ (inv_ne_zero M')))
  have hT : ∀ z k, T z (finSumFinEquiv k) = (M : ℂ)⁻¹ * Sum.elim (z 0) (z 1) k := fun z k => by
    cases k <;> simp [T, LinearEquiv.smulOfNeZero, LinearEquiv.smulOfUnit, Units.smul_def, -Fin.natAdd_eq_addNat]
  have hp : ∀ (n : Fin (g + g) ⊕ Fin (g + g) → ℤ) k,
      remaining_condition (reindex finSumFinEquiv finSumFinEquiv (fromBlocks τ 0 0 τ)) (fun j => (1 : ℕ) * n j) (finSumFinEquiv k) =
        (M : ℂ)⁻¹ * Sum.elim (remaining_condition τ fun j => M * n (j.map (Fin.castAdd g) (Fin.castAdd g)))
          (remaining_condition τ fun j => M * n (j.map (Fin.natAdd g) (Fin.natAdd g))) k := fun n k => by
    rw [eq_inv_mul_iff_mul_eq₀ M', remaining_condition, remaining_condition, remaining_condition, fromCols_mulVec, fromCols_mulVec, fromCols_mulVec, one_mulVec,
      one_mulVec, one_mulVec]
    cases k <;> simp [mulVec, dotProduct, Fin.sum_univ_add, Finset.mul_sum, mul_add, mul_left_comm,
      -Fin.natAdd_eq_addNat]
  obtain ⟨i, ind, top⟩ := K.dual_joint_count_bound g M hM τ he hτ E x hx Θ (Fin 2) (fun _ => IsComplexStructure τ M) (fun _ => ⊥)
    (fun _ => ⊤) _ _ hR _ T Ψ x' hΘ (fun _ z => ⟨fun ⟨n, e⟩ => ⟨fun j => (M ^ 2 : ℕ) * n j, e.trans (congrArg _
      (funext fun j => by push_cast; field_simp)), AddSubgroup.mem_bot.2 (funext fun j => by
        rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, Pi.zero_apply])⟩, fun ⟨n, e, h⟩ => by
      choose k hk using fun j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun (AddSubgroup.mem_bot.1 h) j)
      exact ⟨k, e.trans (congrArg _ (funext fun j => by rw [hk]; push_cast; field_simp))⟩⟩)
    (fun _ y => ⟨fun _ a ha => (Θ.t a).injective (by rw [← Θ.t_add2, AddSubgroup.mem_bot.1 ha, add_zero]),
      fun _ => ⟨⟨y, trivial⟩, rfl⟩⟩) (even_two_mul _) hW hx' fun z => ⟨fun ⟨n, e⟩ => by
      have q := fun k => mul_left_cancel₀ (inv_ne_zero M') ((hT z k).symm.trans ((congrFun e _).trans (hp n k)))
      exact Fin.forall_fin_two.2 ⟨⟨_, funext fun k => q (.inl k)⟩, ⟨_, funext fun k => q (.inr k)⟩⟩, fun h => by
      obtain ⟨n, e⟩ := h 0
      obtain ⟨n', e'⟩ := h 1
      refine ⟨Sum.elim (Fin.append (n ∘ .inl) (n' ∘ .inl)) (Fin.append (n ∘ .inr) (n' ∘ .inr)), funext fun k => ?_⟩
      obtain ⟨k, rfl⟩ := finSumFinEquiv.surjective k
      rw [hT, hp, e, e']
      congr 3 <;> ext (j | j) <;> simp [-Fin.natAdd_eq_addNat]⟩
  let e : E →ₐ[AlgebraicNumbers3] (⊤ : IntermediateField AlgebraicNumbers3 E) := (topEquiv (F := AlgebraicNumbers3) (E := E)).symm
  have r : ∀ j, Set.range ((i j).comp e) = Set.range (i j) := fun j => topEquiv.symm.surjective.range_comp _
  refine ⟨Ψ, _, _, (i 0).comp e, (i 1).comp e, φ, y, ((hP E E).2 _ _ _).2.1.2
    ⟨linDisjoint_iff_sum_eq_zero2.2 fun n z hz c hc k => ?_, ?_⟩, sp⟩
  · have := Fintype.linearIndependent_iff.1 (ind 0 n (e ∘ z) (hz.map' e.toLinearMap (LinearMap.ker_eq_bot.2 e.injective)))
      (fun k => ⟨i 1 (e (c k)), subset_adjoin _ _ (Set.mem_iUnion₂.2 ⟨1, by decide, _, rfl⟩)⟩) hc k
    simpa using congrArg Subtype.val this
  · rw [r, r, ← top]
    exact congrArg _ (Set.ext fun _ => by simp [Fin.exists_fin_two])

end ArithmeticCore.AbelianHeights2.Semistable2
