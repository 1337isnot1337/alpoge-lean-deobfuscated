/- Reading edition
Extracts a nonsingular integer matrix from a set spanning the rational dual and derives
projection generator bounds controlled by a fast-growing function.
-/

import P.SpecialPoints.T.TwoVarietyUniformityPrerequisites
import P.PureShimura.A.AckermannExplicitConstants

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteCoords.PeriodDomainPowers
open Matrix PureShimura2.L PureShimuraBounds2.K
open PureShimura2.LinearGroup.HeightBoundedSubspaces hiding CutOutInWeight2

theorem exists_nonsingular_matrix_rows2 {n : ℕ} (T : Set (Vec2 n ℤ)) (h : ∀ b : Vec2 n ℚ, (∀ t ∈ T, b ⬝ᵥ matrixCentralizer t = 0) → b = 0) : ∃ A : SquareMatrix n ℤ, (∀ i, A i ∈ T) ∧ A.det ≠ 0 := by
  obtain ⟨s, a, e, i⟩ := exists_linearIndependent ℚ (matrixCentralizer '' T)
  have t : ⊤ ≤ Submodule.span ℚ (Set.range (Subtype.val : s → _)) := top_le_iff.2 (by_contra fun n => by
    obtain ⟨f, hfNeZero, l⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    rw [Subtype.range_val, e] at l
    refine hfNeZero ((Pi.basisFun ℚ _).ext (congrFun (h _ fun t m => Eq.trans ?_ (l (Submodule.subset_span ⟨t, m, rfl⟩)))))
    rw [← congrArg f ((Pi.basisFun ℚ _).sum_repr (matrixCentralizer t)), map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, mul_comm]; rfl)
  let ε := (Pi.basisFun ℚ (Fin n)).indexEquiv (Module.Basis.mk i t)
  choose A m k using fun j => a (ε j).2
  have u : IsUnit ((Int.castRingHom ℚ).mapMatrix (of A)) := linearIndependent_rows_iff_isUnit.1
    ((funext k : (fun j => matrixCentralizer (A j)) = _) ▸ i.comp ε ε.injective : LinearIndependent ℚ fun j => matrixCentralizer (A j))
  exact ⟨of A, m, fun z => ((isUnit_iff_isUnit_det _).1 u).ne_zero (by rw [← RingHom.map_det, z, map_zero])⟩
theorem boundedDenominator_holds2 : PureShimuraBounds2.G.BoundedDenominator := fun D D' E e _ R hR l G x s n => by
  obtain ⟨a, la, ha⟩ := exists_cut_out_exponent_bound hR l
  obtain ⟨S, s1, s2⟩ := ha.cut2 G x s
  have dt : ∀ u v t, LinearGroup.prob e u v ⬝ᵥ matrixCentralizer t = u ⬝ᵥ matrixCentralizer (t ∘ e ∘ .inl) + v ⬝ᵥ matrixCentralizer (t ∘ e ∘ .inr) := fun u v t =>
    (comp_equiv_symm_dotProduct ..).trans (Fintype.sum_sum_type _)
  obtain ⟨A, a1, a2⟩ := exists_nonsingular_matrix_rows2 ((· ∘ e ∘ .inr) '' S) fun v h => n v ((s2 _).2 fun t m => by
    rw [dt, zero_dotProduct, zero_add]; exact h _ ⟨t, m, rfl⟩)
  refine ⟨A.det.natAbs, Int.natAbs_pos.2 a2, ?_, fun u v m => ?_⟩
  · have d := det_le (A := A) (abv := AbsoluteValue.abs) (x := (((x + 2) ^ a : ℕ) : ℤ)) fun i j => by
      obtain ⟨t, m, r⟩ := a1 i
      rw [← r]
      exact s1 t m _
    rw [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul, ← Int.natCast_natAbs] at d
    have c := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_fin] at c
    have : levelPowerOperator (ackScale 0 (size_bound_mono_ack hR)) D'.n 0 := ⟨le_trans (by omega) (lt_ack_right 6 R).le⟩
    have : levelPowerOperator (ackScale 0 (size_bound_mono_ack hR)) a 0 := ⟨la⟩
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega) ((le_affineLineGrading_of_le _ (D'.n.factorial + a * D'.n) 99).trans (iterate_le_ack_nine hR)))
    rw [pow_add, pow_mul]
    exact le_trans (by exact_mod_cast d) (Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le)
  choose r hr using fun i => show ∃ r : ℤ, v ⬝ᵥ matrixCentralizer (A i) = r by
    obtain ⟨t, p, r⟩ := a1 i
    rw [← r]
    exact ⟨-(u ⬝ᵥ t ∘ e ∘ .inl), (eq_neg_of_add_eq_zero_right ((dt ..).symm.trans ((s2 _).1 m t p))).trans (by simp [dotProduct, matrixCentralizer])⟩
  have q := congrArg (fun B => (Int.castRingHom ℚ).mapMatrix B *ᵥ v) (adjugate_mul A)
  simp only [map_mul, map_zsmul, map_one, ← mulVec_mulVec, smul_mulVec, one_mulVec] at q
  rw [show (Int.castRingHom ℚ).mapMatrix A *ᵥ v = matrixCentralizer r from funext fun i => (dotProduct_comm ..).trans (hr i)] at q
  refine ⟨A.det.sign • A.adjugate *ᵥ r, ?_⟩
  rw [← Int.cast_natCast, ← Int.sign_mul_self_eq_natAbs, Int.cast_smul_eq_zsmul, mul_smul, ← q]
  exact funext fun i => by simp [matrixCentralizer, mulVec, dotProduct]

end PureShimura2.FiniteCoords.PeriodDomainPowers
