/- Reading edition
Uses a finite classification of group elements modulo a fixed subgroup to build bounded
matrix models, choosing a class function and an explicit power bound.
-/

import P.SpecialPoints.Q.QuantitativeReductionStatements
import P.SpecialPoints.A.AckermannIterationArithmetic
import P.PureShimura.M.MonomialRepresentativesOfWeylElements

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.QuantitativeReduction.BoundedMatrixModels
open Matrix PureShimura2 PureShimura2.LatticeModel PureShimura2.FiniteGrowthAlgebra PureShimura2.L
open PureShimura2.Lie (isAutomorphismMatrix)

theorem weightLevelSet (hkLe3 : Wiring2) {n l : ℕ} {H : Transfer4.WeightedLieData n l} (σ : Std H) : ∃ f : SquareMatrix n ℂ → Fin n → Fin n,
    ∀ g g', isAutomorphismMatrix H.L g → isAutomorphismMatrix H.L g' → f g = f g' → g * g'⁻¹ ∈ G H ⊤ ⊤ := by
  obtain ⟨_, -, nb, -⟩ := hkLe3 n l H σ
  obtain ⟨c1, -, h1⟩ := σ.std_properties
  obtain ⟨c2, h2⟩ := exists_controlAssignment_of_factorial_unit (H := H)
  have u : ∀ c : ℕ, IsUnit (c.factorial : ℂ) := fun c => (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit
  obtain ⟨γ, δ⟩ := h1 c1 le_rfl ℂ (u _)
  have a : ∀ g : SquareMatrix n ℂ, ∃ f : Fin n → Fin n, isAutomorphismMatrix H.L g → ∃ (w : SecondAuxIndex.IntLatticeAut l) (s s' : SquareMatrix n ℂ), (∀ b, H.wt (f b) = w (H.wt b)) ∧
      MatchedBasic H w s s' ∧ s' * g ∈ G H ⊤ ⊤ := fun g => by
    refine (em (isAutomorphismMatrix H.L g)).elim (fun h => ?_) fun h => ⟨id, fun a => (h a).elim⟩
    obtain ⟨g', e⟩ := h.1.exists_right_inv
    obtain ⟨w, hWSpec, s, s', s1, s2⟩ := γ.exists_weyl_representative_of_homogeneous δ (h2 c2 le_rfl ℂ (u _)) h.2 e
    choose f hf using hWSpec.1
    exact ⟨f, fun _ => ⟨w, s, s', hf, s1, s2⟩⟩
  choose f hf using a
  refine ⟨f, fun g g' h h' e => ?_⟩
  obtain ⟨w, s, s', p, q, r⟩ := hf g h
  obtain ⟨v, t, t', p', q', r'⟩ := hf g' h'
  obtain rfl : w = v := σ.weight_equiv_ext fun b => (p b).symm.trans (e ▸ p' b)
  obtain ⟨rfl, rfl⟩ := MatchedBasic.model_hom_ext_of_projection δ (fun b => ⟨_, p b⟩) q q'
  obtain ⟨k, hKMem, hKSpec, -⟩ := γ.G_le_units r'
  have := (nb s ⟨IsUnit.of_mul_eq_one _ q.inv, q.hm⟩).2 _ (mul_mem r hKMem)
  rwa [inv_eq_right_inv q.inv, ← mul_assoc, ← mul_assoc, q.inv, one_mul, mul_assoc,
    ← inv_eq_right_inv (show g' * (k * s') = 1 by rw [← mul_assoc, mul_eq_one_comm, ← mul_assoc, hKSpec])] at this
theorem bounded_models_of_finite_index (hkLe3 : Wiring2) : WiringBound := fun n l H σ R b s => by
  obtain ⟨f, hf⟩ := weightLevelSet hkLe3 σ
  obtain ⟨_, -, nb, -⟩ := hkLe3 n l H σ
  refine ⟨(n ^ n).factorial, Setup6.up (Setup6.toPoint2 b (Setup6.scale2 (j := 0) b s.1 s.1)), Nat.factorial_pos _, fun g h => ⟨?_, (nb g h).2⟩,
    fun g => (finFunctionFinEquiv (f g)).castLE (Nat.self_le_factorial _), fun g g' h h' e =>
      hf g g' h h' (finFunctionFinEquiv.injective (Fin.castLE_injective _ e))⟩
  have scale2 : ∀ i, isAutomorphismMatrix H.L (g ^ i) := fun i => ⟨h.1.pow i, i.rec ((pow_zero g).symm ▸ limMatrix_const_one) fun i a => (pow_succ g i).symm ▸ harm.mul a h.2⟩
  have k : ∀ i j, i < j → j ≤ n ^ n → f (g ^ j) = f (g ^ i) → g ^ (n ^ n).factorial ∈ G H ⊤ ⊤ := fun i j lt le e => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' lt.le
    have := hf _ _ (scale2 _) (scale2 _) e
    rw [pow_add, mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 (scale2 i).1)] at this
    obtain ⟨c, hc⟩ := Nat.dvd_factorial (m := d) (n := n ^ n) (by omega) (by omega)
    rw [hc, pow_mul]
    exact pow_mem this c
  obtain ⟨i, j, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (n ^ n + 1) => f (g ^ i.1)) (by simp)
  exact ne.lt_or_gt.elim (fun a => k i j a j.is_le e.symm) fun a => k j i a i.is_le e

end PureShimuraBounds2.QuantitativeReduction.BoundedMatrixModels
