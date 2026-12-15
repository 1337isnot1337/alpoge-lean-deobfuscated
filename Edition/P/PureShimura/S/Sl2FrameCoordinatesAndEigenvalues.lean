/- Reading edition
Studies orthogonal sl2 frames at a domain point, computing adjoint actions of their
coordinate vectors and showing signed sums satisfy a cubic relation with half-integer
eigenvalues.
-/

import P.PureShimura.S.Sl2FrameExponentialCoordinates
import P.PureShimura.S.Sl2WeightIntegrality
import P.PureShimura.L.LieLatticeHodgeSpecifications

set_option autoImplicit false
noncomputable section
namespace PureShimura2.L
open Matrix Finset
variable {n : ℕ} {L : LieLattice2 n} {y b v : Fin n → ℝ} {ι : Type} [Fintype ι] {e : ι → Fin n → ℝ}

theorem mem_pp_iff : b ∈ Lie.pp L y ↔ weightAt L y b := by
  rw [isOdd_iff_ad_sq, Lie.pp, LinearMap.mem_ker, mulVecLin_apply, add_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, add_comm,
    add_eq_zero_iff_eq_neg]
theorem Package.reindex9 {κ : Type} [Fintype κ] (o : Package L y e) (σ : κ ≃ ι) : Package L y (e ∘ σ) :=
  ⟨fun i j => ⟨(o.stabilizer_proj_eq_of_cond_indep _ _).1, fun d => (o.stabilizer_proj_eq_of_cond_indep _ _).2 (σ.injective.ne d)⟩, fun i => by
    have := o.combined_hypotheses (σ i)
    rwa [← σ.sum_comp] at this, fun i => o.sl2 _⟩
theorem diagonalEqualizer_single [DecidableEq ι] (i : ι) : diagonalEqualizer L y e (Pi.single i 1) = realPeriodCoords L y (e i) := by
  rw [diagonalEqualizer, sum_eq_single i (fun j _ d => by rw [Pi.single_eq_of_ne d, zero_smul]) (by simp), Pi.single_eq_same, one_smul]
variable (h : y ∈ periodPoints2 L) (o : Package L y e)
include h o
theorem Package.ad_coord_apply_self (i : ι) : ad L ℝ (realPeriodCoords L y (e i)) *ᵥ twistMatrix L y *ᵥ e i = -(twistMatrix L y *ᵥ e i) :=
  ((isOdd_realPeriodCoords h _).norm_charpoly_root_le h ((o.pre_finiteness_statement_holds i).trans (one_smul ℝ _).symm)).trans (neg_one_smul _ _)
theorem Package.ad_coord_apply_of_ne {i j : ι} (d : i ≠ j) : ad L ℝ (realPeriodCoords L y (e i)) *ᵥ twistMatrix L y *ᵥ e j = 0 :=
  ((isOdd_realPeriodCoords h _).norm_charpoly_root_le h ((o.finiteness_statement_holds d).trans (zero_smul ℝ _).symm)).trans (by rw [neg_zero, zero_smul])
theorem Package.ad_coord_apply_base (i : ι) : ad L ℝ (realPeriodCoords L y (e i)) *ᵥ y = e i - twistMatrix L y *ᵥ e i := by
  classical
  have := o.projective_height_properties h (Pi.single i 1)
  rw [diagonalEqualizer_single, zero_smul, hyPos, mulVec_sub, sub_eq_zero, mulVec_sum] at this
  rw [this, sum_eq_single i (fun j _ d => by rw [mulVec_add, o.finiteness_statement_holds d.symm, o.ad_coord_apply_of_ne h d.symm, add_zero]) (by simp),
    mulVec_add, o.pre_finiteness_statement_holds, o.ad_coord_apply_self h, sub_eq_add_neg]
theorem Package.two_mul_eigenvalue_int {ε : ι → ℝ} (t : ∀ i, ε i = 1 ∨ ε i = -1) {m : ℝ} (k : ad L ℝ (diagonalEqualizer L y e ε) *ᵥ v = m • v) (d : v ≠ 0) :
    ∃ z : ℤ, 2 * m = z := by
  classical
  let u : ι → Fin n → ℝ := fun i => if ε i = 1 then e i else twistMatrix L y *ᵥ e i
  let w : ι → Fin n → ℝ := fun i => if ε i = 1 then twistMatrix L y *ᵥ e i else e i
  have hDisjoint := disjoint_filter_filter_not univ univ fun i => ε i = 1
  refine (weight_bound_of_nilpotent (L := L) (e := ∑ i, u i) (f := ∑ i, w i) (k := -(2 : ℝ)⁻¹ • diagonalEqualizer L y e ε) ?_ ?_ ?_ ?_ ?_ d ?_).2.1
  · rw [ad_sum_mulVec_sum_diag fun i j d => ?_, diagonalEqualizer, smul_sum]
    · refine sum_congr rfl fun i _ => ?_
      simp only [u, w, realPeriodCoords]
      split_ifs with a
      · rw [a]; module
      · rw [(t i).resolve_left a, ad_mul_vec_antisymm]; module
    · simp only [u, w]
      split_ifs
      exacts [(o.stabilizer_proj_eq_of_cond_indep i j).2 d, (o.stabilizer_proj_eq_of_cond_indep i j).1, by rw [← (isAut_involution h.1).monoElt, (o.stabilizer_proj_eq_of_cond_indep i j).1, mulVec_zero],
        by rw [ad_mul_vec_antisymm, (o.stabilizer_proj_eq_of_cond_indep j i).2 d.symm, neg_zero]]
  · rw [ad_smul, smul_mulVec, mulVec_sum, smul_sum, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [w]
    split_ifs with a
    · rw [o.basisThreePointLimit h, a]; module
    · rw [o.ad_diagonal_mulVec_basis, (t i).resolve_left a]; module
  · rw [sum_ite, add_comm]; exact o.empty2 h _ _ hDisjoint.symm
  · rw [ad_smul, smul_mulVec, mulVec_sum, smul_sum, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [u]
    split_ifs with a
    · rw [o.ad_diagonal_mulVec_basis, a]; module
    · rw [o.basisThreePointLimit h, (t i).resolve_left a]; module
  · rw [sum_ite]; exact o.empty2 h _ _ hDisjoint
  · rw [ad_smul, smul_mulVec, k]; module
theorem Package.ad_cubic_relation {ε : ι → ℝ} (t : ∀ i, ε i = 1 ∨ ε i = -1) : ad L ℝ (diagonalEqualizer L y e ε) * (ad L ℝ (diagonalEqualizer L y e ε) ^ 2 - 1) *
    ((4 : ℝ) • ad L ℝ (diagonalEqualizer L y e ε) ^ 2 - 1) = 0 := by
  obtain ⟨c⟩ := nonempty_of_posDef_selfAdjoint (hodgeMetric_posDef2 h) ((diagonal_sum_anti_fixed (e := e) h ε).sym h)
  have := c.ext (id * (id ^ 2 - 1) * ((4 : ℝ) • id ^ 2 - 1)) 0 fun m q => by
    obtain ⟨v, d, k⟩ := c.norm_charpoly_root_le m q
    have t' : ∀ i, |ε i| ≤ 1 := fun i => by rcases t i with a | a <;> simp [a]
    obtain ⟨z, hz⟩ := o.two_mul_eigenvalue_int h t k d
    have hzLeTwo : z ≤ 2 := by exact_mod_cast (by linarith [o.le h ε zero_le_one t' k d] : (z : ℝ) ≤ 2)
    have hNegTwoLe : -2 ≤ z := by exact_mod_cast (by linarith [o.upperTail h ε zero_le_one t' k d] : -2 ≤ (z : ℝ))
    show m * (m ^ 2 - 1) * (4 * m ^ 2 - 1) = 0
    rw [show m = z / 2 by linarith]
    interval_cases z <;> norm_num
  simpa only [map_mul, map_sub, map_pow, map_smul, map_one, map_zero, c.id] using this
omit h o

theorem analytic_frame_coordinates_exist : Lie.AnalyticFrameCoordinates := by
  intro n L y h b hb
  have p := mem_pp_iff.1 hb
  obtain ⟨c⟩ := nonempty_of_posDef_selfAdjoint (hodgeMetric_posDef2 h) (p.sym h)
  obtain ⟨T, t1, o, t2⟩ := spec h p c
  replace o := o.reindex9 T.equivFin.symm
  rw [← T.equivFin.symm.sum_comp] at t2
  have hMemT := fun a => t1 _ (T.equivFin.symm a).2
  generalize hτ : (fun a => (T.equivFin.symm a).1) = τ
  replace hτ := congrFun hτ
  simp only [Function.comp_def, hτ] at o t2 hMemT
  have he := fun a => c.mulVec_proj_eigen (τ a) y
  refine ⟨_, τ, fun a => realPeriodCoords L y (c.E (τ a) *ᵥ y), ⟨t2, fun a => ⟨(hMemT a).1, fun z => (hMemT a).2 ?_, mem_pp_iff.2 (isOdd_realPeriodCoords h _), ?_⟩,
    fun a a' d => ⟨?_, ?_⟩, fun ε => ?_⟩, ⟨fun m a => ?_, fun m => ⟨hb, ?_⟩⟩, fun U s hU m a => ?_⟩
  · rw [← o.pre_finiteness_statement_holds a, z, ad_zero, zero_mulVec]
  · rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, o.ad_coord_apply_base h, mulVec_sub, o.pre_finiteness_statement_holds, o.ad_coord_apply_self h, mulVec_sub, mulVec_neg, o.pre_finiteness_statement_holds,
      o.ad_coord_apply_self h, neg_neg]
  · have := o.logHeight2 h (Pi.single a 1) (Pi.single a' 1)
    rwa [diagonalEqualizer_single, diagonalEqualizer_single] at this
  · rw [Lie.monoElt, Lie.monoElt, o.ad_coord_apply_base h, mulVec_sub, o.finiteness_statement_holds d, o.ad_coord_apply_of_ne h d, sub_self]
  · have := o.ad_cubic_relation h (ε := fun a => ((ε a : ℤ) : ℝ)) fun a => by rcases Int.units_eq_one_or (ε a) with q | q <;> simp [q]
    simpa only [diagonalEqualizer, Int.cast_smul_eq_zsmul, Units.smul_def] using this
  · have := eigenvalue_pos_of_posDef_mul (hodgeMetric_posDef2 h) m.2 (a := 1 - τ a * τ a) (by
      rw [sub_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, he, mulVec_smul, he, smul_smul, sub_smul, one_smul]) (hMemT a).2
    nlinarith [(hMemT a).1]
  · have := c.pos (1 - id ^ 2) fun a q => by
      obtain ⟨v, d, k⟩ := c.norm_charpoly_root_le a q
      replace k := (congrArg (ad L ℝ · *ᵥ v) t2).symm.trans k
      have n1 : ‖τ‖ < 1 := (pi_norm_lt_iff one_pos).2 fun i => (abs_of_pos (hMemT i).1).trans_lt (m i)
      have hUpper := o.le h τ (norm_nonneg τ) (norm_le_pi_norm τ) k d
      have hLower := o.upperTail h τ (norm_nonneg τ) (norm_le_pi_norm τ) k d
      show 0 < 1 - a ^ 2
      nlinarith
    rwa [map_sub, map_one, map_pow, c.id] at this
  · have cm : c.E (τ a) * ad L ℝ b = ad L ℝ b * c.E (τ a) := by
      have := (Commute.all (fun x => by classical exact if x = τ a then (1 : ℝ) else 0) id).map c.F
      rwa [c.id] at this
    have e1 : c.E (τ a) *ᵥ y ∈ U := by
      rw [← U.smul_mem_iff (hMemT a).1.ne', ← he, mulVec_mulVec, ← cm, ← mulVec_mulVec, ad_mul_vec_antisymm]
      exact c.diagonal_equalizer_stable (s b m) _ _ (neg_mem (hU b m))
    refine U.smul_mem _ (s _ e1 _ ?_)
    rw [twistMatrix, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
    exact add_mem e1 (U.smul_mem _ (hU _ (hU _ e1)))

end PureShimura2.L
