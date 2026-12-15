/- Reading edition
Uses an orthogonal sl2-type frame to build diagonal elements, decompose the basepoint, and
bound eigenvalues. Shows that exponentials of anti-fixed elements move period points and
translate injectively.
-/

import P.PureShimura.C.CartanInvolutionSl2Decomposition

set_option autoImplicit false
noncomputable section
namespace PureShimura2.L
open Matrix Finset
open NormedSpace (exp)
variable {n : ℕ} {L : LieLattice2 n} {y y' z Y Y' b v : Fin n → ℝ} {m μ : ℝ} {ι : Type} [Fintype ι] {e : ι → Fin n → ℝ}

variable (L) in
def diagonalEqualizer (y : Fin n → ℝ) (e : ι → Fin n → ℝ) (τ : ι → ℝ) : Fin n → ℝ := ∑ i, τ i • realPeriodCoords L y (e i)
variable (L) in
def hyPos (y : Fin n → ℝ) (e : ι → Fin n → ℝ) : Fin n → ℝ := y - ∑ j, (e j + twistMatrix L y *ᵥ e j)
theorem Package.pre_finiteness_statement_holds (o : Package L y e) (i : ι) : ad L ℝ (realPeriodCoords L y (e i)) *ᵥ e i = e i := by
  rw [realPeriodCoords, ad_smul, smul_mulVec, o.sl2]; module
theorem Package.finiteness_statement_holds (o : Package L y e) {i j : ι} (d : i ≠ j) : ad L ℝ (realPeriodCoords L y (e i)) *ᵥ e j = 0 := by
  rw [realPeriodCoords, ad_smul, smul_mulVec, ad_bracket_eq_commutator, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, (o.stabilizer_proj_eq_of_cond_indep i j).1, ad_mul_vec_antisymm _ (e j),
    (o.stabilizer_proj_eq_of_cond_indep j i).2 d.symm]
  simp
theorem Package.ad_diagonal_mulVec_basis (o : Package L y e) (τ : ι → ℝ) (j : ι) : ad L ℝ (diagonalEqualizer L y e τ) *ᵥ e j = τ j • e j := by
  rw [diagonalEqualizer, ad_sum, sum_mulVec, sum_eq_single j (fun i _ d => by rw [ad_smul, smul_mulVec, o.finiteness_statement_holds d, smul_zero]) (by simp), ad_smul,
    smul_mulVec, o.pre_finiteness_statement_holds]
variable (h : y ∈ periodPoints2 L)
include h
theorem diagonal_sum_anti_fixed (τ : ι → ℝ) : weightAt L y (diagonalEqualizer L y e τ) := by
  rw [weightAt, diagonalEqualizer, mulVec_sum, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by rw [mulVec_smul, isOdd_realPeriodCoords h, smul_neg]
theorem involution_fixes_remainder : twistMatrix L y *ᵥ hyPos L y e = hyPos L y e := by
  simp only [hyPos, mulVec_sub, involution_mulVec_self, mulVec_sum, mulVec_add, encoding_of_combined_input h, add_comm]
namespace Package
variable (o : Package L y e) (τ : ι → ℝ)
include o
theorem basisThreePointLimit (j : ι) : ad L ℝ (diagonalEqualizer L y e τ) *ᵥ twistMatrix L y *ᵥ e j = -τ j • twistMatrix L y *ᵥ e j := (diagonal_sum_anti_fixed h τ).norm_charpoly_root_le h (o.ad_diagonal_mulVec_basis τ j)
theorem conditional_main (i : ι) : ad L ℝ (hyPos L y e) *ᵥ twistMatrix L y *ᵥ e i = 0 := by
  rw [← involution_fixes_remainder h, ← (isAut_involution h.1).monoElt, show ad L ℝ (hyPos L y e) *ᵥ e i = 0 from o.combined_hypotheses i, mulVec_zero]
theorem projective_height_properties : ad L ℝ (diagonalEqualizer L y e τ) *ᵥ hyPos L y e = (0 : ℝ) • hyPos L y e := by
  rw [ad_mul_vec_antisymm, diagonalEqualizer, mulVec_sum, sum_eq_zero, neg_zero, zero_smul]
  intro i _
  rw [realPeriodCoords, mulVec_smul, mulVec_smul, base_scale_input, o.conditional_main h, show ad L ℝ (hyPos L y e) *ᵥ e i = 0 from o.combined_hypotheses i, ad_zero]
  simp
theorem logHeight2 (τ' : ι → ℝ) : ad L ℝ (diagonalEqualizer L y e τ) *ᵥ diagonalEqualizer L y e τ' = 0 := by
  nth_rw 2 [diagonalEqualizer]
  rw [mulVec_sum]
  exact sum_eq_zero fun i _ => by rw [realPeriodCoords, mulVec_smul, mulVec_smul, ad_bracket_eigen_add (o.ad_diagonal_mulVec_basis τ i) (o.basisThreePointLimit h τ i)]; simp
theorem map_mem2 (c : RestIndex (extendModuli L y) (ad L ℝ (diagonalEqualizer L y e τ))) (f : ℝ → ℝ) :
    c.F f *ᵥ y = f 0 • hyPos L y e + ∑ i, (f (τ i) • e i + f (-τ i) • twistMatrix L y *ᵥ e i) := by
  rw [← c.map_mem2 (o.projective_height_properties h τ), hyPos, mulVec_sub, mulVec_sum]
  simp only [mulVec_add, c.map_mem2 (o.ad_diagonal_mulVec_basis τ _), c.map_mem2 (o.basisThreePointLimit h τ _), sub_add_cancel]
theorem le (z : 0 ≤ μ) (t : ∀ i, |τ i| ≤ μ) (k : ad L ℝ (diagonalEqualizer L y e τ) *ᵥ v = m • v) (d : v ≠ 0) : m ≤ μ :=
  (diagonal_sum_anti_fixed h τ).le h z (Set.mem_of_eq_of_mem (sub_add_cancel y _).symm (add_mem
    (Submodule.subset_span ⟨0, neg_nonpos.2 z, o.projective_height_properties h τ⟩) (sum_mem fun i _ => add_mem
      (Submodule.subset_span ⟨_, (abs_le.1 (t i)).1, o.ad_diagonal_mulVec_basis τ i⟩)
      (Submodule.subset_span ⟨_, neg_le_neg (abs_le.1 (t i)).2, o.basisThreePointLimit h τ i⟩)))) k d
theorem upperTail (z : 0 ≤ μ) (t : ∀ i, |τ i| ≤ μ) (k : ad L ℝ (diagonalEqualizer L y e τ) *ᵥ v = m • v) (d : v ≠ 0) : -m ≤ μ :=
  o.le h τ z t ((diagonal_sum_anti_fixed h τ).norm_charpoly_root_le h k) fun q => d (by rw [← encoding_of_combined_input h v, q, mulVec_zero])
theorem nil' (t : ∀ i, |τ i| ≤ 1) (k : ad L ℝ (diagonalEqualizer L y e τ) *ᵥ v = (1 : ℝ) • v) : ad L ℝ v ^ 3 = 0 := by
  obtain ⟨c⟩ := nonempty_of_posDef_selfAdjoint (hodgeMetric_posDef2 h) ((diagonal_sum_anti_fixed (e := e) h τ).sym h)
  refine c.ext' fun a _ u q => by_contra fun d => ?_
  rw [zero_mulVec, pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at d
  linarith [o.le h τ zero_le_one t (ad_bracket_eigen_add k (ad_bracket_eigen_add k (ad_bracket_eigen_add k q))) d,
    o.upperTail h τ zero_le_one t q fun w => d (by simp only [w, mulVec_zero])]
theorem empty2 (s t : Finset ι) (d : Disjoint s t) : ad L ℝ (∑ i ∈ s, e i + ∑ i ∈ t, twistMatrix L y *ᵥ e i) ^ 3 = 0 := by
  classical
  refine o.nil' h (fun i => if i ∈ s then 1 else -1) (fun i => by split_ifs <;> simp) ?_
  rw [mulVec_add, mulVec_sum, mulVec_sum, one_smul]
  exact congrArg₂ (· + ·) (sum_congr rfl fun i a => by rw [o.ad_diagonal_mulVec_basis, if_pos a, one_smul])
    (sum_congr rfl fun i a => by rw [o.basisThreePointLimit h, if_neg (disjoint_right.1 d a), neg_neg, one_smul])
theorem posDef_of_small_params (t : ∀ i, |τ i| < 1) : (extendModuli L y * (1 - ad L ℝ (diagonalEqualizer L y e τ))).PosDef := by
  obtain ⟨c⟩ := nonempty_of_posDef_selfAdjoint (hodgeMetric_posDef2 h) ((diagonal_sum_anti_fixed (e := e) h τ).sym h)
  have := c.pos (1 - id) fun a q => by
    obtain ⟨v, d, k⟩ := c.norm_charpoly_root_le a q
    exact sub_pos.2 ((o.le h τ (norm_nonneg τ) (norm_le_pi_norm τ) k d).trans_lt ((pi_norm_lt_iff one_pos).2 t))
  rwa [map_sub, map_one, c.id] at this
end Package
omit h in
theorem ex_eq_exp_value {Q : Matrix (Fin n) (Fin n) ℝ} (c : RestIndex Q (ad L ℝ Y)) :
    exp (ad L ℝ Y) = c.F Real.exp ∧ exp (-ad L ℝ Y) = c.F (Real.exp ∘ Neg.neg) :=
  ⟨(congrArg exp c.id.symm).trans (c.exp id), (congrArg exp (by rw [map_neg, c.id])).trans (c.exp (-id))⟩
omit h in
theorem exp_mul_exp_neg2 (A : Matrix (Fin n) (Fin n) ℝ) : exp A * exp (-A) = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_right, add_neg_cancel, NormedSpace.exp_zero]
theorem Package.change_support_weight_bound (o : Package L y e) (τ l : ι → ℝ) (t : ∀ i, (1 - τ i) * Real.exp (l i) = 1 + τ i) :
    (1 - ad L ℝ (diagonalEqualizer L y e τ)) *ᵥ exp (ad L ℝ (diagonalEqualizer L y e l)) *ᵥ y = (1 + ad L ℝ (diagonalEqualizer L y e τ)) *ᵥ y := by
  obtain ⟨c⟩ := nonempty_of_posDef_selfAdjoint (hodgeMetric_posDef2 h) ((diagonal_sum_anti_fixed (e := e) h l).sym h)
  have := o.map_mem2 h l c 1
  rw [map_one, one_mulVec] at this
  rw [(ex_eq_exp_value c).1, o.map_mem2 h, congrArg (1 + ad L ℝ (diagonalEqualizer L y e τ)).mulVec this]
  simp only [sub_mulVec, add_mulVec, one_mulVec, mulVec_add, mulVec_sum, mulVec_smul, o.ad_diagonal_mulVec_basis, o.basisThreePointLimit h, o.projective_height_properties h, Real.exp_zero,
    Pi.one_apply, one_smul, zero_smul, add_zero, sub_zero]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  have k : (1 + τ i) * Real.exp (-l i) = 1 - τ i := by rw [← t, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  linear_combination (norm := module) t i • e i + k • twistMatrix L y *ᵥ e i
theorem weightAt.ex (p : weightAt L y Y) : harm L (exp (ad L ℝ Y)) ∧ exp (ad L ℝ Y) * twistMatrix L y = twistMatrix L y * exp (-ad L ℝ Y) ∧
    (extendModuli L y * exp (-ad L ℝ Y)).PosDef ∧ ∀ b, ad L ℝ Y *ᵥ b = 0 → exp (ad L ℝ Y) *ᵥ b = b := by
  obtain ⟨c⟩ := nonempty_of_posDef_selfAdjoint (hodgeMetric_posDef2 h) (p.sym h)
  rw [(ex_eq_exp_value c).1, (ex_eq_exp_value c).2]
  refine ⟨c.indicator2 (f := (AddMonoidHom.mulLeft (c.F Real.exp)).comp (adLinear L ℝ).toAddMonoidHom)
    (g := (AddMonoidHom.mulRight (c.F Real.exp)).comp (adLinear L ℝ ∘ₗ mulVecLin (c.F Real.exp)).toAddMonoidHom) fun a _ u k => ?_,
    c.slotDegree c (fun _ _ _ k => p.norm_charpoly_root_le h k) _, c.pos _ fun _ _ => Real.exp_pos _, fun b k => by
      rw [c.map_mem2 (k.trans (zero_smul ℝ b).symm), Real.exp_zero, one_smul]⟩
  change _ * ad L ℝ u = ad L ℝ (_ *ᵥ u) * _
  rw [c.slotDegree c (φ := (a + ·)) fun _ _ _ k' => ad_bracket_eigen_add k k', c.map_mem2 k, ad_smul, smul_mul_assoc, ← mul_smul_comm, ← map_smul]
  exact congrArg _ (c.ext _ _ fun x _ => Real.exp_add a x)
theorem weightAt.exp_mulVec_mem_periods (p : weightAt L y Y) : exp (ad L ℝ Y) *ᵥ y ∈ periodPoints2 L := (p.ex h).1.periodPoints2 (exp_mul_exp_neg2 _) h
theorem isActiveSlot (h' : y' ∈ periodPoints2 L) : ∃ Y, weightAt L y Y ∧ ∃ z ∈ periodPoints2 L, twistMatrix L z = twistMatrix L y ∧ y' = exp (ad L ℝ Y) *ᵥ z := by
  have q : (extendModuli L y * (twistMatrix L y' * twistMatrix L y)).PosDef := by
    have := (hodgeMetric_posDef2 h').conjTranspose_mul_mul_same (B := twistMatrix L y) (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ (involution_mul_self h.1)))
    change ((twistMatrix L y)ᵀ * _ * _).PosDef at this
    convert this using 1
    simp only [extendModuli]
    linear_combination (norm := noncomm_ring) involution_transpose_killing h * twistMatrix L y' * twistMatrix L y
  obtain ⟨c⟩ := nonempty_of_posDef_selfAdjoint (hodgeMetric_posDef2 h) (T := twistMatrix L y' * twistMatrix L y) (by
    have : (extendModuli L y * _)ᵀ = _ := q.1
    rwa [transpose_mul, show (extendModuli L y)ᵀ = _ from (hodgeMetric_posDef2 h).1] at this)
  have hPos : ∀ a ∈ c.s, 0 < a := fun a m => let ⟨_, d, k⟩ := c.norm_charpoly_root_le a m; eigenvalue_pos_of_posDef_mul (hodgeMetric_posDef2 h) q k d
  let f : ℝ → ℝ := fun x => Real.log x / 2
  obtain ⟨Y, hY⟩ := exists_ad_of_derivation h (δ := c.F f) (c.indicator2 (f := (adLinear L ℝ ∘ₗ mulVecLin (c.F f)).toAddMonoidHom)
    (g := ((LinearMap.mulLeft ℝ (c.F f) - LinearMap.mulRight ℝ (c.F f)) ∘ₗ adLinear L ℝ).toAddMonoidHom) fun a m u k => by
      change ad L ℝ (_ *ᵥ u) = _ * ad L ℝ u - ad L ℝ u * _
      rw [c.slotDegree c (φ := (a * ·)) fun _ _ _ k' => by
          rw [((isAut_involution h'.1).mul (isAut_involution h.1)).monoElt, k, k', ad_smul, smul_mulVec, mulVec_smul, smul_smul],
        c.map_mem2 k, ad_smul, ← mul_sub, ← map_sub, c.ext _ (f a • 1) fun x w => by
          simp [f, Real.log_mul (hPos a m).ne' (hPos x w).ne', add_div], map_smul, map_one, mul_smul_comm, mul_one])
  have p : weightAt L y Y := ad_injective h (by
    have := c.slotDegree c (M := twistMatrix L y) (φ := Inv.inv) (fun a m u k => by
      rw [← mulVec_mulVec, encoding_of_combined_input h, eq_inv_smul_iff₀ (hPos a m).ne', ← mulVec_smul, ← k, ← mulVec_mulVec, encoding_of_combined_input h']) f
    rw [c.ext (f ∘ Inv.inv) (-f) fun x _ => by simp [f, neg_div], map_neg, hY] at this
    rw [(isAut_involution h.1).ad_mulVec_eq_conj (involution_mul_self h.1), ad_neg, mul_assoc, this, ← mul_assoc, involution_mul_self h.1, one_mul])
  have g : exp (ad L ℝ Y) * exp (ad L ℝ Y) = twistMatrix L y' * twistMatrix L y := by
    rw [← hY, c.exp, ← map_mul]
    exact (c.ext _ id fun x w => (Real.exp_add _ _).symm.trans (by rw [add_halves]; exact Real.exp_log (hPos x w))).trans c.id
  have i := exp_mul_exp_neg2 (ad L ℝ Y)
  have i' := mul_eq_one_comm.1 i
  refine ⟨Y, p, _, ((p.ex h).1.inv2 i).periodPoints2 i' h', ?_, by rw [mulVec_mulVec, i, one_mulVec]⟩
  rw [((p.ex h).1.inv2 i).twistMatrix i']
  linear_combination (norm := noncomm_ring) i' * exp (ad L ℝ Y) * twistMatrix L y * exp (ad L ℝ Y) + (p.ex h).2.1 * exp (ad L ℝ Y) +
    twistMatrix L y * i' - exp (-ad L ℝ Y) * g * twistMatrix L y * exp (ad L ℝ Y) - exp (-ad L ℝ Y) * twistMatrix L y' * involution_mul_self h.1 * exp (ad L ℝ Y)
theorem weightAt.exists_lattice_matrix_factorization (p : weightAt L y Y) (t : twistMatrix L z = twistMatrix L y) : twistMatrix L y * twistMatrix L (exp (ad L ℝ Y) *ᵥ z) = exp (-ad L ℝ Y) * exp (-ad L ℝ Y) := by
  rw [(p.ex h).1.twistMatrix (exp_mul_exp_neg2 _), t, (p.ex h).2.1, ← mul_assoc, ← mul_assoc, involution_mul_self h.1, one_mul]
theorem eq_of_exp_translates_agree (p : weightAt L y Y) (p' : weightAt L y Y') (t : twistMatrix L z = twistMatrix L y) (k : exp (ad L ℝ Y) *ᵥ y = exp (ad L ℝ Y') *ᵥ z) :
    z = y := by
  obtain ⟨c⟩ := nonempty_of_posDef_selfAdjoint (hodgeMetric_posDef2 h) (p.sym h)
  have s := (p.exists_lattice_matrix_factorization h rfl).symm.trans (k ▸ p'.exists_lattice_matrix_factorization h t)
  have : exp (-ad L ℝ Y) = exp (-ad L ℝ Y') := c.ext' fun a _ u w => by_contra fun d => by
    have w' := c.map_mem2 w (Real.exp ∘ Neg.neg)
    rw [← (ex_eq_exp_value c).2] at w'
    refine (eigenvalue_pos_of_posDef_mul (hodgeMetric_posDef2 h) (p'.ex h).2.2.1 (a := -Real.exp (-a)) ?_ (sub_ne_zero.2 d)).not_gt (neg_neg_of_pos (Real.exp_pos _))
    rw [mulVec_sub, mulVec_mulVec u (exp (-ad L ℝ Y')) (exp (-ad L ℝ Y')), ← s, ← mulVec_mulVec, w', mulVec_smul, mulVec_smul, w']
    simp only [Function.comp]
    module
  rw [← one_mulVec z, ← mul_eq_one_comm.1 (exp_mul_exp_neg2 (ad L ℝ Y')), ← mulVec_mulVec, ← k, ← this, mulVec_mulVec,
    mul_eq_one_comm.1 (exp_mul_exp_neg2 _), one_mulVec]

end PureShimura2.L
