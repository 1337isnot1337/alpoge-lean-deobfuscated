/- Reading edition
Analyzes the involution 1+2·ad(y)² and the associated Hodge metric, proving odd vectors
have bounded ad eigenvalues and decomposing them into commuting sl2 frames via spectral
projections.
-/

import P.PureShimura.S.StructureConstantAdjointAlgebra
import P.PureShimura.S.SpectralCalculusForQSymmetricMatrices

set_option autoImplicit false
noncomputable section
namespace PureShimura2.L
open Matrix Finset
variable {n : ℕ} {L : LieLattice2 n} {y H b u v w : Fin n → ℝ} {m μ : ℝ}

variable (L) in
def extendModuli (y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := -(killingMatrix2 L ℝ * twistMatrix L y)
variable (L) in
def weightAt (y H : Fin n → ℝ) : Prop := twistMatrix L y *ᵥ H = -H
theorem ad_bracket_eigen_add (a : ad L ℝ H *ᵥ u = m • u) (c : ad L ℝ H *ᵥ v = μ • v) :
    ad L ℝ H *ᵥ ad L ℝ u *ᵥ v = (m + μ) • ad L ℝ u *ᵥ v := by rw [base_scale_input, a, c, ad_smul, smul_mulVec, mulVec_smul, add_smul]
theorem cellsFromWires {M : Type} [AddCommGroup M] [Module ℝ M] {x : M} (h : x = -x) : x = 0 := by
  rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ] at h
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero
theorem isOdd_iff_ad_sq : weightAt L y H ↔ ad L ℝ y *ᵥ ad L ℝ y *ᵥ H = -H := by
  rw [weightAt, twistMatrix, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, one_mulVec]
  exact ⟨fun h => by linear_combination (norm := module) (2 : ℝ)⁻¹ • h, fun h => by rw [h]; module⟩
variable (h : y ∈ periodPoints2 L)
include h
theorem hodgeMetric_posDef2 : (extendModuli L y).PosDef := h.2
theorem encoding_of_combined_input (v : Fin n → ℝ) : twistMatrix L y *ᵥ twistMatrix L y *ᵥ v = v := by rw [mulVec_mulVec, involution_mul_self h.1, one_mulVec]
theorem involution_transpose_killing : (twistMatrix L y)ᵀ * killingMatrix2 L ℝ = killingMatrix2 L ℝ * twistMatrix L y := by
  linear_combination (norm := noncomm_ring) (isAut_involution h.1).killingMatrix2 (involution_mul_self h.1) * twistMatrix L y - (twistMatrix L y)ᵀ * killingMatrix2 L ℝ * involution_mul_self h.1
theorem ad_eq_zero_of_fixed (e : twistMatrix L y *ᵥ w = w) : ad L ℝ y *ᵥ w = 0 := cellsFromWires (by rw [← neg_mulVec, ← ad_mul_involution h.1, ← mulVec_mulVec, e])
theorem isOdd_ad_self (w : Fin n → ℝ) : weightAt L y (ad L ℝ y *ᵥ w) := by rw [weightAt, mulVec_mulVec, involution_mul_ad h.1, neg_mulVec]
theorem weightAt.lower_left_trace_eq_zero (p : weightAt L y H) : twistMatrix L y * ad L ℝ H = -(ad L ℝ H * twistMatrix L y) := by rw [isAut_involution h.1, p, ad_neg, neg_mul]
theorem weightAt.sym (p : weightAt L y H) : (ad L ℝ H)ᵀ * extendModuli L y = extendModuli L y * ad L ℝ H := by
  rw [extendModuli]
  linear_combination (norm := noncomm_ring) killingMatrix2 L ℝ * p.lower_left_trace_eq_zero h - ad_transpose_killing (L := L) H * twistMatrix L y
theorem weightAt.norm_charpoly_root_le (p : weightAt L y H) (e : ad L ℝ H *ᵥ v = m • v) : ad L ℝ H *ᵥ twistMatrix L y *ᵥ v = -m • twistMatrix L y *ᵥ v := by
  rw [mulVec_mulVec, ← neg_eq_iff_eq_neg.2 (p.lower_left_trace_eq_zero h), neg_mulVec, ← mulVec_mulVec, e, mulVec_smul, neg_smul]
theorem weightAt.le (p : weightAt L y H) (z : 0 ≤ μ) (k : y ∈ Submodule.span ℝ {w | ∃ a, -μ ≤ a ∧ ad L ℝ H *ᵥ w = a • w})
    (e : ad L ℝ H *ᵥ v = m • v) (o : v ≠ 0) : m ≤ μ := by
  obtain ⟨c⟩ := nonempty_of_posDef_selfAdjoint (hodgeMetric_posDef2 h) (p.sym h)
  have W : ∀ t x, x ∈ Submodule.span ℝ {w | ∃ a, t ≤ a ∧ ad L ℝ H *ᵥ w = a • w} →
      ad L ℝ y *ᵥ x ∈ Submodule.span ℝ {w | ∃ a, -μ + t ≤ a ∧ ad L ℝ H *ᵥ w = a • w} := fun t x q =>
    ((Submodule.map₂_span_span ℝ (mulVecBilin ℝ ℝ ∘ₗ adLinear L ℝ) _ _).le.trans (Submodule.span_mono (by
      rintro _ ⟨u, ⟨a, a1, a2⟩, w, ⟨a', hScaledNOneLe, hTagCapacity⟩, rfl⟩
      exact ⟨_, add_le_add a1 hScaledNOneLe, ad_bracket_eigen_add a2 hTagCapacity⟩))) (Submodule.apply_mem_map₂ _ k q)
  by_contra g
  have q := (Submodule.span_le (p := LinearMap.ker (mulVecLin (c.E (-m))))).2
    (by rintro w ⟨a, a1, a2⟩; exact c.projector_mulVec_eq_zero_of_ne a2 (by linarith : -m < a).ne') (W _ _ (W m v (Submodule.subset_span ⟨m, le_rfl, e⟩)))
  have r := c.proj_mulVec_of_eigen (p.norm_charpoly_root_le h e)
  nth_rw 1 [twistMatrix] at r
  rw [add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, one_mulVec, mulVec_add, mulVec_smul, show c.E (-m) *ᵥ _ = 0 from q,
    c.projector_mulVec_eq_zero_of_ne e (by linarith : -m < m).ne', smul_zero, add_zero] at r
  exact o (by rw [← encoding_of_combined_input h v, ← r, mulVec_zero])

omit h
variable (L) in
def realPeriodCoords (y e : Fin n → ℝ) : Fin n → ℝ := (-2 : ℝ) • ad L ℝ e *ᵥ twistMatrix L y *ᵥ e
variable (L) in
structure Package (y : Fin n → ℝ) {ι : Type} [Fintype ι] (e : ι → Fin n → ℝ) : Prop where
  stabilizer_proj_eq_of_cond_indep : ∀ i j, ad L ℝ (e i) *ᵥ e j = 0 ∧ (i ≠ j → ad L ℝ (e i) *ᵥ twistMatrix L y *ᵥ e j = 0)
  combined_hypotheses : ∀ i, ad L ℝ (y - ∑ j, (e j + twistMatrix L y *ᵥ e j)) *ᵥ e i = 0
  sl2 : ∀ i, ad L ℝ (ad L ℝ (e i) *ᵥ twistMatrix L y *ᵥ e i) *ᵥ e i = -(2 : ℝ)⁻¹ • e i
include h
theorem isOdd_realPeriodCoords (e : Fin n → ℝ) : weightAt L y (realPeriodCoords L y e) := by
  rw [weightAt, realPeriodCoords, mulVec_smul, (isAut_involution h.1).monoElt, encoding_of_combined_input h, ad_mul_vec_antisymm, smul_neg]

theorem spec (p : weightAt L y H) (c : RestIndex (extendModuli L y) (ad L ℝ H)) : ∃ t : Finset ℝ, (∀ a ∈ t, 0 < a ∧ c.E a *ᵥ y ≠ 0) ∧
    Package L y (fun a : t => c.E a *ᵥ y) ∧ H = ∑ a : t, a.1 • realPeriodCoords L y (c.E a *ᵥ y) := by
  classical
  obtain ⟨J, hJDef⟩ : ∃ J : ℝ → Fin n → ℝ, ∀ a, c.E a *ᵥ y = J a := ⟨_, fun _ => rfl⟩
  simp only [hJDef]
  have f1 : ∀ a, ad L ℝ H *ᵥ J a = a • J a := fun a => hJDef a ▸ c.mulVec_proj_eigen a y
  have f2 : ∀ a, twistMatrix L y *ᵥ J a = J (-a) := fun a => by
    have := congrArg (· *ᵥ y) (c.slotDegree c (φ := Neg.neg) (fun _ _ _ e => p.norm_charpoly_root_le h e) fun x => if x = -a then 1 else 0)
    simp only [← mulVec_mulVec, involution_mulVec_self, Function.comp_def, neg_inj] at this
    rw [← hJDef, ← hJDef]; exact this.symm
  have hAdShift : ∀ w β ν, ad L ℝ H *ᵥ w = β • w → c.E ν *ᵥ ad L ℝ w *ᵥ y = ad L ℝ w *ᵥ J (ν - β) := fun w β ν e => by
    have := congrArg (· *ᵥ y) (c.slotDegree c (φ := (β + ·)) (fun _ _ _ e' => ad_bracket_eigen_add e e') fun x => if x = ν then 1 else 0)
    simp only [← mulVec_mulVec, Function.comp_def, ← eq_sub_iff_add_eq'] at this
    rw [← hJDef]; exact this
  have hJZeroOff : ∀ a, a ∉ c.s → J a = 0 := fun a m => by rw [← hJDef, c.proj_eq_zero_of_not_mem m, zero_mulVec]
  have g : ∀ a a', a + a' ≠ 0 → ad L ℝ (J a) *ᵥ J a' = 0 := fun a a' z => by
    obtain ⟨ν, rfl⟩ : ∃ ν, a' = ν - a := ⟨a + a', by ring⟩
    replace z : ν ≠ 0 := by simpa using z
    have k : ∀ i : ℕ, ad L ℝ (J a) *ᵥ J (ν - a) = ad L ℝ (J (a + i * ν)) *ᵥ J (ν - (a + i * ν)) := fun i => by
      induction i with
      | zero => simp
      | succ i ih =>
        have := congrArg (c.E ν *ᵥ ·) (ad_eq_zero_of_fixed h (w := J (a + i * ν) + J (-(a + i * ν))) (by rw [mulVec_add, f2, f2, neg_neg, add_comm]))
        simp only [ad_mul_vec_antisymm y, ad_add, add_mulVec, mulVec_neg, mulVec_add, hAdShift _ _ _ (f1 _), mulVec_zero] at this
        rw [ih, show a + (i + 1 : ℕ) * ν = ν - -(a + i * ν) by push_cast; ring, sub_sub_cancel, ad_mul_vec_antisymm (J (ν - _))]
        linear_combination (norm := module) -this
    obtain ⟨_, ⟨i, rfl⟩, m⟩ := (Set.infinite_range_of_injective (f := fun i : ℕ => a + i * ν) fun i j e =>
      Nat.cast_injective (mul_right_cancel₀ z (add_left_cancel e))).exists_notMem_finset c.s
    rw [k i, hJZeroOff _ m, ad_zero, zero_mulVec]
  have hAdJEq : ∀ a, ad L ℝ (J a) *ᵥ y = ad L ℝ (J a) *ᵥ J (-a) := fun a => by
    rw [← c.sum_proj_mulVec y, mulVec_sum]
    simp only [hJDef]
    exact sum_eq_single _ (fun a' _ e => g _ _ fun z => e (eq_neg_of_add_eq_zero_right z)) fun m => by rw [hJZeroOff _ m, mulVec_zero]
  have hAdYDiff : ∀ a, ad L ℝ y *ᵥ (J a - J (-a)) = realPeriodCoords L y (J a) := fun a => by
    rw [realPeriodCoords, f2, mulVec_sub, ad_mul_vec_antisymm y, ad_mul_vec_antisymm y, hAdJEq, hAdJEq, neg_neg a, ad_mul_vec_antisymm (J (-a))]; module
  let t := c.s.filter fun a => 0 < a ∧ J a ≠ 0
  have dec : ∀ f : ℝ → ℝ, c.F f *ᵥ y = f 0 • J 0 + ∑ a : t, (f a • J a + f (-a) • J (-a)) := fun f => by
    have n0 : ∀ a, J a ≠ 0 → J (-a) ≠ 0 := fun a z e => z (by rw [← neg_neg a, ← f2, e, mulVec_zero])
    rw [sum_coe_sort t fun a => f a • J a + f (-a) • J (-a), sum_add_distrib, ← sum_image (s := t) (g := Neg.neg)
      (f := fun a => f a • J a) neg_injective.injOn, ← sum_union, ← sum_insert (f := fun a => f a • J a),
      ← congrArg (c.F f).mulVec (c.sum_proj_mulVec y), mulVec_sum]
    · simp only [hJDef, c.map_mem2 (f1 _)]
      refine sum_congr_of_eq_on_inter (fun a m q => smul_eq_zero_of_right _ (by_contra fun z => q ?_))
        (fun a _ m => smul_eq_zero_of_right _ (hJZeroOff a m)) fun _ _ _ => rfl
      rcases lt_trichotomy a 0 with l | rfl | l
      exacts [mem_insert_of_mem (mem_union_right _ (mem_image.2 ⟨-a, mem_filter.2 ⟨by_contra fun m => n0 a z (hJZeroOff _ m), neg_pos.2 l,
        n0 a z⟩, neg_neg a⟩)), mem_insert_self _ _, mem_insert_of_mem (mem_union_left _ (mem_filter.2 ⟨m, l, z⟩))]
    · simp [t]
    · refine disjoint_left.2 fun a m q => ?_
      obtain ⟨a', q', rfl⟩ := mem_image.1 q
      linarith [(mem_filter.1 m).2.1, (mem_filter.1 q').2.1]
  have hPosMem : ∀ a : t, 0 < a.1 := fun a => (mem_filter.1 a.2).2.1
  refine ⟨t, fun a m => (mem_filter.1 m).2, ⟨fun i j => ⟨g _ _ (add_pos (hPosMem i) (hPosMem j)).ne', fun z => ?_⟩, fun i => ?_, fun i => ?_⟩, ?_⟩
  · rw [f2]; exact g _ _ fun e => z (Subtype.ext (add_neg_eq_zero.1 e))
  · have := dec 1
    simp only [map_one, one_mulVec, Pi.one_apply, one_smul] at this
    simp only [f2, sub_eq_of_eq_add this]
    exact g _ _ (by rw [zero_add]; exact (hPosMem i).ne')
  · have k := hAdShift (realPeriodCoords L y (J i)) 0 i (by rw [realPeriodCoords, f2, mulVec_smul, ad_bracket_eigen_add (f1 _) (f1 _), add_neg_cancel, smul_comm])
    rw [ad_mul_vec_antisymm, ← hAdYDiff, isOdd_iff_ad_sq.1 (show weightAt L y (J i - J (-i)) by rw [weightAt, mulVec_sub, f2, f2, neg_neg, neg_sub]), neg_neg, mulVec_sub,
      c.proj_mulVec_of_eigen (f1 _), c.projector_mulVec_eq_zero_of_ne (f1 _) (by linarith [hPosMem i] : -i.1 < i.1).ne, sub_zero, sub_zero, hAdYDiff, realPeriodCoords, ad_smul, smul_mulVec] at k
    linear_combination (norm := module) (2 : ℝ)⁻¹ • k
  · have := congrArg (ad L ℝ y *ᵥ ·) (dec id)
    simp only [c.id, ad_mul_vec_antisymm H, mulVec_neg, isOdd_iff_ad_sq.1 p, neg_neg, id, zero_smul, zero_add, neg_smul, ← sub_eq_add_neg, ← smul_sub,
      mulVec_sum, mulVec_smul, hAdYDiff] at this
    exact this

end PureShimura2.L
