/- Reading edition
Parametrizes the orbit of a period point by a Cayley transform over a convex domain of odd
vectors, relating it to exponentials of ad and proving the resulting orbit set is closed.
-/

import P.PureShimura.S.Sl2FrameExponentialCoordinates

set_option autoImplicit false
noncomputable section
namespace PureShimura2.L
open Matrix Finset Topology
open NormedSpace (exp)
variable {n : ℕ} {L : LieLattice2 n} {y y' z Y b : Fin n → ℝ}

variable (L) in
def shiftedVertexProduct (y : Fin n → ℝ) : Set (Fin n → ℝ) := {b | weightAt L y b ∧ (extendModuli L y * (1 - ad L ℝ b)).PosDef}
variable (L) in
def twistedBlock (y b : Fin n → ℝ) : Fin n → ℝ := ((1 - ad L ℝ b)⁻¹ * (1 + ad L ℝ b)) *ᵥ y
@[fun_prop] theorem continuous_ad2 {R : Type} [RCLike R] : Continuous (ad L R) := (adLinear L R).continuous_of_finiteDimensional
theorem isUnit_det_one_sub_ad (m : b ∈ shiftedVertexProduct L y) : IsUnit (1 - ad L ℝ b).det :=
  (right_ne_zero_of_mul ((det_mul _ _).symm.trans_ne m.2.det_pos.ne')).isUnit
theorem cayley_eq_iff (m : b ∈ shiftedVertexProduct L y) : y' = twistedBlock L z b ↔ (1 - ad L ℝ b) *ᵥ y' = (1 + ad L ℝ b) *ᵥ z :=
  ⟨fun e => by rw [e, twistedBlock, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ (isUnit_det_one_sub_ad m)],
    fun e => by rw [twistedBlock, ← mulVec_mulVec, ← e, mulVec_mulVec, nonsing_inv_mul _ (isUnit_det_one_sub_ad m), one_mulVec]⟩
theorem continuousAt_cayley2 (m : b ∈ shiftedVertexProduct L y) : ContinuousAt (twistedBlock L y) b := by
  have a : ContinuousAt (fun b => (1 - ad L ℝ b)⁻¹) b := ContinuousAt.comp (f := fun b => 1 - ad L ℝ b)
    (continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt (isUnit_det_one_sub_ad m).unit)) (by fun_prop)
  exact (Continuous.matrix_mulVec continuous_id continuous_const).continuousAt.comp (a.mul (by fun_prop))
theorem convex_cayleyDomain : Convex ℝ (shiftedVertexProduct L y) := convex_iff_forall_pos.2 fun a p b q s t hs ht e => ⟨by
  rw [weightAt, mulVec_add, mulVec_smul, mulVec_smul, p.1, q.1]; module, by
  convert (p.2.smul hs).add (q.2.smul ht) using 1
  rw [← mul_smul_comm, ← mul_smul_comm, ← mul_add, ad_add, ad_smul, ad_smul]
  congr 1
  linear_combination (norm := module) e.symm • (1 : Matrix (Fin n) (Fin n) ℝ)⟩
variable (h : y ∈ periodPoints2 L)
include h
theorem zero_mem_and_eq : 0 ∈ shiftedVertexProduct L y ∧ y = twistedBlock L y 0 := by
  have : 0 ∈ shiftedVertexProduct L y := ⟨by simp [weightAt], by simpa [ad_zero] using hodgeMetric_posDef2 h⟩
  exact ⟨this, (cayley_eq_iff this).2 (by simp [ad_zero])⟩
theorem value_le_one {a : ℝ} {v : Fin n → ℝ} (s : ∀ v, 0 ≤ v ⬝ᵥ (extendModuli L y * (1 - ad L ℝ b)) *ᵥ v) (e : ad L ℝ b *ᵥ v = a • v) (d : v ≠ 0) :
    a ≤ 1 := by
  have := s v
  rw [← mulVec_mulVec, show (1 - ad L ℝ b) *ᵥ v = (1 - a) • v by rw [sub_mulVec, e, one_mulVec]; module, mulVec_smul,
    dotProduct_smul] at this
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_left this ((hodgeMetric_posDef2 h).dotProduct_mulVec_pos d))
theorem mem_domain_and_exp_of_cayley_eq (p : weightAt L y b) (s : ∀ v, 0 ≤ v ⬝ᵥ (extendModuli L y * (1 - ad L ℝ b)) *ᵥ v)
    (e : (1 - ad L ℝ b) *ᵥ y' = (1 + ad L ℝ b) *ᵥ y) :
    b ∈ shiftedVertexProduct L y ∧ ∃ Y, weightAt L y Y ∧ y' = exp (ad L ℝ Y) *ᵥ y ∧ ad L ℝ Y *ᵥ b = 0 := by
  obtain ⟨c⟩ := nonempty_of_posDef_selfAdjoint (hodgeMetric_posDef2 h) (p.sym h)
  obtain ⟨t, t1, o, k⟩ := spec h p c
  replace k : b = diagonalEqualizer L y _ _ := k
  have lt : ∀ a : t, |a.1| < 1 := fun ⟨a, m⟩ => abs_lt.2 ⟨neg_one_lt_zero.trans (t1 a m).1,
    (value_le_one h s (c.mulVec_proj_eigen a y) (t1 a m).2).lt_of_ne (by
      rintro rfl
      have w : c.E 1 * ad L ℝ b = c.E 1 := (congrArg _ c.id.symm).trans ((map_mul _ _ _).symm.trans
        (c.ext _ _ fun x _ => by by_cases q : x = 1 <;> simp [q]))
      have := congrArg (c.E 1).mulVec e
      rw [mulVec_mulVec, mulVec_mulVec, mul_sub, mul_add, w, mul_one, sub_self, zero_mulVec, add_mulVec] at this
      exact (t1 1 m).2 (cellsFromWires (eq_neg_of_add_eq_zero_left this.symm)))⟩
  generalize (fun a : t => c.E a *ᵥ y) = f at o k
  clear t1 c
  subst k
  have m : _ ∈ shiftedVertexProduct L y := ⟨p, o.posDef_of_small_params h _ lt⟩
  exact ⟨m, _, diagonal_sum_anti_fixed h _, ((cayley_eq_iff m).2 e).trans ((cayley_eq_iff m).2 (o.change_support_weight_bound h _ (fun a => Real.log ((1 + a.1) / (1 - a.1))) fun a => by
    have := abs_lt.1 (lt a)
    rw [Real.exp_log (div_pos (by linarith) (by linarith)), mul_div_cancel₀ _ (by linarith)])).symm, o.logHeight2 h _ _⟩
theorem cayley_eq_exp_ad (m : b ∈ shiftedVertexProduct L y) : ∃ Y, weightAt L y Y ∧ twistedBlock L y b = exp (ad L ℝ Y) *ᵥ y ∧ ad L ℝ Y *ᵥ b = 0 :=
  (mem_domain_and_exp_of_cayley_eq h m.1 m.2.posSemidef.dotProduct_mulVec_nonneg ((cayley_eq_iff m).1 rfl)).2
theorem exists_cayley_of_exp (p : weightAt L y Y) : ∃ b ∈ shiftedVertexProduct L y, exp (ad L ℝ Y) *ᵥ y = twistedBlock L y b := by
  obtain ⟨c⟩ := nonempty_of_posDef_selfAdjoint (hodgeMetric_posDef2 h) (p.sym h)
  obtain ⟨t, -, o, k⟩ := spec h p c
  replace k : Y = diagonalEqualizer L y _ _ := k
  generalize (fun a : t => c.E a *ᵥ y) = f at o k
  clear c
  subst k
  have m : _ ∈ shiftedVertexProduct L y := ⟨diagonal_sum_anti_fixed h _, o.posDef_of_small_params h (fun a => (Real.exp a - 1) / (Real.exp a + 1)) fun a => by
    have := Real.exp_pos a
    rw [abs_lt, lt_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
    constructor <;> linarith⟩
  exact ⟨_, m, (cayley_eq_iff m).2 (o.change_support_weight_bound h _ _ fun a => by
    have := Real.exp_pos a
    field_simp
    ring)⟩
theorem isCompact_closedCayleyDomain : IsCompact {b | weightAt L y b ∧ ∀ v, 0 ≤ v ⬝ᵥ (extendModuli L y * (1 - ad L ℝ b)) *ᵥ v} := by
  refine hCompact2 (hodgeMetric_posDef2 h) n ((isClosed_eq (by fun_prop) continuous_neg).inter (by
    change IsClosed {b | ∀ v, 0 ≤ v ⬝ᵥ (extendModuli L y * (1 - ad L ℝ b)) *ᵥ v}
    rw [Set.setOf_forall]
    exact isClosed_iInter fun v => isClosed_le continuous_const (by fun_prop))) fun b ⟨p, s⟩ => ?_
  obtain ⟨c⟩ := nonempty_of_posDef_selfAdjoint (hodgeMetric_posDef2 h) (p.sym h)
  have := c.tr (1 - id * id) fun a m => by
    obtain ⟨v, d, k⟩ := c.norm_charpoly_root_le a m
    have := value_le_one h s k d
    have := value_le_one h s (p.norm_charpoly_root_le h k) fun q => d (by rw [← encoding_of_combined_input h v, q, mulVec_zero])
    change 0 ≤ 1 - a * a
    nlinarith
  rw [map_sub, map_mul, map_one, c.id, trace_sub, trace_one, Fintype.card_fin, sub_nonneg] at this
  rwa [extendModuli, neg_mulVec, ← mulVec_mulVec, p, mulVec_neg, neg_neg, killing_eq_trace_ad_mul]
variable (L) in
def baseMultiplicity (y : Fin n → ℝ) (W : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {y' | ∃ b, (weightAt L y b ∧ ∀ v, 0 ≤ v ⬝ᵥ (extendModuli L y * (1 - ad L ℝ b)) *ᵥ v) ∧ ∃ z ∈ W, (1 - ad L ℝ b) *ᵥ y' = (1 + ad L ℝ b) *ᵥ z}
theorem isClosed_cayleyImage {W : Set (Fin n → ℝ)} (w : IsCompact W) : IsClosed (baseMultiplicity L y W) := by
  have := isCompact_iff_compactSpace.1 ((isCompact_closedCayleyDomain h).prod w)
  convert isClosedMap_snd_of_compactSpace (X := ↥({b | weightAt L y b ∧ ∀ v, 0 ≤ v ⬝ᵥ (extendModuli L y * (1 - ad L ℝ b)) *ᵥ v} ×ˢ W))
    {q | (1 - ad L ℝ q.1.1.1) *ᵥ q.2 = (1 + ad L ℝ q.1.1.1) *ᵥ q.1.1.2} (isClosed_eq (by fun_prop) (by fun_prop))
  exact Set.ext fun x => ⟨fun ⟨b, p, z, m, e⟩ => ⟨(⟨(b, z), p, m⟩, x), e, rfl⟩, fun ⟨⟨⟨_, p⟩, _⟩, e, r⟩ => ⟨_, p.1, _, p.2, r ▸ e⟩⟩
theorem cayleyImage_singleton_eq : baseMultiplicity L y {y} = twistedBlock L y '' shiftedVertexProduct L y := Set.ext fun x =>
  ⟨fun ⟨b, p, z, m, e⟩ => by
    subst m
    exact ⟨b, (mem_domain_and_exp_of_cayley_eq h p.1 p.2 e).1, ((cayley_eq_iff (mem_domain_and_exp_of_cayley_eq h p.1 p.2 e).1).2 e).symm⟩,
  fun ⟨b, m, e⟩ => ⟨b, ⟨m.1, m.2.posSemidef.dotProduct_mulVec_nonneg⟩, y, rfl, (cayley_eq_iff m).1 e.symm⟩⟩
theorem target_matches (k : z ∈ periodPoints2 L) (t : twistMatrix L z = twistMatrix L y) (d : (4 + (ad L ℝ y - ad L ℝ z) ^ 2).det ≠ 0) : z = y := by
  have c := ad_bracket_eq_commutator (L := L) y z
  rw [ad_eq_zero_of_fixed h (t ▸ involution_mulVec_self), ad_zero] at c
  have s : ad L ℝ z ^ 2 = ad L ℝ y ^ 2 := smul_right_injective _ two_ne_zero (add_left_cancel t)
  have a := h.1
  have a' := k.1
  have : (ad L ℝ y - ad L ℝ z) ^ 2 = 0 := ((isUnit_iff_isUnit_det _).2 d.isUnit).mul_left_cancel (by
    generalize ad L ℝ y = A at *
    generalize ad L ℝ z = B at *
    rw [show (A - B) ^ 2 = 2 * (A ^ 2 - A * B) by linear_combination (norm := noncomm_ring) s - c]
    linear_combination (norm := noncomm_ring) 8 * (A * a) - 4 * (a * B) + 4 * (A * B * s) - 4 * (A * a') + 4 * (A * c * B) +
      4 * (A ^ 2 * s))
  by_contra q
  have r := (hodgeMetric_posDef2 h).dotProduct_mulVec_pos (sub_ne_zero.2 (Ne.symm q))
  rw [extendModuli, neg_mulVec, ← mulVec_mulVec, mulVec_sub (twistMatrix L y), involution_mulVec_self, ← t, involution_mulVec_self, dotProduct_neg, star_trivial, killing_eq_trace_ad_mul, ad_sub,
    ← pow_two, this, trace_zero, neg_zero] at r
  exact r.false
theorem hermitianDomain_complexModel_eq_image : hermitianDomain2 L y = twistedBlock L y '' shiftedVertexProduct L y ∧ IsClosed (hermitianDomain2 L y) := by
  suffices hermitianDomain2 L y = twistedBlock L y '' shiftedVertexProduct L y from ⟨this, this ▸ cayleyImage_singleton_eq h ▸ isClosed_cayleyImage h isCompact_singleton⟩
  refine Set.Subset.antisymm ?_ ((convex_cayleyDomain.isPreconnected.image _ fun b m => (continuousAt_cayley2 m).continuousWithinAt).subset_connectedComponentIn
    ⟨0, (zero_mem_and_eq h).1, (zero_mem_and_eq h).2.symm⟩ (by
      rintro _ ⟨b, m, rfl⟩
      obtain ⟨Y, p, e, -⟩ := cayley_eq_exp_ad h m
      exact e ▸ p.exp_mulVec_mem_periods h))
  let W := {z | twistMatrix L z = twistMatrix L y} ∩ ({z | ad L ℝ z ^ 3 = -ad L ℝ z} ∩ {z | (4 + (ad L ℝ y - ad L ℝ z) ^ 2).det = 0})
  have w : IsCompact W := hCompact2 (hodgeMetric_posDef2 h) (-(ad L ℝ y ^ 2).trace) ((isClosed_eq (by unfold twistMatrix; fun_prop) continuous_const).inter
    ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) continuous_const))) fun z m => by
      rw [extendModuli, neg_mulVec, ← mulVec_mulVec, ← show twistMatrix L z = twistMatrix L y from m.1, involution_mulVec_self, dotProduct_neg, killing_eq_trace_ad_mul, ← pow_two,
        show ad L ℝ z ^ 2 = ad L ℝ y ^ 2 from smul_right_injective _ two_ne_zero (add_left_cancel m.1)]
  have hImageAvoids : ∀ x ∈ twistedBlock L y '' shiftedVertexProduct L y, x ∉ baseMultiplicity L y W := by
    rintro _ ⟨b, m, rfl⟩ ⟨b', p, z, ⟨t, c, d⟩, e⟩
    replace t : twistMatrix L z = twistMatrix L y := t
    obtain ⟨Y, q, r, -⟩ := cayley_eq_exp_ad h m
    obtain ⟨-, Y', q', r', -⟩ := mem_domain_and_exp_of_cayley_eq (y := z) ⟨c, show (extendModuli L z).PosDef by rw [extendModuli, t]; exact h.2⟩ (by rw [weightAt, t]; exact p.1)
      (by rw [extendModuli, t]; exact p.2) e
    obtain rfl := eq_of_exp_translates_agree h q (by rw [weightAt, ← t]; exact q') t (r.symm.trans r')
    replace d : (4 + (ad L ℝ z - ad L ℝ z) ^ 2).det = 0 := d
    rw [sub_self, zero_pow two_ne_zero, add_zero] at d
    exact (PosDef.ofNat 4).det_pos.ne' d
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _ _
    (cayleyImage_singleton_eq h ▸ isClosed_cayleyImage h isCompact_singleton) (isClosed_cayleyImage h w) (fun x m => ?_) (Set.eq_empty_of_forall_notMem fun x m =>
      hImageAvoids x m.2.1 m.2.2)).resolve_right fun s => hImageAvoids y ⟨0, (zero_mem_and_eq h).1, (zero_mem_and_eq h).2.symm⟩ (s (mem_connectedComponentIn h))
  obtain ⟨Y, p, z, k, t, rfl⟩ := isActiveSlot h (connectedComponentIn_subset _ _ m)
  obtain ⟨b, q, e⟩ := exists_cayley_of_exp k (Y := Y) (by rw [weightAt, t]; exact p)
  by_cases d : (4 + (ad L ℝ y - ad L ℝ z) ^ 2).det = 0
  · exact .inr ⟨b, ⟨by rw [weightAt, ← t]; exact q.1, by rw [extendModuli, ← t]; exact q.2.posSemidef.dotProduct_mulVec_nonneg⟩, z, ⟨t, k.1, d⟩,
      (cayley_eq_iff q).1 e⟩
  · obtain rfl := target_matches h k t d
    exact .inl ⟨b, q, e.symm⟩

end PureShimura2.L
