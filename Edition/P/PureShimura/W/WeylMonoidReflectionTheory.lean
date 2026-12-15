/- Reading edition
Studies integer reflections attached to coroot data, the monoid they generate, and
positive and simple roots, proving weight preservation, simple-reflection generation,
induction principles and triviality of positivity-preserving elements.
-/

import P.PureShimura.C.ChevalleySubgroupsAndBasicRelations
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra
open Matrix PureShimura2.L
open Transfer4 (WeightedLieData)
variable {n l : ℕ} {H : WeightedLieData n l} {R : Type} [CommRing R]
variable {i j i' j' : Fin n} {m m' : ℤ} {ν ν' ρ v : Fin l → ℤ} {Λ : AuxVar2 l}

abbrev IntLatticeEnd (l : ℕ) := Module.End ℤ (Fin l → ℤ)
def reflection3 (v ν : Fin l → ℤ) : IntLatticeEnd l where
  toFun w := w - (w ⬝ᵥ ν) • v
  map_add' a b := by rw [add_dotProduct, add_smul]; abel
  map_smul' c a := by rw [smul_dotProduct, RingHom.id_apply, smul_sub, smul_assoc]
theorem reflection_apply2 (v ν w : Fin l → ℤ) : reflection3 v ν w = w - (w ⬝ᵥ ν) • v := rfl
theorem dot_reflection_swap (v ν w μ : Fin l → ℤ) : reflection3 v ν w ⬝ᵥ μ = w ⬝ᵥ μ - w ⬝ᵥ ν * v ⬝ᵥ μ := by rw [reflection_apply2, sub_dotProduct, smul_dotProduct, smul_eq_mul]
theorem LocalPowers.reflection_involutive (c : LocalPowers H i j m ν) (w) : reflection3 (H.wt i) ν (reflection3 (H.wt i) ν w) = w := by
  rw [reflection_apply2 _ _ (reflection3 _ _ _), dot_reflection_swap, c.two, reflection_apply2]; module
theorem LocalPowers.reflection_mul_self2 (c : LocalPowers H i j m ν) : reflection3 (H.wt i) ν * reflection3 (H.wt i) ν = 1 := LinearMap.ext c.reflection_involutive
theorem LocalPowers.reflection_self (c : LocalPowers H i j m ν) : reflection3 (H.wt i) ν (H.wt i) = -H.wt i := by rw [reflection_apply2, c.two]; module
theorem LocalPowers.symm (c : LocalPowers H i j m ν) : LocalPowers H j i m (-ν) :=
  ⟨(add_comm _ _).trans c.of_equiv2, c.ne, by rw [dotProduct_neg, c.hSum8, neg_neg], by
    rw [← neg_sub, smul_neg, c.monoElt, ← smul_neg, diagonal_neg]; simp only [dotProduct_neg],
    fun a => by have := c.rowSchedule a; rw [dotProduct_neg]; omega, fun k => by
      simp only [dotProduct_neg, neg_mul, Finset.sum_neg_distrib, mul_neg, c.form, neg_sq, c.neg2, Pi.neg_apply]⟩
theorem LocalPowers.project2 (c : LocalPowers H i j m ν) : reflection3 (H.wt j) (-ν) = reflection3 (H.wt i) ν := LinearMap.ext fun w => by
  rw [reflection_apply2, reflection_apply2, c.neg2, dotProduct_neg, neg_smul_neg]
theorem wt_add_mem_range_of_root_entry {M : SquareMatrix n R} (h : M ∈ TaggedSlotIndex H R {v}) {b} (e : M *ᵥ Pi.single b 1 ≠ 0) : H.wt b + v ∈ Set.range H.wt := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 e
  exact ⟨a, by_contra fun f => ha (by simpa using h a b fun g => f (sub_eq_iff_eq_add'.1 g))⟩
variable (H Λ ρ) in
def SlotIndex (v : Fin l → ℤ) : Prop := v ∈ Set.range H.wt ∧ v ∈ Λ ∧ 0 < v ⬝ᵥ ρ
variable (H Λ ρ) in
def IsSimpleSlot (v : Fin l → ℤ) : Prop := SlotIndex H ρ Λ v ∧ ∀ a b, SlotIndex H ρ Λ a → SlotIndex H ρ Λ b → v ≠ a + b
variable (H) in
def liftedSum (p : (Fin l → ℤ) → Prop) : Set (IntLatticeEnd l) := {ω | ∃ i j m ν, LocalPowers H i j m ν ∧ p (H.wt i) ∧ ω = reflection3 (H.wt i) ν}
variable (H Λ) in
def weylSubmonoid : Submonoid (IntLatticeEnd l) := .closure (liftedSum H (· ∈ Λ))
theorem reflection_mem_weylMonoid (c : LocalPowers H i j m ν) (h : H.wt i ∈ Λ) : reflection3 (H.wt i) ν ∈ weylSubmonoid H Λ := Submonoid.subset_closure ⟨i, j, m, ν, c, h, rfl⟩
theorem weylMonoid_le_invertible : weylSubmonoid H Λ ≤ unitsSubmonoid (weylSubmonoid H Λ) := Submonoid.closure_le.2 (by rintro _ ⟨i, j, m, ν, c, h, rfl⟩; exact ⟨_, reflection_mem_weylMonoid c h, c.reflection_mul_self2, c.reflection_mul_self2⟩)
theorem SlotIndex.not_slotIndex_and_neg (h : SlotIndex H ρ Λ v) (h' : SlotIndex H ρ Λ (-v)) : False := by
  have := h.2.2; have := h'.2.2; rw [neg_dotProduct] at this; omega
theorem SlotIndex.discriminant_ne_zero_of_adjoint (h : SlotIndex H ρ Λ v) : v ≠ 0 := fun e => by simpa [e] using h.2.2
theorem positiveRoot_height_induction {p : (Fin l → ℤ) → Prop} (h : ∀ v, SlotIndex H ρ Λ v → (∀ w, SlotIndex H ρ Λ w → w ⬝ᵥ ρ < v ⬝ᵥ ρ → p w) → p v)
    (hWitness : SlotIndex H ρ Λ v) : p v := by
  induction e : (v ⬝ᵥ ρ).toNat using Nat.strong_induction_on generalizing v with
  | _ k ih => exact h v hWitness fun w a b => ih _ (by have := a.2.2; omega) a rfl
theorem dotProduct_nonpos_of_simple (h : ∀ a, IsSimpleSlot H ρ Λ a → a ⬝ᵥ ν ≤ 0) (hWitness : SlotIndex H ρ Λ v) : v ⬝ᵥ ν ≤ 0 :=
  positiveRoot_height_induction (p := fun v => v ⬝ᵥ ν ≤ 0) (fun v a ih => by_contra fun e => e (h v ⟨a, by
    rintro b c d f rfl
    have := d.2.2; have := f.2.2; have := ih b d; have := ih c f
    rw [add_dotProduct] at *
    omega⟩)) hWitness

variable (σ : Std H) {ω : IntLatticeEnd l}
include σ
theorem Std.sub_mem_range_and_reflection_mem_range (c : LocalPowers H i j m ν) (hWitness : v ∈ Set.range H.wt) (h : 0 < v ⬝ᵥ ν) :
    v - H.wt i ∈ Set.range H.wt ∧ reflection3 (H.wt i) ν v ∈ Set.range H.wt := by
  obtain ⟨b, rfl⟩ := hWitness
  have m0 : (m / 2 : ℝ) ≠ 0 := by simpa using c.ne
  have s := single_mem_weightSpace2 (H := H) (R := ℝ) (ν := ν) b
  have hHalfShift := c.minimalBreakpoints σ.real_taggedIndex (μ := m / 2) (by ring) s
  have hHalfShiftAlt := c.minimalBreakpoints σ.real_taggedIndex (μ := m / 2) (by ring) (ad_single_mem_weightSpace_add s c.hSum8)
  rw [c.z (ad_single_mem_weightSpace_add s c.two) (by omega), mulVec_zero, zero_add] at hHalfShift
  have e := ad_single_mem_graded (H := H) (R := ℝ) (S := {H.wt j}) rfl
  have n1 : ad H.L ℝ (Pi.single j 1) *ᵥ Pi.single b 1 ≠ 0 := fun f => by
    rw [f, mulVec_zero] at hHalfShift
    simpa [m0, h.ne'] using congrFun hHalfShift b
  have hSubEq := wt_add_mem_range_of_root_entry e n1
  rw [c.neg2, ← sub_eq_add_neg] at hSubEq
  refine ⟨hSubEq, ?_⟩
  obtain f | f : H.wt b ⬝ᵥ ν = 1 ∨ H.wt b ⬝ᵥ ν = 2 := by have := c.rowSchedule b; omega
  · rwa [reflection_apply2, f, one_smul]
  · rw [reflection_apply2, f, two_smul, sub_eq_add_neg, neg_add, ← c.neg2]
    refine wt_add_mem_range_of_root_entry (mul_mem_graded_of_add_mem e e (by rintro _ rfl _ rfl; rfl)) fun g => ?_
    rw [hHalfShift, mulVec_mulVec _ (ad H.L ℝ (Pi.single j 1)) (ad H.L ℝ (Pi.single j 1)), g, f, mulVec_smul, mulVec_zero, ← add_smul,
      eq_comm, smul_eq_zero] at hHalfShiftAlt
    exact hHalfShiftAlt.elim (fun t => m0 (by push_cast at t; linarith)) n1
theorem Std.reflection_preserves_weights (c : LocalPowers H i j m ν) (hWitness : v ∈ Set.range H.wt) : reflection3 (H.wt i) ν v ∈ Set.range H.wt := by
  rcases lt_trichotomy 0 (v ⬝ᵥ ν) with h | h | h
  exacts [(σ.sub_mem_range_and_reflection_mem_range c hWitness h).2, by rwa [reflection_apply2, ← h, zero_smul, sub_zero], c.project2 ▸ (σ.sub_mem_range_and_reflection_mem_range c.symm hWitness (by simpa using h)).2]
theorem Std.neg_mem_weights (hWitness : v ∈ Set.range H.wt) : -v ∈ Set.range H.wt := by
  obtain ⟨b, rfl⟩ := hWitness; exact (σ.of_equiv2 b).imp fun _ h => eq_neg_of_add_eq_zero_right h.1
theorem Std.weyl_preserves_weights_and_lattice (h : ω ∈ weylSubmonoid H Λ) : (∀ v ∈ Set.range H.wt, ω v ∈ Set.range H.wt) ∧ ∀ v, ω v - v ∈ Λ := by
  induction h using Submonoid.closure_induction with
  | one => exact ⟨fun _ a => a, fun v => by simp⟩
  | mul a b _ _ ha hb => exact ⟨fun v c => ha.1 _ (hb.1 v c), fun v => by simpa using add_mem (ha.2 (b v)) (hb.2 v)⟩
  | mem a h =>
    obtain ⟨i, j, m, ν, c, h, rfl⟩ := h
    exact ⟨fun _ => σ.reflection_preserves_weights c, fun v => by rw [reflection_apply2, sub_sub_cancel_left]; exact neg_mem (zsmul_mem h _)⟩
theorem Std.weyl_preserves_lattice (h : ω ∈ weylSubmonoid H Λ) (hWitness : v ∈ Λ) : ω v ∈ Λ := by simpa using add_mem ((σ.weyl_preserves_weights_and_lattice h).2 v) hWitness
theorem Std.linear_pairing_ext (h : ∀ v ∈ Set.range H.wt, ω v ⬝ᵥ ν' = v ⬝ᵥ ν) (v) : ω v ⬝ᵥ ν' = v ⬝ᵥ ν := by
  rw [pi_eq_sum_univ' v, map_sum, sum_dotProduct, sum_dotProduct]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_dotProduct, smul_dotProduct, h _ (σ.base.1 k)]
theorem Std.conj' {ω' : IntLatticeEnd l} (h : ∀ v ∈ Set.range H.wt, ω v ∈ Set.range H.wt) (h' : ∀ v ∈ Set.range H.wt, ω' v ∈ Set.range H.wt)
    (k : ω' * ω = 1) (c : LocalPowers H i j m ν) (c' : LocalPowers H i' j' m' ν') (e : H.wt i' = ω (H.wt i)) :
    ω * reflection3 (H.wt i) ν = reflection3 (H.wt i') ν' * ω := by
  have s : ∀ d, ∀ v ∈ Set.range H.wt, ω v ⬝ᵥ ν' - v ⬝ᵥ ν = d → v - d • H.wt i ∈ Set.range H.wt ∧
      ω (v - d • H.wt i) ⬝ᵥ ν' - (v - d • H.wt i) ⬝ᵥ ν = d := fun d v a b => ⟨by
    have := h' _ (σ.reflection_preserves_weights c' (h _ (σ.reflection_preserves_weights c a)))
    rwa [show reflection3 (H.wt i') ν' (ω (reflection3 (H.wt i) ν v)) = ω (v - d • H.wt i) by
      simp only [reflection_apply2, map_sub, map_smul, ← e, sub_dotProduct, smul_dotProduct, c'.two, ← b, smul_eq_mul]
      module, ← Module.End.mul_apply, k] at this, by simp only [map_sub, map_smul, ← e, sub_dotProduct, smul_dotProduct, c.two, c'.two, smul_eq_mul]; omega⟩
  refine LinearMap.ext fun v => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, reflection_apply2, reflection_apply2, map_sub, map_smul, ← e, σ.linear_pairing_ext (ω := ω) (ν := ν) (ν' := ν') ?_ v]
  rintro _ ⟨b, rfl⟩
  obtain ⟨a1, a2⟩ := s _ _ ⟨b, rfl⟩ rfl
  obtain ⟨a3, hA3Spec⟩ := s _ _ a1 a2
  obtain ⟨⟨a, hAMem⟩, -⟩ := s _ _ a3 hA3Spec
  have := c.rowSchedule b
  have := c.rowSchedule a
  simp only [hAMem, sub_dotProduct, smul_dotProduct, c.two, smul_eq_mul] at this
  omega
theorem Std.conj (h : ω ∈ weylSubmonoid H Λ) (c : LocalPowers H i j m ν) (c' : LocalPowers H i' j' m' ν') (e : H.wt i' = ω (H.wt i)) :
    ω * reflection3 (H.wt i) ν = reflection3 (H.wt i') ν' * ω :=
  let ⟨_, a, _, b⟩ := weylMonoid_le_invertible h; σ.conj' (σ.weyl_preserves_weights_and_lattice h).1 (σ.weyl_preserves_weights_and_lattice a).1 b c c' e
theorem Std.dual_apply_sum_mul_eval (hWitness : SlotIndex H ρ Λ v) : ∃ i j m ν, LocalPowers H i j m ν ∧ IsSimpleSlot H ρ Λ (H.wt i) ∧ 0 < v ⬝ᵥ ν := by
  obtain ⟨b, rfl⟩ := hWitness.1
  obtain ⟨_, _, μ, d⟩ := σ.exists_sl2_data hWitness.discriminant_ne_zero_of_adjoint
  by_contra! e
  refine absurd (d.two ▸ dotProduct_nonpos_of_simple (ν := μ) ?_ hWitness) (by norm_num)
  rintro a h
  obtain ⟨i, rfl⟩ := h.1.1
  obtain ⟨j, m, ν, c⟩ := σ.exists_sl2_data h.1.discriminant_ne_zero_of_adjoint
  have a1 := c.weight_sum2 μ
  rw [Finset.sum_congr rfl fun a _ => mul_comm _ _, d.weight_sum2] at a1
  exact nonpos_of_mul_nonpos_right (a1 ▸ mul_nonpos_of_nonneg_of_nonpos d.scaled_adjoint_product_nonneg.le (e i j m ν c h)) c.scaled_adjoint_product_nonneg

variable (r : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → H.wt i ⬝ᵥ ρ ≠ 0)
include r
theorem Std.degree_blockSum_ge (hWitness : v ∈ Set.range H.wt) (h : v ∈ Λ) (h0 : v ≠ 0) : SlotIndex H ρ Λ v ∨ SlotIndex H ρ Λ (-v) := by
  obtain ⟨b, rfl⟩ := hWitness
  exact (r b h0 h).lt_or_gt.symm.imp (fun a => ⟨⟨b, rfl⟩, h, a⟩) fun a => ⟨σ.neg_mem_weights ⟨b, rfl⟩, neg_mem h, by simpa using a⟩
theorem Std.weyl_maps_positive_to_signed (h : ω ∈ weylSubmonoid H Λ) (hWitness : SlotIndex H ρ Λ v) : SlotIndex H ρ Λ (ω v) ∨ SlotIndex H ρ Λ (-ω v) :=
  σ.degree_blockSum_ge r ((σ.weyl_preserves_weights_and_lattice h).1 v hWitness.1) (σ.weyl_preserves_lattice h hWitness.2.1) fun e => let ⟨ω', _, _, b⟩ := weylMonoid_le_invertible h
    hWitness.discriminant_ne_zero_of_adjoint ((LinearMap.congr_fun b v).symm.trans (by rw [Module.End.mul_apply, e, map_zero]))
theorem Std.simpleReflection_permutes_positive (c : LocalPowers H i j m ν) (s : IsSimpleSlot H ρ Λ (H.wt i)) (hWitness : SlotIndex H ρ Λ v) (e : v ≠ H.wt i) : SlotIndex H ρ Λ (reflection3 (H.wt i) ν v) := by
  refine (σ.weyl_maps_positive_to_signed r (reflection_mem_weylMonoid c s.1.2.1) hWitness).resolve_right fun h => ?_
  have d : 0 < v ⬝ᵥ ν := by
    have := h.2.2
    rw [neg_dotProduct, dot_reflection_swap] at this
    exact pos_of_mul_pos_left (b := H.wt i ⬝ᵥ ρ) (by have := hWitness.2.2; omega) s.1.2.2.le
  have k := (σ.degree_blockSum_ge r (σ.sub_mem_range_and_reflection_mem_range c hWitness.1 d).1 (sub_mem hWitness.2.1 s.1.2.1) (sub_ne_zero.2 e)).resolve_right fun k => s.2 _ _ hWitness k (by abel)
  obtain ⟨b, rfl⟩ := hWitness.1
  obtain f | f : H.wt b ⬝ᵥ ν = 1 ∨ H.wt b ⬝ᵥ ν = 2 := by have := c.rowSchedule b; omega
  · exact k.not_slotIndex_and_neg (by rwa [reflection_apply2, f, one_smul] at h)
  · exact s.2 _ _ k h (by rw [reflection_apply2, f]; module)
theorem Std.slotIndex_induction_reflection {p : (Fin l → ℤ) → Prop} (hs : ∀ v, IsSimpleSlot H ρ Λ v → p v) (hr : ∀ i j m ν, LocalPowers H i j m ν → IsSimpleSlot H ρ Λ (H.wt i) →
    ∀ v, SlotIndex H ρ Λ v → p v → p (reflection3 (H.wt i) ν v)) (hWitness : SlotIndex H ρ Λ v) : p v := positiveRoot_height_induction (fun v a ih => by
  obtain ⟨i, j, m, ν, c, s, d⟩ := σ.dual_apply_sum_mul_eval a
  by_cases e : v = H.wt i
  · exact hs v (e ▸ s)
  · have := σ.simpleReflection_permutes_positive r c s a e
    exact c.reflection_involutive v ▸ hr i j m ν c s _ this (ih _ this (by rw [dot_reflection_swap]; exact sub_lt_self _ (mul_pos d s.1.2.2)))) hWitness
theorem Std.weylMonoid_eq_closure_simple : weylSubmonoid H Λ = .closure (liftedSum H (IsSimpleSlot H ρ Λ)) := by
  refine le_antisymm (Submonoid.closure_le.2 ?_) (Submonoid.closure_mono fun _ ⟨i, j, m, ν, c, s, e⟩ => ⟨i, j, m, ν, c, s.1.2.1, e⟩)
  have k := fun v => σ.slotIndex_induction_reflection r (v := v) (p := fun v => ∀ i j m ν, LocalPowers H i j m ν → H.wt i = v → reflection3 (H.wt i) ν ∈
      Submonoid.closure (liftedSum H (IsSimpleSlot H ρ Λ))) (fun v s i j m ν c e => Submonoid.subset_closure ⟨i, j, m, ν, c, e ▸ s, rfl⟩) (by
    intro i j m ν c s v a ih i' j' m' ν' c' e
    obtain ⟨b, rfl⟩ := a.1
    obtain ⟨_, _, _, d⟩ := σ.exists_sl2_data a.discriminant_ne_zero_of_adjoint
    have t : _ ∈ Submonoid.closure (liftedSum H (IsSimpleSlot H ρ Λ)) := Submonoid.subset_closure ⟨i, j, m, ν, c, s, rfl⟩
    have := mul_mem (mul_mem t (ih _ _ _ _ d rfl)) t
    rwa [σ.conj (reflection_mem_weylMonoid c s.1.2.1) d c' e, mul_assoc, c.reflection_mul_self2, mul_one] at this)
  rintro _ ⟨i, j, m, ν, c, h, rfl⟩
  exact (σ.degree_blockSum_ge r ⟨i, rfl⟩ h c.coroot2).elim (fun a => k _ a _ _ _ _ c rfl) fun a => c.project2 ▸ k _ a _ _ _ _ c.symm c.neg2
theorem Std.exists_list_nodup_mem_iff {L : List (IntLatticeEnd l)} (h : ∀ s ∈ L, s ∈ liftedSum H (IsSimpleSlot H ρ Λ)) : L.prod ∈ weylSubmonoid H Λ :=
  σ.weylMonoid_eq_closure_simple r ▸ list_prod_mem fun s a => Submonoid.subset_closure (h s a)
theorem Std.exists_shorter_reflection_word (c : LocalPowers H i j m ν) (s : IsSimpleSlot H ρ Λ (H.wt i)) (L : List (IntLatticeEnd l)) (h : ∀ s ∈ L, s ∈ liftedSum H (IsSimpleSlot H ρ Λ))
    (e : SlotIndex H ρ Λ (-L.prod (H.wt i))) :
    ∃ L' : List (IntLatticeEnd l), (∀ s ∈ L', s ∈ liftedSum H (IsSimpleSlot H ρ Λ)) ∧ L'.length < L.length ∧ L'.prod = L.prod * reflection3 (H.wt i) ν := by
  induction L with
  | nil => exact (s.1.not_slotIndex_and_neg e).elim
  | cons t L ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
    rcases σ.weyl_maps_positive_to_signed r (σ.exists_list_nodup_mem_iff r h2) s.1 with a | a
    · obtain ⟨i', j', m', ν', c', s', rfl⟩ := h1
      exact ⟨L, h2, by simp, by rw [List.prod_cons, mul_assoc, σ.conj (σ.exists_list_nodup_mem_iff r h2) c c'
        (by_contra fun f => (σ.simpleReflection_permutes_positive r c' s' a (Ne.symm f)).not_slotIndex_and_neg e), ← mul_assoc, c'.reflection_mul_self2, one_mul]⟩
    · obtain ⟨L', a1, a2, a3⟩ := ih h2 a
      exact ⟨t :: L', List.forall_mem_cons.2 ⟨h1, a1⟩, by simpa, by simp [a3, mul_assoc]⟩
theorem Std.weylMonoid_induction {p : IntLatticeEnd l → Prop} (h1 : p 1) (hs : ∀ ω ∈ weylSubmonoid H Λ, ∀ i j m ν, LocalPowers H i j m ν → IsSimpleSlot H ρ Λ (H.wt i) →
    SlotIndex H ρ Λ (ω (H.wt i)) → p ω → p (ω * reflection3 (H.wt i) ν)) (h : ω ∈ weylSubmonoid H Λ) : p ω := by
  obtain ⟨L, a, rfl⟩ := Submonoid.exists_list_of_mem_closure ((σ.weylMonoid_eq_closure_simple r).le h)
  clear h
  induction e : L.length using Nat.strong_induction_on generalizing L with
  | _ k ih =>
    obtain rfl | ⟨L, t, rfl⟩ := L.eq_nil_or_concat'
    · exact h1
    obtain ⟨i, j, m, ν, c, s, rfl⟩ := a t (by simp)
    have b := fun s h => a s (List.mem_append_left _ h)
    rw [List.prod_append, List.prod_singleton]
    rw [List.length_append, List.length_singleton] at e
    rcases σ.weyl_maps_positive_to_signed r (σ.exists_list_nodup_mem_iff r b) s.1 with d | d
    · exact hs _ (σ.exists_list_nodup_mem_iff r b) i j m ν c s d (ih _ (by omega) L b rfl)
    · obtain ⟨L', a1, a2, a3⟩ := σ.exists_shorter_reflection_word r c s L b d
      exact a3 ▸ ih _ (by omega) L' a1 rfl
theorem Std.weyl_mem_stabilizer_of_nonneg (d : ∀ v, SlotIndex H ρ Λ v → 0 ≤ v ⬝ᵥ ν) (h : ω ∈ weylSubmonoid H Λ) :
    (∀ v, SlotIndex H ρ Λ v → 0 ≤ ω v ⬝ᵥ ν) → ω ∈ weylSubmonoid H (hPrimeCase Λ ν) :=
  σ.weylMonoid_induction r (p := fun ω => (∀ v, SlotIndex H ρ Λ v → 0 ≤ ω v ⬝ᵥ ν) → ω ∈ weylSubmonoid H (hPrimeCase Λ ν))
    (fun _ => one_mem _) (fun ω a i j m μ c s b ih k => by
      obtain ⟨i', e⟩ := b.1
      obtain ⟨_, _, _, c'⟩ := σ.exists_sl2_data (i := i') (e ▸ b.discriminant_ne_zero_of_adjoint)
      have z : H.wt i' ⬝ᵥ ν = 0 := by
        have := d _ b; have := k _ s.1
        rw [Module.End.mul_apply, c.reflection_self, map_neg, neg_dotProduct] at this
        rw [e]; omega
      rw [σ.conj a c c' e] at k ⊢
      exact mul_mem (reflection_mem_weylMonoid c' ⟨e ▸ b.2.1, z⟩) (ih fun v f => by simpa [dot_reflection_swap, z] using k v f)) h
theorem Std.eq_of_weyl_pairing (d : ∀ v, SlotIndex H ρ Λ v → 0 ≤ v ⬝ᵥ ν) (d' : ∀ v, SlotIndex H ρ Λ v → 0 ≤ v ⬝ᵥ ν') (h : ω ∈ weylSubmonoid H Λ) :
    (∀ v, ω v ⬝ᵥ ν' = v ⬝ᵥ ν) → ν' = ν :=
  σ.weylMonoid_induction r (p := fun ω => (∀ v, ω v ⬝ᵥ ν' = v ⬝ᵥ ν) → ν' = ν) (fun k => funext fun s => by simpa using k (Pi.single s 1))
    (fun ω a i j m μ c s b ih k => ih fun v => by
      have h1 := d' _ b; have h2 := d _ s.1; have h3 := k (H.wt i); have h4 := k (reflection3 (H.wt i) μ v)
      rw [Module.End.mul_apply, c.reflection_self, map_neg, neg_dotProduct] at h3
      rw [Module.End.mul_apply, c.reflection_involutive, dot_reflection_swap, show H.wt i ⬝ᵥ ν = 0 by omega] at h4
      omega) h
theorem Std.weyl_eq_one_of_preserves_positive (h : ω ∈ weylSubmonoid H Λ) : (∀ v, SlotIndex H ρ Λ v → SlotIndex H ρ Λ (ω v)) → ω = 1 :=
  σ.weylMonoid_induction r (p := fun ω => (∀ v, SlotIndex H ρ Λ v → SlotIndex H ρ Λ (ω v)) → ω = 1) (fun _ => rfl)
    (fun ω _ i j m μ c s b _ k => (b.not_slotIndex_and_neg (by simpa [c.reflection_self] using k _ s.1)).elim) h

end PureShimura2.FiniteGrowthAlgebra
