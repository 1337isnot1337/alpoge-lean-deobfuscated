/- Reading edition
Counts roots with multiplicity in the residue disk around a constant, proves additivity
under products, and shows the count equals the root multiplicity of the reduced polynomial
by induction on degree.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {b : Valuation Ω ℝ≥0}

private noncomputable def diskRootCount (b : Valuation Ω ℝ≥0) (l : L) (p : Polynomial Ω) : ℤ :=
  ∑ᶠ (c : Ω) (_ : b (c - algebraMap L Ω l) < 1), (p.rootMultiplicity c : ℤ)

private theorem finite_disk_roots (l : L) {p : Polynomial Ω} (hp : p ≠ 0) :
    {c | b (c - algebraMap L Ω l) < 1 ∧ (p.rootMultiplicity c : ℤ) ≠ 0}.Finite := by
  refine (p.roots.toFinset.finite_toSet).subset fun c hc => ?_
  have h0 : 0 < p.rootMultiplicity c := by
    have := hc.2
    omega
  simpa [Multiset.mem_toFinset, mem_roots hp] using (rootMultiplicity_pos hp).1 h0

private theorem diskRootCount_mul (l : L) {p q : Polynomial Ω} (hp : p ≠ 0) (hq : q ≠ 0) :
    diskRootCount b l (p * q) = diskRootCount b l p + diskRootCount b l q := by
  unfold diskRootCount
  rw [← finsum_cond_add _ (finite_disk_roots l hp) (finite_disk_roots l hq)]
  refine finsum_congr fun c => finsum_congr fun _ => ?_
  rw [rootMultiplicity_mul (mul_ne_zero hp hq)]
  push_cast
  rfl

private theorem diskRootCount_C (l : L) (a : Ω) : diskRootCount b l (C a) = 0 := by
  simp [diskRootCount, rootMultiplicity_C]

private theorem diskRootCount_X_sub_C (l : L) (c : Ω) :
    diskRootCount b l (X - C c) = if b (c - algebraMap L Ω l) < 1 then 1 else 0 := by
  unfold diskRootCount
  rw [finsum_cond_eq_finset_sum_filter _ _ {c} fun x _ hx => by
    rw [rootMultiplicity_X_sub_C] at hx
    by_contra h
    simp_all]
  by_cases h : b (c - algebraMap L Ω l) < 1 <;> simp [h, rootMultiplicity_X_sub_C]

private theorem reduces_C {a : Ω} {a' : L} (h : b (a - algebraMap L Ω a') < 1) :
    IsCoefficientwiseReduction b (C a) (C a') := by
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using h
  · simp [coeff_C, hk.ne']

private theorem reduces_X_sub_C {c : Ω} {c' : L} (h : b (c - algebraMap L Ω c') < 1) :
    IsCoefficientwiseReduction b (X - C c) (X - C c') := by
  intro k
  rcases k with _ | _ | k
  · rw [← b.map_neg]
    convert h using 2
    simp [coeff_X_zero]
    ring
  · simp [coeff_X]
  · simp [coeff_X]

private theorem reduces_one_sub_C_mul_X {d : Ω} (h : b d < 1) : IsCoefficientwiseReduction b (1 - C d * X) (1 : Polynomial L) := by
  intro k
  simp only [coeff_sub, coeff_one, coeff_C_mul_X]
  rcases k with _ | _ | k
  · simp
  · simpa using h
  · simp

private theorem exists_reduction_of_factor (hK : GaussNormAxioms L b) {p u q : Polynomial Ω} {p' u' : Polynomial L} (hpu : p = u * q)
    (hp : IsCoefficientwiseReduction b p p') (hp0 : p' ≠ 0) (hu : IsCoefficientwiseReduction b u u') (hu0 : u' ≠ 0) :
    ∃ q' : Polynomial L, IsCoefficientwiseReduction b q q' ∧ p' = u' * q' ∧ q' ≠ 0 := by
  have h1 : gaussNorm2 b u = 1 := le_antisymm (hK.size u u' hu).1 (not_lt.1 fun h => hu0 ((hK.size u u' hu).2.2 h))
  have h2 : gaussNorm2 b q ≤ 1 := by
    have := (hK.size p p' hp).1
    rwa [hpu, hK.mul, h1, one_mul] at this
  obtain ⟨q', hq⟩ := hK.red q h2
  have h3 : p' = u' * q' := hK.uniq p _ _ hp (hpu ▸ hK.addLe u q u' q' hu hq)
  exact ⟨q', hq, h3, fun h => hp0 (by simp [h3, h])⟩

private theorem ne_zero_of_reduction_ne_zero (hK : GaussNormAxioms L b) {p : Polynomial Ω} {p' : Polynomial L} (hp : IsCoefficientwiseReduction b p p')
    (hp0 : p' ≠ 0) : p ≠ 0 := by
  rintro rfl
  exact hp0 ((hK.size 0 p' hp).2.2 (by simp [(hK.zero 0).2]))

private theorem diskRootCount_of_natDegree_zero (hb : IsResidueSetting L b) (hK : GaussNormAxioms L b) (l : L) {p : Polynomial Ω} {p' : Polynomial L}
    (hd : p.natDegree = 0) (hp : IsCoefficientwiseReduction b p p') :
    diskRootCount b l p = p'.rootMultiplicity l := by
  have hle : b (p.coeff 0) ≤ 1 := by
    have := (hK.size p p' hp).1
    exact (hK.coeff p 0).trans this
  obtain ⟨a', ha'⟩ := hb.residue _ hle
  have hC : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hd
  have : p' = C a' := hK.uniq p _ _ hp (hC ▸ reduces_C ha')
  rw [hC, diskRootCount_C, this, rootMultiplicity_C]
  rfl

private theorem diskRootCount_eq_rootMultiplicity_aux (hb : IsResidueSetting L b) (hK : GaussNormAxioms L b) (l : L) (n : ℕ) :
    ∀ (p : Polynomial Ω) (p' : Polynomial L), p.natDegree = n → IsCoefficientwiseReduction b p p' → p' ≠ 0 →
      diskRootCount b l p = p'.rootMultiplicity l := by
  have := hb.closed
  induction n with
  | zero => exact fun p p' hd hp hp0 => diskRootCount_of_natDegree_zero hb hK l hd hp
  | succ n ih =>
    intro p p' hd hp hp0
    have hpne := ne_zero_of_reduction_ne_zero hK hp hp0
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root p (by
      rw [degree_eq_natDegree hpne, hd]; exact_mod_cast Nat.succ_ne_zero n)
    set q := p /ₘ (X - C c) with hqDef2
    have hpq : p = (X - C c) * q := ((mul_divByMonic_eq_iff_isRoot).2 hc).symm
    have hqDeg : q.natDegree = n := by
      rw [hqDef2, natDegree_divByMonic _ (monic_X_sub_C c), hd, natDegree_X_sub_C]; rfl
    have hqNeZero : q ≠ 0 := fun h => hpne (by rw [hpq, h, mul_zero])
    have hXSubCNe2 : (X - C c : Polynomial Ω) ≠ 0 := X_sub_C_ne_zero c
    by_cases hcb : b c ≤ 1
    · obtain ⟨c', hc'⟩ := hb.residue c hcb
      have hXSubCNe : (X - C c' : Polynomial L) ≠ 0 := X_sub_C_ne_zero c'
      obtain ⟨q', hq, hpq', hReduction59⟩ := exists_reduction_of_factor hK hpq hp hp0 (reduces_X_sub_C hc') hXSubCNe
      rw [hpq, diskRootCount_mul l hXSubCNe2 hqNeZero, diskRootCount_X_sub_C, ih q q' hqDeg hq hReduction59, hpq',
        rootMultiplicity_mul (mul_ne_zero hXSubCNe hReduction59), rootMultiplicity_X_sub_C]
      have key : b (c - algebraMap L Ω l) < 1 ↔ l = c' :=
        ⟨fun h => hb.eq_of_sub_algebra_map_lt_one h hc', fun h => h ▸ hc'⟩
      by_cases hl : l = c'
      · subst hl
        simp [hc']
      · simp [hl, key]
    · have hc0 : c ≠ 0 := by rintro rfl; simp at hcb
      have hInvLt : b c⁻¹ < 1 := by
        rw [map_inv₀]
        exact inv_lt_one_of_one_lt₀ (not_le.1 hcb)
      set u : Polynomial Ω := 1 - C c⁻¹ * X
      set q₂ : Polynomial Ω := C (-c) * q
      have hFactorEq : X - C c = C (-c) * u := by
        simp only [u, mul_sub, mul_one, ← mul_assoc, ← C_mul, neg_mul, mul_inv_cancel₀ hc0, C_neg, C_1]
        ring
      have hpu : p = u * q₂ := by rw [hpq, hFactorEq]; simp only [q₂]; ring
      have huNeZero : u ≠ 0 := fun h => hXSubCNe2 (by rw [hFactorEq, h, mul_zero])
      have hq2NeZero : q₂ ≠ 0 := mul_ne_zero (by simpa using hc0) hqNeZero
      have hq2Deg : q₂.natDegree = n := by rw [natDegree_C_mul (neg_ne_zero.2 hc0), hqDeg]
      obtain ⟨q', hq, hpq', hReduction59⟩ := exists_reduction_of_factor hK hpu hp hp0 (reduces_one_sub_C_mul_X hInvLt) one_ne_zero
      have hNotLt : ¬b (c - algebraMap L Ω l) < 1 := fun h => hcb (hb.le_one_of_sub_algebra_map_lt_one h)
      have hu : diskRootCount b     l u = 0 := by
        have h1 : diskRootCount     b l (X - C c) = diskRootCount b l (C (-c)) + diskRootCount b l u := by
          rw [hFactorEq, diskRootCount_mul l (by simpa using hc0) huNeZero]
        have h2 : (if b (c - algebraMap L Ω l) < 1 then (1 : ℤ) else 0) = 0 := by simp [hNotLt]
        rw [diskRootCount_X_sub_C, h2,      diskRootCount_C, zero_add] at h1
        exact h1.symm
      rw [hpu, diskRootCount_mul        l huNeZero hq2NeZero, hu, zero_add, ih q₂ q' hq2Deg hq hReduction59, hpq', one_mul]

theorem diskRootCount_eq_rootMultiplicity : ResidueDiskRootStep := by
  intro hPL L Ω _ _ _ b hb p p' l hp hp0
  exact diskRootCount_eq_rootMultiplicity_aux hb (hPL L Ω b hb) l _ p p' rfl hp hp0

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
