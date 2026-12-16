/- Reading edition
Computes squared norm changes under compatible opposite shifts and bounds support fiber
limit norms for families with constant Gram data or orthogonal opposite perturbations.
-/

module

public import P.PrimeCoordinates.S.SharpProjectiveFiltrationNormBounds
import P.PrimeCoordinates.C.ConjugationLimitExtensions

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace LocalModels

theorem norm_sq_box_opposite_shifts {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {n n' x : X} (h : n ⊞₂ n' = 0)
    (hx : PairingSumZero n n' x) (a b : ℝ≥0) :
    norm2 (x ⊞₂ a • n ⊞₂ b • n') ^ 2 = norm2 x ^ 2 + 2 * (a - b) * pairing2 x n + (a - b) ^ 2 * norm2 n ^ 2 := by
  have hn : PairingSumZero n n' (a • n) := (compatible_self_of_box_eq_zero h).smul a
  have h₁ : pairing2 (x ⊞₂ a • n) n + pairing2 (x ⊞₂ a • n) n' = 0 := PairingSumZero.box h hx hn
  have h₂ := PairingSumZero.inner_box_of_compatible h hx hn
  rw [inner_smul_right2, inner_self, inner_comm, inner_comm n x] at h₂
  rw [normOf_box_sq, normOf_box_sq, normOf_smul, normOf_smul, inner_smul_right2, inner_smul_right2, (norm_inner_dist_of_box_eq_zero h).1,
    show pairing2 (x ⊞₂ a • n) n' = -(pairing2 x n + a * norm2 n ^ 2) by linarith]
  ring

variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {N : Finset (OnePoint K)} {z y : OnePoint K → UnitFiltration M} {n n' : UnitFiltration M}

omit [Infinite K] in
theorem cancelsOnSteps_iff_orthogonal2 (h : Filtration2.IsOpposite n n') {x : UnitFiltration M} : Filtration2.CancelsOnSteps n n' x ↔ PairingSumZero n n' x := h.compatible_iff_inner_add_eq_zero x
omit [Infinite K] in
theorem is_opposite_symm (h : Filtration2.IsOpposite n n') : Filtration2.IsOpposite n' n := (box_comm _ _).trans h

theorem gram_fiber_limit_eq_sum (h : Filtration2.IsOpposite n n') (hk : ∀ v ∈ N, Filtration2.CancelsOnSteps n n' (z v)) (s) :
    pairing2 (supportFiberLimit p N z s) n = ∑ v ∈ N, pairing2 (z v) n := by
  have h₁ := sum_gram_le_supportFiberLimit p N z s n
  have h₂ := sum_gram_le_supportFiberLimit p N z s n'
  have h₃ := h.inner_add_inner_nonpos (supportFiberLimit p N z s)
  have h₄ : ∑ v ∈ N, pairing2 (z v) n + ∑ v ∈ N, pairing2 (z v) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun v hWitness => (h.compatible_iff_inner_add_eq_zero _).1 (hk v hWitness)
  linarith

theorem fiber_norm_sq_opposite_shifts (h : Filtration2.IsOpposite n n') (hk : ∀ v ∈ N, Filtration2.CancelsOnSteps n n' (z v)) (a b : OnePoint K → ℝ≥0) (s) :
    norm2 (supportFiberLimit p N (fun v => z v ⊞₂ a v • n ⊞₂ b v • n') s) ^ 2 = norm2 (supportFiberLimit p N z s) ^ 2 +
      2 * ((∑ v ∈ N, a v : ℝ≥0) - (∑ v ∈ N, b v : ℝ≥0)) * ∑ v ∈ N, pairing2 (z v) n +
      ((∑ v ∈ N, a v : ℝ≥0) - (∑ v ∈ N, b v : ℝ≥0)) ^ 2 * norm2 n ^ 2 := by
  have hk' : ∀ v ∈ N, Filtration2.CancelsOnSteps n' n (z v ⊞₂ a v • n) := fun v hWitness => (cancelsOnSteps_iff_orthogonal2 (is_opposite_symm h)).2
    (PairingSumZero.box h ((cancelsOnSteps_iff_orthogonal2 h).1 (hk v hWitness)) ((compatible_self_of_box_eq_zero h).smul _)).symm
  rw [support_fiber_add_smul p N _ s (is_opposite_symm h) hk' b, support_fiber_add_smul p N z s h hk a,
    norm_sq_box_opposite_shifts h ((cancelsOnSteps_iff_orthogonal2 h).1 (support_fiber_cancels_on_steps p N z s h hk)), gram_fiber_limit_eq_sum h hk]

section ClassicalArguments
open Classical
variable {a : OnePoint K}
omit [Field K] [Infinite K] in
private theorem sum_single_indicator_eq_one (ha : a ∈ N) : ∑ v ∈ N, (if v = a then 1 else 0 : ℝ≥0) = 1 := by simp [ha]
omit [Field K] [Infinite K] in
private theorem sum_constant_except_one (ha : a ∈ N) (c : ℝ≥0) :
    ((∑ v ∈ N, (if v = a then 0 else c) : ℝ≥0) : ℝ) = (N.card - 1) * c := by
  rw [← Finset.add_sum_erase _ _ ha, ite_eq_left rfl, zero_add,
    Finset.sum_congr rfl (g := fun _ => c) fun v hWitness => ite_eq_right (Finset.ne_of_mem_erase hWitness), Finset.sum_const,
    Finset.card_erase_of_mem ha, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast,
    Nat.cast_sub (Finset.card_pos.2 ⟨a, ha⟩), Nat.cast_one]

theorem fiber_norm_le_sum_erase_shift (h : Filtration2.IsOpposite n n') (hk : ∀ v ∈ N, Filtration2.CancelsOnSteps n n' (z v)) (ha : a ∈ N) (hza : z a = n)
    {c : ℝ≥0} (hc : (N.card - 1 : ℝ) * c = 1) (s) :
    norm2 (supportFiberLimit p N z s) ≤ ∑ v ∈ N.erase a, norm2 (z v ⊞₂ c • n) := by
  set u : OnePoint K → UnitFiltration M := fun v => if v = a then 0 else z v ⊞₂ c • n with hu
  have hku : ∀ v ∈ N, Filtration2.CancelsOnSteps n n' (u v) := fun v hWitness => (cancelsOnSteps_iff_orthogonal2 h).2 <| by
    simp only [hu]
    split_ifs
    exacts [compatible_zero _ _, PairingSumZero.box h ((cancelsOnSteps_iff_orthogonal2 h).1 (hk v hWitness)) ((compatible_self_of_box_eq_zero h).smul _)]
  have e : ∀ v ∈ N, z v = u v ⊞₂ (if v = a then 1 else 0 : ℝ≥0) • n ⊞₂ (if v = a then 0 else c) • n' := by
    intro v hWitness
    by_cases hva : v = a
    · simp [hu, hva, hza]
    · simpa [hu, hva] using
        (PairingSumZero.box_add_cancel_of_orthogonal (smul_box_eq_zero h c) (x := z v) (((cancelsOnSteps_iff_orthogonal2 h).1 (hk v hWitness)).smul_left2 c)).symm
  have h₁ := fiber_norm_sq_opposite_shifts (p := p) h hku (fun v => if v = a then 1 else 0) (fun v => if v = a then 0 else c) s
  rw [← supportFiberLimit_congr p N z _ s e, sum_single_indicator_eq_one ha, sum_constant_except_one ha, hc] at h₁
  have h₂ : norm2 (supportFiberLimit p N z s) = norm2 (supportFiberLimit p N u s) :=
    (sq_eq_sq₀ (normOf_nonneg _) (normOf_nonneg _)).1 (by simpa using h₁)
  refine h₂.trans_le ((norm_supportFiberLimit_le p N u s).trans_eq ?_)
  rw [← Finset.add_sum_erase _ _ ha, show u a = 0 from ite_eq_left rfl, normOf_zero, zero_add]
  exact Finset.sum_congr rfl fun v hWitness => congrArg norm2 (ite_eq_right (Finset.ne_of_mem_erase hWitness))

theorem fiber_norm_sq_le_of_constant_gram {q : ℕ} (hq : N.card = q + 1) (h0 : 0 < q) {m t : ℝ} (hm : ∀ v ∈ N, norm2 (z v) ^ 2 = m)
    (ht : ∀ v ∈ N, ∀ v' ∈ N, v ≠ v' → pairing2 (z v) (z v') = t) (s) :
    norm2 (supportFiberLimit p N z s) ^ 2 ≤ (q ^ 2 + 1) * m + 2 * q * t := by
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < N.card by omega)
  obtain ⟨M', d, V', hd⟩ := FiniteRankModel.exists_asymptotic_compatibility M (z a)
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have h₁ := fiber_norm_le_sum_erase_shift (p := p) (z := fun v => d.toFiltration3 (z v)) hd.isOpposite (fun v _ => hd.eval_pairing_cancels _) ha rfl
    (c := (q : ℝ≥0)⁻¹) (by rw [hq]; push_cast; field_simp; ring) s
  set r := √(m + m / q ^ 2 + 2 * t / q) with hr
  have hNormSqErase : ∀ v ∈ N.erase a, norm2 (d.toFiltration3 (z v) ⊞₂ (q : ℝ≥0)⁻¹ • d.toFiltration3 (z a)) ^ 2 = m + m / q ^ 2 + 2 * t / q := by
    intro v hWitness
    have hvMem := Finset.mem_of_mem_erase hWitness
    rw [normOf_box_sq, normOf_smul, inner_smul_right2, hd.pairing_preserved, norm_toFiltration, norm_toFiltration, mul_pow, hm v hvMem, hm a ha,
      ht v hvMem a ha (Finset.ne_of_mem_erase hWitness)]
    push_cast
    ring
  obtain ⟨b, hb⟩ := Finset.card_pos.1 (show 0 < (N.erase a).card by rw [Finset.card_erase_of_mem ha]; omega)
  have hrSq : r ^ 2 = m + m / q ^ 2 + 2 * t / q := Real.sq_sqrt (hNormSqErase b hb ▸ sq_nonneg _)
  rw [Finset.sum_congr rfl (g := fun _ => r) fun v hWitness => by rw [hr, ← hNormSqErase v hWitness, Real.sqrt_sq (normOf_nonneg _)],
    Finset.sum_const, Finset.card_erase_of_mem ha, hq, Nat.add_sub_cancel, nsmul_eq_mul] at h₁
  calc norm2 (supportFiberLimit p N z s) ^ 2 ≤ (q * r) ^ 2 :=
        pow_le_pow_left₀ (normOf_nonneg _) ((norm_support_fiber_le_of_map p N z s d s).trans h₁) 2
    _ = (q ^ 2 + 1) * m + 2 * q * t := by rw [mul_pow, hrSq]; field_simp

theorem fiber_norm_sq_one_opposite_shift (h : Filtration2.IsOpposite n n') (hk : ∀ v ∈ N, Filtration2.CancelsOnSteps n n' (z v)) (h0 : ∀ v ∈ N, pairing2 (z v) n = 0)
    (ha : a ∈ N) (hya : y a = z a ⊞₂ n) (hy : ∀ v ∈ N, v ≠ a → y v = z v ⊞₂ n') (s) :
    norm2 (supportFiberLimit p N y s) ^ 2 = norm2 (supportFiberLimit p N z s) ^ 2 + (N.card - 2) ^ 2 * norm2 n ^ 2 := by
  have e : ∀ v ∈ N, y v = z v ⊞₂ (if v = a then 1 else 0 : ℝ≥0) • n ⊞₂ (if v = a then 0 else 1 : ℝ≥0) • n' := by
    intro v hWitness
    by_cases hva : v = a
    · simp [hva, hya]
    · simp [hva, hy v hWitness hva]
  rw [supportFiberLimit_congr p N y _ s e, fiber_norm_sq_opposite_shifts h hk, sum_single_indicator_eq_one ha, sum_constant_except_one ha, Finset.sum_eq_zero h0]
  push_cast
  ring
end ClassicalArguments

omit [Infinite K] in
theorem exists_dim_preserving_hom_of_opposite (hM : M.mass2 = 1) {b b' : UnitFiltration M} (h : Filtration2.IsOpposite b b') :
    ∃ (M' : FiniteRankModel.{0} K) (φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel) (hφ : ∀ A : M.Sub Unit, FiniteRankModel.relativeDimension (M := M') (φ.app Unit A) = FiniteRankModel.relativeDimension A)
      (c : FiniteRankModel.DimensionPreservingMap M M'), FiniteRankModel.AsymptoticCompatibility c b (FiniteRankModel.mapFiltration φ hφ b') ∧
        ∀ x, Filtration2.CancelsOnSteps b b' x → c.toFiltration3 x = FiniteRankModel.mapFiltration φ hφ x := by
  let a : GroupAction2 PUnit.{1} M :=
    { hom _ := { app ι _ := BoundedLatticeHom.id _, mapComm _ _ := rfl, comapComm _ _ := rfl }
      one _ _ _ := rfl, mul _ _ _ _ _ := rfl, size2 _ _ _ _ := rfl }
  obtain ⟨T, E, c, h₁, h₂, -⟩ := exists_ext_compat_pair (AdmissibleData.identityDefect ⟨M, a, hM⟩) b b' h (fun _ => rfl) fun _ => rfl
  exact ⟨T.src.M, E.i.hom, E.i.size2 Unit, c.toDimensionPreservingMap, h₁, h₂⟩

theorem fiber_norm_sq_le_add_opposite_family (hM : M.mass2 = 1) {m : ℝ} (hy : EqualNormOppositeFamily N y m) (h2 : 2 ≤ N.card)
    (h0 : ∀ v ∈ N, ∀ v' ∈ N, pairing2 (z v) (y v') = 0) (s) :
    norm2 (supportFiberLimit p N (fun v => z v ⊞₂ y v) s) ^ 2 ≤ norm2 (supportFiberLimit p N z s) ^ 2 + (N.card - 2) ^ 2 * m ^ 2 := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < N.card from h2)
  have ho := hy.pairwise_opposite_on a ha b hb hab
  obtain ⟨M', φ, hφ, c, hc, hi⟩ := exists_dim_preserving_hom_of_opposite hM ho
  have hFiltProp : ∀ v ∈ N, Filtration2.CancelsOnSteps (y a) (y b) (z v) := fun v hWitness =>
    (ho.compatible_iff_inner_add_eq_zero _).2 (by rw [h0 v hWitness a ha, h0 v hWitness b hb, add_zero])
  have hMapYa : c.toFiltration3 (y a) = FiniteRankModel.mapFiltration φ hφ (y a) := hi _ ((cancelsOnSteps_iff_orthogonal2 ho).2 (compatible_self_of_box_eq_zero ho))
  have hMapYv : ∀ v ∈ N, v ≠ a → c.toFiltration3 (y v) = FiniteRankModel.mapFiltration φ hφ (y b) := fun v hWitness hva => by
    have hav := hy.pairwise_opposite_on a ha v hWitness hva.symm
    have h₁ := (opposite_cancels_map hc hav ((cancelsOnSteps_iff_orthogonal2 hav).2 (compatible_self_of_box_eq_zero hav))).1
    exact hc.isOpposite.box_right_cancel (hc.eval_pairing_cancels _) ((cancelsOnSteps_iff_orthogonal2 hc.isOpposite).2 (compatible_self_of_box_eq_zero (is_opposite_symm hc.isOpposite)).symm)
      (Eq.trans (is_opposite_symm h₁) (Eq.symm (is_opposite_symm hc.isOpposite)))
  have box : ∀ v ∈ N, ∀ u ∈ N, c.toFiltration3 (y v) = FiniteRankModel.mapFiltration φ hφ (y u) →
      c.toFiltration3 (z v ⊞₂ y v) = FiniteRankModel.mapFiltration φ hφ (z v) ⊞₂ FiniteRankModel.mapFiltration φ hφ (y u) := fun v hWitness u hu e => by
    rw [toFiltration_box_of_gram_le c (by rw [hi _ (hFiltProp v hWitness), e, gram_mapFiltration, h0 v hWitness u hu, h0 v hWitness v hWitness]), hi _ (hFiltProp v hWitness), e]
  have h₁ := fiber_norm_sq_one_opposite_shift (p := p) (z := fun v => FiniteRankModel.mapFiltration φ hφ (z v)) (y := fun v => c.toFiltration3 (z v ⊞₂ y v))
    ((mapFiltration_isOpposite_iff φ hφ).2 ho) (fun v hWitness => (mapFiltration_cancelsOnSteps_iff φ hφ).2 (hFiltProp v hWitness))
    (fun v hWitness => (gram_mapFiltration φ hφ _ _).trans (h0 v hWitness a ha)) ha (box a ha a ha hMapYa)
    (fun v hWitness hva => box v hWitness b hb (hMapYv v hWitness hva)) s
  rw [supportFiberLimit_map, norm_mapFiltration, norm_mapFiltration, hy.norm a ha] at h₁
  exact h₁ ▸ pow_le_pow_left₀ (normOf_nonneg _) (norm_support_fiber_le_of_map p N _ s c s) 2

end AuxiliaryTheory.PrimeCoordinates
