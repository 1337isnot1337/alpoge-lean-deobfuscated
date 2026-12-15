/- Reading edition
Expands squared norms of points shifted along opposite pairs in a cone metric, derives the
corresponding formulas for support fiber limits, and bounds limits of uniformly spread
families by mass and pairing data.
-/

module
public import P.PrimeCoordinates.E.EqualNormOppositeFamilies
import P.PrimeCoordinates.C.ConjugationLimitExtensionsPart2
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace LocalModels

theorem norm_sq_box_opposite_shifts {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {n n' x : X}
    (h : n ⊞₂ n' = 0) (hx : Orthogonal2 n n' x) (a b : ℝ≥0) : norm2 (x ⊞₂ a • n ⊞₂ b • n') ^ 2 =
      norm2 x ^ 2 + 2 * (a - b) * pairing2 x n + (a - b) ^ 2 * norm2 n ^ 2 := by
  obtain ⟨h1, h2, -⟩ := norm_inner_dist_of_box_eq_zero h
  have hn' : Orthogonal2 n n' n' := (compatible_self_of_box_eq_zero (by rw [box_comm]; exact h)).symm
  have e := Orthogonal2.inner_box_left_of_compatible (smul_box_eq_zero h a) (hx.smul_left2 a) (hn'.smul_left2 a)
  have hxn : pairing2 x n' = -pairing2 x n := by unfold Orthogonal2 at hx; linarith
  rw [inner_smul_right2, inner_comm n' n, h2, inner_comm n' x, hxn] at e
  rw [normOf_box_sq, normOf_box_sq, normOf_smul, normOf_smul, inner_smul_right2, inner_smul_right2, inner_comm _ n', e, h1]
  ring

variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]
variable {N : Finset (OnePoint K)} {z y : OnePoint K → TriBits M} {n n' : TriBits M}

omit [Infinite K] in
theorem compatible_iff_params_ok (h : Filtration2.IsOpposite n n') {x : TriBits M} : Filtration2.CancelsOnSteps n n' x ↔ Orthogonal2 n n' x :=
  h.compatible_iff_params_ok
omit [Infinite K] in
theorem is_opposite_symm (h : Filtration2.IsOpposite n n') : Filtration2.IsOpposite n' n := h.symm

theorem gram_fiber_limit_eq_sum (h : Filtration2.IsOpposite n n') (hk : ∀ v ∈ N, Filtration2.CancelsOnSteps n n' (z v)) (s) :
    pairing2 (supportFiberLimit p N z s) n = ∑ v ∈ N, pairing2 (z v) n := by
  have hp := h.compatible_iff_params_ok.1 (support_fiber_cancels_on_steps p N z s h hk)
  have h3 : ∑ v ∈ N, pairing2 (z v) n + ∑ v ∈ N, pairing2 (z v) n' = 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun v hWitness => h.compatible_iff_params_ok.1 (hk v hWitness)
  unfold Orthogonal2 at hp; linarith [sum_gram_le_supportFiberLimit p N z s n, sum_gram_le_supportFiberLimit p N z s n']

theorem fiber_norm_sq_opposite_shifts (h : Filtration2.IsOpposite n n') (hk : ∀ v ∈ N, Filtration2.CancelsOnSteps n n' (z v))
    (a b : OnePoint K → ℝ≥0) (s) :
    norm2 (supportFiberLimit p N (fun v => z v ⊞₂ a v • n ⊞₂ b v • n') s) ^ 2 = norm2 (supportFiberLimit p N z s) ^ 2 +
      2 * ((∑ v ∈ N, a v : ℝ≥0) - (∑ v ∈ N, b v : ℝ≥0)) * ∑ v ∈ N, pairing2 (z v) n +
      ((∑ v ∈ N, a v : ℝ≥0) - (∑ v ∈ N, b v : ℝ≥0)) ^ 2 * norm2 n ^ 2 := by
  have hk' : ∀ v ∈ N, Filtration2.CancelsOnSteps n' n (z v ⊞₂ a v • n) := fun v hWitness =>
    (h.compatible_box (hk v hWitness) (h.compatible_smul h.compatible_left (a v))).symm
  rw [support_fiber_add_smul p N _ s h.symm hk' b, support_fiber_add_smul p N z s h hk a,
    norm_sq_box_opposite_shifts h (h.compatible_iff_params_ok.1 (support_fiber_cancels_on_steps p N z s h hk)), gram_fiber_limit_eq_sum h hk]

section ClassicalSection
open Classical
variable {a : OnePoint K}
omit [Field K] [Infinite K] in
private theorem sum_single_indicator_eq_one (ha : a ∈ N) : ∑ v ∈ N, (if v = a then 1 else 0 : ℝ≥0) = 1 := by simp [ha]
omit [Field K] [Infinite K] in
private theorem sum_constant_except_one (ha : a ∈ N) (c : ℝ≥0) :
    ((∑ v ∈ N, (if v = a then 0 else c) : ℝ≥0) : ℝ) = (N.card - 1) * c := by
  rw [← Finset.add_sum_erase N _ ha, Finset.sum_congr rfl fun v hWitness =>
    show (if v = a then 0 else c) = c by simp [Finset.ne_of_mem_erase hWitness]]
  simp [Finset.card_erase_of_mem ha, NNReal.coe_sub (Nat.one_le_cast.2 (Finset.card_pos.2 ⟨a, ha⟩))]

theorem fiber_norm_le_sum_erase_shift (h : Filtration2.IsOpposite n n') (hk : ∀ v ∈ N, Filtration2.CancelsOnSteps n n' (z v)) (ha : a ∈ N)
    (hza : z a = n) {c : ℝ≥0} (hc : (N.card - 1 : ℝ) * c = 1) (s) :
    norm2 (supportFiberLimit p N z s) ≤ ∑ v ∈ N.erase a, norm2 (z v ⊞₂ c • n) := by
  have h0 : n ⊞₂ n' = 0 := h
  have hk' : ∀ v ∈ N, Filtration2.CancelsOnSteps n' n (z v ⊞₂ (if v = a then 0 else c) • n) := fun v hWitness =>
    (h.compatible_box (hk v hWitness) (h.compatible_smul h.compatible_left _)).symm
  have e := support_fiber_add_smul p N _ s h.symm hk' fun v => if v = a then 1 else 0
  have hw : ∑ v ∈ N, (if v = a then 0 else c) = 1 := NNReal.eq (by simpa [sum_constant_except_one ha c] using hc)
  rw [support_fiber_add_smul p N z s h hk, sum_single_indicator_eq_one ha, hw, one_smul, one_smul,
    h.box_opposite_cancel (support_fiber_cancels_on_steps p N z s h hk)] at e
  rw [← e]; refine (norm_supportFiberLimit_le p N _ s).trans (le_of_eq ?_); rw [← Finset.add_sum_erase N _ ha]
  simp only [↓reduceIte, hza, zero_smul', box_zero, one_smul, h0, normOf_zero, zero_add]
  exact Finset.sum_congr rfl fun v hWitness => by simp [Finset.ne_of_mem_erase hWitness, box_zero]

theorem fiber_norm_sq_le_of_constant_gram {q : ℕ} (hq : N.card = q + 1) (h0 : 0 < q) {m t : ℝ}
    (hm : ∀ v ∈ N, norm2 (z v) ^ 2 = m) (ht : ∀ v ∈ N, ∀ v' ∈ N, v ≠ v' → pairing2 (z v) (z v') = t) (s) :
    norm2 (supportFiberLimit p N z s) ^ 2 ≤ (q ^ 2 + 1) * m + 2 * q * t := by
  obtain ⟨a, ha⟩ : N.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨b, hb⟩ : (N.erase a).Nonempty :=
    Finset.card_pos.1 (by rw [Finset.card_erase_of_mem ha]; omega)
  obtain ⟨M', d, V', g⟩ := FiniteRankModel.exists_asymptotic_compatibility M (z a)
  have hQRealPos : (0 : ℝ) < q := by exact_mod_cast h0
  set c : ℝ≥0 := (q : ℝ≥0)⁻¹
  have hQMulCEqOne : (q : ℝ) * c = 1 := by simp [c, hQRealPos.ne']
  set X := m + c ^ 2 * m + 2 * c * t
  have hsq : ∀ v ∈ N.erase a, norm2 (d.toFiltration3 (z v) ⊞₂ c • d.toFiltration3 (z a)) ^ 2 = X := fun v hWitness => by
    obtain ⟨hva, hWitness⟩ := Finset.mem_erase.1 hWitness
    rw [normOf_box_sq, normOf_smul, inner_smul_right2, d.normOf_transfer, d.normOf_transfer, g.inner_eq_integral_mul, mul_pow, hm a ha,
      hm v hWitness, ht v hWitness a ha hva]; ring
  have hX : 0 ≤ X := hsq b hb ▸ sq_nonneg _
  have hle := (norm_support_fiber_le_of_map p N z s d s).trans (fiber_norm_le_sum_erase_shift (z := fun v => d.toFiltration3 (z v)) g.of_equiv2
    (fun v _ => g.eval_pairing_cancels _) ha rfl (c := c) (by rw [hq]; push_cast; simpa using hQMulCEqOne) s)
  rw [Finset.sum_congr rfl fun v hWitness =>
    show norm2 _ = √X by rw [← hsq v hWitness, Real.sqrt_sq (normOf_nonneg _)], Finset.sum_const,
    Finset.card_erase_of_mem ha, hq, nsmul_eq_mul, Nat.add_sub_cancel] at hle
  calc norm2 (supportFiberLimit p N z s) ^ 2 ≤ (q * √X) ^ 2 := pow_le_pow_left₀ (normOf_nonneg _) hle 2
    _ = (q ^ 2 + 1) * m + 2 * q * t := by
      rw [mul_pow, Real.sq_sqrt hX]
      linear_combination (m * (q * c + 1) + 2 * q * t) * hQMulCEqOne

theorem fiber_norm_sq_one_opposite_shift (h : Filtration2.IsOpposite n n') (hk : ∀ v ∈ N, Filtration2.CancelsOnSteps n n' (z v))
    (h0 : ∀ v ∈ N, pairing2 (z v) n = 0) (ha : a ∈ N) (hya : y a = z a ⊞₂ n)
    (hy : ∀ v ∈ N, v ≠ a → y v = z v ⊞₂ n') (s) :
    norm2 (supportFiberLimit p N y s) ^ 2 = norm2 (supportFiberLimit p N z s) ^ 2 + (N.card - 2) ^ 2 * norm2 n ^ 2 := by
  have e := fiber_norm_sq_opposite_shifts (p := p) h hk (fun v => if v = a then 1 else 0)
    (fun v => if v = a then 0 else 1) s
  rw [sum_single_indicator_eq_one ha, sum_constant_except_one ha, Finset.sum_eq_zero h0] at e
  rw [supportFiberLimit_congr p N y _ s fun v hWitness => ?_, e]
  · push_cast; ring
  by_cases hva : v = a
  · subst hva; simp [hya, box_zero]
  · simp [hy v hWitness hva, hva, box_zero]

end ClassicalSection
omit [Infinite K] in
theorem exists_dim_preserving_hom_of_opposite (hM : M.mass2 = 1) {b b' : TriBits M} (h : Filtration2.IsOpposite b b') :
    ∃ (M' : FiniteRankModel.{0} K) (φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel)
      (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := M') (φ.app Unit A) = FiniteRankModel.size2 A)
      (c : FiniteRankModel.DimensionPreservingMap M M'), FiniteRankModel.AsymptoticCompatibility c b (FiniteRankModel.mapFiltration φ hφ b') ∧
        ∀ x, Filtration2.CancelsOnSteps b b' x → c.toFiltration3 x = FiniteRankModel.mapFiltration φ hφ x := by
  let a : GroupAction2 Unit M :=
    { hom := fun _ => SubmoduleModel.Hom.id2 _
      one := fun _ _ _ => rfl
      mul := fun _ _ _ _ _ => rfl
      size2 := fun _ _ _ _ => rfl }
  obtain ⟨T, E, c, hg, hk, -⟩ := exists_ext_compat_pair (⟨M, a, hM⟩ : AdmissibleData K Unit).scaledGermValuation b b' h
    (fun _ => GroupAction2.act_one _) fun _ => GroupAction2.act_one _
  exact ⟨_, E.i.hom, E.i.size2 Unit, c.toDimensionPreservingMap, hg, hk⟩

theorem fiber_norm_sq_le_add_opposite_family (hM : M.mass2 = 1) {m : ℝ} (hy : EqualNormOppositeFamily N y m) (h2 : 2 ≤ N.card)
    (h0 : ∀ v ∈ N, ∀ v' ∈ N, pairing2 (z v) (y v') = 0) (s) :
    norm2 (supportFiberLimit p N (fun v => z v ⊞₂ y v) s) ^ 2 ≤
      norm2 (supportFiberLimit p N z s) ^ 2 + (N.card - 2) ^ 2 * m ^ 2 := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < N.card by omega)
  obtain ⟨M', φ, hφ, c, hg, hc⟩ := exists_dim_preserving_hom_of_opposite hM (hy.of_equiv2 a ha b hb hab)
  have hGramSumZero : ∀ x, pairing2 (c.toFiltration3 x) (c.toFiltration3 (y a)) + pairing2 (c.toFiltration3 x) (FiniteRankModel.mapFiltration φ hφ (y b)) = 0 := fun x =>
    hg.of_equiv2.compatible_iff_params_ok.1 (hg.eval_pairing_cancels x)
  have hGramZeroOnN : ∀ v ∈ N, pairing2 (c.toFiltration3 (z v)) (c.toFiltration3 (y a)) = 0 := fun v hWitness => by
    rw [hg.inner_eq_integral_mul, h0 v hWitness a ha]
  have hyv : ∀ v ∈ N, v ≠ a → c.toFiltration3 (y v) = FiniteRankModel.mapFiltration φ hφ (y b) := fun v hWitness hva => by
    have e1 := hg.inner_eq_integral_mul (y v)
    rw [inner_comm (y v), (norm_inner_dist_of_box_eq_zero (hy.of_equiv2 a ha v hWitness (Ne.symm hva))).2.1, hy.norm a ha] at e1
    have e2 := hGramSumZero (y v)
    have hMappedYNormEqM : norm2 (FiniteRankModel.mapFiltration φ hφ (y b)) = m := by rw [(norm_inner_dist_of_box_eq_zero hg.of_equiv2).1, c.normOf_transfer, hy.norm a ha]
    refine dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm ?_ (sq_nonneg _)))
    rw [dist_sq_eq_norm_sq_sub_inner, c.normOf_transfer, hy.norm v hWitness, hMappedYNormEqM]; linarith
  have e := fiber_norm_sq_one_opposite_shift (p := p) (z := fun v => c.toFiltration3 (z v))
    (y := fun v => c.toFiltration3 (z v ⊞₂ y v)) hg.of_equiv2 (fun v _ => hg.eval_pairing_cancels _) hGramZeroOnN ha
    (c.transfer_add_of_inner_eq (hg.inner_eq_integral_mul (z a))) (fun v hWitness hva => by
      rw [c.transfer_add_of_inner_eq, hyv v hWitness hva]; rw [hyv v hWitness hva, h0 v hWitness v hWitness]
      linarith [hGramSumZero (z v), hGramZeroOnN v hWitness]) s
  rw [supportFiberLimit_congr p N _ (fun v => FiniteRankModel.mapFiltration φ hφ (z v)) s fun v hWitness => hc _
      ((hy.of_equiv2 a ha b hb hab).compatible_iff_params_ok.2 (by simp [Orthogonal2, h0 v hWitness a ha, h0 v hWitness b hb])),
    supportFiberLimit_map, norm_mapFiltration, c.normOf_transfer, hy.norm a ha] at e
  exact (pow_le_pow_left₀ (normOf_nonneg _) (norm_support_fiber_le_of_map p N _ s c s) 2).trans e.le

end AuxiliaryTheory.PrimeCoordinates
