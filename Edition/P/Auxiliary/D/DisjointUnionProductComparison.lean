/- Reading edition
Relates canonical configurations on a disjoint union of index sets to products of
configurations on each part, via permuted splitting maps and common breakpoint scales,
yielding eventual product estimates.
-/

module

public import P.Auxiliary.B.BreakpointSetsAndCanonicalConfigs
public import P.Auxiliary.P.PaddedEmbeddingComparison

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.Transfer2

variable {I I' : Finset BinaryIndex} {x x' : PartitionPath BinaryIndex} {j m n : ℕ} {E : Finset ℝ} {R δ : ℝ}

def splitPermuted (g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))) (c : Fin m) (ω : CMFieldProperties2 (I ∪ I') j) :
    CMFieldProperties2 I j × CMFieldProperties2 I' j :=
  ((g c).1 • ω.upper_companion subset_union_left, (g c).2 • ω.upper_companion subset_union_right)

variable {g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))}

theorem split_permuted_injective (c : Fin m) : Function.Injective (splitPermuted g c : CMFieldProperties2 (I ∪ I') j → _) := fun _ _ h =>
  CMFieldProperties2.split_injective subset_union_left subset_union_right subset_rfl
    (Prod.ext (MulAction.injective _ (Prod.mk.inj h).1) (MulAction.injective _ (Prod.mk.inj h).2))

private theorem shifted_step_smul_eq_iff (σ : Equiv.Perm (Fin (2 ^ j))) (Y : CoordIndex BinaryIndex) (ω ω' : CMFieldProperties2 I j) :
    (σ • ω).component2 Y = (σ • ω').component2 Y ↔ ω.component2 Y = ω'.component2 Y := by
  rw [CMFieldProperties2.class_word_smul, CMFieldProperties2.class_word_smul]
  exact ⟨fun h => funext fun i => by simpa using congrFun h (σ i), fun h => by rw [h]⟩

theorem shifted_step_eq_iff_split (hx : IsAdmissible I x) (hx' : IsAdmissible I' x') {e : ℝ} (he : 0 < e) (c : Fin m) (ω ω' : CMFieldProperties2 (I ∪ I') j) :
    ω.component2 (x.add x' e) = ω'.component2 (x.add x' e) ↔ (splitPermuted g c ω).1.component2 (x e) = (splitPermuted g c ω').1.component2 (x e) ∧
      (splitPermuted g c ω).2.component2 (x' e) = (splitPermuted g c ω').2.component2 (x' e) := by
  rw [add_path_apply_pos he, CMFieldProperties2.shifted_step_inf_eq_iff subset_union_left subset_union_right (hx.2.pos e he) (hx'.2.pos e he)]
  exact and_congr (shifted_step_smul_eq_iff _ _ _ _).symm (shifted_step_smul_eq_iff _ _ _ _).symm

def scaledAxisPoint (E : Finset ℝ) (j : ℕ) (e : E) : EuclideanPlane := !₂[e * dyadicScale j, 0]

structure AdmissibleScale (I I' : Finset BinaryIndex) (E : Finset ℝ) (x x' : PartitionPath BinaryIndex) : Prop where
  on : IsAdmissible I x
  hGenerated : IsAdmissible I' x'
  sub : minimalBreakpoints x ⊆ E
  sub' : minimalBreakpoints x' ⊆ E
  sub_add : minimalBreakpoints (x.add x') ⊆ E

private theorem breakpoint_config_controlled_approx (hx : x.IsAdapted2) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) :
    ControlledApprox (R * dyadicScale j) (breakpointConfig I j x E) (canonicalConfig I j x) :=
  exists_bounded_refinement hx (breakpoints_valid_of_adapted hx) (fun e he => (hE e he).1) fun e he =>
    mul_le_mul_of_nonneg_right (hE e he).2 (variance_pos j).le

private theorem breakpoint_config_radius_le (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) : (breakpointConfig I j x E).radius2 ≤ R * dyadicScale j :=
  breakpoint_config_radius_le_of_abs hR fun e he => (abs_of_pos (hE e he).1).trans_le (hE e he).2

private theorem breakpoint_mul_radius_le (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) :
    ((breakpointConfig I j x E).mul (breakpointConfig I' j x' E)).radius2 ≤ R * dyadicScale j :=
  (Compatibility.radius_mul _ _).trans_le (max_le (breakpoint_config_radius_le hR hE) (breakpoint_config_radius_le hR hE))

private theorem product_approx_padded_union (h : AdmissibleScale I I' E x x') (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R)
    {φ : (CMFieldProperties2 I j × CMFieldProperties2 I' j) × Fin n → CMFieldProperties2 (I ∪ I') j × Fin m} (hφ : Function.Injective φ)
    (hg : ∀ β, splitPermuted g (φ β).2 (φ β).1 = β.1)
    (hδ : |scaledPathLogCount (x.add x') (I ∪ I') j - (scaledPathLogCount x I j + scaledPathLogCount x' I' j)| ≤ δ) (c : ℝ) :
    ApproxPaddedRefines φ (Fin m) (scaledAxisPoint E j) δ (R * dyadicScale j) (((canonicalConfig I j x).mul (canonicalConfig I' j x')).up c)
      ((canonicalConfig (I ∪ I') j (x.add x')).up c) := by
  refine ⟨_, _, ((breakpointConfig_mono h.sub).mul (breakpointConfig_mono h.sub')).up le_rfl, ?_,
    (breakpoint_config_controlled_approx (h.on.add h.hGenerated).1.1 hE).up c, breakpoint_mul_radius_le hR hE, breakpoint_config_radius_le (x := x.add x') (I := I ∪ I') hR hE⟩
  refine padded_refines_of_deterministic hφ (fun β => (φ β).2) _ (((partition_sample_deterministic _ _ _ _).mul (partition_sample_deterministic _ _ _ _)).up c)
    ((partition_sample_deterministic _ _ _ _).up c) (fun _ _ H => H none rfl) ?_ ?_
  · have key : ∀ (e : E) β β', (φ β).2 = (φ β').2 → (φ β).1.component2 (x.add x' e) = (φ β').1.component2 (x.add x' e) →
        β.1.1.component2 (x e) = β'.1.1.component2 (x e) ∧ β.1.2.component2 (x' e) = β'.1.2.component2 (x' e) := fun e β β' hc H => by
      rw [← hg β, ← hg β', ← hc]
      exact (shifted_step_eq_iff_split h.on h.hGenerated (hE e e.2).1 _ _ _).1 H
    rintro ((_ | e) | (_ | e))
    exacts [.inl rfl, .inr ⟨⟨e, rfl⟩, fun β β' hc H => (key e β β' hc (H (some e) rfl)).1⟩,
      .inl rfl, .inr ⟨⟨e, rfl⟩, fun β β' hc H => (key e β β' hc (H (some e) rfl)).2⟩]
  · change -scaledPathLogCount x I j + -scaledPathLogCount x' I' j + c ≤ -scaledPathLogCount (x.add x') (I ∪ I') j + c + δ
    linarith [(abs_le.1 hδ).2]

private theorem union_approx_padded_product (h : AdmissibleScale I I' E x x') (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R)
    {φ : CMFieldProperties2 (I ∪ I') j × Fin m → (CMFieldProperties2 I j × CMFieldProperties2 I' j) × Fin n} (hφ : Function.Injective φ)
    (hg : ∀ β, (φ β).1 = splitPermuted g β.2 β.1)
    (hδ : |scaledPathLogCount (x.add x') (I ∪ I') j - (scaledPathLogCount x I j + scaledPathLogCount x' I' j)| ≤ δ) (c : ℝ) :
    ApproxPaddedRefines φ (Fin m) (scaledAxisPoint E j) δ (R * dyadicScale j) ((canonicalConfig (I ∪ I') j (x.add x')).up c)
      (((canonicalConfig I j x).mul (canonicalConfig I' j x')).up c) := by
  refine ⟨_, _, (breakpointConfig_mono h.sub_add).up le_rfl, ?_,
    ((breakpoint_config_controlled_approx h.on.1.1 hE).mul (breakpoint_config_controlled_approx h.hGenerated.1.1 hE)).up c, breakpoint_config_radius_le (x := x.add x') (I := I ∪ I') hR hE,
    breakpoint_mul_radius_le hR hE⟩
  refine padded_refines_of_deterministic hφ (fun β => β.2) _ ((partition_sample_deterministic _ _ _ _).up c)
    (((partition_sample_deterministic _ _ _ _).mul (partition_sample_deterministic _ _ _ _)).up c)
    (fun _ _ H => Prod.ext (H (.inl none) rfl) (H (.inr none) rfl)) ?_ ?_
  · rintro (_ | e)
    · exact .inl rfl
    · refine .inr ⟨⟨e, rfl⟩, fun β β' hc H => (shifted_step_eq_iff_split (g := g) h.on h.hGenerated (hE e e.2).1 β.2 _ _).2 ?_⟩
      rw [← hg β, hc, ← hg β']
      exact ⟨H (.inl (some e)) rfl, H (.inr (some e)) rfl⟩
  · change -scaledPathLogCount (x.add x') (I ∪ I') j + c ≤ -scaledPathLogCount x I j + -scaledPathLogCount x' I' j + c + δ
    linarith [(abs_le.1 hδ).1]

private theorem exists_common_breakpoint_scale (hd : Disjoint I I') {ι : Type} [Fintype ι] (z : ι → PartitionPath BinaryIndex × PartitionPath BinaryIndex)
    (hz : ∀ i, IsAdmissible I (z i).1 ∧ IsAdmissible I' (z i).2) : ∃ (E : Finset ℝ) (R C : ℝ), 0 ≤ R ∧ (∀ e ∈ E, e ∈ Set.Ioc 0 R) ∧
      ∀ i, AdmissibleScale I I' E (z i).1 (z i).2 ∧ ∀ j, #(I ∪ I') ≤ j → |scaledPathLogCount ((z i).1.add (z i).2) (I ∪ I') j -
        (scaledPathLogCount (z i).1 I j + scaledPathLogCount (z i).2 I' j)| ≤ C * (dyadicScale j * (j + 1)) := by
  choose C hC using fun i => scaled_path_log_count_add_error_le hd (hz i).1 (hz i).2
  let E := univ.biUnion fun i => minimalBreakpoints (z i).1 ∪ minimalBreakpoints (z i).2 ∪ minimalBreakpoints ((z i).1.add (z i).2)
  have sub : ∀ i, _ ⊆ E := fun i =>
    subset_biUnion_of_mem (fun i => minimalBreakpoints (z i).1 ∪ minimalBreakpoints (z i).2 ∪ minimalBreakpoints ((z i).1.add (z i).2)) (mem_univ i)
  refine ⟨E, ∑ e ∈ E, |e|, ∑ i, |C i|, sum_nonneg fun _ _ => abs_nonneg _, fun e he => ⟨?_, ?_⟩, fun i =>
    ⟨⟨(hz i).1, (hz i).2, (subset_union_left.trans subset_union_left).trans (sub i),
      (subset_union_right.trans subset_union_left).trans (sub i), subset_union_right.trans (sub i)⟩,
      fun j hj => (hC i j hj).trans ?_⟩⟩
  · obtain ⟨i, -, hi⟩ := mem_biUnion.1 he
    simp only [mem_union] at hi
    rcases hi with (hi | hi) | hi <;> exact pos_of_mem_minimal_breakpoints hi
  · exact (le_abs_self e).trans (single_le_sum (f := fun e : ℝ => |e|) (fun _ _ => abs_nonneg _) he)
  · have := variance_pos j
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (mem_univ i))) (by positivity)

private theorem log_sub_log_le_log_of_le_mul {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ c * b) :
    Real.log a - Real.log b ≤ Real.log c := by
  rw [← Real.log_div ha.ne' hb.ne']
  exact Real.log_le_log (div_pos ha hb) ((div_le_iff₀ hb).2 h)

private theorem log_le_mul_succ_of_le_pow {m C j : ℕ} (hm : 0 < m) (h : m ≤ (2 ^ j) ^ C) :
    Real.log m ≤ C * (j + 1) := by
  have h₁ : Real.log m ≤ Real.log ((2 ^ j) ^ C) := Real.log_le_log (Nat.cast_pos.2 hm) (by exact_mod_cast h)
  rw [Real.log_pow, Real.log_pow] at h₁
  have h₂ : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ C.cast_nonneg)
  nlinarith [j.cast_nonneg (α := ℝ)]

private theorem eventually_error_exp_le {η : ℝ} (hη : 1 < η) {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 1)) (C R C' L : ℝ) :
    ∀ᶠ j : ℕ in atTop, Real.exp (Real.log (f j) + 2 * (C * (dyadicScale j * (j + 1))) +
      2 * Real.pi * (R * dyadicScale j) * (C' * (j + 1)) + 14 * (R * dyadicScale j) * L) ≤ η := by
  have h := ((((hf.log one_ne_zero).add (tendsto_variance_mul_succ_zero.const_mul (2 * C))).add
    (tendsto_variance_mul_succ_zero.const_mul (2 * Real.pi * R * C'))).add (tendsto_variance_zero.const_mul (14 * R * L))).rexp
  simp only [Real.log_one, mul_zero, add_zero, Real.exp_zero] at h
  exact (h.eventually_le_const hη).mono fun j hj => le_of_eq_of_le (by congr 1; ring) hj

theorem eventual_disjoint_path_estimate (F : Flat) (hd : Disjoint I I') {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : κ → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex)) (a : ι → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, IsAdmissible I (b k).c.1 ∧ IsAdmissible I' (b k).c.2) (ha : ∀ i, IsAdmissible I (a i).c.1 ∧ IsAdmissible I' (a i).c.2) {η : ℝ}
    (hη : 1 < η) : ∀ᶠ j in atTop,
    let P := (matrixPair 1 (fun k => (canonicalConfig (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
      (fun i => (canonicalConfig (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1
    let Q := (matrixPair 1 (fun k => ((canonicalConfig I j (b k).c.1).mul (canonicalConfig I' j (b k).c.2)).up (-(b k).h))
      (fun i => ((canonicalConfig I j (a i).c.1).mul (canonicalConfig I' j (a i).c.2)).up (a i).h) m).ex F 1
    P ≤ η * Q ∧ Q ≤ η * P := by
  classical
  obtain ⟨E, R, C, hR, hE, hCoverBound⟩ := exists_common_breakpoint_scale hd (Sum.elim (fun k => (b k).c) fun i => (a i).c) (Sum.rec hb ha)
  obtain ⟨C', hC'⟩ := exists_nearly_uniform_split_cover (subset_union_left (s₁ := I) (s₂ := I')) subset_union_right hd subset_rfl
  have hInvPowTendstoZero : Tendsto (fun j : ℕ => (1 / 2 ^ j : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have f₁ : Tendsto (fun j : ℕ => (1 + 1 / 2 ^ j : ℝ)) atTop (𝓝 1) := by simpa using hInvPowTendstoZero.const_add 1
  have f₂ : Tendsto (fun j : ℕ => (1 - 1 / 2 ^ j : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (hInvPowTendstoZero.const_sub 1).inv₀ (by simp)
  set L := Real.log (Fintype.card ι) + Real.log (Fintype.card κ)
  filter_upwards [eventually_ge_atTop (#(I ∪ I') + 1), eventually_error_exp_le hη f₁ C R C' L,
    eventually_error_exp_le hη f₂ C R C' L] with j hj s₁ s₂ P Q
  have hj' : #(I ∪ I') ≤ j := Nat.le_of_succ_le hj
  obtain ⟨n, lo, hi, g, hlo, hn, h₁, h₂, hcov⟩ := hC' j hj
  have := CMFieldProperties2.nonempty_of_card_le2 hj'
  have := CMFieldProperties2.nonempty_of_card_le2 ((card_le_card subset_union_left).trans hj')
  have := CMFieldProperties2.nonempty_of_card_le2 ((card_le_card subset_union_right).trans hj')
  let S : CMFieldProperties2 I j × CMFieldProperties2 I' j → Finset (Fin n) := fun y => {c | ∃ ω, splitPermuted g c ω = y}
  have hS : ∀ y c, c ∈ S y ↔ ∃ ω, splitPermuted g c ω = y := fun y c => by simp [S]
  have hcov' : ∀ y, #(S y) ∈ Set.Icc lo hi := fun y => by
    convert hcov y.1 y.2 using 2
    ext c
    rw [hS, mem_filter_univ]
    rfl
  have y₀ : CMFieldProperties2 I j × CMFieldProperties2 I' j := Classical.arbitrary _
  have hHiPos : 0 < hi := hlo.trans_le ((hcov' y₀).1.trans (hcov' y₀).2)
  have hNPos : 0 < n := hlo.trans_le ((hcov' y₀).1.trans ((card_le_univ _).trans_eq (Fintype.card_fin n)))
  have := Fin.pos_iff_nonempty.1 hlo
  have := Fin.pos_iff_nonempty.1 hHiPos
  have := Fin.pos_iff_nonempty.1 hNPos
  have hScaledRNonneg : 0 ≤ R * dyadicScale j := mul_nonneg hR (variance_pos j).le
  have hq : ∀ e, ‖scaledAxisPoint E j e‖ ≤ R * dyadicScale j := fun e => (norm_vec_two_eq_abs _).trans_le <|
    (abs_of_pos (mul_pos (hE e e.2).1 (variance_pos j))).trans_le (mul_le_mul_of_nonneg_right (hE e e.2).2 (variance_pos j).le)
  have hμ : Real.log (Fintype.card (Fin n)) ≤ C' * (j + 1) := by
    rw [Fintype.card_fin]
    exact log_le_mul_succ_of_le_pow hNPos hn
  constructor
  · obtain ⟨φ, hφ, hg⟩ := exists_injective_pack_of_card_le (splitPermuted g) split_permuted_injective S hS fun y => (hcov' y).2
    refine (system_ex_le_of_approx_padded F hφ hScaledRNonneg hq
      (fun k => union_approx_padded_product (hCoverBound (.inl k)).1 hR hE hφ hg ((hCoverBound (.inl k)).2 j hj') _)
      (fun i => union_approx_padded_product (hCoverBound (.inr i)).1 hR hE hφ hg ((hCoverBound (.inr i)).2 j hj') _) m
      (log_sub_log_le_log_of_le_mul (by positivity) (by positivity) ?_) hμ).trans (mul_le_mul_of_nonneg_right s₁ (WeightedTensor.ex_nonneg _ _ _))
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    linarith
  · obtain ⟨φ, hφ, hg⟩ := exists_injective_cover_of_card_ge (splitPermuted g) S hS fun y => (hcov' y).1
    refine (system_ex_le_of_approx_padded F hφ hScaledRNonneg hq
      (fun k => product_approx_padded_union (hCoverBound (.inl k)).1 hR hE hφ hg ((hCoverBound (.inl k)).2 j hj') _)
      (fun i => product_approx_padded_union (hCoverBound (.inr i)).1 hR hE hφ hg ((hCoverBound (.inr i)).2 j hj') _) m
      (log_sub_log_le_log_of_le_mul (by positivity) (by positivity) ?_) hμ).trans (mul_le_mul_of_nonneg_right s₂ (WeightedTensor.ex_nonneg _ _ _))
    have hpos : (0 : ℝ) < 1 - 1 / 2 ^ j :=
      sub_pos.2 ((div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (by omega)))
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    rw [le_inv_mul_iff₀ hpos]
    linarith

end AuxiliaryTheory.PlanarValuation.Transfer2
