/- Reading edition
Splits configurations over a disjoint union of index sets via permuted restrictions,
verifying approximate padded refinements in both directions and assembling an eventual
near-multiplicativity bound for disjoint path pairs.
-/

module

public import P.Auxiliary.M.MinimalBreakpointsAndDyadicScalePart2
public import P.Auxiliary.P.PaddedRefinementTransferBoundsPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.Transfer2

variable {I I' : Finset BinaryIndex} {x x' : PartitionPath BinaryIndex} {j m n : ℕ} {E : Finset ℝ} {R δ : ℝ}

def splitPermuted (g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))) (c : Fin m)
    (ω : CMFieldProperties2 (I ∪ I') j) : CMFieldProperties2 I j × CMFieldProperties2 I' j :=
  ((g c).1 • ω.upper_companion subset_union_left, (g c).2 • ω.upper_companion subset_union_right)

variable {g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))}

theorem split_permuted_injective (c : Fin m) :
    Function.Injective (splitPermuted g c : CMFieldProperties2 (I ∪ I') j → _) := by
  intro ω ω' h
  simp only [splitPermuted, Prod.mk.injEq, smul_left_cancel_iff] at h
  exact CMFieldProperties2.split_injective subset_union_left subset_union_right subset_rfl (Prod.ext h.1 h.2)

private theorem shifted_step_smul_eq_iff (σ : Equiv.Perm (Fin (2 ^ j))) (Y : ConfigPartition BinaryIndex) (ω ω' : CMFieldProperties2 I j) :
    (σ • ω).component2 Y = (σ • ω').component2 Y ↔ ω.component2 Y = ω'.component2 Y := by
  rw [CMFieldProperties2.class_word_smul, CMFieldProperties2.class_word_smul]
  exact ⟨fun h => funext fun i => by simpa using congrFun h (σ i), fun h => h ▸ rfl⟩

theorem shifted_step_eq_iff_split (hx : IsAdmissible I x) (hx' : IsAdmissible I' x') {e : ℝ} (he : 0 < e) (c : Fin m)
    (ω ω' : CMFieldProperties2 (I ∪ I') j) : ω.component2 (x.add x' e) = ω'.component2 (x.add x' e) ↔
      (splitPermuted g c ω).1.component2 (x e) = (splitPermuted g c ω').1.component2 (x e) ∧
      (splitPermuted g c ω).2.component2 (x' e) = (splitPermuted g c ω').2.component2 (x' e) := by
  rw [add_path_apply_pos he,
    CMFieldProperties2.shifted_step_inf_eq_iff subset_union_left subset_union_right (hx.2.pos e he) (hx'.2.pos e he)]
  simp only [splitPermuted, shifted_step_smul_eq_iff]

def scaledAxisPoint (E : Finset ℝ) (j : ℕ) (e : E) : EuclideanPlane := !₂[e * dyadicScale j, 0]

structure AdmissibleScale (I I' : Finset BinaryIndex) (E : Finset ℝ) (x x' : PartitionPath BinaryIndex) : Prop where
  on : IsAdmissible I x
  baseAdapted : IsAdmissible I' x'
  sub : minimalBreakpoints x ⊆ E
  sub' : minimalBreakpoints x' ⊆ E
  sub_add : minimalBreakpoints (x.add x') ⊆ E

private theorem breakpoint_config_controlled_approx (hx : x.IsFinitelyAdapted) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) :
    ControlledApprox (R * dyadicScale j) (breakpointConfig I j x E) (canonicalConfig I j x) :=
  exists_bounded_refinement hx (breakpoints_valid_of_adapted hx) (fun e he => (hE e he).1) fun e he =>
    mul_le_mul_of_nonneg_right (hE e he).2 (variance_pos j).le

private theorem breakpoint_config_radius_le (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) :
    (breakpointConfig I j x E).radius2 ≤ R * dyadicScale j :=
  breakpoint_config_radius_le_of_abs hR fun e he => (abs_of_pos (hE e he).1).le.trans (hE e he).2

private theorem breakpoint_mul_radius_le (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) :
    ((breakpointConfig I j x E).mul (breakpointConfig I' j x' E)).radius2 ≤ R * dyadicScale j := by
  rw [Compatibility.radius_mul]
  exact max_le (breakpoint_config_radius_le hR hE) (breakpoint_config_radius_le hR hE)

private theorem product_approx_padded_union (h : AdmissibleScale I I' E x x') (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R)
    {φ : (CMFieldProperties2 I j × CMFieldProperties2 I' j) × Fin n → CMFieldProperties2 (I ∪ I') j × Fin m} (hφ : Function.Injective φ)
    (hg : ∀ β, splitPermuted g (φ β).2 (φ β).1 = β.1)
    (hδ : |scaledPathLogCount (x.add x') (I ∪ I') j - (scaledPathLogCount x I j + scaledPathLogCount x' I' j)| ≤ δ) (c : ℝ) :
    ApproxPaddedRefines φ (Fin m) (scaledAxisPoint E j) δ (R * dyadicScale j) (((canonicalConfig I j x).mul (canonicalConfig I' j x')).up c)
      ((canonicalConfig (I ∪ I') j (x.add x')).up c) := by
  refine ⟨_, _, (Compatibility.Reaches.mul (breakpointConfig_mono h.sub) (breakpointConfig_mono h.sub')).up le_rfl,
    padded_refines_of_deterministic hφ (fun β => (φ β).2) _ (((breakpointConfig_isDeterministic ..).mul (breakpointConfig_isDeterministic ..)).up c)
      ((breakpointConfig_isDeterministic ..).up c) (fun _ _ h => h none rfl) ?_ ?_,
    (breakpoint_config_controlled_approx ⟨_, (IsAdmissible.add h.on h.baseAdapted).2⟩ hE).up c, breakpoint_mul_radius_le hR hE,
    breakpoint_config_radius_le (I := I ∪ I') (x := x.add x') hR hE⟩
  · rintro ((_ | e) | (_ | e)) <;> first
      | refine .inr ⟨⟨e, rfl⟩, fun β β' hc hl => ?_⟩
      | exact .inl rfl
    all_goals
      have := (shifted_step_eq_iff_split (g := g) h.on h.baseAdapted (hE e e.2).1 (φ β).2 _ _).1 (hl (some e) rfl)
      rw [hg, hc, hg] at this
      first | exact this.1 | exact this.2
  · simp only [Compatibility.up, Compatibility.mul, breakpointConfig]; linarith [(abs_le.1 hδ).2]

private theorem union_approx_padded_product (h : AdmissibleScale I I' E x x') (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R)
    {φ : CMFieldProperties2 (I ∪ I') j × Fin m → (CMFieldProperties2 I j × CMFieldProperties2 I' j) × Fin n} (hφ : Function.Injective φ)
    (hg : ∀ β, (φ β).1 = splitPermuted g β.2 β.1)
    (hδ : |scaledPathLogCount (x.add x') (I ∪ I') j - (scaledPathLogCount x I j + scaledPathLogCount x' I' j)| ≤ δ) (c : ℝ) :
    ApproxPaddedRefines φ (Fin m) (scaledAxisPoint E j) δ (R * dyadicScale j) ((canonicalConfig (I ∪ I') j (x.add x')).up c)
      (((canonicalConfig I j x).mul (canonicalConfig I' j x')).up c) := by
  refine ⟨_, _, (breakpointConfig_mono h.sub_add).up le_rfl,
    padded_refines_of_deterministic hφ (fun β => β.2) _ ((breakpointConfig_isDeterministic ..).up c)
      (((breakpointConfig_isDeterministic ..).mul (breakpointConfig_isDeterministic ..)).up c)
      (fun _ _ h => Prod.ext (h (.inl none) rfl) (h (.inr none) rfl)) ?_ ?_,
    ((breakpoint_config_controlled_approx ⟨_, h.on.2⟩ hE).mul (breakpoint_config_controlled_approx ⟨_, h.baseAdapted.2⟩ hE)).up c,
    breakpoint_config_radius_le (I := I ∪ I') (x := x.add x') hR hE, breakpoint_mul_radius_le hR hE⟩
  · rintro (_ | e)
    · exact .inl rfl
    · refine .inr ⟨⟨e, rfl⟩, fun β β' hc hl => ?_⟩
      have h1 : (φ β).1.1.component2 (x e) = (φ β').1.1.component2 (x e) := hl (.inl (some e)) rfl
      have h2 : (φ β).1.2.component2 (x' e) = (φ β').1.2.component2 (x' e) := hl (.inr (some e)) rfl
      rw [hg, hg, ← hc] at h1 h2
      exact (shifted_step_eq_iff_split (g := g) h.on h.baseAdapted (hE e e.2).1 β.2 _ _).2 ⟨h1, h2⟩
  · simp only [Compatibility.up, Compatibility.mul, breakpointConfig]; linarith [(abs_le.1 hδ).1]

private theorem exists_common_breakpoint_scale (hd : Disjoint I I') {ι : Type} [Fintype ι]
    (z : ι → PartitionPath BinaryIndex × PartitionPath BinaryIndex) (hz : ∀ i, IsAdmissible I (z i).1 ∧ IsAdmissible I' (z i).2) :
    ∃ (E : Finset ℝ) (R C : ℝ), 0 ≤ R ∧ (∀ e ∈ E, e ∈ Set.Ioc 0 R) ∧
      ∀ i, AdmissibleScale I I' E (z i).1 (z i).2 ∧ ∀ j, #(I ∪ I') ≤ j →
        |scaledPathLogCount ((z i).1.add (z i).2) (I ∪ I') j - (scaledPathLogCount (z i).1 I j + scaledPathLogCount (z i).2 I' j)| ≤
          C * (dyadicScale j * (j + 1)) := by
  classical
  choose C hC using fun i => scaled_path_log_count_add_error_le hd (hz i).1 (hz i).2
  let B i := minimalBreakpoints (z i).1 ∪ minimalBreakpoints (z i).2 ∪ minimalBreakpoints ((z i).1.add (z i).2)
  have hmem i : B i ⊆ univ.biUnion B := subset_biUnion_of_mem B (mem_univ i)
  refine ⟨univ.biUnion B, ∑ e ∈ univ.biUnion B, |e|, ∑ i, |C i|, sum_nonneg fun _ _ => abs_nonneg _,
    fun e he => ⟨?_, (le_abs_self e).trans (single_le_sum (fun e _ => abs_nonneg e) he)⟩,
    fun i => ⟨⟨(hz i).1, (hz i).2, fun e he => hmem i (by simp [B, he]),
      fun e he => hmem i (by simp [B, he]), fun e he => hmem i (by simp [B, he])⟩,
    fun j hj => (hC i j hj).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (single_le_sum (fun i _ => abs_nonneg (C i)) (mem_univ i)))
      (mul_nonneg (variance_pos j).le (by positivity)))⟩⟩
  obtain ⟨i, -, he⟩ := mem_biUnion.1 he
  simp only [B, mem_union] at he
  rcases he with (he | he) | he <;> exact pos_of_mem_minimal_breakpoints he

private theorem log_sub_log_le_log_of_le_mul {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ c * b) :
    Real.log a - Real.log b ≤ Real.log c := by
  rw [← Real.log_div ha.ne' hb.ne']
  exact Real.log_le_log (div_pos ha hb) ((div_le_iff₀ hb).2 h)

private theorem log_le_mul_succ_of_le_pow {m C j : ℕ} (hm : 0 < m) (h : m ≤ (2 ^ j) ^ C) :
    Real.log m ≤ C * (j + 1) := by
  have h2 := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9] : Real.log 2 ≤ 1)
    (Nat.cast_nonneg (α := ℝ) j)
  calc Real.log m ≤ Real.log (((2 : ℝ) ^ j) ^ C) :=
        Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h)
    _ = C * (j * Real.log 2) := by rw [Real.log_pow, Real.log_pow]
    _ ≤ C * (j + 1) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg C)

private theorem eventually_error_exp_le {η : ℝ} (hη : 1 < η) {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 1))
    (C R C' L : ℝ) :
    ∀ᶠ j : ℕ in atTop, Real.exp (Real.log (f j) + 2 * (C * (dyadicScale j * (j + 1))) +
      2 * Real.pi * (R * dyadicScale j) * (C' * (j + 1)) + 14 * (R * dyadicScale j) * L) ≤ η := by
  have hw := tendsto_variance_mul_succ_zero
  have h0 : Tendsto (fun j : ℕ => Real.exp (Real.log (f j) + 2 * (C * (dyadicScale j * (j + 1))) +
      2 * Real.pi * R * C' * (dyadicScale j * (j + 1)) + 14 * R * L * dyadicScale j)) atTop
      (𝓝 (Real.exp (Real.log 1 + 2 * (C * 0) + 2 * Real.pi * R * C' * 0 + 14 * R * L * 0))) :=
    (Real.continuous_exp.tendsto _).comp
      (((((Real.continuousAt_log one_ne_zero).tendsto.comp hf).add
        ((hw.const_mul C).const_mul 2)).add (hw.const_mul _)).add (tendsto_variance_zero.const_mul _))
  simp only [Real.log_one, mul_zero, add_zero, Real.exp_zero] at h0
  filter_upwards [h0.eventually (ge_mem_nhds hη)] with j hj
  convert hj using 2; ring

theorem eventual_disjoint_path_estimate (F : Flat) (hd : Disjoint I I') {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : κ → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex)) (a : ι → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, IsAdmissible I (b k).c.1 ∧ IsAdmissible I' (b k).c.2) (ha : ∀ i, IsAdmissible I (a i).c.1 ∧ IsAdmissible I' (a i).c.2)
    {η : ℝ} (hη : 1 < η) : ∀ᶠ j in atTop,
    let P := (matrixPair 1 (fun k => (canonicalConfig (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
      (fun i => (canonicalConfig (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1
    let Q := (matrixPair 1 (fun k => ((canonicalConfig I j (b k).c.1).mul (canonicalConfig I' j (b k).c.2)).up (-(b k).h))
      (fun i => ((canonicalConfig I j (a i).c.1).mul (canonicalConfig I' j (a i).c.2)).up (a i).h) m).ex F 1
    P ≤ η * Q ∧ Q ≤ η * P := by
  classical
  obtain ⟨E, R, C, hR, hE, hF⟩ :=
    exists_common_breakpoint_scale hd (Sum.elim (fun k => (b k).c) fun i => (a i).c) (Sum.rec hb ha)
  obtain ⟨C₂, hC₂⟩ := exists_nearly_uniform_split_cover subset_union_left subset_union_right hd subset_rfl
  have hlim : Tendsto (fun j : ℕ => (1 : ℝ) / 2 ^ j) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hhi : Tendsto (fun j : ℕ => 1 + (1 : ℝ) / 2 ^ j) atTop (𝓝 1) := by
    simpa using hlim.const_add 1
  have hlo : Tendsto (fun j : ℕ => (1 - (1 : ℝ) / 2 ^ j)⁻¹) atTop (𝓝 1) := by
    simpa using (hlim.const_sub 1).inv₀ (by norm_num)
  let L := Real.log (Fintype.card ι) + Real.log (Fintype.card κ)
  filter_upwards [eventually_error_exp_le hη hhi C R C₂ L, eventually_error_exp_le hη hlo C R C₂ L,
    eventually_ge_atTop (#(I ∪ I') + 1)] with j hJGe hjl hj
  intro P Q
  obtain ⟨m', lo, hi, g, hgSpec, hm, hIntervalSpec, hch, hS⟩ := hC₂ j hj
  have hCardUnionLeJ : #(I ∪ I') ≤ j := by omega
  have := CMFieldProperties2.nonempty_of_card_le2 ((card_le_card (subset_union_left (s₂ := I'))).trans hCardUnionLeJ)
  have := CMFieldProperties2.nonempty_of_card_le2 ((card_le_card (subset_union_right (s₁ := I))).trans hCardUnionLeJ)
  have := CMFieldProperties2.nonempty_of_card_le2 hCardUnionLeJ
  let S : CMFieldProperties2 I j × CMFieldProperties2 I' j → Finset (Fin m') := fun y => {c | ∃ ω, splitPermuted g c ω = y}
  have hMemSIff : ∀ y c, c ∈ S y ↔ ∃ ω, splitPermuted g c ω = y := by simp [S]
  have hSc : ∀ y, #(S y) ∈ Set.Icc lo hi := fun y => hS y.1 y.2
  obtain ⟨y⟩ : Nonempty (CMFieldProperties2 I j × CMFieldProperties2 I' j) := inferInstance
  have hm0 : 0 < m' := hgSpec.trans_le ((hSc y).1.trans ((card_le_univ _).trans (by simp)))
  have : Nonempty (Fin m') := ⟨⟨0, hm0⟩⟩
  have hR' : 0 ≤ R * dyadicScale j := mul_nonneg hR (variance_pos j).le
  have hq : ∀ p, ‖scaledAxisPoint E j p‖ ≤ R * dyadicScale j := fun p => by
    rw [scaledAxisPoint, norm_vec_two_eq_abs, abs_mul, abs_of_pos (hE p p.2).1, abs_of_pos (variance_pos j)]
    exact mul_le_mul_of_nonneg_right (hE p p.2).2 (variance_pos j).le
  have hμ : Real.log (Fintype.card (Fin m')) ≤ C₂ * (j + 1) := by
    rw [Fintype.card_fin]; exact log_le_mul_succ_of_le_pow hm0 hm
  have hcard : ∀ (A : Type) [Fintype A] [Nonempty A], (0 : ℝ) < Fintype.card A :=
    fun _ _ _ => Nat.cast_pos.2 Fintype.card_pos
  constructor
  · obtain ⟨φ, hφ, hg⟩ := exists_injective_pack_of_card_le (splitPermuted g) split_permuted_injective S hMemSIff fun y => (hSc y).2
    have : Nonempty (Fin hi) := ⟨⟨0, hgSpec.trans_le ((hSc y).1.trans (hSc y).2)⟩⟩
    refine (system_ex_le_of_approx_padded F hφ hR' hq
      (fun k => union_approx_padded_product (hF (.inl k)).1 hR hE hφ hg ((hF (.inl k)).2 j hCardUnionLeJ) (-(b k).h))
      (fun i => union_approx_padded_product (hF (.inr i)).1 hR hE hφ hg ((hF (.inr i)).2 j hCardUnionLeJ) (a i).h) m
      (log_sub_log_le_log_of_le_mul (mul_pos (hcard _) (hcard _)) (mul_pos (hcard _) (hcard _)) ?_) hμ).trans
      (mul_le_mul_of_nonneg_right hJGe (WeightedTensor.ex_nonneg _ _ _))
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast
    ring_nf at hch ⊢; linarith
  · obtain ⟨φ, hφ, hg⟩ := exists_injective_cover_of_card_ge (splitPermuted g) S hMemSIff fun y => (hSc y).1
    have : Nonempty (Fin lo) := ⟨⟨0, hgSpec⟩⟩
    have h2 : (1 : ℝ) / 2 ^ j < 1 := by
      rw [div_lt_one (by positivity)]; exact one_lt_pow₀ one_lt_two (by omega)
    refine (system_ex_le_of_approx_padded F hφ hR' hq
      (fun k => product_approx_padded_union (hF (.inl k)).1 hR hE hφ hg ((hF (.inl k)).2 j hCardUnionLeJ) (-(b k).h))
      (fun i => product_approx_padded_union (hF (.inr i)).1 hR hE hφ hg ((hF (.inr i)).2 j hCardUnionLeJ) (a i).h) m
      (log_sub_log_le_log_of_le_mul (mul_pos (hcard _) (hcard _)) (mul_pos (hcard _) (hcard _))
        ((le_inv_mul_iff₀ (by linarith)).2 ?_)) hμ).trans
      (mul_le_mul_of_nonneg_right hjl (WeightedTensor.ex_nonneg _ _ _))
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast
    ring_nf at hIntervalSpec ⊢; linarith

end AuxiliaryTheory.PlanarValuation.Transfer2
