/- Reading edition
Shows partition entropy strictly decreases along strict refinements, defines finite
partition chains with positive gaps, and describes paths through chain levels by
thresholds, expressing inner quantiles as weighted sums of gaps.
-/

module

public import P.Auxiliary.A.AdmissiblePathFiltrationsPart2
public import P.Auxiliary.B.BalancedWordClassCountingPart2
import P.Auxiliary.A.AgreementSetoidsAndRenamings

@[expose] public section

open Finset Filter Topology MeasureTheory
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PartitionModels
variable {I : Finset BinaryIndex}

theorem partition_entropy_top (I : Finset BinaryIndex) : partitionEntropy I (⊤ : ConfigPartition BinaryIndex) = 0 := by
  unfold partitionEntropy
  exact expect_eq_zero fun a _ => by simp [Setoid.top_def]

open Classical in
private theorem class_density_pos (Y : ConfigPartition BinaryIndex) (a : BinaryAssignment I) :
    (0 : ℝ) < dens (univ.filter fun b : BinaryAssignment I => Y (extend2 I a) (extend2 I b)) := by
  exact_mod_cast Nonempty.dens_pos ⟨a, mem_filter.2 ⟨mem_univ _, Y.iseqv.refl _⟩⟩

private theorem agree_on_extend_restrict (ω : Config BinaryIndex) : agreeOn I ω (extend2 I fun n => ω n) :=
  PartitionPathRenaming.agree_on_iff.2 fun n hn => by simp [extend2, hn]

theorem partition_entropy_lt_of_lt {Y Y' : ConfigPartition BinaryIndex} (hY : Y.DependsOnlyOn I) (h : Y < Y') : partitionEntropy I Y' < partitionEntropy I Y := by
  classical
  obtain ⟨hle, hn⟩ := lt_iff_le_not_ge.1 h
  obtain ⟨ω, ω', h1, h2⟩ : ∃ ω ω', Y' ω ω' ∧ ¬ Y ω ω' := by
    by_contra! H
    exact hn fun a b hab => H a b hab
  have F : ∀ {ω}, Y' ω (extend2 I fun n => ω n) := (hY.trans hle) (agree_on_extend_restrict _)
  have sub (a : BinaryAssignment I) : (univ.filter fun b : BinaryAssignment I => Y (extend2 I a) (extend2 I b)) ⊆
      univ.filter fun b => Y' (extend2 I a) (extend2 I b) :=
    fun b hb => mem_filter.2 ⟨mem_univ _, hle (mem_filter.1 hb).2⟩
  have hStrictSubset := (ssubset_iff_of_subset (sub fun n => ω n)).2 ⟨fun n => ω' n,
    mem_filter.2 ⟨mem_univ _, Y'.iseqv.trans (Y'.iseqv.symm F) (Y'.iseqv.trans h1 F)⟩,
    fun hb => h2 <| Y.iseqv.trans (hY (agree_on_extend_restrict ω)) <|
      Y.iseqv.trans (mem_filter.1 hb).2 (Y.iseqv.symm (hY (agree_on_extend_restrict ω')))⟩
  unfold partitionEntropy
  exact expect_lt_expect (fun a _ => neg_le_neg (Real.log_le_log (class_density_pos Y a)
    (by exact_mod_cast dens_le_dens (sub a)))) ⟨fun n => ω n, mem_univ _, neg_lt_neg
    (Real.log_lt_log (class_density_pos Y _) (by exact_mod_cast dens_lt_dens hStrictSubset))⟩

private theorem intervalIntegral_const_on_Ioc {a b k : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hf : ∀ h ∈ Set.Ioc a b, f h = k) :
    IntervalIntegrable f volume a b ∧ ∫ h in a..b, f h = k * (b - a) := by
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
    ((integrableOn_const (C := k) measure_Ioc_lt_top.ne).congr_fun (fun h hh => (hf h hh).symm)
      measurableSet_Ioc), ?_⟩
  rw [intervalIntegral.integral_congr_ae (g := fun _ => k) (.of_forall fun h hh =>
    hf h (by rwa [Set.uIoc_of_le hab] at hh)), intervalIntegral.integral_const, smul_eq_mul,
    mul_comm]

theorem integral_eq_sum_of_antitone_grid {q : ℕ} (E : Fin (q + 1) → ℝ) (hE : Antitone E) (f : ℝ → ℝ)
    (c : Fin q → ℝ) (hf : ∀ i : Fin q, ∀ h ∈ Set.Ioc (E i.succ) (E i.castSucc), f h = c i) :
    ∫ h in E (Fin.last q)..E 0, f h = ∑ i, c i * (E i.castSucc - E i.succ) := by
  suffices ∀ q (E : Fin (q + 1) → ℝ), Antitone E → ∀ c : Fin q → ℝ,
      (∀ i : Fin q, ∀ h ∈ Set.Ioc (E i.succ) (E i.castSucc), f h = c i) →
      IntervalIntegrable f volume (E (Fin.last q)) (E 0) ∧
        ∫ h in E (Fin.last q)..E 0, f h = ∑ i, c i * (E i.castSucc - E i.succ) from
    (this q E hE c hf).2
  intro q
  induction q with
  | zero =>
    intro E _ c _
    exact ⟨.refl, by rw [Fin.sum_univ_zero]; exact intervalIntegral.integral_same⟩
  | succ q ih =>
    intro E hE c hf
    obtain ⟨tailWitness, h1⟩ := ih (E ∘ Fin.succ) (hE.comp_monotone (Fin.strictMono_succ.monotone))
      (c ∘ Fin.succ) fun i h hh => hf i.succ h
        (by simpa only [Function.comp_apply, Fin.succ_castSucc] using hh)
    obtain ⟨i0, h0⟩ := intervalIntegral_const_on_Ioc (hE (Fin.castSucc_lt_succ (i := (0 : Fin (q + 1)))).le) (hf 0)
    simp only [Function.comp_apply, Fin.succ_last, Nat.succ_eq_add_one, Fin.castSucc_zero]
      at tailWitness h1 i0 h0
    refine ⟨tailWitness.trans i0, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals tailWitness i0, h1, h0, Fin.sum_univ_succ]
    simp only [Fin.castSucc_zero, Fin.succ_castSucc]
    ring

structure PartitionChain (I : Finset BinaryIndex) where
  q : ℕ
  Y : Fin (q + 1) → ConfigPartition BinaryIndex
  mono : StrictMono Y
  bot : Y 0 = agreeOn I
  top : Y (Fin.last q) = ⊤

theorem exists_chain_containing {S : Set (ConfigPartition BinaryIndex)} (hS : S.Finite) (hc : IsChain (· ≤ ·) S)
    (hI : ∀ Y ∈ S, ConfigPartition.DependsOnlyOn Y I) : ∃ c : PartitionChain I, ∀ Y ∈ S, ∃ m, c.Y m = Y := by
  classical
  have hT := (hS.insert ⊤).insert (agreeOn I)
  have lo : ∀ Y ∈ insert (agreeOn I) (insert ⊤ S), agreeOn I ≤ Y := by
    rintro Y (rfl | rfl | hY)
    exacts [le_rfl, le_top, hI Y hY]
  have ch : IsChain (· ≤ ·) (insert (agreeOn I) (insert ⊤ S)) :=
    (hc.insert fun _ _ _ => .inr le_top).insert fun b hb _ => .inl (lo b (.inr hb))
  let F := hT.toFinset
  let _ : LinearOrder F := { (inferInstance : PartialOrder F) with
    le_total := fun a b => ch.total (hT.mem_toFinset.1 a.2) (hT.mem_toFinset.1 b.2)
    toDecidableLE := Classical.decRel _ }
  have mem {Y} (h : Y ∈ insert (agreeOn I) (insert ⊤ S)) : Y ∈ F := hT.mem_toFinset.2 h
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card F = q + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (Fintype.card_pos_iff.2 ⟨⟨_, mem (.inl rfl)⟩⟩)).symm⟩
  let e := monoEquivOfFin F hq
  refine ⟨⟨q, fun m => (e m).1, Subtype.strictMono_coe _ |>.comp e.strictMono, ?_, ?_⟩,
    fun Y hY => ⟨e.symm ⟨Y, mem (.inr (.inr hY))⟩, by simp⟩⟩
  · exact le_antisymm ((e.monotone (Fin.zero_le _)).trans_eq
      (e.apply_symm_apply ⟨_, mem (.inl rfl)⟩)) (lo _ (hT.mem_toFinset.1 (e 0).2))
  · exact le_antisymm le_top
      ((e.apply_symm_apply ⟨⊤, mem (.inr (.inl rfl))⟩).symm.trans_le (e.monotone (Fin.le_last _)))

namespace PartitionChain
variable (c : PartitionChain I)

theorem on (m : Fin (c.q + 1)) : (c.Y m).DependsOnlyOn I := by
  rw [ConfigPartition.DependsOnlyOn, ← c.bot]
  exact c.mono.monotone (Fin.zero_le m)

def e (i : Fin c.q) : ℝ := partitionEntropy I (c.Y i.castSucc) - partitionEntropy I (c.Y i.succ)

theorem entropy_strict_anti : StrictAnti fun m => partitionEntropy I (c.Y m) :=
  fun _ _ h => partition_entropy_lt_of_lt (c.on _) (c.mono h)

theorem entropy_drop_pos (i : Fin c.q) : 0 < c.e i :=
  sub_pos.2 (c.entropy_strict_anti (Fin.castSucc_lt_succ (i := i)))

structure HasLevelThresholds (x : PartitionPath BinaryIndex) (ξ : Fin c.q → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ ξ i
  eq : ∀ t, 0 < t → ∃ m, x t = c.Y m ∧ ∀ i : Fin c.q, m ≤ i.castSucc ↔ t ≤ ξ i

variable {c} {x x' : PartitionPath BinaryIndex} {ξ compositeMap : Fin c.q → ℝ}

private theorem join_at_eq_of_pos (hx : IsAdmissible I x) {t : ℝ} (ht : 0 < t) : x.joinAt I t = x t :=
  sup_eq_left.2 (hx.2.pos t ht)

private theorem join_at_eq_agree_on_of_nonpos (hx : IsAdmissible I x) {t : ℝ} (ht : t ≤ 0) : x.joinAt I t = agreeOn I := by
  rw [PartitionPath.joinAt, hx.1.2 t ht, bot_sup_eq]

theorem exists_thresholds_of_chain_cover (hx : IsAdmissible I x) (h : ∀ t, ∃ m, c.Y m = x.joinAt I t) : ∃ ξ, c.HasLevelThresholds x ξ := by
  obtain ⟨t₀, ht₀⟩ := hx.2.high
  have zero (i : Fin c.q) : (0 : ℝ) ∈ {t | x t ≤ c.Y i.castSucc} :=
    (hx.1.2 0 le_rfl).trans_le bot_le
  have bdd (i : Fin c.q) : BddAbove {t | x t ≤ c.Y i.castSucc} := by
    refine ⟨t₀, fun t (ht : x t ≤ _) => le_of_not_gt fun hlt => ?_⟩
    have h1 := (hx.2.mono hlt.le).trans ht
    rw [ht₀, ← c.top] at h1
    exact (c.mono (Fin.castSucc_lt_last i)).not_ge h1
  refine ⟨fun i => sSup {t | x t ≤ c.Y i.castSucc}, fun i => le_csSup (bdd i) (zero i),
    fun t ht => ?_⟩
  obtain ⟨m, hm⟩ := h t
  rw [join_at_eq_of_pos hx ht] at hm
  refine ⟨m, hm.symm, fun i => ⟨fun hmi => le_csSup (bdd i) ?_, fun hti => ?_⟩⟩
  · exact hm.symm.trans_le (c.mono.monotone hmi)
  by_contra hmi
  obtain ⟨ε, hε, hl⟩ := hx.2.left t
  obtain ⟨s, hs : x s ≤ _, htSpec⟩ :=
    exists_lt_of_lt_csSup ⟨0, zero i⟩ ((sub_lt_self t hε).trans_le hti)
  have : x t ≤ c.Y i.castSucc := by
    rcases le_or_gt t s with h1 | h1
    · exact (hx.2.mono h1).trans hs
    · exact (hl s ⟨htSpec, h1.le⟩).symm.trans_le hs
  exact (c.mono (not_le.1 hmi)).not_ge (hm.trans_le this)

theorem apply_zero : c.HasLevelThresholds PartitionPath.zeroPath 0 :=
  ⟨fun _ => le_rfl, fun t ht => ⟨Fin.last _, by simp [PartitionPath.zeroPath, PartitionPath.F, ht.not_ge, c.top],
    fun i => by simp [(Fin.castSucc_lt_last i).not_ge, ht.not_ge]⟩⟩

theorem HasLevelThresholds.shift3 (h : c.HasLevelThresholds x ξ) {y : ℝ} (hy : 0 ≤ y) : c.HasLevelThresholds (shift3 x y) (y • ξ) := by
  rcases hy.eq_or_lt with rfl | hy
  · simpa [PlanarValuation.shift3] using apply_zero
  refine ⟨fun i => mul_nonneg hy.le (h.nonneg i), fun t ht => ?_⟩
  obtain ⟨m, hm, hi⟩ := h.eq (t / y) (div_pos ht hy)
  exact ⟨m, by simp [PlanarValuation.shift3, hy.not_ge, PartitionPath.rescaleTime, hm], fun i => by
    rw [hi, div_le_iff₀' hy]; rfl⟩

theorem HasLevelThresholds.entropyQuantile_eq_on_Ioc (h : c.HasLevelThresholds x ξ) (hx : IsAdmissible I x) (i : Fin c.q) {s : ℝ}
    (hs : s ∈ Set.Ioc (partitionEntropy I (c.Y i.succ)) (partitionEntropy I (c.Y i.castSucc))) : x.entropyQuantile I s = ξ i := by
  have key (m) : s ≤ partitionEntropy I (c.Y m) ↔ m ≤ i.castSucc := by
    refine ⟨fun hm => not_lt.1 fun H => ?_, fun hm => hs.2.trans (c.entropy_strict_anti.antitone hm)⟩
    exact (hs.1.trans_le hm).not_ge (c.entropy_strict_anti.antitone (Fin.castSucc_lt_iff_succ_le.1 H))
  have : {t | s ≤ partitionEntropy I (x.joinAt I t)} = Set.Iic (ξ i) := by
    ext t
    rcases le_or_gt t 0 with ht | ht
    · simp [join_at_eq_agree_on_of_nonpos hx ht, ← c.bot, key, ht.trans (h.nonneg i)]
    · obtain ⟨m, hm, hi⟩ := h.eq t ht
      simp [join_at_eq_of_pos hx ht, hm, key, hi]
  rw [PartitionPath.entropyQuantile, this, csSup_Iic]

theorem HasLevelThresholds.quantileInner (h : c.HasLevelThresholds x ξ) (h' : c.HasLevelThresholds x' compositeMap) (hx : IsAdmissible I x) (hx' : IsAdmissible I x') :
    PartitionPath.quantileInner I x x' = ∑ i, ξ i * compositeMap i * c.e i := by
  have := integral_eq_sum_of_antitone_grid (fun m => partitionEntropy I (c.Y m)) c.entropy_strict_anti.antitone
    (fun s => x.entropyQuantile I s * x'.entropyQuantile I s) (fun i => ξ i * compositeMap i)
    fun i s hs => by rw [h.entropyQuantile_eq_on_Ioc hx i hs, h'.entropyQuantile_eq_on_Ioc hx' i hs]
  simp only [c.top, c.bot, partition_entropy_top] at this
  exact this

private theorem fin_le_of_castSucc_imp {n : ℕ} (a b : Fin (n + 1))
    (H : ∀ i : Fin n, b ≤ i.castSucc → a ≤ i.castSucc) : a ≤ b := by
  rcases Fin.eq_castSucc_or_eq_last b with ⟨j, rfl⟩ | rfl
  exacts [H j le_rfl, Fin.le_last a]

open Classical in
theorem HasLevelThresholds.positive_thresholds_are_breakpoints (h : c.HasLevelThresholds x ξ) : IsBreakpointSet x ((univ.image ξ).filter (0 < ·)) := by
  refine ⟨fun e he => (mem_filter.1 he).2, fun s t hs hst hE => ?_⟩
  obtain ⟨m, hm, hi⟩ := h.eq s hs
  obtain ⟨m', hm', hi'⟩ := h.eq t (hs.trans_le hst)
  have iff (i : Fin c.q) : m ≤ i.castSucc ↔ m' ≤ i.castSucc := by
    rw [hi, hi']
    exact ⟨fun hsi => (hE _ (mem_filter.2 ⟨mem_image_of_mem _ (mem_univ i),
      hs.trans_le hsi⟩)).resolve_left hsi.not_gt, hst.trans⟩
  rw [hm, hm', le_antisymm (fin_le_of_castSucc_imp _ _ fun i => (iff i).2)
    (fin_le_of_castSucc_imp _ _ fun i => (iff i).1)]

theorem HasLevelThresholds.positive_threshold_mem_breakpoints (h : c.HasLevelThresholds x ξ) {E : Finset ℝ} (hE : IsBreakpointSet x E) {i : Fin c.q}
    (hi : 0 < ξ i) : ξ i ∈ E := by
  by_contra hn
  have ev : ∀ᶠ t in 𝓝[>] ξ i, ξ i < t ∧ ∀ e ∈ E, e < ξ i ∨ t ≤ e := by
    refine (eventually_mem_nhdsWithin (a := ξ i) (s := Set.Ioi _)).and
      ((eventually_all_finset E).2 fun e he => ?_)
    rcases lt_or_gt_of_ne (ne_of_mem_of_not_mem he hn) with hl | hl
    · exact .of_forall fun _ => .inl hl
    · exact (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hl)).mono
        fun _ => .inr
  obtain ⟨t, ht, hAtT⟩ := ev.exists
  obtain ⟨m, hm, hmi⟩ := h.eq _ hi
  obtain ⟨m', hm', hEqAtT⟩ := h.eq t (hi.trans ht)
  have := hE.2 _ _ hi ht.le hAtT
  rw [hm, hm'] at this
  exact ht.not_ge ((hEqAtT i).1 (c.mono.injective this ▸ (hmi i).2 le_rfl))

end PartitionChain

theorem exists_common_chain_thresholds {x x' : PartitionPath BinaryIndex} (hx : IsAdmissible I x) (hx' : IsAdmissible I x')
    (hc : PartitionPath.ComparableOn I x x') :
    ∃ (c : PartitionChain I) (ξ compositeMap : Fin c.q → ℝ), c.HasLevelThresholds x ξ ∧ c.HasLevelThresholds x' compositeMap := by
  have mono {z : PartitionPath BinaryIndex} (hz : IsAdmissible I z) : Monotone (z.joinAt I) :=
    fun _ _ hst => sup_le_sup_right (hz.2.mono hst) _
  have fin {z : PartitionPath BinaryIndex} (hz : IsAdmissible I z) : (Set.range (z.joinAt I)).Finite :=
    (hz.2.finite.image (· ⊔ agreeOn I)).subset (Set.range_subset_iff.2 fun t => ⟨z t, ⟨t, rfl⟩, rfl⟩)
  obtain ⟨c, hCOnRanges⟩ := exists_chain_containing (S := Set.range (x.joinAt I) ∪ Set.range (x'.joinAt I))
    ((fin hx).union (fin hx'))
    (by
      rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩) _ (⟨t, rfl⟩ | ⟨t, rfl⟩) -
      · exact (le_total s t).imp (fun h => mono hx h) (fun h => mono hx h)
      · exact hc.2.2 s t
      · exact (hc.2.2 t s).symm
      · exact (le_total s t).imp (fun h => mono hx' h) (fun h => mono hx' h))
    (by rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩) <;> exact le_sup_right)
  obtain ⟨ξ, h⟩ := PartitionChain.exists_thresholds_of_chain_cover hx fun t => hCOnRanges _ (.inl ⟨t, rfl⟩)
  obtain ⟨compositeMap, h'⟩ := PartitionChain.exists_thresholds_of_chain_cover hx' fun t => hCOnRanges _ (.inr ⟨t, rfl⟩)
  exact ⟨c, ξ, compositeMap, h, h'⟩

end AuxiliaryTheory.PlanarValuation.PartitionModels
