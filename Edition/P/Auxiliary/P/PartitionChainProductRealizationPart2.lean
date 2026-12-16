/- Reading edition
Realises partition chains by product index sets whose log sizes match entropy gaps
asymptotically, and proves canonical configurations are mutually comparable with product
tensors, including for concatenated chains.
-/

module

public import P.Auxiliary.P.PartitionChainEntropyFiltrationsPart2
public import P.Auxiliary.D.DeterministicTensorsMutualComparabilityPart2
public import P.Auxiliary.P.PartitionPathApproximationsAndRankLimitsPart2

@[expose] public section

open Finset Filter Topology MeasureTheory
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PartitionModels
variable {I : Finset BinaryIndex} {j : ℕ}

structure ChainRealization (c : PartitionChain I) (j : ℕ) (n : Fin c.q → ℕ) where
  e : CMFieldProperties2 I j ≃ ∀ i, Fin (n i)
  log : ∀ i, Real.log (n i) = logClassWordCount (c.Y i.castSucc) I j - logClassWordCount (c.Y i.succ) I j
  component2 : ∀ m ω ω', ω.component2 (c.Y m) = ω'.component2 (c.Y m) ↔ ∀ i : Fin c.q, m ≤ i.castSucc → e ω i = e ω' i

theorem normalized_log_image_tendsto_entropy (I : Finset BinaryIndex) (Y : ConfigPartition BinaryIndex) :
    Tendsto (fun j => logClassWordCount Y I j / 2 ^ j) atTop (𝓝 (partitionEntropy I Y)) := by
  obtain ⟨C, hC⟩ := log_count_entropy_error_bound I
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (r := (2 : ℝ)) one_lt_two
  have h0 := tendsto_pow_const_div_const_pow_of_one_lt 0 (r := (2 : ℝ)) one_lt_two
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (g := fun j : ℕ => C * ((j : ℝ) ^ 1 / 2 ^ j + (j : ℝ) ^ 0 / 2 ^ j))
    (.of_forall fun _ => dist_nonneg) ?_ (by simpa using (h1.add h0).const_mul C)
  filter_upwards [eventually_ge_atTop #I] with j hj
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  have e : logClassWordCount Y I j / 2 ^ j - partitionEntropy I Y = (logClassWordCount Y I j - 2 ^ j * partitionEntropy I Y) / 2 ^ j := by
    field_simp
  rw [Real.dist_eq, e, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  calc _ ≤ C * (j + 1) := hC Y j hj
    _ = _ := by field_simp

theorem exists_chain_realizations (c : PartitionChain I) :
    ∃ n : ℕ → Fin c.q → ℕ, (∀ j, #I ≤ j → Nonempty (ChainRealization c j (n j))) ∧
    ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (c.e i)) := by
  have H : ∀ j, #I ≤ j → ∃ n, Nonempty (ChainRealization c j n) := fun j hj => by
    obtain ⟨n, e, hl, he⟩ := exists_partition_chain_coordinates hj c.Y c.mono.monotone c.bot.le c.top
    exact ⟨n, ⟨⟨e, hl, he⟩⟩⟩
  choose! n hn using H
  refine ⟨n, hn, fun i => ?_⟩
  refine ((normalized_log_image_tendsto_entropy I (c.Y i.castSucc)).sub (normalized_log_image_tendsto_entropy I (c.Y i.succ))).congr' ?_
  filter_upwards [eventually_ge_atTop #I] with j hj
  obtain ⟨R⟩ := hn j hj
  rw [R.log, sub_div]

private theorem horizontal_eq_zero_of_eq_zero {a w : ℝ} (h : a = 0) : (!₂[a * w, 0] : EuclideanPlane) = 0 := by
  subst h
  ext i
  fin_cases i <;> simp

private theorem scaled_horizontal_mem_convex_hull {S : Set EuclideanPlane} {a b w : ℝ} (h0 : 0 ∈ S) (hb : !₂[b * w, 0] ∈ S)
    (ha : 0 ≤ a) (hab : a ≤ b) : !₂[a * w, 0] ∈ convexHull ℝ S := by
  rcases (ha.trans hab).eq_or_lt with hNonneg6 | hNonneg6
  · obtain rfl : a = 0 := le_antisymm (hNonneg6 ▸ hab) ha
    rw [horizontal_eq_zero_of_eq_zero rfl]
    exact subset_convexHull ℝ S h0
  · have := (convex_convexHull ℝ S).smul_mem_of_zero_mem (subset_convexHull ℝ S h0)
      (subset_convexHull ℝ S hb) (t := a / b) ⟨div_nonneg ha hNonneg6.le, div_le_one_of_le₀ hab hNonneg6.le⟩
    convert this using 1
    ext i
    fin_cases i <;> simp
    field_simp

namespace ChainRealization
variable {c : PartitionChain I} {n : Fin c.q → ℕ} (R : ChainRealization c j n) {x : PartitionPath BinaryIndex} {ξ : Fin c.q → ℝ}
include R

theorem log_image_eq_tail_sum (m : Fin (c.q + 1)) :
    logClassWordCount (c.Y m) I j = ∑ i : Fin c.q, if m ≤ i.castSucc then Real.log (n i) else 0 := by
  refine Fin.reverseInduction ?_ (fun k ih => ?_) m
  · rw [c.top, log_class_word_count_top]
    exact (Finset.sum_eq_zero fun i _ => by simp [not_le.2 (Fin.castSucc_lt_last i)]).symm
  · have hk : Real.log (n k) = ∑ i, if i = k then Real.log (n i) else 0 := by simp
    rw [show logClassWordCount (c.Y k.castSucc) I j = logClassWordCount (c.Y k.succ) I j + Real.log (n k) by
      linarith [R.log k], ih, hk, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.succ_le_castSucc_iff, Fin.castSucc_le_castSucc_iff]
    rcases lt_trichotomy k i with h | rfl | h
    · simp [h, h.le, h.ne']
    · simp
    · simp [not_le.2 h, not_lt.2 h.le, h.ne]

theorem path_cost_eq_weighted_log_sum (h : c.HasLevelThresholds x ξ) : scaledPathLogCount x I j = dyadicScale j / 2 * ∑ i, ξ i * Real.log (n i) := by
  have key : ∀ t ∈ Set.Ioi (0 : ℝ),
      logClassWordCount (x t) I j = ∑ i, (Set.Iic (ξ i)).indicator (fun _ => Real.log (n i)) t := by
    intro t ht
    obtain ⟨m, hm, hmi⟩ := h.eq t ht
    rw [hm, R.log_image_eq_tail_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [Set.indicator, Set.mem_Iic, hmi]
  rw [scaledPathLogCount, setIntegral_congr_fun measurableSet_Ioi key, integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, setIntegral_const,
      Real.volume_real_Ioc_of_le (h.nonneg i), smul_eq_mul, sub_zero]
  · intro i _
    rw [integrable_indicator_iff measurableSet_Iic, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic, Set.Iic_inter_Ioi]
    exact integrableOn_const measure_Ioc_lt_top.ne

theorem coordinate_model_maps_to_path (h : c.HasLevelThresholds x ξ) (hx : x.IsFinitelyAdapted) : ((productConfig n j ξ).comap2 R.e).Reaches (canonicalConfig I j x) := by
  have key : ∀ i, ξ i = 0 ∨ ξ i ∈ minimalBreakpoints x := fun i =>
    (h.nonneg i).eq_or_lt.imp Eq.symm (h.positive_threshold_mem_breakpoints (breakpoints_valid_of_adapted hx))
  refine ((coordinate_model_deterministic n j ξ).comap2 R.e).commutant_bound_of_pow_sub (breakpointConfig_isDeterministic I j x (minimalBreakpoints x)) ?_ ?_ ?_
  · rintro (_ | i)
    · exact .inl rfl
    · rcases key i with h0 | hm
      · exact .inl (horizontal_eq_zero_of_eq_zero h0)
      · exact .inr ⟨some ⟨ξ i, hm⟩, rfl⟩
  · show -(dyadicScale j / 2 * ∑ i, ξ i * Real.log (n i)) ≤ -scaledPathLogCount x I j
    rw [R.path_cost_eq_weighted_log_sum h]
  · rintro (_ | i) ω ω' hω
    · exact congrArg R.e (hω none rfl)
    · rcases key i with h0 | hm
      · exact congrArg (R.e · i) (hω none (horizontal_eq_zero_of_eq_zero h0).symm)
      · obtain ⟨m, hm', hmi⟩ := h.eq (ξ i) ((breakpoints_valid_of_adapted hx).1 _ hm)
        refine (R.component2 m ω ω').1 ?_ i ((hmi i).2 le_rfl)
        have e := hω (some ⟨ξ i, hm⟩) rfl
        rw [← hm']
        exact e

theorem path_le_coordinate_model (h : c.HasLevelThresholds x ξ) : (canonicalConfig I j x).IsAttachRefinement ((productConfig n j ξ).comap2 R.e) := by
  classical
  have hb := breakpoints_subset h.positive_thresholds_are_breakpoints
  let M : minimalBreakpoints x × Fin c.q → Type := fun p => Option (Fin (n p.2))
  let component2 : ∀ p, CMFieldProperties2 I j → M p := fun p ω => some (R.e ω p.2)
  let q : minimalBreakpoints x × Fin c.q → EuclideanPlane := fun p => !₂[min (p.1 : ℝ) (ξ p.2) * dyadicScale j, 0]
  refine ⟨minimalBreakpoints x × Fin c.q, inferInstance, M, inferInstance, component2, q, ?_, fun p => ?_⟩
  · refine (breakpointConfig_isDeterministic I j x (minimalBreakpoints x)).commutant_bound_of_pow_sub (((coordinate_model_deterministic n j ξ).comap2 R.e).extend_labels M component2 q) ?_ ?_ ?_
    · rintro (_ | ⟨t, ht⟩)
      · exact .inl rfl
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 (hb ht)).1
        refine .inr ⟨.inr (⟨_, ht⟩, i), ?_⟩
        show (!₂[min (ξ i) (ξ i) * dyadicScale j, 0] : EuclideanPlane) = !₂[ξ i * dyadicScale j, 0]
        rw [min_self]
    · show -scaledPathLogCount x I j ≤ -(dyadicScale j / 2 * ∑ i, ξ i * Real.log (n i))
      rw [R.path_cost_eq_weighted_log_sum h]
    · rintro (_ | ⟨t, ht⟩) ω ω' hω
      · exact R.e.injective (hω (.inl none) rfl)
      · obtain ⟨m, hm, hmi⟩ := h.eq t (Finset.mem_filter.1 (hb ht)).2
        show ω.component2 (x t) = ω'.component2 (x t)
        rw [hm, R.component2]
        intro i hi
        refine Option.some_injective _ (hω (.inr (⟨t, ht⟩, i)) ?_)
        show (!₂[min t (ξ i) * dyadicScale j, 0] : EuclideanPlane) = !₂[t * dyadicScale j, 0]
        rw [min_eq_left ((hmi i).1 hi)]
  · obtain ⟨⟨t, ht⟩, i⟩ := p
    refine ⟨{none, some i}, fun
      | none => fun z => some (z i)
      | some i' => fun z => if hi : i' = i then some (hi ▸ z) else none, ?_, ?_⟩
    · exact scaled_horizontal_mem_convex_hull ⟨none, .inl rfl, rfl⟩ ⟨some i, .inr rfl, rfl⟩
        (le_min (Finset.mem_filter.1 (hb ht)).2.le (h.nonneg i)) (min_le_right _ _)
    · intro ω z hz l hl
      obtain rfl := ((coordinate_model_deterministic n j ξ).comap2 R.e).eq_of_tensor_ne_zero hz
      rcases hl with rfl | rfl
      · rfl
      · show (if hi : i = i then some (hi ▸ R.e ω i) else none) = some (R.e ω i)
        simp

theorem eq_of_pairing_components_eq (h : c.HasLevelThresholds x ξ) (hx : x.IsFinitelyAdapted) : MutuallyComparable (canonicalConfig I j x) ((productConfig n j ξ).comap2 R.e) := by
  exact ⟨R.path_le_coordinate_model h, (R.coordinate_model_maps_to_path h hx).toAttachRefinement⟩

end ChainRealization

section glue
variable {q q' : ℕ}

def exists_pow_eval_lower_bound {α : Type} (f : Fin q → α) (g : Fin q' → α) (i : Fin (q + q')) : α :=
  Sum.elim f g (finSumFinEquiv.symm i)

theorem append_apply_fin_sum_equiv {α : Type} (f : Fin q → α) (g : Fin q' → α) (p : Fin q ⊕ Fin q') :
    exists_pow_eval_lower_bound f g (finSumFinEquiv p) = Sum.elim f g p := by
  simp [exists_pow_eval_lower_bound]

theorem smul_append (y : ℝ) (f : Fin q → ℝ) (g : Fin q' → ℝ) :
    y • exists_pow_eval_lower_bound f g = exists_pow_eval_lower_bound (y • f) (y • g) := by
  funext i
  simp only [exists_pow_eval_lower_bound, Pi.smul_apply]
  cases finSumFinEquiv.symm i <;> rfl

theorem sum_fin_add_eq_sum_parts (φ : Fin (q + q') → ℝ) :
    ∑ i, φ i = ∑ a, φ (finSumFinEquiv (.inl a)) + ∑ b, φ (finSumFinEquiv (.inr b)) := by
  exact (finSumFinEquiv.sum_comp φ).symm.trans (Fintype.sum_sum_type _)

variable (n : Fin q → ℕ) (n' : Fin q' → ℕ)

def appendCoordinatesEquiv : ((∀ i, Fin (n i)) × ∀ i, Fin (n' i)) ≃ ∀ i, Fin (exists_pow_eval_lower_bound n n' i) :=
  (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm.trans
    (Equiv.piCongrLeft' _ finSumFinEquiv)

theorem append_coordinates_eq_iff (ω ω' : (∀ i, Fin (n i)) × ∀ i, Fin (n' i)) (i : Fin (q + q')) :
    appendCoordinatesEquiv n n' ω i = appendCoordinatesEquiv n n' ω' i ↔
      Sum.elim (fun a => ω.1 a = ω'.1 a) (fun b => ω.2 b = ω'.2 b) (finSumFinEquiv.symm i) := by
  change (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm ω (finSumFinEquiv.symm i) =
    (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm ω' (finSumFinEquiv.symm i) ↔ _
  generalize finSumFinEquiv.symm i = p
  cases p <;> exact Iff.rfl

theorem coordinate_mul_eqv_append (j : ℕ) (ξ : Fin q → ℝ) (compositeMap : Fin q' → ℝ) :
    ((productConfig n j ξ).mul (productConfig n' j compositeMap)).Eqv
      ((productConfig (exists_pow_eval_lower_bound n n') j (exists_pow_eval_lower_bound ξ compositeMap)).comap2 (appendCoordinatesEquiv n n')) := by
  have hd := (coordinate_model_deterministic n j ξ).mul (coordinate_model_deterministic n' j compositeMap)
  have hg := (coordinate_model_deterministic (exists_pow_eval_lower_bound n n') j (exists_pow_eval_lower_bound ξ compositeMap)).comap2 (appendCoordinatesEquiv n n')
  have w0 : ((productConfig n j ξ).mul (productConfig n' j compositeMap)).w0 =
      ((productConfig (exists_pow_eval_lower_bound n n') j (exists_pow_eval_lower_bound ξ compositeMap)).comap2 (appendCoordinatesEquiv n n')).w0 := by
    simp only [productConfig, Compatibility.mul, Compatibility.comap2, sum_fin_add_eq_sum_parts, append_apply_fin_sum_equiv, Sum.elim_inl, Sum.elim_inr]
    ring
  have pl : ∀ p, (!₂[exists_pow_eval_lower_bound ξ compositeMap (finSumFinEquiv p) * dyadicScale j, 0] : EuclideanPlane) =
      !₂[Sum.elim ξ compositeMap p * dyadicScale j, 0] := fun p => by rw [append_apply_fin_sum_equiv]
  have g : ∀ p ω ω', appendCoordinatesEquiv n n' ω (finSumFinEquiv p) = appendCoordinatesEquiv n n' ω' (finSumFinEquiv p) ↔
      Sum.elim (fun a => ω.1 a = ω'.1 a) (fun b => ω.2 b = ω'.2 b) p := fun p ω ω' => by
    rw [append_coordinates_eq_iff, Equiv.symm_apply_apply]
  refine ⟨hd.commutant_bound_of_pow_sub hg ?_ w0.le ?_, hg.commutant_bound_of_pow_sub hd ?_ w0.ge ?_⟩
  · rintro ((_ | a) | (_ | b))
    exacts [.inl rfl, .inr ⟨some (finSumFinEquiv (.inl a)), pl (.inl a)⟩, .inl rfl,
      .inr ⟨some (finSumFinEquiv (.inr b)), pl (.inr b)⟩]
  · rintro ((_ | a) | (_ | b)) ω ω' hω
    exacts [congrArg Prod.fst ((appendCoordinatesEquiv n n').injective (hω none rfl)),
      (g (.inl a) ω ω').1 (hω (some (finSumFinEquiv (.inl a))) (pl (.inl a))),
      congrArg Prod.snd ((appendCoordinatesEquiv n n').injective (hω none rfl)),
      (g (.inr b) ω ω').1 (hω (some (finSumFinEquiv (.inr b))) (pl (.inr b)))]
  · rintro (_ | i)
    · exact .inl rfl
    · obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective i
      exacts [.inr ⟨.inl (some a), (pl (.inl a)).symm⟩, .inr ⟨.inr (some b), (pl (.inr b)).symm⟩]
  · rintro (_ | i) ω ω' hω
    · exact congrArg (appendCoordinatesEquiv n n') (Prod.ext (hω (.inl none) rfl) (hω (.inr none) rfl))
    · obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective i
      exacts [(g _ ω ω').2 (hω (.inl (some a)) (pl (.inl a)).symm),
        (g _ ω ω').2 (hω (.inr (some b)) (pl (.inr b)).symm)]

end glue

theorem ChainRealization.exists_product_comparison_bridge {I' : Finset BinaryIndex} {c : PartitionChain I} {c' : PartitionChain I'} {n : Fin c.q → ℕ}
    {n' : Fin c'.q → ℕ}
    (R : ChainRealization c j n) (R' : ChainRealization c' j n') {x x' : PartitionPath BinaryIndex} {ξ : Fin c.q → ℝ} {compositeMap : Fin c'.q → ℝ}
    (h : c.HasLevelThresholds x ξ) (h' : c'.HasLevelThresholds x' compositeMap) (hx : x.IsFinitelyAdapted) (hx' : x'.IsFinitelyAdapted) :
    ∃ e, MutuallyComparable ((canonicalConfig I j x).mul (canonicalConfig I' j x')) e ∧
      MutuallyComparable e ((productConfig (exists_pow_eval_lower_bound n n') j (exists_pow_eval_lower_bound ξ compositeMap)).comap2
        ((R.e.prodCongr R'.e).trans (appendCoordinatesEquiv n n'))) := by
  refine ⟨_, (R.eq_of_pairing_components_eq h hx).mul (R'.eq_of_pairing_components_eq h' hx'), ?_⟩
  have H := coordinate_mul_eqv_append n n' j ξ compositeMap
  exact ⟨(H.1.comap2 (Prod.map R.e R'.e)).toAttachRefinement, (H.2.comap2 (Prod.map R.e R'.e)).toAttachRefinement⟩

end AuxiliaryTheory.PlanarValuation.PartitionModels
