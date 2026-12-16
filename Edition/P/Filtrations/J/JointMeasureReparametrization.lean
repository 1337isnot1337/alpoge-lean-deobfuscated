/- Reading edition
Shows joint measures of upper-set rectangles match valuations of suprema, that admissible
reparametrizations and scalings push joint measures forward, and that indicator and
identity reparametrizations behave as expected.
-/

module

public import P.Filtrations.J.JointMeasureOfSumFiltration

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.Filtration2.Pairing2
variable {L : Type*} [CompleteValuedLattice L]

private theorem exists_antitone_cofinal_seq {U : Set ℝ} (hNonzero : U.Nonempty) :
    ∃ a : ℕ → ℝ, Antitone a ∧ (∀ n, a n ∈ U) ∧ ∀ b ∈ U, ∃ n, a n ≤ b := by
  by_cases hBelowFind : ∃ m ∈ U, ∀ b ∈ U, m ≤ b
  · obtain ⟨m, hm, hle⟩ := hBelowFind
    exact ⟨fun _ => m, antitone_const, fun _ => hm, fun b hb => ⟨0, hle b hb⟩⟩
  push Not at hBelowFind
  obtain ⟨u, hu, -, hlim, hmem⟩ :=
    (isGLB_sInf (((↑) : ℝ → EReal) '' U)).exists_seq_antitone_tendsto (hNonzero.image _)
  choose a haU hau using hmem
  refine ⟨a, fun m n h => by simpa [← hau] using hu h, haU, fun b hb => ?_⟩
  obtain ⟨c, hc, hcb⟩ := hBelowFind b hb
  have hlt := (sInf_le (mem_image_of_mem _ hc)).trans_lt (EReal.coe_lt_coe_iff.2 hcb)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hlt)).exists
  exact ⟨n, by simpa [← hau] using hn.le⟩

private theorem iSup_antitone_eq_iSup_seq {α : Type*} [CompleteLattice α] {f : ℝ → α} (hf : Antitone f)
    {U : Set ℝ} {a : ℕ → ℝ} (haU : ∀ n, a n ∈ U) (hWeightPow2 : ∀ b ∈ U, ∃ n, a n ≤ b) :
    ⨆ b ∈ U, f b = ⨆ n, f (a n) :=
  le_antisymm (iSup₂_le fun b hb => (hWeightPow2 b hb).elim fun n hn => (hf hn).trans (le_iSup (f ∘ a) n))
    (iSup_le fun n => le_iSup₂_of_le (a n) (haU n) le_rfl)

theorem measure_biUnion_ordConnected {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (z : Filtration2 L) (w : L)
    {s : ℝ → Set Ω} (hs : Antitone s) (h : ∀ a, μ.real (s a) = val (w ⊓ z.step a)) {U : Set ℝ}
    (hU : U.OrdConnected) : μ.real (⋃ a ∈ U, s a) = val (w ⊓ ⨆ a ∈ U, z.step a) := by
  rcases U.eq_empty_or_nonempty with rfl | hNonzero
  · simp [CompleteValuedLattice.val_bot]
  obtain ⟨a, ha, haU, hWeightPow2⟩ := exists_antitone_cofinal_seq hNonzero
  have hmono : Monotone fun n => z.step (a n) := Antitone.comp z.anti ha
  rw [show ⋃ b ∈ U, s b = _ from iSup_antitone_eq_iSup_seq hs haU hWeightPow2,
    iSup_antitone_eq_iSup_seq z.anti haU hWeightPow2, CompleteValuedLattice.inf_iSup_directed hmono.directed_le]
  exact measure_iUnion_eq_val_iSup (Antitone.comp hs ha) (monotone_const.inf hmono) fun n => h (a n)

theorem biUnion_Ici_eq_upper_set {U : Set ℝ} (hU : IsUpperSet U) : ⋃ a ∈ U, Ici a = U :=
  Subset.antisymm (iUnion₂_subset fun _ ha _ hat => hU hat ha) fun _ ht => mem_biUnion ht le_rfl

theorem joint_measure_prod_upper_sets (x y : Filtration2 L) {U V : Set ℝ} (hU : IsUpperSet U) (hV : IsUpperSet V) :
    (jointMeasure x y).real (U ×ˢ V) = val ((⨆ a ∈ U, x.step a) ⊓ ⨆ b ∈ V, y.step b) := by
  have hIciProdMeasureEq : ∀ a, (jointMeasure x y).real (Ici a ×ˢ V) = val (x.step a ⊓ ⨆ b ∈ V, y.step b) := fun a => by
    rw [← measure_biUnion_ordConnected (s := fun b => Ici a ×ˢ Ici b) y (x.step a)
      (fun b c h => prod_mono subset_rfl (Ici_subset_Ici.2 h)) (jointMeasure_Ici_prod_Ici x y a) hV.ordConnected,
      ← prod_iUnion₂, biUnion_Ici_eq_upper_set hV]
  rw [inf_comm, ← measure_biUnion_ordConnected (s := fun a => Ici a ×ˢ V) x _
    (fun a c h => prod_mono (Ici_subset_Ici.2 h) subset_rfl) (fun a => by rw [hIciProdMeasureEq, inf_comm])
    hU.ordConnected, ← iUnion₂_prod_const, biUnion_Ici_eq_upper_set hU]

theorem jointMeasure_comp (φ ψ : ℝ → ℝ) (hφ : MonotoneWithLinearGrowth φ) (hψ : MonotoneWithLinearGrowth ψ) (x y : Filtration2 L) :
    jointMeasure (comp φ hφ x) (comp ψ hψ y) = (jointMeasure x y).map fun p => (φ p.1, ψ p.2) := by
  have := hφ.mono.measurable
  have := hψ.mono.measurable
  refine jointMeasure_unique _ _ fun a b => ?_
  rw [measureReal_def, Measure.map_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    ← measureReal_def, step_comp, step_comp]
  exact joint_measure_prod_upper_sets x y (U := {t | a ≤ φ t}) (V := {t | b ≤ ψ t})
    (fun _ _ h h' => h'.trans (hφ.mono h)) fun _ _ h h' => h'.trans (hψ.mono h)

theorem jointMeasure_self (x : Filtration2 L) : jointMeasure x x = x.extendedGroupLaw.map fun a => (a, a) := by
  refine jointMeasure_unique _ _ fun a b => ?_
  have hpre : (fun t : ℝ => (t, t)) ⁻¹' (Ici a ×ˢ Ici b) = Ici (max a b) := by ext; simp
  rw [measureReal_def, Measure.map_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    ← measureReal_def, hpre, distribution_Ici]
  rcases le_total a b with h | h <;> simp [h, x.anti h]

theorem iSup_step_Ici (x : Filtration2 L) (a : ℝ) : ⨆ b ∈ Ici a, x.step b = x.step a :=
  le_antisymm (iSup₂_le fun _ hb => x.anti hb) (le_iSup₂_of_le a le_rfl le_rfl)

theorem nonneg_scalar_mul (t : ℝ≥0) : MonotoneWithLinearGrowth fun a => (t : ℝ) * a :=
  ⟨fun a b hab => by gcongr, t, fun a => by rw [abs_mul, NNReal.abs_eq]; gcongr; linarith⟩

theorem scale_eq_comp (t : ℝ≥0) (x : Filtration2 L) : scale_transfer_props t x = comp _ (nonneg_scalar_mul t) x := by
  refine Filtration2.ext (funext fun a => ?_)
  rw [step_comp]
  rcases eq_or_ne t 0 with rfl | ht
  · by_cases ha : a ≤ 0 <;> simp [transformed_filtration_eq, step_const, ha, x.top]
  · have hSetEq8 : {b : ℝ | a ≤ (t : ℝ) * b} = Ici (a / t) := by
      ext b
      simp [div_le_iff₀' (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht))]
    rw [hSetEq8, iSup_step_Ici, step_scale_of_ne_zero ht]

theorem jointMeasure_scale (s t : ℝ≥0) (x y : Filtration2 L) :
    jointMeasure (scale_transfer_props s x) (scale_transfer_props t y) = (jointMeasure x y).map fun p => ((s : ℝ) * p.1, (t : ℝ) * p.2) := by
  rw [scale_eq_comp, scale_eq_comp, jointMeasure_comp]

theorem admissible_id : MonotoneWithLinearGrowth id :=
  ⟨monotone_id, ⟨1, fun a => by simp only [id, one_mul]; linarith [abs_nonneg a]⟩⟩

theorem comp_id2 (x : Filtration2 L) : comp id admissible_id x = x :=
  Filtration2.ext (funext fun a => by rw [step_comp]; exact iSup_step_Ici x a)

theorem frobenius_data_indicator_of_is_upper_set {U : Set ℝ} (hU : IsUpperSet U) : MonotoneWithLinearGrowth (U.indicator 1) :=
  ⟨fun a b hab => by by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;> simp_all [hU hab],
    1, fun a => by by_cases ha : a ∈ U <;> simp [ha]; positivity⟩

theorem bool_indicator_eq_comp_upper (x : Filtration2 L) {U : Set ℝ} (hU : IsUpperSet U) :
    indicator2 (⨆ b ∈ U, x.step b) = comp _ (frobenius_data_indicator_of_is_upper_set hU) x := by
  refine Filtration2.ext (funext fun a => ?_)
  rw [step_indicator, step_comp]
  have hSetEq8 : {b | a ≤ U.indicator 1 b} = if a ≤ 0 then univ else if a ≤ 1 then U else ∅ := by
    ext b
    by_cases b ∈ U <;> split_ifs <;> simp [*]
    linarith
  split_ifs at hSetEq8 ⊢ <;> simp [hSetEq8, x.top]

end AuxiliaryTheory.Filtration2.Pairing2
