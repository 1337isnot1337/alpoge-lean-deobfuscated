/- Reading edition
Identifies joint measures of quadrant unions with valuations of lattice suprema using
rational pairs, then shows the joint law of a filtration with a sum is the pushforward
under addition.
-/

module

public import P.Auxiliary.J.JointMeasureMarginalsAndMoments

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.Filtration2.Pairing2
variable {L : Type*} [CompleteValuedLattice L]

section Limits
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [SemilatticeSup ι]
  [Nonempty ι] [(atTop : Filter ι).IsCountablyGenerated] {s : ι → Set Ω} {u : ι → L}

theorem measure_iUnion_eq_val_iSup (hs : Monotone s) (hu : Monotone u) (h : ∀ i, μ.real (s i) = val (u i)) :
    μ.real (⋃ i, s i) = val (⨆ i, u i) :=
  tendsto_nhds_unique (((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iUnion_atTop hs)).congr h) (CompleteValuedLattice.tendsto_val_iSup hu)

theorem measure_iInter_eq_val_iInf (hm : ∀ i, MeasurableSet (s i)) (hs : Antitone s) (hu : Antitone u)
    (h : ∀ i, μ.real (s i) = val (u i)) : μ.real (⋂ i, s i) = val (⨅ i, u i) :=
  tendsto_nhds_unique (((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iInter_atTop (fun i => (hm i).nullMeasurableSet) hs
      ⟨Classical.arbitrary ι, measure_ne_top _ _⟩)).congr h) (CompleteValuedLattice.tendsto_val_iInf hu)
end Limits

def normalize_to_quadric (x y : Filtration2 L) (p : ℝ × ℝ) : L := x.step p.1 ⊓ y.step p.2

variable (x y : Filtration2 L)

theorem joint_step_antitone : Antitone (normalize_to_quadric x y) := fun _ _ h => inf_le_inf (x.anti h.1) (y.anti h.2)

theorem jointMeasure_Ici (p : ℝ × ℝ) : (jointMeasure x y).real (Ici p) = val (normalize_to_quadric x y p) :=
  Ici_prod_eq p ▸ jointMeasure_Ici_prod_Ici x y p.1 p.2

theorem joint_step_inf_finset_sup {ι : Type*} (p : ℝ × ℝ) (s : Finset ι) (f : ι → ℝ × ℝ) :
    normalize_to_quadric x y p ⊓ s.sup (fun i => normalize_to_quadric x y (f i)) = s.sup fun i => normalize_to_quadric x y (p ⊔ f i) := by
  classical
  simpa [normalize_to_quadric, Finset.sup_image, Function.comp_def] using sup_inf_sup_antitone_prod x.anti y.anti {p} (s.image f)

theorem measure_biUnion_Ici_eq_val_sup {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ) :
    (jointMeasure x y).real (⋃ i ∈ s, Ici (f i)) = val (s.sup fun i => normalize_to_quadric x y (f i)) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp [CompleteValuedLattice.val_bot]
  | insert j s hj ih =>
    have e1 := measureReal_union_add_inter (μ := jointMeasure x y) (s := Ici (f j))
      (Finset.measurableSet_biUnion s fun i _ => measurableSet_Ici (a := f i))
      (measure_ne_top _ _) (measure_ne_top _ _)
    have e2 := ValuedLattice.val_sup_add_val_inf2 (normalize_to_quadric x y (f j)) (s.sup fun i => normalize_to_quadric x y (f i))
    simp only [inter_iUnion₂, Ici_inter_Ici, ih, jointMeasure_Ici] at e1
    rw [joint_step_inf_finset_sup] at e2
    rw [Finset.set_biUnion_insert, Finset.sup_insert]
    linarith

theorem measure_iUnion_Ici_eq_val_iSup {ι : Type*} [Countable ι] (f : ι → ℝ × ℝ) :
    (jointMeasure x y).real (⋃ i, Ici (f i)) = val (⨆ i, normalize_to_quadric x y (f i)) := by
  classical
  rw [iUnion_eq_iUnion_finset, iSup_eq_iSup_finset]
  exact measure_iUnion_eq_val_iSup
    (fun _ _ h => iUnion₂_mono' fun i hi => ⟨i, Finset.mem_of_subset h hi, le_rfl⟩)
    (fun _ _ h => biSup_mono fun _ => Finset.mem_of_subset h)
    fun t => by rw [measure_biUnion_Ici_eq_val_sup, Finset.sup_eq_iSup]

theorem measure_inter_iUnion_Ici {ι κ : Type*} [Countable ι] [Countable κ] (f : ι → ℝ × ℝ)
    (g : κ → ℝ × ℝ) :
    (jointMeasure x y).real ((⋃ i, Ici (f i)) ∩ ⋃ k, Ici (g k)) =
      val ((⨆ i, normalize_to_quadric x y (f i)) ⊓ ⨆ k, normalize_to_quadric x y (g k)) := by
  have e1 := measureReal_union_add_inter (μ := jointMeasure x y) (s := ⋃ i, Ici (f i))
    (MeasurableSet.iUnion fun k => measurableSet_Ici (a := g k))
  have hSumElim := measure_iUnion_Ici_eq_val_iSup x y (Sum.elim f g)
  simp only [iUnion_sum, iSup_sum, Sum.elim_inl, Sum.elim_inr] at hSumElim
  rw [measure_iUnion_Ici_eq_val_iSup x y f, measure_iUnion_Ici_eq_val_iSup x y g] at e1
  linarith [ValuedLattice.val_sup_add_val_inf2 (⨆ i, normalize_to_quadric x y (f i)) (⨆ k, normalize_to_quadric x y (g k))]

theorem iSup_joint_step_neg_nat (a : ℝ) : ⨆ n : ℕ, normalize_to_quadric x y (a, -n) = x.step a := by
  have hm : Monotone fun n : ℕ => y.step (-n) := fun _ _ h => y.anti (by simpa)
  have htop : ⨆ n : ℕ, y.step (-n) = ⊤ := top_unique <| y.top ▸ iSup_le fun b =>
    (exists_nat_ge (-b)).elim fun n hn =>
      (y.anti (neg_le.1 hn)).trans (le_iSup (fun n : ℕ => y.step (-n)) n)
  exact (CompleteValuedLattice.inf_iSup_directed hm.directed_le (x.step a)).symm.trans (by rw [htop, inf_top_eq])

theorem iUnion_Ici_neg_nat2 (a : ℝ) : ⋃ n : ℕ, Ici (a, (-n : ℝ)) = {p : ℝ × ℝ | a ≤ p.1} := by
  ext p
  simp only [mem_iUnion, mem_Ici, Prod.le_def, mem_ofPred_eq]
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => (exists_nat_ge (-p.2)).imp fun n hn => ⟨h, neg_le.1 hn⟩⟩

def RationalPairAbove (c : ℝ) : Type := {q : ℚ × ℚ // c < q.1 + q.2}

instance (c : ℝ) : Countable (RationalPairAbove c) := inferInstanceAs (Countable {q : ℚ × ℚ // c < q.1 + q.2})

def RationalPairAbove.point2 {c : ℝ} (q : RationalPairAbove c) : ℝ × ℝ := (q.1.1, q.1.2)

theorem exists_rational_pair_above_le {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) : ∃ q : RationalPairAbove c, q.point2 ≤ p := by
  obtain ⟨q₁, h₁, h₁'⟩ := exists_rat_btwn (show p.1 - (p.1 + p.2 - c) / 2 < p.1 by linarith)
  obtain ⟨q₂, h₂, h₂'⟩ := exists_rat_btwn (show p.2 - (p.1 + p.2 - c) / 2 < p.2 by linarith)
  exact ⟨⟨(q₁, q₂), by push_cast; linarith⟩, h₁'.le, h₂'.le⟩

theorem iUnion_rational_Ici_eq_sum_gt (c : ℝ) : ⋃ q : RationalPairAbove c, Ici q.point2 = {p : ℝ × ℝ | c < p.1 + p.2} := by
  ext p
  simp only [mem_iUnion, mem_Ici, mem_ofPred_eq]
  exact ⟨fun ⟨q, hq⟩ => (show c < q.point2.1 + q.point2.2 from q.2).trans_le (add_le_add hq.1 hq.2),
    exists_rational_pair_above_le⟩

def cellsFromWires (c : ℝ) : L := ⨆ q : RationalPairAbove c, normalize_to_quadric x y q.point2

theorem joint_step_le_open_sum_step {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) : normalize_to_quadric x y p ≤ cellsFromWires x y c := by
  obtain ⟨q, hq⟩ := exists_rational_pair_above_le h
  exact (joint_step_antitone x y hq).trans (le_iSup (fun q : RationalPairAbove c => normalize_to_quadric x y q.point2) q)

theorem open_sum_step_antitone : Antitone (cellsFromWires x y) := fun _ _ h =>
  iSup_le fun q => joint_step_le_open_sum_step x y (h.trans_lt (show _ < q.point2.1 + q.point2.2 from q.2))

theorem measure_fst_ge_inter_sum_gt (a c : ℝ) :
    (jointMeasure x y).real ({p | a ≤ p.1} ∩ {p | c < p.1 + p.2}) = val (x.step a ⊓ cellsFromWires x y c) := by
  simpa only [iUnion_Ici_neg_nat2, iUnion_rational_Ici_eq_sum_gt, iSup_joint_step_neg_nat, cellsFromWires] using
    measure_inter_iUnion_Ici x y (fun n : ℕ => (a, (-n : ℝ))) (fun q : RationalPairAbove c => q.point2)

theorem sum_step_eq_iInf_open_sum_step (c : ℝ) : (sum2 x y).step c = ⨅ c' : Iio c, cellsFromWires x y c' := by
  rw [step_sum]
  apply le_antisymm
  · refine le_iInf fun c' => ?_
    obtain ⟨m, h1, h2⟩ := exists_between c'.2
    exact (iInf₂_le m h2).trans (iSup_le fun a => joint_step_le_open_sum_step x y (p := (a, m - a)) (by simpa))
  · refine le_iInf₂ fun c' hc' => (iInf_le _ ⟨c', hc'⟩).trans (iSup_le fun q => ?_)
    have hle : ((q.point2.1, c' - q.point2.1) : ℝ × ℝ) ≤ q.point2 :=
      ⟨le_rfl, sub_le_iff_le_add'.2 (show c' < q.point2.1 + q.point2.2 from q.2).le⟩
    exact (joint_step_antitone x y hle).trans (le_iSup (fun a => x.step a ⊓ y.step (c' - a)) q.point2.1)

theorem jointMeasure_sum_right : jointMeasure x (sum2 x y) = (jointMeasure x y).map fun p => (p.1, p.1 + p.2) := by
  refine jointMeasure_unique x (sum2 x y) fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  obtain ⟨d, hd, hdb, hdt⟩ := exists_seq_strictMono_tendsto b
  have hpre : (fun p : ℝ × ℝ => (p.1, p.1 + p.2)) ⁻¹' (Ici a ×ˢ Ici b) =
      ⋂ n, ({p : ℝ × ℝ | a ≤ p.1} ∩ {p | d n < p.1 + p.2}) :=
    ext fun p => ⟨fun h => mem_iInter.2 fun n => ⟨h.1, (hdb n).trans_le h.2⟩,
      fun h => ⟨(mem_iInter.1 h 0).1, le_of_tendsto' hdt fun n => (mem_iInter.1 h n).2.le⟩⟩
  rw [hpre, measure_iInter_eq_val_iInf (s := fun n => {p : ℝ × ℝ | a ≤ p.1} ∩ {p | d n < p.1 + p.2})
    (u := fun n => x.step a ⊓ cellsFromWires x y (d n)) (fun _ => by measurability)
    (fun _ _ h => inter_subset_inter_right _ fun _ hp => (hd.monotone h).trans_lt hp)
    (fun _ _ h => inf_le_inf_left _ (open_sum_step_antitone x y (hd.monotone h)))
    (fun n => measure_fst_ge_inter_sum_gt x y a (d n)), ← inf_iInf, sum_step_eq_iInf_open_sum_step]
  congr 2
  refine le_antisymm (le_iInf fun c' => ?_) (le_iInf fun n => iInf_le_of_le ⟨d n, hdb n⟩ le_rfl)
  obtain ⟨n, hn⟩ := (hdt.eventually (lt_mem_nhds c'.2)).exists
  exact iInf_le_of_le n (open_sum_step_antitone x y hn.le)

theorem measure_sum : (sum2 x y).extendedGroupLaw = (jointMeasure x y).map fun p => p.1 + p.2 := by
  rw [← map_snd_jointMeasure x (sum2 x y), jointMeasure_sum_right, Measure.map_map measurable_snd (by fun_prop)]
  rfl

end AuxiliaryTheory.Filtration2.Pairing2
