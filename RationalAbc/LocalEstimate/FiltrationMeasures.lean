import RationalAbc.LocalEstimate.LatticeFiltrations
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# The joint measure of two filtrations

For a filtration x and a lattice element S, consider the value of
S ⊓ x.step a as a function of a. This is the upper tail of a finite
measure, the slice at S. For a second filtration y, the slices at
y.step b form a decreasing family dominated by the slice at the top.

P.M96915 builds a measure on the plane from a family of this kind.
Radon–Nikodym derivatives determine nested subgraphs at rational
levels, up to null sets. Their cuts give a measurable second coordinate.
P.M74361 uses left continuity to identify the joint upper tails
with the valuation of the meet of the two steps.

P.M49636 and P.M81603 take marginals and prove square integrability
by the layer cake formula. The common total mass is the value of
the top element. No normalization to a probability measure is assumed.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry

-- Project 11 · P.M96915
section
open Filter Topology MeasureTheory Set
open scoped ENNReal
namespace LinearSystems.FiltrationMeasures

theorem exists_finite_measure_of_left_continuous_tail {F : ℝ → ℝ} {M : ℝ} (anti : Antitone F) (left : ∀ a, ContinuousWithinAt F (Iic a) a)
    (top : Tendsto F atTop (𝓝 0)) (bdd : ∀ a, F a ≤ M) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ ∀ a, μ.real (Ici a) = F a := by
  have nonneg : ∀ a, 0 ≤ F a := fun a => anti.le_of_tendsto top a
  let f : StieltjesFunction ℝ :=
    { toFun := fun t => F (-t)
      mono' := fun s t h => anti (neg_le_neg h)
      right_continuous' := fun t =>
        (left (-t)).comp continuous_neg.continuousWithinAt fun s hs => mem_Iic.mpr (neg_le_neg (mem_Ici.mp hs)) }
  have : IsFiniteMeasure f.measure := f.isFiniteMeasure_of_forall_abs_le (C := M) fun t => by
    rw [abs_of_nonneg (nonneg (-t))]; exact bdd _
  refine ⟨f.measure.map Neg.neg, inferInstance, fun a => ?_⟩
  rw [map_measureReal_apply measurable_neg measurableSet_Ici, neg_preimage, neg_Ici, Measure.real,
    f.measure_Iic (top.comp tendsto_neg_atBot_atTop), sub_zero, ENNReal.toReal_ofReal (nonneg _)]
  exact congrArg F (neg_neg a)

theorem exists_measurable_rational_cut {Ω : Type*} [MeasurableSpace Ω] {E : ℚ → Set Ω} (hE : ∀ q, MeasurableSet (E q)) :
    ∃ Y : Ω → ℝ, Measurable Y ∧ ∀ ω, (∀ q q', q ≤ q' → ω ∈ E q' → ω ∈ E q) → (∃ q, ω ∈ E q) → (∃ q, ω ∉ E q) →
      ∀ q : ℚ, (ω ∈ E q → q ≤ Y ω) ∧ (q < Y ω → ω ∈ E q) := by
  classical
  let Z : Ω → EReal := fun ω => ⨆ q : ℚ, if ω ∈ E q then ((q : ℝ) : EReal) else ⊥
  have mZ : Measurable Z := Measurable.iSup fun q => Measurable.ite (hE q) measurable_const measurable_const
  refine ⟨fun ω => (Z ω).toReal, mZ.ereal_toReal, fun ω anti ⟨q₀, h₀⟩ ⟨q₁, h₁⟩ q => ?_⟩
  have low : ∀ q : ℚ, ω ∈ E q → ((q : ℝ) : EReal) ≤ Z ω := fun q hq => le_iSup_of_le q (by rw [ite_eq_left hq])
  have high : ∀ q : ℚ, ω ∉ E q → Z ω ≤ ((q : ℝ) : EReal) := fun q hq => iSup_le fun q' => by
    split_ifs with h
    · exact EReal.coe_le_coe_iff.2 (Rat.cast_le.2 (le_of_not_ge fun l => hq (anti _ _ l h)))
    · exact bot_le
  have real : ((Z ω).toReal : EReal) = Z ω := EReal.coe_toReal
    ((high q₁ h₁).trans_lt (EReal.coe_lt_top _)).ne ((EReal.bot_lt_coe _).trans_le (low q₀ h₀)).ne'
  refine ⟨fun hq => EReal.coe_le_coe_iff.1 (real ▸ low q hq), fun hq => by_contra fun h => ?_⟩
  exact hq.not_ge (EReal.coe_le_coe_iff.1 (real ▸ high q h))

def unitIntervalMeasure : Measure ℝ := volume.restrict (Ioo 0 1)

instance instFiniteUnitInterval : IsFiniteMeasure unitIntervalMeasure := by unfold unitIntervalMeasure; infer_instance

theorem unitIntervalMeasure_ofReal_lt {c : ℝ≥0∞} (hc : c ≤ 1) : unitIntervalMeasure {u | ENNReal.ofReal u < c} = c := by
  have fin : c ≠ ∞ := (hc.trans_lt ENNReal.one_lt_top).ne
  have le : c.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hc
  have e : {u | ENNReal.ofReal u < c} ∩ Ioo 0 1 = Ioo 0 c.toReal := by
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo]
    exact ⟨fun h => ⟨h.2.1, (ENNReal.ofReal_lt_iff_lt_toReal h.2.1.le fin).1 h.1⟩,
      fun h => ⟨(ENNReal.ofReal_lt_iff_lt_toReal h.1.le fin).2 h.2, h.1, h.2.trans_le le⟩⟩
  rw [unitIntervalMeasure, Measure.restrict_apply (measurableSet_lt (by fun_prop) measurable_const), e, Real.volume_Ioo, sub_zero,
    ENNReal.ofReal_toReal fin]

def rnDerivSubgraph (m μ : Measure ℝ) : Set (ℝ × ℝ) := {p | ENNReal.ofReal p.2 < m.rnDeriv μ p.1}

theorem measurableSet_rnDerivSubgraph (m μ : Measure ℝ) : MeasurableSet (rnDerivSubgraph m μ) :=
  measurableSet_lt (by fun_prop) ((m.measurable_rnDeriv μ).comp measurable_fst)

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem prod_measure_inter_rnDerivSubgraph {m : Measure ℝ} (h : m ≤ μ) {A : Set ℝ} (hA : MeasurableSet A) :
    μ.prod unitIntervalMeasure (A ×ˢ univ ∩ rnDerivSubgraph m μ) = m A := by
  have := isFiniteMeasure_of_le μ h
  rw [Measure.prod_apply ((hA.prod .univ).inter (measurableSet_rnDerivSubgraph m μ)),
    ← Measure.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le h) A, ← lintegral_indicator hA]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_le_one_of_le h] with a ha
  by_cases haMem : a ∈ A
  · rw [indicator_of_mem haMem, ← unitIntervalMeasure_ofReal_lt ha]
    congr 1
    ext u
    simp [rnDerivSubgraph, haMem]
  · rw [indicator_of_notMem haMem]
    simp [haMem, preimage]

theorem ae_rnDerivSubgraph_mono {m m' : Measure ℝ} (h : m ≤ m') (h' : m' ≤ μ) :
    ∀ᵐ p ∂μ.prod unitIntervalMeasure, p ∈ rnDerivSubgraph m μ → p ∈ rnDerivSubgraph m' μ := by
  have := isFiniteMeasure_of_le μ h'
  have := isFiniteMeasure_of_le m' h
  have le : m.rnDeriv μ ≤ᵐ[μ] m'.rnDeriv μ :=
    ae_le_of_forall_setLIntegral_le_of_sigmaFinite (m.measurable_rnDeriv μ) fun s _ _ => by
      rw [Measure.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le (h.trans h')),
        Measure.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le h')]
      exact h s
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae le] with p hp hm using lt_of_lt_of_le hm hp

theorem exists_measure_with_tail_bounds {m : ℝ → Measure ℝ} (le : ∀ b, m b ≤ μ) (anti : Antitone m)
    (low : ∀ t, (∀ b, m b univ ≤ t) → μ univ ≤ t) (high : ∀ t, (∀ b, t ≤ m b univ) → t = 0) :
    ∃ ν : Measure (ℝ × ℝ), IsFiniteMeasure ν ∧ ∀ A, MeasurableSet A → ∀ b,
      m b A ≤ ν (A ×ˢ Ici b) ∧ ∀ c < b, ν (A ×ˢ Ici b) ≤ m c A := by
  set P := μ.prod unitIntervalMeasure
  let E : ℚ → Set (ℝ × ℝ) := fun q => rnDerivSubgraph (m q) μ
  have hMeas : ∀ q, MeasurableSet (E q) := fun q => measurableSet_rnDerivSubgraph _ _
  have hSubgraphMeasure : ∀ q, P (E q) = m q univ := fun q => by simpa using prod_measure_inter_rnDerivSubgraph (le q) .univ
  obtain ⟨Y, hYMeas, hY⟩ := exists_measurable_rational_cut hMeas
  have dec : ∀ᵐ p ∂P, ∀ q q', q ≤ q' → p ∈ E q' → p ∈ E q := by
    simp only [ae_all_iff]
    exact fun q q' h => ae_rnDerivSubgraph_mono (anti (Rat.cast_le.2 h)) (le q)
  have some : ∀ᵐ p ∂P, ∃ q, p ∈ E q := by
    have full : P univ ≤ P (⋃ q, E q) := by
      have : P univ = μ univ := by simp [P, ← univ_prod_univ, unitIntervalMeasure]
      refine this.le.trans (low _ fun b => ?_)
      obtain ⟨q, hq⟩ := exists_rat_lt b
      exact (anti hq.le univ).trans ((hSubgraphMeasure q).ge.trans (measure_mono (subset_iUnion E q)))
    have := (ae_eq_univ_iff_measure_eq (.iUnion fun q => (hMeas q).nullMeasurableSet)).2
      (le_antisymm (measure_mono (subset_univ _)) full)
    filter_upwards [this] with p hp using mem_iUnion.1 (hp.symm ▸ mem_univ p : p ∈ ⋃ q, E q)
  have none : ∀ᵐ p ∂P, ∃ q, p ∉ E q := by
    have null : P (⋂ q, E q) = 0 := high _ fun b => by
      obtain ⟨q, hq⟩ := exists_rat_gt b
      exact (measure_mono (iInter_subset E q)).trans ((hSubgraphMeasure q).le.trans (anti hq.le univ))
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 null] with p hp using by simpa using hp
  have good : ∀ᵐ p ∂P, ∀ q : ℚ, (p ∈ E q → q ≤ Y p) ∧ (q < Y p → p ∈ E q) := by
    filter_upwards [dec, some, none] with p h₁ h₂ h₃ using hY p h₁ h₂ h₃
  have hPairMeas : Measurable fun p : ℝ × ℝ => (p.1, Y p) := measurable_fst.prodMk hYMeas
  refine ⟨P.map fun p => (p.1, Y p), inferInstance, fun A hA b => ?_⟩
  rw [Measure.map_apply hPairMeas (hA.prod measurableSet_Ici)]
  constructor
  ·
    obtain ⟨u, mono, lt, lim⟩ := Real.exists_seq_rat_strictMono_tendsto b
    let S : ℕ → Set (ℝ × ℝ) := fun n => (fun p => (p.1, Y p)) ⁻¹' (A ×ˢ Ici (u n : ℝ))
    have inter : (fun p => (p.1, Y p)) ⁻¹' (A ×ˢ Ici b) = ⋂ n, S n := by
      ext p
      simp only [S, mem_preimage, mem_prod, mem_Ici, mem_iInter]
      exact ⟨fun h n => ⟨h.1, (lt n).le.trans h.2⟩, fun h => ⟨(h 0).1, le_of_tendsto' lim fun n => (h n).2⟩⟩
    have dec : Antitone S := fun i j h =>
      preimage_mono (prod_mono le_rfl (Ici_subset_Ici.2 (Rat.cast_le.2 (mono.monotone h))))
    rw [inter, dec.measure_iInter (fun n => (hPairMeas (hA.prod measurableSet_Ici)).nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩]
    refine le_iInf fun n => (anti (lt n).le A).trans ((prod_measure_inter_rnDerivSubgraph (le _) hA).ge.trans (measure_mono_ae ?_))
    filter_upwards [good] with p hp h using ⟨h.1.1, (hp (u n)).1 h.2⟩
  · intro c hc
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hc
    refine le_trans (measure_mono_ae ?_) ((prod_measure_inter_rnDerivSubgraph (le q) hA).le.trans (anti hq.le A))
    filter_upwards [good] with p hp h using ⟨⟨h.1, trivial⟩, (hp q).2 (hq'.trans_le h.2)⟩

end LinearSystems.FiltrationMeasures
end

-- Project 11 · P.M74361
section
open Filter Topology MeasureTheory Set
open scoped ENNReal
namespace LinearSystems.FiltrationMeasures
open ValuedLattice CompleteValuedLattice
variable {L : Type*} [CompleteValuedLattice L]

theorem antitone_val_inf_step (S : L) (x : LatticeFiltration L) : Antitone fun a => val (S ⊓ x.step a) :=
  fun _ _ h => val_mono (inf_le_inf_left S (x.anti h))

theorem exists_earlier_step_with_val_lt_add (x : LatticeFiltration L) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b < a, val (x.step b) < val (x.step a) + ε := by
  have : Nonempty (Iio a) := nonempty_Iio_subtype
  have dir : Directed (· ≥ ·) fun b : Iio a => x.step b :=
    Antitone.directed_ge fun b c h => x.anti (Subtype.coe_le_coe.2 h)
  have hGreatestLowerBound := isGLB_val_iInf dir
  rw [iInf_subtype'', ← x.left] at hGreatestLowerBound
  obtain ⟨_, ⟨b, rfl⟩, -, hb⟩ := hGreatestLowerBound.exists_between (lt_add_of_pos_right _ hε)
  exact ⟨b, b.2, hb⟩

theorem continuousWithinAt_val_inf_step_left (S : L) (x : LatticeFiltration L) (a : ℝ) :
    ContinuousWithinAt (fun b => val (S ⊓ x.step b)) (Iic a) a := by
  refine tendsto_order.2 ⟨fun t ht => ?_, fun t ht => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with b hb using ht.trans_le (antitone_val_inf_step S x hb)
  · obtain ⟨c, hc, lt⟩ := exists_earlier_step_with_val_lt_add x a (sub_pos.2 ht)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hc)] with b hb
    linarith [antitone_val_inf_step S x hb, val_inf_sub_le_of_le S (x.anti hc.le)]

theorem tendsto_val_inf_step_atTop (S : L) (x : LatticeFiltration L) : Tendsto (fun a => val (S ⊓ x.step a)) atTop (𝓝 0) := by
  have lim := tendsto_val_iInf x.anti
  rw [x.bot, val_bot] at lim
  exact squeeze_zero (fun _ => val_nonneg _) (fun _ => val_mono inf_le_right) lim

theorem tendsto_val_inf_step_atBot (S : L) (x : LatticeFiltration L) : Tendsto (fun a => val (S ⊓ x.step a)) atBot (𝓝 (val S)) := by
  have lim := tendsto_val_iSup (a := fun a : ℝᵒᵈ => x.step (OrderDual.ofDual a)) fun _ _ h => x.anti h
  have lim' : Tendsto (fun a => val (x.step a)) atBot (𝓝 (val (⊤ : L))) := x.top ▸ lim
  have low : Tendsto (fun a => val S - (val (⊤ : L) - val (x.step a))) atBot (𝓝 (val S)) := by
    simpa using (lim'.const_sub (val (⊤ : L))).const_sub (val S)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds (fun a => ?_) fun a => val_mono inf_le_left
  have := val_inf_sub_le_of_le S (le_top : x.step a ≤ ⊤)
  rw [inf_top_eq] at this
  dsimp only
  linarith

theorem exists_measure_of_slice_difference (x : LatticeFiltration L) {S T : L} (h : T ≤ S) : ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
    ∀ a, μ.real (Ici a) = val (S ⊓ x.step a) - val (T ⊓ x.step a) := by
  refine exists_finite_measure_of_left_continuous_tail (M := totalValue L) (fun a b hab => ?_)
    (fun a => (continuousWithinAt_val_inf_step_left S x a).sub (continuousWithinAt_val_inf_step_left T x a))
    (by simpa using (tendsto_val_inf_step_atTop S x).sub (tendsto_val_inf_step_atTop T x)) fun a => ?_
  · have mod := valuation_sup_add_inf (S ⊓ x.step b) (T ⊓ x.step a)
    have meet : S ⊓ x.step b ⊓ (T ⊓ x.step a) = T ⊓ x.step b := by
      rw [inf_inf_inf_comm, inf_eq_right.2 h, inf_eq_left.2 (x.anti hab)]
    have join : val (S ⊓ x.step b ⊔ T ⊓ x.step a) ≤ val (S ⊓ x.step a) :=
      val_mono (sup_le (inf_le_inf_left S (x.anti hab)) (inf_le_inf_right _ h))
    rw [meet] at mod
    linarith
  · linarith [val_le_total (S ⊓ x.step a), val_nonneg (T ⊓ x.step a)]

def slice (x : LatticeFiltration L) (S : L) : Measure ℝ := (exists_measure_of_slice_difference x (bot_le : ⊥ ≤ S)).choose

instance instFiniteSlice (x : LatticeFiltration L) (S : L) : IsFiniteMeasure (slice x S) := (exists_measure_of_slice_difference x (bot_le : ⊥ ≤ S)).choose_spec.1

theorem slice_real_Ici (x : LatticeFiltration L) (S : L) (a : ℝ) : (slice x S).real (Ici a) = val (S ⊓ x.step a) := by
  rw [slice, (exists_measure_of_slice_difference x (bot_le : ⊥ ≤ S)).choose_spec.2, bot_inf_eq, val_bot, sub_zero]

theorem slice_mono (x : LatticeFiltration L) {S T : L} (h : T ≤ S) : slice x T ≤ slice x S := by
  obtain ⟨ρ, _, hρ⟩ := exists_measure_of_slice_difference x h
  have : slice x S = slice x T + ρ := Measure.ext_of_Ici _ _ fun a => (measureReal_eq_measureReal_iff).1 <| by
    rw [measureReal_add_apply, hρ, slice_real_Ici, slice_real_Ici, add_sub_cancel]
  exact this ▸ Measure.le_add_right le_rfl

theorem slice_univ (x : LatticeFiltration L) (S : L) : slice x S univ = ENNReal.ofReal (val S) := by
  have lim := tendsto_measure_Ici_atBot (slice x S)
  simp only [← ofReal_measureReal (measure_ne_top (slice x S) (Ici _)), slice_real_Ici] at lim
  exact tendsto_nhds_unique lim (ENNReal.tendsto_ofReal (tendsto_val_inf_step_atBot S x))

theorem exists_joint_measure (x y : LatticeFiltration L) : ∃ ν : Measure (ℝ × ℝ), IsFiniteMeasure ν ∧
    ∀ a b, ν.real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b) := by
  obtain ⟨ν, _, hν⟩ := exists_measure_with_tail_bounds (μ := slice x ⊤) (m := fun b => slice x (y.step b))
    (fun b => slice_mono x le_top) (fun b c h => slice_mono x (y.anti h))
    (fun t ht => by
      simp only [slice_univ] at ht ⊢
      simpa only [top_inf_eq] using
        le_of_tendsto' (ENNReal.tendsto_ofReal (tendsto_val_inf_step_atBot ⊤ y)) (by simpa only [top_inf_eq] using ht))
    (fun t ht => by
      simp only [slice_univ] at ht
      simpa using
        ge_of_tendsto' (ENNReal.tendsto_ofReal (tendsto_val_inf_step_atTop ⊤ y)) (by simpa only [top_inf_eq] using ht))
  refine ⟨ν, ‹_›, fun a b => ?_⟩
  obtain ⟨low, high⟩ := hν (Ici a) measurableSet_Ici b
  have read : ∀ c, (slice x (y.step c)).real (Ici a) = val (x.step a ⊓ y.step c) := fun c => by
    rw [slice_real_Ici, inf_comm]
  refine le_antisymm ?_ ((read b).ge.trans (ENNReal.toReal_mono (measure_ne_top _ _) low))
  refine ge_of_tendsto ((continuousWithinAt_val_inf_step_left (x.step a) y b).mono Iio_subset_Iic_self).tendsto ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (high c hc)).trans (read c).le

end LinearSystems.FiltrationMeasures
end

-- Project 11 · P.M49636
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
universe u

namespace LatticeFiltration
variable {L : Type*} [CompleteValuedLattice L]
theorem exists_joint_measure (x y : LatticeFiltration L) : ∃ ν : Measure (ℝ × ℝ), IsFiniteMeasure ν ∧
    ∀ a b, ν.real (Set.Ici a ×ˢ Set.Ici b) = val (x.step a ⊓ y.step b) := FiltrationMeasures.exists_joint_measure x y
def jointMeasure (x y : LatticeFiltration L) : Measure (ℝ × ℝ) := (exists_joint_measure x y).choose
def distribution (x : LatticeFiltration L) : Measure ℝ := (jointMeasure x x).map Prod.fst
def firstMoment (x : LatticeFiltration L) : ℝ := ∫ a, a ∂x.distribution
def integratedDegree (deg : L → ℝ) (x : LatticeFiltration L) : ℝ :=
  (∫ a in Set.Ioi (0:ℝ), deg (x.step a)) + ∫ a in Set.Iic (0:ℝ), (deg (x.step a) - deg ⊤)
end LatticeFiltration
def LatticeFiltration.subtractFirstMoment {L : Type*} [CompleteValuedLattice L] (y : LatticeFiltration L) : LatticeFiltration L := y.translate (-y.firstMoment)

end LinearSystems
end

-- Project 11 · P.M81603
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
namespace LatticeFiltration
variable {L : Type*} [CompleteValuedLattice L]

theorem val_mono {a b : L} (h : a ≤ b) : val a ≤ val b := ValuedLattice.strict.monotone h
theorem val_nonneg (a : L) : 0 ≤ val a := CompleteValuedLattice.val_bot (L := L) ▸ val_mono bot_le
theorem val_le_total (a : L) : val a ≤ totalValue L := val_mono le_top

instance instFiniteJoint (x y : LatticeFiltration L) : IsFiniteMeasure (jointMeasure x y) := (exists_joint_measure x y).choose_spec.1
instance instFiniteDistribution (x : LatticeFiltration L) : IsFiniteMeasure x.distribution := by unfold distribution; infer_instance
theorem jointMeasure_Ici_prod_Ici (x y : LatticeFiltration L) (a b : ℝ) : (jointMeasure x y).real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b) :=
  (exists_joint_measure x y).choose_spec.2 a b

theorem tendsto_val_step_neg_nat (y : LatticeFiltration L) : Tendsto (fun n : ℕ => val (y.step (-n))) atTop (𝓝 (totalValue L)) := by
  have mono : Monotone fun n : ℕ => y.step (-n) := fun m n h => y.anti (neg_le_neg (Nat.cast_le.2 h))
  obtain ⟨b, hb, lim⟩ := ValuedLattice.up _ mono ⟨totalValue L, by rintro _ ⟨n, rfl⟩; exact val_le_total _⟩
  have top : b = ⊤ := by
    refine top_le_iff.1 (y.top ▸ iSup_le fun a => ?_)
    obtain ⟨n, hn⟩ := exists_nat_ge (-a)
    exact (y.anti (by linarith)).trans (hb n)
  rwa [top] at lim

theorem tendsto_val_inf_step_neg_nat (S : L) (y : LatticeFiltration L) :
    Tendsto (fun n : ℕ => val (S ⊓ y.step (-n))) atTop (𝓝 (val S)) := by
  have low : Tendsto (fun n : ℕ => val S + val (y.step (-n)) - totalValue L) atTop (𝓝 (val S)) := by
    simpa using ((tendsto_val_step_neg_nat y).const_add (val S)).sub_const (totalValue L)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds (fun n => ?_) fun n => val_mono inf_le_left
  have := ValuedLattice.valuation_sup_add_inf S (y.step (-n))
  have := val_le_total (S ⊔ y.step (-n))
  dsimp only
  linarith

theorem measure_ext_Ici_prod_Ici {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a b, μ.real (Ici a ×ˢ Ici b) = ν.real (Ici a ×ˢ Ici b)) : μ = ν := by
  have gen : MeasurableSpace.generateFrom (range (Ici : ℝ → Set ℝ)) = Real.measurableSpace :=
    ((borel_eq_generateFrom_Ici ℝ).symm.trans BorelSpace.measurable_eq.symm)
  have cover : ⋃ n : ℕ, Ici (-n : ℝ) = univ := eq_univ_of_forall fun a => by
    obtain ⟨n, hn⟩ := exists_nat_ge (-a)
    exact mem_iUnion.2 ⟨n, by simp only [mem_Ici]; linarith⟩
  have span : IsCountablySpanning (range (Ici : ℝ → Set ℝ)) := ⟨fun n => Ici (-n), fun n => ⟨_, rfl⟩, cover⟩
  refine Measure.ext_of_generateFrom_of_iUnion (image2 (· ×ˢ ·) (range Ici) (range Ici))
    (fun n => Ici (-n : ℝ) ×ˢ Ici (-n : ℝ)) (generateFrom_eq_prod gen gen span span).symm
    (isPiSystem_Ici.prod isPiSystem_Ici) ?_ (fun n => mem_image2_of_mem ⟨_, rfl⟩ ⟨_, rfl⟩)
    (fun n => measure_ne_top _ _) ?_
  · refine eq_univ_of_forall fun p => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (max (-p.1) (-p.2))
    refine mem_iUnion.2 ⟨n, ?_, ?_⟩ <;> simp only [mem_Ici] <;>
      linarith [le_max_left (-p.1) (-p.2), le_max_right (-p.1) (-p.2)]
  · rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact (measureReal_eq_measureReal_iff).1 (h a b)

theorem jointMeasure_unique (x y : LatticeFiltration L) {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (h : ∀ a b, μ.real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b)) : jointMeasure x y = μ :=
  measure_ext_Ici_prod_Ici fun a b => by rw [jointMeasure_Ici_prod_Ici, h]

theorem jointMeasure_swap (x y : LatticeFiltration L) : jointMeasure y x = (jointMeasure x y).map Prod.swap :=
  jointMeasure_unique _ _ fun a b => by
    rw [map_measureReal_apply measurable_swap (measurableSet_Ici.prod measurableSet_Ici), preimage_swap_prod,
      jointMeasure_Ici_prod_Ici, inf_comm]

private theorem tendsto_measureReal_iUnion {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {s : ℕ → Set α} (hs : Monotone s) : Tendsto (fun n => μ.real (s n)) atTop (𝓝 (μ.real (⋃ n, s n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hs)

private theorem iUnion_Ici_neg_nat : ⋃ n : ℕ, Ici (-n : ℝ) = univ := eq_univ_of_forall fun a => by
  obtain ⟨n, hn⟩ := exists_nat_ge (-a)
  exact mem_iUnion.2 ⟨n, by simp only [mem_Ici]; linarith⟩

private theorem monotone_Ici_neg_nat : Monotone fun n : ℕ => Ici (-n : ℝ) :=
  fun _ _ h => Ici_subset_Ici.2 (neg_le_neg (Nat.cast_le.2 h))

theorem jointMeasure_Ici_prod_univ (x y : LatticeFiltration L) (a : ℝ) : (jointMeasure x y).real (Ici a ×ˢ univ) = val (x.step a) := by
  have lim := tendsto_measureReal_iUnion (jointMeasure x y) (s := fun n : ℕ => Ici a ×ˢ Ici (-n : ℝ))
    fun _ _ h => prod_mono le_rfl (monotone_Ici_neg_nat h)
  rw [← prod_iUnion, iUnion_Ici_neg_nat] at lim
  simp only [jointMeasure_Ici_prod_Ici] at lim
  exact tendsto_nhds_unique lim (tendsto_val_inf_step_neg_nat _ y)

theorem jointMeasure_univ_prod_Ici (x y : LatticeFiltration L) (b : ℝ) : (jointMeasure x y).real (univ ×ˢ Ici b) = val (y.step b) := by
  rw [jointMeasure_swap y x, map_measureReal_apply measurable_swap (MeasurableSet.univ.prod measurableSet_Ici),
    preimage_swap_prod, jointMeasure_Ici_prod_univ]

private theorem map_fst_jointMeasure_Ici (x y : LatticeFiltration L) (a : ℝ) : ((jointMeasure x y).map Prod.fst).real (Ici a) = val (x.step a) := by
  rw [map_measureReal_apply measurable_fst measurableSet_Ici, ← prod_univ, jointMeasure_Ici_prod_univ]

theorem distribution_Ici (x : LatticeFiltration L) (a : ℝ) : x.distribution.real (Ici a) = val (x.step a) := map_fst_jointMeasure_Ici x x a

theorem distribution_univ (x : LatticeFiltration L) : x.distribution.real univ = totalValue L := by
  have lim := tendsto_measureReal_iUnion x.distribution monotone_Ici_neg_nat
  rw [iUnion_Ici_neg_nat] at lim
  simp only [distribution_Ici] at lim
  exact tendsto_nhds_unique lim (tendsto_val_step_neg_nat x)

theorem distribution_eq_of_tail (x : LatticeFiltration L) {μ : Measure ℝ} [IsFiniteMeasure μ] (h : ∀ a, μ.real (Ici a) = val (x.step a)) :
    x.distribution = μ :=
  Measure.ext_of_Ici _ _ fun a => (measureReal_eq_measureReal_iff).1 (by rw [distribution_Ici, h])

theorem map_fst_jointMeasure (x y : LatticeFiltration L) : (jointMeasure x y).map Prod.fst = x.distribution := (distribution_eq_of_tail x (map_fst_jointMeasure_Ici x y)).symm

theorem map_snd_jointMeasure (x y : LatticeFiltration L) : (jointMeasure x y).map Prod.snd = y.distribution := by
  rw [jointMeasure_swap y x, Measure.map_map measurable_snd measurable_swap]
  exact map_fst_jointMeasure y x

theorem jointMeasure_univ (x y : LatticeFiltration L) : (jointMeasure x y).real univ = totalValue L := by
  rw [← distribution_univ x, ← map_fst_jointMeasure x y, map_measureReal_apply measurable_fst MeasurableSet.univ, preimage_univ]

theorem distribution_Iio (x : LatticeFiltration L) (a : ℝ) : x.distribution.real (Iio a) = totalValue L - val (x.step a) := by
  rw [← compl_Ici, measureReal_compl measurableSet_Ici, distribution_univ, distribution_Ici]

private theorem lintegral_weighted_tail_lt_top {μ : Measure ℝ} [IsFiniteMeasure μ] {s : ℝ → Set ℝ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioi 0)) (h : ∀ t > 0, g t = t * μ.real (s t)) :
    ∫⁻ t in Ioi 0, μ (s t) * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) < ∞ := by
  refine lt_of_eq_of_lt ?_ hg.lintegral_lt_top
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [h t ht, ENNReal.ofReal_mul (le_of_lt ht), ofReal_measureReal, mul_comm]
  norm_num

private theorem memLp_two_of_lintegral_sq_lt_top {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Measurable f)
    (h : ∫⁻ a, ENNReal.ofReal (f a ^ (2 : ℝ)) ∂μ < ∞) : MemLp f 2 μ := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  refine ⟨(hf.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun a => sq_nonneg _)]
  simpa using h

theorem memLp_two_id (x : LatticeFiltration L) : MemLp (fun a : ℝ => a) 2 x.distribution := by
  have m₁ : Measurable fun a : ℝ => max a 0 := by fun_prop
  have m₂ : Measurable fun a : ℝ => max (-a) 0 := by fun_prop
  have pos : MemLp (fun a : ℝ => max a 0) 2 x.distribution := by
    refine memLp_two_of_lintegral_sq_lt_top m₁ ?_
    rw [lintegral_rpow_eq_lintegral_meas_le_mul _ (f := fun a => max a 0) (ae_of_all _ fun a => le_max_right a 0)
      m₁.aemeasurable two_pos]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_weighted_tail_lt_top x.integrablePositive fun t ht => ?_)
    rw [← distribution_Ici]
    congr 2
    ext a
    simp [ht.not_ge]
  have neg : MemLp (fun a : ℝ => max (-a) 0) 2 x.distribution := by
    refine memLp_two_of_lintegral_sq_lt_top m₂ ?_
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul _ (f := fun a => max (-a) 0)
      (ae_of_all _ fun a => le_max_right (-a) 0) m₂.aemeasurable two_pos]
    have int : IntegrableOn (fun t => -t * (totalValue L - val (x.step (-t)))) (Ioi 0) := by
      have h := x.integrableNegative
      rw [← neg_zero] at h
      exact h.comp_neg_Ioi
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_weighted_tail_lt_top int.neg fun t ht => ?_)
    rw [Pi.neg_apply, ← distribution_Iio, neg_mul, neg_neg]
    congr 2
    ext a
    simp [ht.le.not_gt, lt_neg]
  convert pos.sub neg using 1
  ext a
  simp only [Pi.sub_apply]
  rcases le_total a 0 with h | h <;> simp [h]

theorem memLp_fst_jointMeasure (x y : LatticeFiltration L) : MemLp (fun p : ℝ × ℝ => p.1) 2 (jointMeasure x y) := by
  have := memLp_two_id x
  rw [← map_fst_jointMeasure x y] at this
  exact this.comp_of_map measurable_fst.aemeasurable

theorem memLp_snd_jointMeasure (x y : LatticeFiltration L) : MemLp (fun p : ℝ × ℝ => p.2) 2 (jointMeasure x y) := by
  have := memLp_two_id y
  rw [← map_snd_jointMeasure x y] at this
  exact this.comp_of_map measurable_snd.aemeasurable

end LatticeFiltration

end LinearSystems
end

end RationalAbcReading.LocalGeometry
