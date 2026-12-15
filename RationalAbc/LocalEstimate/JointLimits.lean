import RationalAbc.LocalEstimate.UniformTails
import RationalAbc.LocalEstimate.StepTails

/-!
# Reading a filtration from its limiting joint measure

For families with uniform tails, take classes of the steps level by
level. This can lose left continuity, so take the infimum over all
strictly smaller levels. Each closed upper quadrant lies inside a
slightly larger open quadrant, itself inside a larger closed quadrant.
Approaching from outside identifies the limiting quadrant mass with
the value of the meet of the two repaired steps.

Pair a family with itself. The minimum of the coordinates has the
required upper tails, total mass and finite second moment. Thus the
repaired steps define a filtration. For a pair of such limits, the
integrals of continuous tests of quadratic growth converge, including
the products and squared differences for pairings and distances.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Filter Topology MeasureTheory Set
open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open scoped NNReal ENNReal
noncomputable section
namespace RationalAbcReading.LocalGeometry.LinearSystems.FiltrationLimits
universe u
open LatticeFiltration

-- Project 11 · P.M20904 · lines 15–32
section One
variable {L : Type*} [CompleteValuedLattice L]

theorem prod_norm_sq_le (p : ℝ × ℝ) : ‖p‖ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_total |p.1| |p.2| with h | h
  · rw [max_eq_right h, sq_abs]; linarith [sq_nonneg p.1]
  · rw [max_eq_left h, sq_abs]; linarith [sq_nonneg p.2]

theorem sum_sq_le_prod_norm (p : ℝ × ℝ) : p.1 ^ 2 + p.2 ^ 2 ≤ 2 * ‖p‖ ^ 2 := by
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le p) 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le p) 2
  rw [Real.norm_eq_abs, sq_abs] at h₁ h₂
  linarith

theorem joint_second_moment (x y : LatticeFiltration L) : Integrable (fun p : ℝ × ℝ => ‖p‖ ^ 2) (jointMeasure x y) :=
  ((memLp_fst_jointMeasure x y).integrable_sq.add (memLp_snd_jointMeasure x y).integrable_sq).mono' (by fun_prop)
    (ae_of_all _ fun p => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (prod_norm_sq_le p))

-- Project 11 · P.M20904 · lines 34–52
theorem joint_excess_le (x y : LatticeFiltration L) (A : ℝ≥0) :
    ∫ p, excessSq A p ∂jointMeasure x y ≤ dist x (x.truncate A) ^ 2 + dist y (y.truncate A) ^ 2 := by
  have cont := continuous_excessSq (E := ℝ) A
  have intFst := integrable_excessSq (integrable_norm_sq x) A
  have intSnd := integrable_excessSq (integrable_norm_sq y) A
  rw [dist_sq_excess, dist_sq_excess]
  rw [← map_fst_jointMeasure x y] at intFst ⊢
  rw [← map_snd_jointMeasure x y] at intSnd ⊢
  have intFstJoint := intFst.comp_measurable measurable_fst
  have intSndJoint := intSnd.comp_measurable measurable_snd
  rw [integral_map measurable_fst.aemeasurable cont.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable cont.aestronglyMeasurable]
  refine (integral_mono (integrable_excessSq (joint_second_moment x y) A) (intFstJoint.add intSndJoint) fun p => ?_).trans_eq
    (integral_add intFstJoint intSndJoint)
  simp only [excessSq, Pi.add_apply, Function.comp_apply, Prod.norm_def]
  rcases le_total ‖p.1‖ ‖p.2‖ with h | h
  · rw [max_eq_right h]; linarith [sq_nonneg (max (‖p.1‖ - A) 0)]
  · rw [max_eq_left h]; linarith [sq_nonneg (max (‖p.2‖ - A) 0)]
end One

-- Project 11 · P.M20904 · lines 54–61
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteValuedLattice (L i)] {N : Type u} [CompleteValuedLattice N]
  (U : CompleteValuedLattice.Ultraproduct 𝒰 L N) {x y : ∀ i, LatticeFiltration (L i)}

theorem UniformTails.joint (hx : UniformTails 𝒰 x) (hy : UniformTails 𝒰 y) (ε : ℝ) (hε : 0 < ε) :
    ∃ A, ∀ᶠ i in (𝒰 : Filter I), ∫ p, excessSq A p ∂jointMeasure (x i) (y i) ≤ ε := by
  obtain ⟨A, hA⟩ := hx.pair hy (Real.sqrt_pos.2 (half_pos hε))
  refine ⟨A, hA.mono fun i hi => (joint_excess_le _ _ A).trans ?_⟩
  linarith [pow_le_pow_left₀ dist_nonneg hi.1 2, pow_le_pow_left₀ dist_nonneg hi.2 2, Real.sq_sqrt (half_pos hε).le]

-- Project 11 · P.M20904 · lines 63–79
def pointwiseStep (x : ∀ i, LatticeFiltration (L i)) (a : ℝ) : N := U.cls fun i => (x i).step a

def limitStep (x : ∀ i, LatticeFiltration (L i)) (a : ℝ) : N := ⨅ b ∈ Iio a, pointwiseStep U x b

theorem pointwiseStep_anti (x : ∀ i, LatticeFiltration (L i)) : Antitone (pointwiseStep U x) :=
  fun _ _ h => OrderHomClass.mono U.cls fun i => (x i).anti h

theorem limitStep_anti (x : ∀ i, LatticeFiltration (L i)) : Antitone (limitStep U x) :=
  fun _ _ h => biInf_mono (Iio_subset_Iio h)

theorem limitStep_le (x : ∀ i, LatticeFiltration (L i)) {a b : ℝ} (h : b < a) : limitStep U x a ≤ pointwiseStep U x b :=
  biInf_le _ (mem_Iio.2 h)

theorem tendsto_joint_tail (x y : ∀ i, LatticeFiltration (L i)) (a b : ℝ) :
    Tendsto (fun i => (jointMeasure (x i) (y i)).real (Ici a ×ˢ Ici b)) 𝒰 (𝓝 (val (pointwiseStep U x a ⊓ pointwiseStep U y b))) := by
  simp only [jointMeasure_Ici_prod_Ici, pointwiseStep, ← map_inf U.cls]
  exact U.tendsto_val _

-- Project 11 · P.M20904 · lines 81–111
theorem joint_tail {γ : Measure (ℝ × ℝ)} [IsFiniteMeasure γ] (h : WeakLimit (fun i => jointMeasure (x i) (y i)) 𝒰 γ)
    (a b : ℝ) : γ.real (Ici a ×ˢ Ici b) = val (limitStep U x a ⊓ limitStep U y b) := by
  have pos : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => Nat.one_div_pos_of_nat
  have approach : ∀ c : ℝ, Monotone fun n : ℕ => c - 1 / ((n : ℝ) + 1) := fun c m n hmn =>
    sub_le_sub_left (Nat.one_div_le_one_div hmn) c
  have step : ∀ {a b a' b' : ℝ}, a' < a → b' < b → val (pointwiseStep U x a ⊓ pointwiseStep U y b) ≤ γ.real (Ici a' ×ˢ Ici b') ∧
      γ.real (Ici a ×ˢ Ici b) ≤ val (pointwiseStep U x a' ⊓ pointwiseStep U y b') := fun {a b a' b'} ha hb => by
    have sub : Ioi a' ×ˢ Ioi b' ⊆ Ici a' ×ˢ Ici b' := prod_mono Ioi_subset_Ici_self Ioi_subset_Ici_self
    have key := h.closed_open_bounds (F := Ici a ×ˢ Ici b) (G := Ioi a' ×ˢ Ioi b') (isClosed_Ici.prod isClosed_Ici)
      (isOpen_Ioi.prod isOpen_Ioi) (prod_mono (Ici_subset_Ioi.2 ha) (Ici_subset_Ioi.2 hb))
    refine ⟨(key.1 _ (tendsto_joint_tail U x y a b)).trans (measureReal_mono sub), ?_⟩
    exact key.2 _ _ (tendsto_joint_tail U x y a' b') fun i => measureReal_mono sub
  refine le_antisymm ?_ ?_
  · have lim := CompleteValuedLattice.tendsto_val_iInf (a := fun n : ℕ => pointwiseStep U x (a - 1 / (n + 1)) ⊓ pointwiseStep U y (b - 1 / (n + 1)))
      fun m n hmn => inf_le_inf (pointwiseStep_anti U x (approach a hmn)) (pointwiseStep_anti U y (approach b hmn))
    rw [iInf_inf_eq, ← iInf_left_sequence (pointwiseStep_anti U x), ← iInf_left_sequence (pointwiseStep_anti U y)] at lim
    exact ge_of_tendsto' lim fun n => (step (sub_lt_self a (pos n)) (sub_lt_self b (pos n))).2
  · have lim := tendsto_measure_iInter_atTop (μ := γ)
      (s := fun n : ℕ => Ici (a - 1 / ((n : ℝ) + 1)) ×ˢ Ici (b - 1 / ((n : ℝ) + 1)))
      (fun n => (measurableSet_Ici.prod measurableSet_Ici).nullMeasurableSet)
      (fun m n hmn => prod_mono (Ici_subset_Ici.2 (approach a hmn)) (Ici_subset_Ici.2 (approach b hmn))) ⟨0, measure_ne_top _ _⟩
    have meet : ∀ c : ℝ, ⋂ n : ℕ, Ici (c - 1 / ((n : ℝ) + 1)) = Ici c := fun c =>
      (iInf_left_sequence (s := fun c : ℝ => Ici c) (fun _ _ => Ici_subset_Ici.2) c).symm.trans <| by
        ext t; simpa using ⟨fun h => le_of_forall_lt_imp_le_of_dense h, fun h b hb => hb.le.trans h⟩
    have both : ⋂ n : ℕ, Ici (a - 1 / ((n : ℝ) + 1)) ×ˢ Ici (b - 1 / ((n : ℝ) + 1)) = Ici a ×ˢ Ici b := by
      simp only [Set.prod_eq, iInter_inter_distrib, ← preimage_iInter, meet]
    rw [both] at lim
    refine ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim) fun n => ?_
    obtain ⟨a', h₁, h₂⟩ := exists_between (sub_lt_self a (pos n))
    obtain ⟨b', h₃, h₄⟩ := exists_between (sub_lt_self b (pos n))
    exact (ValuedLattice.val_mono (inf_le_inf (limitStep_le U x h₂) (limitStep_le U y h₄))).trans (step h₁ h₃).1

-- Project 11 · P.M20904 · lines 113–126
include U in
theorem exists_joint_limit (hx : UniformTails 𝒰 x) (hy : UniformTails 𝒰 y) : ∃ γ : Measure (ℝ × ℝ), ∃ _ : IsFiniteMeasure γ,
    WeakLimit (fun i => jointMeasure (x i) (y i)) 𝒰 γ ∧ Integrable (fun p => ‖p‖ ^ 2) γ := by
  obtain ⟨C, hC⟩ := U.bdd
  obtain ⟨A, hA⟩ := hx.joint hy 1 one_pos
  have hM : ∀ᶠ i in (𝒰 : Filter I), ∫ p, ‖p‖ ^ 2 ∂jointMeasure (x i) (y i) ≤ 2 * A ^ 2 * C + 2 := by
    filter_upwards [hC, hA] with i h₁ h₂
    have := moment_le (joint_second_moment (x i) (y i)) A
    rw [jointMeasure_univ] at this
    nlinarith [sq_nonneg A]
  obtain ⟨γ, fin, hγ⟩ := exists_weak_limit 𝒰 (fun i => jointMeasure (x i) (y i)) (fun i => joint_second_moment _ _)
    (hC.mono fun i hi => (jointMeasure_univ _ _).trans_le hi) hM
  exact ⟨γ, fin, hγ, (hγ.integral_le (by fun_prop) (fun p => sq_nonneg _)
    (fun i => joint_second_moment _ _) hM).1⟩

-- Project 11 · P.M20904 · lines 127–145

theorem isFiltration_limitStep (hx : UniformTails 𝒰 x) : IsFiltration (limitStep U x) := by
  obtain ⟨γ, _, hγ, int⟩ := exists_joint_limit U hx hx
  have hm : Measurable fun p : ℝ × ℝ => min p.1 p.2 := by fun_prop
  refine isFiltration_of_Ici (limitStep_anti U x) (iInf_left_twice _) (μ := γ.map fun p => min p.1 p.2) (fun a => ?_) ?_ ?_
  · rw [map_measureReal_apply hm measurableSet_Ici, ← inf_idem (limitStep U x a), ← joint_tail U hγ]
    congr 1
    ext p
    simp [Prod.le_def]
  · have lim := hγ (fun _ => 1) continuous_const 1 fun _ => abs_one.le
    simp only [integral_const, jointMeasure_univ, smul_eq_mul, mul_one] at lim
    rw [map_measureReal_apply hm MeasurableSet.univ, preimage_univ]
    exact tendsto_nhds_unique lim U.tendsto_totalValue
  · refine (integrable_map_measure (by fun_prop) hm.aemeasurable).2 (integrable_quadratic int (K := 0) (K' := 2)
      (by fun_prop) fun p => ?_)
    rw [Function.comp_apply, abs_of_nonneg (sq_nonneg _), zero_add]
    refine le_trans ?_ (sum_sq_le_prod_norm p)
    rcases min_choice p.1 p.2 with h | h <;> rw [h] <;> linarith [sq_nonneg p.1, sq_nonneg p.2]


-- Project 11 · P.M20904 · lines 146–166
structure IsLimit (x : ∀ i, LatticeFiltration (L i)) (z : LatticeFiltration N) : Prop where
  tails : UniformTails 𝒰 x
  step : ∀ a, z.step a = limitStep U x a

theorem exists_limit (hx : UniformTails 𝒰 x) : ∃ z, IsLimit U x z := ⟨.ofLaws _ (isFiltration_limitStep U hx), hx, fun _ => rfl⟩

variable {U} {z w : LatticeFiltration N}

theorem IsLimit.unique (h : IsLimit U x z) (h' : IsLimit U x w) : z = w :=
  LatticeFiltration.ext (funext fun a => (h.step a).trans (h'.step a).symm)

theorem IsLimit.tendsto_joint_integral (hx : IsLimit U x z) (hy : IsLimit U y w) {f : ℝ × ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ p, |f p| ≤ C * (1 + p.1 ^ 2 + p.2 ^ 2)) :
    Tendsto (fun i => ∫ p, f p ∂jointMeasure (x i) (y i)) 𝒰 (𝓝 (∫ p, f p ∂jointMeasure z w)) := by
  obtain ⟨γ, _, hγ, int⟩ := exists_joint_limit U hx.tails hy.tails
  have nonneg : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  rw [jointMeasure_unique z w fun a b => by rw [joint_tail U hγ, hx.step, hy.step]]
  refine hγ.tendsto_integral_quadratic (fun i => joint_second_moment _ _) int (hx.tails.joint hy.tails) hf (K := 2 * C)
    fun p => (hC p).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left (sum_sq_le_prod_norm p) nonneg]


end RationalAbcReading.LocalGeometry.LinearSystems.FiltrationLimits
