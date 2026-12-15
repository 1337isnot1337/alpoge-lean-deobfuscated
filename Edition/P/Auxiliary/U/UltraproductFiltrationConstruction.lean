/- Reading edition
Builds the limiting filtration of a uniformly approximable family as left limits of
ultraproduct step classes, using weak limits of joint measures, and proves its existence,
uniqueness and convergence of continuous integrals.
-/

module

public import P.Auxiliary.U.UniformApproximabilityAlongUltrafilter
public import P.Auxiliary.F.FiltrationFromMeasureTails

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.Ultralimit3
universe u
open MetricCone Filtration2

section One
variable {L : Type*} [CompleteValuedLattice L]

theorem prod_norm_sq_le_sum_sq (p : ℝ × ℝ) : ‖p‖ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases max_choice |p.1| |p.2| with h | h <;> rw [h, sq_abs] <;>
    nlinarith [sq_nonneg p.1, sq_nonneg p.2]

theorem sq_add_sq_le_two_norm_sq (p : ℝ × ℝ) : p.1 ^ 2 + p.2 ^ 2 ≤ 2 * ‖p‖ ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le p) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le p) 2
  rw [Real.norm_eq_abs, sq_abs] at h1 h2
  linarith

theorem integrable_norm_sq_jointMeasure (x y : Filtration2 L) :
    Integrable (fun p : ℝ × ℝ => ‖p‖ ^ 2) (jointMeasure x y) := by
  exact ((memLp_fst_jointMeasure x y).integrable_sq.add (memLp_snd_jointMeasure x y).integrable_sq).mono'
    (continuous_norm.pow 2).aestronglyMeasurable
    (ae_of_all _ fun p => by simpa using prod_norm_sq_le_sum_sq p)

theorem joint_tail_le_truncation_errors (x y : Filtration2 L) (A : ℝ≥0) :
    ∫ p, reductionDefect A p ∂jointMeasure x y ≤ dist x (x.truncate2 A) ^ 2 + dist y (y.truncate2 A) ^ 2 := by
  have key (p : ℝ × ℝ) : reductionDefect (A : ℝ) p ≤ reductionDefect (A : ℝ) p.1 + reductionDefect (A : ℝ) p.2 := by
    rcases max_choice ‖p.1‖ ‖p.2‖ with h | h <;>
      simp only [reductionDefect, Prod.norm_def, h, le_add_iff_nonneg_right, le_add_iff_nonneg_left] <;>
      positivity
  have m1 : Integrable (fun p : ℝ × ℝ => reductionDefect (A : ℝ) p.1) (jointMeasure x y) :=
    ((map_fst_jointMeasure x y).symm ▸ integrable_squaredExcess (integrable_norm_sq_distribution x) (A : ℝ) :
      Integrable _ _).comp_measurable measurable_fst
  have hSndIntegrable : Integrable (fun p : ℝ × ℝ => reductionDefect (A : ℝ) p.2) (jointMeasure x y) :=
    ((map_snd_jointMeasure x y).symm ▸ integrable_squaredExcess (integrable_norm_sq_distribution y) (A : ℝ) :
      Integrable _ _).comp_measurable measurable_snd
  rw [dist_sq_truncate_eq_integral, dist_sq_truncate_eq_integral, ← map_fst_jointMeasure x y, ← map_snd_jointMeasure x y,
    integral_map measurable_fst.aemeasurable (continuous_squaredExcess _).aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable (continuous_squaredExcess _).aestronglyMeasurable,
    ← integral_add m1 hSndIntegrable]
  exact integral_mono (integrable_squaredExcess (integrable_norm_sq_jointMeasure x y) _) (m1.add hSndIntegrable) key
end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteValuedLattice (L i)] {N : Type u} [CompleteValuedLattice N]
  (U : CompleteValuedLattice.UltraLimit 𝒰 L N) {x y : ∀ i, Filtration2 (L i)}

theorem uniformlyApproximableAlong.exists_joint_tail_bound (hx : uniformlyApproximableAlong 𝒰 x) (hy : uniformlyApproximableAlong 𝒰 y) (ε : ℝ) (hε : 0 < ε) :
    ∃ A, ∀ᶠ i in (𝒰 : Filter I), ∫ p, reductionDefect A p ∂jointMeasure (x i) (y i) ≤ ε := by
  obtain ⟨A, hA⟩ := hx.pair2 hy (Real.sqrt_pos.2 (half_pos hε))
  refine ⟨A, hA.mono fun i ⟨h1, h2⟩ => (joint_tail_le_truncation_errors _ _ A).trans ?_⟩
  calc _ ≤ √(ε / 2) ^ 2 + √(ε / 2) ^ 2 := by gcongr
    _ = ε := by rw [Real.sq_sqrt (by positivity)]; ring

def forwardStep (x : ∀ i, Filtration2 (L i)) (a : ℝ) : N := U.cls fun i => (x i).step a

def leftLimitStep (x : ∀ i, Filtration2 (L i)) (a : ℝ) : N := ⨅ b ∈ Iio a, forwardStep U x b

theorem antitone_forwardStep (x : ∀ i, Filtration2 (L i)) : Antitone (forwardStep U x) := fun _ _ h =>
  OrderHomClass.mono U.cls fun i => (x i).anti h

theorem antitone_leftLimitStep (x : ∀ i, Filtration2 (L i)) : Antitone (leftLimitStep U x) := fun _ _ h =>
  biInf_mono fun _ hb => lt_of_lt_of_le hb h

theorem leftLimitStep_le_forwardStep (x : ∀ i, Filtration2 (L i)) {a b : ℝ} (h : b < a) :
    leftLimitStep U x a ≤ forwardStep U x b :=
  biInf_le _ h

theorem tendsto_jointMeasure_Ici_prod (x y : ∀ i, Filtration2 (L i)) (a b : ℝ) :
    Tendsto (fun i => (jointMeasure (x i) (y i)).real (Ici a ×ˢ Ici b)) 𝒰
      (𝓝 (val (forwardStep U x a ⊓ forwardStep U y b))) := by
  have e : U.cls (fun i => (x i).step a ⊓ (y i).step b) = forwardStep U x a ⊓ forwardStep U y b :=
    map_inf U.cls (fun i => (x i).step a) fun i => (y i).step b
  simpa only [jointMeasure_Ici_prod_Ici, e] using U.tendsto_val_of_dist_tendsto_zero fun i => (x i).step a ⊓ (y i).step b

omit [∀ i, CompleteValuedLattice (L i)] in
private theorem iInter_Ici_prod_eq (a b : ℝ) :
    ⋂ n : ℕ, Ici (a - 1 / ((n : ℝ) + 1)) ×ˢ Ici (b - 1 / ((n : ℝ) + 1)) = Ici a ×ˢ Ici b := by
  ext p
  simp only [mem_iInter, mem_prod, mem_Ici]
  refine ⟨fun h => ⟨?_, ?_⟩, fun h n => ?_⟩
  iterate 2
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    linarith [(h n).1, (h n).2]
  · have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat.le
    constructor <;> linarith [h.1, h.2]

theorem limit_measure_Ici_prod_eq {γ : Measure (ℝ × ℝ)} [IsFiniteMeasure γ]
    (h : WeaklyConverges (fun i => jointMeasure (x i) (y i)) 𝒰 γ)
    (a b : ℝ) : γ.real (Ici a ×ˢ Ici b) = val (leftLimitStep U x a ⊓ leftLimitStep U y b) := by
  have closed : ∀ c d : ℝ, IsClosed (Ici c ×ˢ Ici d) := fun c d => isClosed_Ici.prod isClosed_Ici
  have hOpenProdIoi : ∀ c d : ℝ, IsOpen (Ioi c ×ˢ Ioi d) := fun c d => isOpen_Ioi.prod isOpen_Ioi
  have sub : ∀ {c d c' d' : ℝ}, c < c' → d < d' → Ici c' ×ˢ Ici d' ⊆ Ioi c ×ˢ Ioi d :=
    fun hc hd => prod_mono (Ici_subset_Ioi.2 hc) (Ici_subset_Ioi.2 hd)
  have sub' : ∀ c d : ℝ, Ioi c ×ˢ Ioi d ⊆ Ici c ×ˢ Ici d :=
    fun _ _ => prod_mono Ioi_subset_Ici_self Ioi_subset_Ici_self
  have up : ∀ c d, c < a → d < b →
      γ.real (Ici a ×ˢ Ici b) ≤ val (forwardStep U x c ⊓ forwardStep U y d) :=
    fun c d hc hd => (h.closed_open_measure_limit_bounds (closed a b) (hOpenProdIoi c d) (sub hc hd)).2 _ _
      (tendsto_jointMeasure_Ici_prod U x y c d) fun _ => measureReal_mono (sub' c d)
  have lo : ∀ c d, c < a → d < b →
      val (leftLimitStep U x a ⊓ leftLimitStep U y b) ≤ γ.real (Ici c ×ˢ Ici d) := fun c d hc hd => by
    obtain ⟨⟨c', h1, h2⟩, ⟨d', h3, h4⟩⟩ := And.intro (exists_between hc) (exists_between hd)
    exact (val_mono (inf_le_inf (leftLimitStep_le_forwardStep U x h2) (leftLimitStep_le_forwardStep U y h4))).trans
      (((h.closed_open_measure_limit_bounds (closed _ _) (hOpenProdIoi c d) (sub h1 h3)).1 _
        (tendsto_jointMeasure_Ici_prod U x y _ _)).trans (measureReal_mono (sub' c d)))
  have anti : Antitone fun n : ℕ =>
      forwardStep U x (a - 1 / ((n : ℝ) + 1)) ⊓ forwardStep U y (b - 1 / ((n : ℝ) + 1)) := fun m n hmn =>
    inf_le_inf (antitone_forwardStep U x (by gcongr)) (antitone_forwardStep U y (by gcongr))
  have e : (⨅ n : ℕ, forwardStep U x (a - 1 / ((n : ℝ) + 1)) ⊓ forwardStep U y (b - 1 / ((n : ℝ) + 1))) =
      leftLimitStep U x a ⊓ leftLimitStep U y b := by
    simp only [leftLimitStep, iInf_Iio_eq_iInf_seq (antitone_forwardStep U _), iInf_inf_eq]
  refine le_antisymm ?_ ?_
  · exact ge_of_tendsto' (e ▸ CompleteValuedLattice.tendsto_val_iInf anti) fun n =>
      up _ _ (sub_lt_self _ Nat.one_div_pos_of_nat) (sub_lt_self _ Nat.one_div_pos_of_nat)
  · have hm : Antitone fun n : ℕ => Ici (a - 1 / ((n : ℝ) + 1)) ×ˢ Ici (b - 1 / ((n : ℝ) + 1)) :=
      fun m n hmn => by dsimp only; gcongr
    have t := tendsto_measure_iInter_atTop (μ := γ)
      (fun n => ((closed _ _).measurableSet).nullMeasurableSet) hm ⟨0, measure_ne_top _ _⟩
    exact ge_of_tendsto'
      ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (iInter_Ici_prod_eq a b ▸ t))
      fun n => lo _ _ (sub_lt_self _ Nat.one_div_pos_of_nat) (sub_lt_self _ Nat.one_div_pos_of_nat)

include U in
theorem exists_joint_limit_integrable_sq (hx : uniformlyApproximableAlong 𝒰 x) (hy : uniformlyApproximableAlong 𝒰 y) : ∃ γ : Measure (ℝ × ℝ), ∃ _ : IsFiniteMeasure γ,
    WeaklyConverges (fun i => jointMeasure (x i) (y i)) 𝒰 γ ∧ Integrable (fun p => ‖p‖ ^ 2) γ := by
  obtain ⟨C, hC⟩ := U.bdd
  obtain ⟨A, hA⟩ := uniformlyApproximableAlong.exists_joint_tail_bound hx hy 1 one_pos
  have hM : ∀ᶠ i in (𝒰 : Filter I), ∫ p, ‖p‖ ^ 2 ∂jointMeasure (x i) (y i) ≤ 2 * A ^ 2 * C + 2 * 1 := by
    filter_upwards [hC, hA] with i hOneLeC10 hiNotMem2
    refine (secondMoment_le_add_squaredExcess (integrable_norm_sq_jointMeasure _ _) A).trans ?_
    rw [jointMeasure_univ]
    gcongr
  obtain ⟨γ, hγ, hw⟩ := exists_weak_ultralimit_of_moment_le 𝒰 (fun i => jointMeasure (x i) (y i))
    (fun i => integrable_norm_sq_jointMeasure _ _) (hC.mono fun i h => (jointMeasure_univ _ _).trans_le h) hM
  exact ⟨γ, hγ, hw, (hw.integrable_and_integral_le_of_nonneg (continuous_norm.pow 2) (fun _ => sq_nonneg _)
    (fun i => integrable_norm_sq_jointMeasure _ _) hM).1⟩

theorem isFiltration_leftLimitStep (hx : uniformlyApproximableAlong 𝒰 x) : IsFiltration (leftLimitStep U x) := by
  obtain ⟨γ, hγ, hw, hint⟩ := exists_joint_limit_integrable_sq U hx hx
  have hUnivEqMass : γ.real univ = mass2 N := by
    have h1 := hw (fun _ => 1) continuous_const 1 fun _ => by simp
    simp only [integral_const, smul_eq_mul, mul_one] at h1
    exact tendsto_nhds_unique h1 (U.tendsto_mass.congr fun _ => (jointMeasure_univ _ _).symm)
  have hm := (continuous_fst.min continuous_snd).measurable (α := ℝ × ℝ)
  refine isFiltration_of_measure_tail (μ := γ.map fun p => min p.1 p.2) (antitone_leftLimitStep U x)
    (fun a => iInf_Iio_eq_iInf_Iio_Iio (forwardStep U x) a) (fun a => ?_) ?_ ?_
  · rw [map_measureReal_apply hm measurableSet_Ici, ← inf_idem (leftLimitStep U x a),
      ← limit_measure_Ici_prod_eq U hw]
    congr 1
    ext p
    simp [Prod.le_def]
  · rw [map_measureReal_apply hm MeasurableSet.univ, preimage_univ, hUnivEqMass]
  · refine (integrable_map_measure (continuous_pow 2).aestronglyMeasurable hm.aemeasurable).2
      (hint.mono' ((continuous_fst.min continuous_snd).pow 2).aestronglyMeasurable
      (ae_of_all _ fun p => ?_))
    simpa [Real.norm_eq_abs, Prod.norm_def] using
      pow_le_pow_left₀ (abs_nonneg _) (abs_min_le_max_abs_abs (a := p.1) (b := p.2)) 2

structure isUltraproductFiltration (x : ∀ i, Filtration2 (L i)) (z : Filtration2 N) : Prop where
  uniformlyApproximable : uniformlyApproximableAlong 𝒰 x
  step : ∀ a, z.step a = leftLimitStep U x a

theorem exists_ultraproduct_filtration (hx : uniformlyApproximableAlong 𝒰 x) : ∃ z, isUltraproductFiltration U x z :=
  ⟨Filtration2.of_dist_le2 (leftLimitStep U x) (isFiltration_leftLimitStep U hx), hx, fun _ => rfl⟩

variable {U} {z w : Filtration2 N}

theorem isUltraproductFiltration.unique2 (h : isUltraproductFiltration U x z) (h' : isUltraproductFiltration U x w) : z = w :=
  Filtration2.ext (funext fun a => (h.step a).trans (h'.step a).symm)

theorem isUltraproductFiltration.tendsto_integral_jointMeasure (hx : isUltraproductFiltration U x z) (hy : isUltraproductFiltration U y w) {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    {C : ℝ}
    (hC : ∀ p, |f p| ≤ C * (1 + p.1 ^ 2 + p.2 ^ 2)) :
    Tendsto (fun i => ∫ p, f p ∂jointMeasure (x i) (y i)) 𝒰 (𝓝 (∫ p, f p ∂jointMeasure z w)) := by
  obtain ⟨γ, hγ, hw, hint⟩ := exists_joint_limit_integrable_sq U hx.uniformlyApproximable hy.uniformlyApproximable
  have e : jointMeasure z w = γ := jointMeasure_unique z w fun a b => by
    rw [limit_measure_Ici_prod_eq U hw, hx.step, hy.step]
  have hCNonneg : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  have hK : ∀ p, |f p| ≤ 2 * C * (1 + ‖p‖ ^ 2) := fun p => by
    nlinarith [hC p, mul_le_mul_of_nonneg_left (sq_add_sq_le_two_norm_sq p) hCNonneg]
  rw [e]
  exact hw.tendsto_integral_of_quadratic_growth (fun _ => integrable_norm_sq_jointMeasure _ _) hint
    (fun ε hε => uniformlyApproximableAlong.exists_joint_tail_bound hx.uniformlyApproximable hy.uniformlyApproximable ε hε) hf hK

end AuxiliaryTheory.Ultralimit3
