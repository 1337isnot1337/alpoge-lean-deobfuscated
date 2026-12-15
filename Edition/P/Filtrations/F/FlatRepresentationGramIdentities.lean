/- Reading edition
Shows that random-variable representations of filtrations turn Gram pairings, distances,
norms, joint measures and tail second moments into ν-integrals, and builds lattice
elements representing measurable sets via indicator functions.
-/

module

public import P.Auxiliary.F.FlatRepresentationsOfFiltrations

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.Filtration2.Flat
open MetricCone
open ValuedLattice (eq_of_le_of_val_le)
variable {L : Type*} [CompleteValuedLattice L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Φ : Flat L ν}
  {f g h : Ω → ℝ} {x y z : Filtration2 L} {A B : Set Ω} {S T : L}

private theorem integrable_sq_of_rep (hx : Φ.Rep f x) : Integrable (fun ω => f ω ^ 2) ν :=
  (Φ.memLp hx).integrable_sq

private theorem integrable_mul_of_rep (hx : Φ.Rep f x) (hy : Φ.Rep g y) :
    Integrable (fun ω => f ω * g ω) ν :=
  (Φ.memLp hx).integrable_mul (Φ.memLp hy)

theorem norm_sq_eq_weighted_step_sum (hx : Φ.Rep f x) : norm2 x ^ 2 = ∫ ω, f ω ^ 2 ∂ν := by
  rw [← inner_self, Φ.inner_eq_integral_mul hx hx]; simp only [sq]

theorem dist_sq_eq_integral_shiftOverlap (hx : Φ.Rep f x) (hy : Φ.Rep g y) : dist x y ^ 2 = ∫ ω, (f ω - g ω) ^ 2 ∂ν := by
  rw [dist_sq_eq_norm_sq_sub_inner, norm_sq_eq_weighted_step_sum hx, norm_sq_eq_weighted_step_sum hy, Φ.inner_eq_integral_mul hx hy, ← integral_add (integrable_sq_of_rep hx) (integrable_sq_of_rep hy),
    ← integral_const_mul, ← integral_sub (f := fun ω => f ω ^ 2 + g ω ^ 2)
    ((integrable_sq_of_rep hx).add (integrable_sq_of_rep hy)) ((integrable_mul_of_rep hx hy).const_mul 2)]
  congr 1; funext ω; ring

theorem unique2 (hx : Φ.Rep f x) (hy : Φ.Rep f y) : x = y := by
  simpa using dist_sq_eq_integral_shiftOverlap hx hy

theorem topPath (Φ : Flat L ν) : Φ.Rep (fun _ => 0) 0 := by
  obtain ⟨x, hx⟩ := Φ.ex (f := fun _ => (0 : ℝ)) measurable_const MemLp.zero'
  have : norm2 x ^ 2 = 0 := by simpa using norm_sq_eq_weighted_step_sum hx
  rwa [normOf_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)] at hx

theorem real_univ_eq_rank (Φ : Flat L ν) : ν.real univ = mass2 L := by
  have h := distribution_univ (0 : Filtration2 L)
  rw [Φ.law (topPath Φ), measureReal_def, Measure.map_apply measurable_const MeasurableSet.univ,
    preimage_univ] at h
  rw [measureReal_def, h]

theorem val_step_eq_measureReal (hx : Φ.Rep f x) (a : ℝ) : val (x.step a) = ν.real (f ⁻¹' Ici a) := by
  rw [← distribution_Ici, Φ.law hx, measureReal_def, measureReal_def,
    Measure.map_apply (Φ.measurable_coe_real hx) measurableSet_Ici]

theorem integral_law_eq_integral_comp (hx : Φ.Rep f x) {F : ℝ → ℝ} (hF : Measurable F) :
    ∫ t, F t ∂x.extendedGroupLaw = ∫ ω, F (f ω) ∂ν := by
  rw [Φ.law hx, integral_map (Φ.measurable_coe_real hx).aemeasurable hF.aestronglyMeasurable]

theorem integrable_law_iff (hx : Φ.Rep f x) {F : ℝ → ℝ} (hF : Measurable F) :
    Integrable F x.extendedGroupLaw ↔ Integrable (fun ω => F (f ω)) ν := by
  rw [Φ.law hx]
  exact integrable_map_measure hF.aestronglyMeasurable (Φ.measurable_coe_real hx).aemeasurable

structure consistentBlockSum (Φ : Flat L ν) (A : Set Ω) (S : L) : Prop where
  measurable_coe_real : MeasurableSet A
  rep : Φ.Rep (A.indicator 1) (indicator2 S)

theorem consistentBlockSum.inner_eq_integral_mul (hS : Φ.consistentBlockSum A S) (hx : Φ.Rep f x) : pairing2 (indicator2 S) x = ∫ ω in A, f ω ∂ν := by
  rw [Φ.inner_eq_integral_mul hS.rep hx, ← integral_indicator hS.measurable_coe_real]
  congr 1; funext ω
  by_cases hω : ω ∈ A <;> simp [hω]

theorem consistentBlockSum.val_inf_eq_measure_inter (hS : Φ.consistentBlockSum A S) (hT : Φ.consistentBlockSum B T) : val (S ⊓ T) = ν.real (A ∩ B) := by
  rw [← inner_indicator_indicator, Φ.inner_eq_integral_mul hS.rep hT.rep, ← integral_indicator_one (hS.measurable_coe_real.inter hT.measurable_coe_real)]
  rw [inter_indicator_one]; rfl

theorem consistentBlockSum.val_eq_measure (hS : Φ.consistentBlockSum A S) : val S = ν.real A := by
  simpa using hS.val_inf_eq_measure_inter hS

theorem consistentBlockSum.mono (hS : Φ.consistentBlockSum A S) (hT : Φ.consistentBlockSum B T) (h : A ⊆ B) : S ≤ T :=
  inf_eq_left.1 <| eq_of_le_of_val_le inf_le_left <| le_of_eq <| by
    rw [hS.val_inf_eq_measure_inter hT, inter_eq_left.2 h, hS.val_eq_measure]

variable [IsFiniteMeasure ν]
theorem exists_consistentBlockSum (Φ : Flat L ν) (hA : MeasurableSet A) : ∃ S, Φ.consistentBlockSum A S := by
  obtain ⟨x, hx⟩ := Φ.ex (measurable_one.indicator hA) ((memLp_const (1 : ℝ)).indicator hA)
  refine ⟨x.step 1, hA, ?_⟩
  have pre : ∀ a, A.indicator (1 : Ω → ℝ) ⁻¹' Ici a =
      if a ≤ 0 then univ else if a ≤ 1 then A else ∅ := fun a => by
    ext ω; by_cases hω : ω ∈ A <;> split_ifs <;> simp [hω] <;> linarith
  have hx' : x = indicator2 (x.step 1) := by
    ext a
    have hWitness := val_step_eq_measureReal hx a
    rw [pre] at hWitness
    rw [step_indicator]
    split_ifs at hWitness ⊢ with h0 h1
    · exact eq_of_le_of_val_le le_top (by rw [hWitness, real_univ_eq_rank Φ]; rfl)
    · refine (eq_of_le_of_val_le (x.anti h1) ?_).symm
      rw [hWitness, val_step_eq_measureReal hx 1, pre]; norm_num
    · exact (eq_of_le_of_val_le bot_le (by simp [hWitness, CompleteValuedLattice.val_bot (L := L)])).symm
  exact hx' ▸ hx

theorem consistentBlockSum.inf2 (hS : Φ.consistentBlockSum A S) (hT : Φ.consistentBlockSum B T) : Φ.consistentBlockSum (A ∩ B) (S ⊓ T) := by
  obtain ⟨U, hU⟩ := exists_consistentBlockSum Φ (hS.measurable_coe_real.inter hT.measurable_coe_real)
  have hle : U ≤ S ⊓ T := le_inf (hU.mono hS inter_subset_left) (hU.mono hT inter_subset_right)
  exact eq_of_le_of_val_le hle (le_of_eq (by rw [hS.val_inf_eq_measure_inter hT, hU.val_eq_measure])) ▸ hU

theorem consistentBlockSum.sup2 (hS : Φ.consistentBlockSum A S) (hT : Φ.consistentBlockSum B T) : Φ.consistentBlockSum (A ∪ B) (S ⊔ T) := by
  obtain ⟨U, hU⟩ := exists_consistentBlockSum Φ (hS.measurable_coe_real.union hT.measurable_coe_real)
  have hle : S ⊔ T ≤ U := sup_le (hS.mono hU subset_union_left) (hT.mono hU subset_union_right)
  have hWitness : val U ≤ val (S ⊔ T) := by
    linarith [ValuedLattice.val_sup_add_val_inf2 S T, measureReal_union_add_inter (μ := ν) (s := A) hT.measurable_coe_real,
      hS.val_inf_eq_measure_inter hT, hS.val_eq_measure, hT.val_eq_measure, hU.val_eq_measure]
  exact (eq_of_le_of_val_le hle hWitness).symm ▸ hU

private theorem jointMeasure_self_eq_map_diag (x : Filtration2 L) : jointMeasure x x = x.extendedGroupLaw.map fun t => (t, t) := by
  refine (jointMeasure_unique (μ := x.extendedGroupLaw.map fun t => (t, t)) x x fun a b => ?_)
  rw [measureReal_def, Measure.map_apply (measurable_id'.prodMk measurable_id')
    (measurableSet_Ici.prod measurableSet_Ici), ← measureReal_def]
  have e : (fun t : ℝ => (t, t)) ⁻¹' (Ici a ×ˢ Ici b) = Ici (max a b) := by ext t; simp
  rw [e, distribution_Ici]
  rcases le_total a b with hab | hab <;> simp [hab, x.anti hab]

private theorem gram_step_indicator_eq_setIntegral (hx : Φ.Rep f x) (a : ℝ) :
    pairing2 (indicator2 (x.step a)) x = ∫ ω in f ⁻¹' Ici a, f ω ∂ν := by
  have hm : Measurable fun t : ℝ => if a ≤ t then t else 0 :=
    Measurable.ite measurableSet_Ici measurable_id measurable_const
  have hMeasIndicator : Measurable fun p : ℝ × ℝ => if a ≤ p.1 then p.2 else 0 :=
    Measurable.ite (measurableSet_Ici.preimage measurable_fst) measurable_snd measurable_const
  rw [inner_indicator_step_eq_integral, jointMeasure_self_eq_map_diag, integral_map (measurable_id'.prodMk measurable_id').aemeasurable
    hMeasIndicator.aestronglyMeasurable]
  dsimp only
  rw [integral_law_eq_integral_comp hx hm, ← integral_indicator (measurableSet_Ici.preimage (Φ.measurable_coe_real hx))]
  congr 1

theorem consistentBlockSum_superlevel (hx : Φ.Rep f x) (a : ℝ) : Φ.consistentBlockSum (f ⁻¹' Ici a) (x.step a) := by
  obtain ⟨U, hU⟩ := exists_consistentBlockSum Φ (measurableSet_Ici.preimage (Φ.measurable_coe_real hx))
  have hvU : val U = val (x.step a) := by rw [hU.val_eq_measure, val_step_eq_measureReal hx]
  have hip := sub_eq_zero.2 ((gram_step_indicator_eq_setIntegral hx a).trans (hU.inner_eq_integral_mul hx).symm)
  rw [inner_indicator_eq_integral, inner_indicator_eq_integral,
    ← integral_sub (integrable_centered_val_inf_step _ x) (integrable_centered_val_inf_step _ x)] at hip
  have hnn : ∀ b, 0 ≤ (val (x.step a ⊓ x.step b) - if b ≤ 0 then val (x.step a) else 0) -
      (val (U ⊓ x.step b) - if b ≤ 0 then val U else 0) := fun b => by
    rw [hvU, sub_sub_sub_cancel_right, sub_nonneg]
    rcases le_or_gt b a with hb | hb
    · rw [inf_eq_left.2 (x.anti hb), ← hvU]; exact val_mono inf_le_left
    · rw [inf_eq_right.2 (x.anti hb.le)]; exact val_mono inf_le_right
  have hae := (integral_eq_zero_iff_of_nonneg hnn
    ((integrable_centered_val_inf_step _ x).sub (integrable_centered_val_inf_step _ x))).1 hip
  have hle : U ≤ x.step a := by
    rw [x.left a]
    refine le_iInf₂ fun b hb => ?_
    have hAeNeBot : (ae (volume.restrict (Ioo b a))).NeBot := by
      rw [ae_neBot]; simpa using hb
    obtain ⟨t, ht, hTProp⟩ := ((ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo b a))).and
      (ae_restrict_of_ae hae)).exists
    have e : val (U ⊓ x.step t) = val U := by
      simp only [Pi.zero_apply, hvU, sub_sub_sub_cancel_right, inf_eq_left.2 (x.anti ht.2.le)]
        at hTProp
      linarith
    exact (inf_eq_left.1 (eq_of_le_of_val_le inf_le_left e.ge)).trans (x.anti ht.1.le)
  exact eq_of_le_of_val_le hle hvU.ge ▸ hU

theorem jointMeasure_eq_map (hx : Φ.Rep f x) (hy : Φ.Rep g y) : jointMeasure x y = ν.map fun ω => (f ω, g ω) := by
  refine jointMeasure_unique x y fun a b => ?_
  rw [measureReal_def, Measure.map_apply ((Φ.measurable_coe_real hx).prodMk (Φ.measurable_coe_real hy))
    (measurableSet_Ici.prod measurableSet_Ici), mk_preimage_prod, ← measureReal_def,
    (consistentBlockSum_superlevel hx a).val_inf_eq_measure_inter (consistentBlockSum_superlevel hy b)]

theorem integral_mul_measurable_pair_eq_zero (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z)
    (inf : ∀ a b, 0 ≤ pairing2 (indicator2 (y.step a ⊓ z.step b)) x)
    (sup : ∀ a b, 0 ≤ pairing2 (indicator2 (y.step a ⊔ z.step b)) x)
    (hy0 : ∀ a, pairing2 (indicator2 (y.step a)) x = 0) (hZNonneg3 : ∀ b, pairing2 (indicator2 (z.step b)) x = 0) {F : ℝ × ℝ → ℝ}
    (hF : Measurable F) (boundedBy_dual : Integrable (fun ω => f ω * F (g ω, h ω)) ν) :
    ∫ ω, f ω * F (g ω, h ω) ∂ν = 0 := by
  have hf := (Φ.memLp hx).integrable one_le_two
  refine integral_mul_eq_zero_of_upper_rect (G := fun ω => (g ω, h ω)) (Φ.measurable_coe_real hx) hf
    ((Φ.measurable_coe_real hy).prodMk (Φ.measurable_coe_real hz)) (fun a b => ?_) hF boundedBy_dual
  have hA := consistentBlockSum_superlevel hy a
  have hB := consistentBlockSum_superlevel hz b
  have key : pairing2 (indicator2 (y.step a ⊔ z.step b)) x + pairing2 (indicator2 (y.step a ⊓ z.step b)) x
      = pairing2 (indicator2 (y.step a)) x + pairing2 (indicator2 (z.step b)) x := by
    rw [(hA.sup2 hB).inner_eq_integral_mul hx, (hA.inf2 hB).inner_eq_integral_mul hx, hA.inner_eq_integral_mul hx, hB.inner_eq_integral_mul hx,
      ← integral_indicator (hA.measurable_coe_real.union hB.measurable_coe_real), ← integral_indicator (hA.measurable_coe_real.inter hB.measurable_coe_real),
      ← integral_indicator hA.measurable_coe_real, ← integral_indicator hB.measurable_coe_real,
      ← integral_add (hf.indicator (hA.measurable_coe_real.union hB.measurable_coe_real)) (hf.indicator (hA.measurable_coe_real.inter hB.measurable_coe_real)),
      ← integral_add (hf.indicator hA.measurable_coe_real) (hf.indicator hB.measurable_coe_real)]
    simp only [indicator_union_add_inter_apply]
  rw [mk_preimage_prod, ← (hA.inf2 hB).inner_eq_integral_mul hx]
  linarith [inf a b, sup a b, hy0 a, hZNonneg3 b]

theorem tailSecondMoment_eq_setIntegral (hx : Φ.Rep f x) (hy : Φ.Rep g y) (a : ℝ) :
    tailSecondMoment x y a = ∫ ω in g ⁻¹' Ici a, f ω ^ 2 ∂ν := by
  have hG := (Φ.measurable_coe_real hx).prodMk (Φ.measurable_coe_real hy)
  rw [tailSecondMoment, jointMeasure_eq_map hx hy, setIntegral_map (MeasurableSet.univ.prod measurableSet_Ici)
    (measurable_fst.pow_const 2).aestronglyMeasurable hG.aemeasurable, mk_preimage_prod,
    preimage_univ, univ_inter]

theorem tailSecondMoment_smul_left (hx : Φ.Rep f x) (hy : Φ.Rep g y) (c : ℝ≥0) (a : ℝ) :
    tailSecondMoment (c • x) y a = c ^ 2 * tailSecondMoment x y a := by
  rw [tailSecondMoment_eq_setIntegral (Φ.smul c hx) hy, tailSecondMoment_eq_setIntegral hx hy, ← integral_const_mul]
  congr 1; funext ω; ring

theorem tail_second_moment_weighted_support_add (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z) (a : ℝ)
    (h0 : ∫ ω in h ⁻¹' Ici a, f ω * g ω ∂ν = 0) :
    tailSecondMoment (x ⊞₂ y) z a = tailSecondMoment x z a + tailSecondMoment y z a := by
  rw [tailSecondMoment_eq_setIntegral (Φ.add hx hy) hz, tailSecondMoment_eq_setIntegral hx hz, tailSecondMoment_eq_setIntegral hy hz]
  simp only [add_sq', mul_assoc]
  have hXRestrict := (integrable_sq_of_rep hx).restrict (s := h ⁻¹' Ici a)
  have hYRestrict := (integrable_sq_of_rep hy).restrict (s := h ⁻¹' Ici a)
  rw [integral_add (f := fun ω => f ω ^ 2 + g ω ^ 2) (hXRestrict.add hYRestrict)
    (((integrable_mul_of_rep hx hy).restrict).const_mul 2), integral_add hXRestrict hYRestrict, integral_const_mul, h0,
    mul_zero, add_zero]

theorem abs_sqrt_tail_diff_le_dist (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z) (a : ℝ) :
    |√(tailSecondMoment x z a) - √(tailSecondMoment y z a)| ≤ dist x y := by
  have hB : MeasurableSet (h ⁻¹' Ici a) := measurableSet_Ici.preimage (Φ.measurable_coe_real hz)
  obtain ⟨x', hx'⟩ := Φ.ex ((Φ.measurable_coe_real hx).indicator hB) ((Φ.memLp hx).indicator hB)
  obtain ⟨y', hy'⟩ := Φ.ex ((Φ.measurable_coe_real hy).indicator hB) ((Φ.memLp hy).indicator hB)
  have e : ∀ {k : Ω → ℝ} {w w' : Filtration2 L}, Φ.Rep k w → Φ.Rep ((h ⁻¹' Ici a).indicator k) w' →
      tailSecondMoment w z a = norm2 w' ^ 2 := fun hw hw' => by
    rw [tailSecondMoment_eq_setIntegral hw hz, norm_sq_eq_weighted_step_sum hw', ← integral_indicator hB]
    congr 1; funext ω
    by_cases hω : ω ∈ h ⁻¹' Ici a <;> simp [hω]
  have hd : dist x' y' ^ 2 ≤ dist x y ^ 2 := by
    rw [dist_sq_eq_integral_shiftOverlap hx' hy', dist_sq_eq_integral_shiftOverlap hx hy]
    refine integral_mono_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _)
      ((Φ.memLp hx).sub (Φ.memLp hy)).integrable_sq (Eventually.of_forall fun ω => ?_)
    by_cases hω : ω ∈ h ⁻¹' Ici a <;> simp [hω, sq_nonneg]
  rw [e hx hx', e hy hy', Real.sqrt_sq (normOf_nonneg _), Real.sqrt_sq (normOf_nonneg _)]
  exact (abs_dist_sub_le x' y' 0).trans
    ((pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 hd)

theorem integral_sq_mul_of_constant_tail_ratio (hx : Φ.Rep f x) (hy : Φ.Rep g y) {c : ℝ}
    (hc : ∀ a, tailSecondMoment x y a = val (y.step a) * c) {F : ℝ → ℝ} (hF : Measurable F)
    (i₁ : Integrable (fun ω => f ω ^ 2 * F (g ω)) ν) (i₂ : Integrable (fun ω => F (g ω)) ν) :
    ∫ ω, f ω ^ 2 * F (g ω) ∂ν = c * ∫ ω, F (g ω) ∂ν := by
  rcases lt_or_ge c 0 with hc0 | hc0
  · have hWitness : ∀ a, val (y.step a) = 0 := fun a => le_antisymm
      (by nlinarith [val_nonneg (y.step a), tail_second_moment_nonneg x y a, hc a]) (val_nonneg _)
    have r := real_univ_eq_rank Φ
    rw [← (by simpa [hWitness] using tendsto_val_step_neg_nat y : 0 = mass2 L), measureReal_eq_zero_iff] at r
    simp [Measure.measure_univ_eq_zero.1 r]
  · have hg := Φ.measurable_coe_real hy
    have fin : IsFiniteMeasure (ν.withDensity fun ω => ENNReal.ofReal (f ω ^ 2)) :=
      isFiniteMeasure_withDensity (integrable_sq_of_rep hx).lintegral_lt_top.ne
    have hmeas : (ν.withDensity fun ω => ENNReal.ofReal (f ω ^ 2)).map g =
        ENNReal.ofReal c • ν.map g := by
      refine Measure.ext_of_Ici _ _ fun a => ?_
      rw [Measure.map_apply hg measurableSet_Ici,
        withDensity_apply _ (measurableSet_Ici.preimage hg), Measure.smul_apply,
        Measure.map_apply hg measurableSet_Ici, smul_eq_mul,
        ← ofReal_integral_eq_lintegral_ofReal (integrable_sq_of_rep hx).integrableOn
          (Eventually.of_forall fun ω => sq_nonneg (f ω)), ← tailSecondMoment_eq_setIntegral hx hy, hc a, val_step_eq_measureReal hy,
        ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, mul_comm]
    have e1 : ∫ t, F t ∂((ν.withDensity fun ω => ENNReal.ofReal (f ω ^ 2)).map g) =
        ∫ ω, f ω ^ 2 * F (g ω) ∂ν := by
      rw [integral_map hg.aemeasurable hF.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul
          ((Φ.measurable_coe_real hx).pow_const 2).ennreal_ofReal
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      congr 1; funext ω; simp [sq_nonneg]
    rw [← e1, hmeas, integral_smul_measure, integral_map hg.aemeasurable hF.aestronglyMeasurable,
      ENNReal.toReal_ofReal hc0, smul_eq_mul]

end AuxiliaryTheory.Filtration2.Flat
