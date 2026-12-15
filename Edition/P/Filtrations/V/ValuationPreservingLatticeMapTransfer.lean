/- Reading edition
Transfers filtrations along order maps preserving valuations, showing Gram pairings can
only increase while norms stay fixed, describes the image, and bounds distances under
Lipschitz-type lattice maps by √C.
-/

module

public import P.Filtrations.I.IndicatorPairingSubmodularity

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.Filtration2.FiltrationGeometry
open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

private theorem val_le_of_le {M : Type*} [Lattice M] [ValuedLattice M] {a b : M} (h : a ≤ b) : val a ≤ val b :=
  ValuedLattice.strict.monotone h

section ValuationPreservingMaps
variable {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (hWitness : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

include hWitness in
private theorem step_term_le_map (S : L) (y : Filtration2 L) (b : ℝ) :
    val (S ⊓ y.step b) - (if b ≤ 0 then val S else 0) ≤
    val (f S ⊓ f (y.step b)) - if b ≤ 0 then val (f S) else 0 := by
  have := val_le_of_le (le_inf (f.mono inf_le_left) (f.mono inf_le_right) : f (S ⊓ y.step b) ≤ _)
  split_ifs <;> linarith [hWitness S, hWitness (S ⊓ y.step b)]

private theorem first_moment_map (y : Filtration2 L) : (map2 f hWitness ht y).mean2 = y.mean2 := by
  have htop : val (⊤ : L') = val (⊤ : L) := by rw [← ht, hWitness]
  rw [← inner_indicator_top, ← inner_indicator_top, inner_indicator_eq_integral, inner_indicator_eq_integral]
  simp only [step_map, top_inf_eq, hWitness, htop]

private theorem centered_step_gram_le_map (x y : Filtration2 L) (a : ℝ) :
    pairing2 (indicator2 (x.step a)) y - (if a ≤ 0 then y.mean2 else 0) ≤
    pairing2 (indicator2 (f (x.step a))) (map2 f hWitness ht y) - if a ≤ 0 then (map2 f hWitness ht y).mean2 else 0 := by
  have : pairing2 (indicator2 (x.step a)) y ≤ pairing2 (indicator2 (f (x.step a))) (map2 f hWitness ht y) := by
    rw [inner_indicator_eq_integral, inner_indicator_eq_integral]
    refine integral_mono (integrable_centered_val_inf_step _ _) (integrable_centered_val_inf_step _ _) fun b => ?_
    exact step_term_le_map f hWitness _ y b
  rw [first_moment_map]
  split_ifs <;> linarith

include hWitness in
private theorem val_map_step_inf_eq (x : Filtration2 L) (a b : ℝ) :
    val (f (x.step a) ⊓ f (x.step b)) = val (x.step a ⊓ x.step b) := by
  rcases le_total a b with h | h <;> simp [x.anti h, f.mono (x.anti h), hWitness]

theorem inner_le_map_and_norm_map (x y : Filtration2 L) :
    pairing2 x y ≤ pairing2 (map2 f hWitness ht x) (map2 f hWitness ht y) ∧ norm2 (map2 f hWitness ht x) = norm2 x := by
  refine ⟨?_, ?_⟩
  · rw [inner_eq_integral_centered_step x y, inner_eq_integral_centered_step (map2 f hWitness ht x)]
    refine integral_mono (integrable_centered_inner_step _ _) (integrable_centered_inner_step _ _) fun a => ?_
    exact centered_step_gram_le_map f hWitness ht x y a
  · have hGramSelfPreserved : pairing2 (map2 f hWitness ht x) (map2 f hWitness ht x) = pairing2 x x := by
      rw [inner_eq_integral_centered_step, inner_eq_integral_centered_step x x]
      simp only [inner_indicator_eq_integral, step_map, first_moment_map, val_map_step_inf_eq f hWitness x, hWitness]
    simpa [inner_self, normOf_nonneg] using hGramSelfPreserved

private theorem val_inf_step_eq_of_map_gram_le {S : L} {y : Filtration2 L}
    (h : pairing2 (indicator2 (f S)) (map2 f hWitness ht y) ≤ pairing2 (indicator2 S) y) (b : ℝ) :
    val (S ⊓ y.step b) = val (f S ⊓ f (y.step b)) := by
  rw [inner_indicator_eq_integral, inner_indicator_eq_integral] at h
  have hae := ae_eq_of_ae_le_integral_ge (integrable_centered_val_inf_step S y)
    (integrable_centered_val_inf_step (f S) (map2 f hWitness ht y))
    (Eventually.of_forall fun b => step_term_le_map f hWitness S y b) h
  have haeAux : (fun b => val (S ⊓ y.step b)) =ᵐ[volume]
      fun b => val (f S ⊓ (map2 f hWitness ht y).step b) := by
    filter_upwards [hae] with c hc
    rw [hWitness] at hc
    split_ifs at hc <;> linarith
  exact eq_of_ae_eq_of_tendsto_left haeAux (tendsto_val_inf_step_left S y b)
    (tendsto_val_inf_step_left (f S) (map2 f hWitness ht y) b)

theorem joint_measure_map_of_inner_le {x y : Filtration2 L} (h : pairing2 (map2 f hWitness ht x) (map2 f hWitness ht y) ≤ pairing2 x y) :
    jointMeasure (map2 f hWitness ht x) (map2 f hWitness ht y) = jointMeasure x y := by
  rw [inner_eq_integral_centered_step x y, inner_eq_integral_centered_step (map2 f hWitness ht x)] at h
  have hae := ae_eq_of_ae_le_integral_ge (integrable_centered_inner_step x y) (integrable_centered_inner_step _ _)
    (Eventually.of_forall fun a => by simpa only [step_map] using centered_step_gram_le_map f hWitness ht x y a) h
  have haeAux : (fun a => pairing2 (indicator2 (x.step a)) y) =ᵐ[volume]
      fun a => pairing2 (indicator2 ((map2 f hWitness ht x).step a)) (map2 f hWitness ht y) := by
    filter_upwards [hae] with a ha
    rw [first_moment_map] at ha
    split_ifs at ha <;> linarith
  refine (jointMeasure_unique x y fun a b => ?_).symm
  rw [jointMeasure_Ici_prod_Ici]
  exact (val_inf_step_eq_of_map_gram_le f hWitness ht (eq_of_ae_eq_of_tendsto_left haeAux (tendsto_gram_indicator_step_left x y a)
    (tendsto_gram_indicator_step_left _ _ a)).ge b).symm

variable (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
include hi in
theorem range_map_eq : range (map2 f hWitness ht) = {y | ∀ a, y.step a ∈ range f} := by
  refine Set.ext fun y => ⟨fun ⟨x, hx⟩ a => ⟨x.step a, by rw [← hx, step_map]⟩, fun hy => ?_⟩
  choose g hg using hy
  have hValEqStep : ∀ a, val (g a) = val (y.step a) := fun a => by rw [← hg, hWitness]
  have anti : Antitone g := fun a b hab => inf_eq_left.1 <| ValuedLattice.eq_of_le_of_val_le inf_le_left
    (by rw [hValEqStep, ← hWitness (g b ⊓ g a), hi, hg, hg, inf_eq_left.2 (y.anti hab)])
  have hMassEq : mass2 L = mass2 L' := by rw [mass2, mass2, ← ht, hWitness]
  refine ⟨Filtration2.of_dist_le2 g ⟨anti, fun a => ?_, ?_, ?_, ?_, ?_⟩, Filtration2.ext (funext hg)⟩
  · refine ValuedLattice.eq_of_le_of_val_le (le_iInf₂ fun b hb => anti hb.le) ?_
    rw [hValEqStep]
    exact ge_of_tendsto (tendsto_val_step_left y a)
      (eventually_nhdsWithin_of_forall fun b hb => hValEqStep b ▸ val_le_of_le (iInf₂_le b hb))
  · refine CompleteValuedLattice.eq_top_of_total_le (hMassEq ▸ le_of_tendsto (tendsto_val_step_neg_nat y) (.of_forall fun n => ?_))
    exact hValEqStep (-n) ▸ val_le_of_le (le_iSup g _)
  · have hlim := CompleteValuedLattice.tendsto_val_iInf y.anti
    rw [y.bot, CompleteValuedLattice.val_bot] at hlim
    exact CompleteValuedLattice.eq_bot_of_val_nonpos <|
      ge_of_tendsto hlim (.of_forall fun c => hValEqStep c ▸ val_le_of_le (iInf_le g c))
  · simpa only [hValEqStep] using y.stepCondition2
  · simpa only [hValEqStep, hMassEq] using y.massCondition
end ValuationPreservingMaps

section OrderMap
variable {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (C : ℝ)
  (hWitness : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤) (hb : f ⊥ = ⊥)

include hWitness in
private theorem rel_map_le_mul_rel (S T : L) : ValuedLattice.rel (f S) (f T) ≤ C * ValuedLattice.rel S T := by
  unfold ValuedLattice.rel
  linarith [val_le_of_le (le_inf (f.mono inf_le_left) (f.mono inf_le_right) : f (S ⊓ T) ≤ _),
    hWitness S (S ⊓ T) inf_le_left]

private theorem shiftOverlap_mapBounded_le (x y : Filtration2 L) {r : ℝ} (hr : 0 ≤ r) :
    shiftOverlap (mapBounded f C hWitness ht hb x) (mapBounded f C hWitness ht hb y) r ≤ C * shiftOverlap x y r := by
  unfold shiftOverlap
  rw [← integral_const_mul]
  exact integral_mono (Filtration2.integrable_rel _ _ r hr) ((Filtration2.integrable_rel x y r hr).const_mul C)
    fun a => rel_map_le_mul_rel f C hWitness (x.step a) (y.step (a - r))

theorem dist_map_bounded_le (x y : Filtration2 L) :
    dist (mapBounded f C hWitness ht hb x) (mapBounded f C hWitness ht hb y) ≤ √C * dist x y := by
  have hI0 : 0 ≤ ∫ r in Ioi (0:ℝ), (shiftOverlap x y r + shiftOverlap y x r) :=
    setIntegral_nonneg measurableSet_Ioi fun r _ =>
      add_nonneg (integral_nonneg fun _ => ValuedLattice.rel_nonneg _ _)
        (integral_nonneg fun _ => ValuedLattice.rel_nonneg _ _)
  rw [dist_eq_sqrt_shiftOverlap, dist_eq_sqrt_shiftOverlap, ← Real.sqrt_mul' C (by positivity), mul_left_comm C,
    ← integral_const_mul C]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (setIntegral_mono_on
    ((integrableOn_pair _ _).add (integrableOn_pair _ _))
    (((integrableOn_pair x y).add (integrableOn_pair y x)).const_mul C) measurableSet_Ioi
    fun r hr => ?_) zero_le_two)
  linarith [shiftOverlap_mapBounded_le f C hWitness ht hb x y hr.le, shiftOverlap_mapBounded_le f C hWitness ht hb y x hr.le]

end OrderMap

end AuxiliaryTheory.Filtration2.FiltrationGeometry
