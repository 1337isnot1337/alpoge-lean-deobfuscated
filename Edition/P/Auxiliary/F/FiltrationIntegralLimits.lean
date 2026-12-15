/- Reading edition
Establishes measurability and integrability of functionals of filtration steps, bounds
integrals over supported filtrations, and proves convergence of integrals, distances and
Gram pairings under approximating order-preserving value maps.
-/

module

public import P.Auxiliary.G.GramPairingLayerCakeFormula

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory

section Chain
variable {α : Type*} [PartialOrder α] {s : ℝ → α} (anti : Antitone s) (fin : (range s).Finite)
include anti fin

theorem measurable_comp_of_finite_range {β : Type*} [MeasurableSpace β] (χ : α → β) :
    Measurable fun a => χ (s a) := by
  intro t _
  have e : (fun a => χ (s a)) ⁻¹' t = ⋃ v ∈ range s ∩ χ ⁻¹' t, s ⁻¹' {v} := by ext a; simp
  rw [e]
  exact (fin.subset inter_subset_left).measurableSet_biUnion fun v _ =>
    (ordConnected_preimage (⟨OrderDual.toDual ∘ s, anti⟩ : ℝ →o αᵒᵈ)
      (s := {OrderDual.toDual v})).measurableSet

theorem integrable_comp_of_eventually_const {T B : α} {lo hi : ℝ} (low : ∀ a ≤ lo, s a = T)
    (high : ∀ a ≥ hi, s a = B)
    (χ : α → ℝ) (h₀ : χ B = 0) : Integrable fun a => χ (s a) - if a ≤ 0 then χ T else 0 := by
  obtain ⟨C, hC⟩ := (fin.image fun v => ‖χ v‖).bddAbove
  refine (Measure.integrableOn_of_bounded (M := C + ‖χ T‖) measure_Icc_lt_top.ne
    ((measurable_comp_of_finite_range anti fin χ).sub (Measurable.ite measurableSet_Iic measurable_const
      measurable_const)).aestronglyMeasurable (ae_of_all _ fun a => (norm_sub_le _ _).trans
      (add_le_add (hC (mem_image_of_mem _ (mem_range_self a)))
        (by dsimp only; split_ifs <;> simp))))
    |>.integrable_of_forall_notMem_eq_zero (s := Icc (min lo 0) (max hi 0)) fun a ha => ?_
  have := low a
  have := high a
  grind [Pi.sub_apply]
end Chain

namespace Filtration2
open MetricCone ValuedLattice
variable {L : Type*} [CompleteValuedLattice L]

theorem integratedDegree_eq_integral_of_int {deg : L → ℝ} {x : Filtration2 L}
    (int : Integrable fun a => deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) :
    integratedDegree deg x = ∫ a, (deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) := by
  rw [integratedDegree, ← integral_add_compl measurableSet_Iic int, compl_Iic, add_comm]
  congr 1 <;> exact setIntegral_congr_fun (by simp) fun a ha => by grind

theorem SupportedIn.integrable_and_integral_le_of_nonneg {x : Filtration2 L} {R : ℝ} (hR : SupportedIn x R) (hRNonneg : 0 ≤ R)
    (hx : (range x.step).Finite)
    (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) {c : ℝ} (h : ∀ a, χ (x.step a) ≤ c) :
    ∫ a, χ (x.step a) ≤ 2 * R * c := by
  have hb a : χ (x.step a) ≤ (Ioc (-R) R).indicator (fun _ => c) a := by
    have := hR.low a
    have := hR.high a
    grind [indicator_apply]
  refine (integral_mono (integrable_step_of_finite_range hx χ h₀ h₁)
    ((integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc)
    hb).trans_eq ?_
  simp [integral_indicator_const _ measurableSet_Ioc, hRNonneg, two_mul, add_mul]

private theorem tendsto_integral_sub_top_of_pointwise {ι : Type*} {l : Filter ι} {x : Filtration2 L}
    (hx : (range x.step).Finite) (χ : ι → L → ℝ) (h₀ : ∀ i, χ i ⊥ = 0)
    (lim : ∀ S, Tendsto (χ · S) l (𝓝 0)) :
    Tendsto (fun i => ∫ a, (χ i (x.step a) - if a ≤ 0 then χ i ⊤ else 0)) l (𝓝 0) := by
  obtain ⟨R, hR⟩ := exists_bound_of_finite_range hx
  refine squeeze_zero_norm
    (a := fun i => volume.real (Icc (-R : ℝ) R) • (2 * ∑ S ∈ hx.toFinset, ‖χ i S‖))
    (fun i => (norm_integral_le_of_norm_le ((integrableOn_const measure_Icc_lt_top.ne)
      |>.integrable_indicator measurableSet_Icc) (ae_of_all _ fun a => ?_)).trans_eq
      (integral_indicator_const _ measurableSet_Icc))
    (by simpa using ((tendsto_finsetSum hx.toFinset fun S _ => (lim S).norm).const_mul 2)
          |>.const_smul (volume.real (Icc (-R : ℝ) R)))
  have hS {S} (h : S ∈ range x.step) : ‖χ i S‖ ≤ ∑ S ∈ hx.toFinset, ‖χ i S‖ :=
    Finset.single_le_sum (fun _ _ => norm_nonneg _) (hx.mem_toFinset.2 h)
  have := hS (mem_range_self a)
  have := hS ⟨-R - 1, hR.low _ (by linarith [R.coe_nonneg])⟩
  have := hR.low a
  have := hR.high a
  have := norm_sub_le (χ i (x.step a)) (χ i ⊤)
  grind [indicator_apply, R.coe_nonneg, norm_nonneg, sub_zero, sub_self, norm_zero]

theorem tendsto_scaled_step_integral {ι : Type*} {l : Filter ι} {x : Filtration2 L} (hx : (range x.step).Finite)
    (χ : ι → L → ℝ)
    (h₀ : ∀ i, χ i ⊥ = 0) (h₁ : ∀ i, χ i ⊤ = 0) (lim : ∀ S, Tendsto (χ · S) l (𝓝 0)) :
    Tendsto (fun i => ∫ a, χ i (x.step a)) l (𝓝 0) := by
  simpa [h₁] using tendsto_integral_sub_top_of_pointwise hx χ h₀ lim

private theorem tendsto_dist_of_finite_range_approx {L' : Type*} [CompleteValuedLattice L'] {ι : Type*} {l : Filter ι}
    {F : ι → Filtration2 L → Filtration2 L'} (hF : ∀ i z w, dist (F i z) (F i w) ≤ dist z w)
    (fin : ∀ z w : Filtration2 L, (range z.step).Finite → (range w.step).Finite →
      Tendsto (fun i => dist (F i z) (F i w)) l (𝓝 (dist z w))) (x y : Filtration2 L) :
    Tendsto (fun i => dist (F i x) (F i y)) l (𝓝 (dist x y)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have e : 0 < ε / 5 := by positivity
  obtain ⟨x', -, hx', -, hxx⟩ := exists_finite_step_approx2 x e
  obtain ⟨y', -, hy', -, hDistLt⟩ := exists_finite_step_approx2 y e
  filter_upwards [Metric.tendsto_nhds.1 (fin x' y' hx' hy') _ e] with i hi
  linarith [(dist_dist_dist_le (F i x) (F i y) (F i x') (F i y')).trans
    (add_le_add (hF i x x') (hF i y y')), dist_dist_dist_le x y x' y',
    dist_comm (dist x y) (dist x' y'),
    dist_triangle4 (dist (F i x) (F i y)) (dist (F i x') (F i y')) (dist x' y') (dist x y)]

section ValuationPreservingMaps
variable {L' : Type*} [CompleteValuedLattice L'] {ι : Type*} {l : Filter ι} (f : ι → L →o L')
  (hWitness : ∀ i a, val (f i a) = val a)
  (ht : ∀ i, f i ⊤ = ⊤) (lim : ∀ S T, Tendsto (fun i => val (f i S ⊓ f i T)) l (𝓝 (val (S ⊓ T))))
include lim

private theorem tendsto_gram_indicator_map_sub (S : L) {y : Filtration2 L} (hy : (range y.step).Finite) :
    Tendsto (fun i => pairing2 (indicator2 (f i S)) (map2 (f i) (hWitness i) (ht i) y) - pairing2 (indicator2 S) y) l (𝓝 0) := by
  refine (tendsto_scaled_step_integral hy (fun i T => val (f i S ⊓ f i T) - val (S ⊓ T))
    (fun i => by simp [map_bot_of_val_eq (f i) (hWitness i), CompleteValuedLattice.val_bot]) (fun i => by simp [ht i, hWitness i])
    (fun T => by simpa using (lim S T).sub_const (val (S ⊓ T)))).congr fun i => ?_
  rw [inner_indicator_eq_integral, inner_indicator_eq_integral,
    ← integral_sub (integrable_centered_val_inf_step _ _) (integrable_centered_val_inf_step _ _)]
  congr 1; ext a; simp only [step_map, hWitness i S]; ring

private theorem tendsto_gram_map_sub {x y : Filtration2 L} (hx : (range x.step).Finite)
    (hy : (range y.step).Finite) :
    Tendsto (fun i => pairing2 (map2 (f i) (hWitness i) (ht i) x) (map2 (f i) (hWitness i) (ht i) y) - pairing2 x y) l
      (𝓝 0) := by
  refine (tendsto_integral_sub_top_of_pointwise hx
    (fun i S => pairing2 (indicator2 (f i S)) (map2 (f i) (hWitness i) (ht i) y) - pairing2 (indicator2 S) y)
    (fun i => by simp [map_bot_of_val_eq (f i) (hWitness i), inner_indicator_eq_integral, CompleteValuedLattice.val_bot])
    (fun S => tendsto_gram_indicator_map_sub f hWitness ht lim S hy)).congr fun i => ?_
  rw [inner_eq_integral_centered_step (map2 _ _ _ x), inner_eq_integral_centered_step x y,
    ← integral_sub (integrable_centered_inner_step _ _) (integrable_centered_inner_step _ _)]
  congr 1; ext a; simp only [step_map, ht i, inner_indicator_top]; split_ifs <;> ring

theorem tendsto_gram_map (x y : Filtration2 L) :
    Tendsto (fun i => pairing2 (map2 (f i) (hWitness i) (ht i) x) (map2 (f i) (hWitness i) (ht i) y)) l
      (𝓝 (pairing2 x y)) := by
  have hn i z : norm2 (map2 (f i) (hWitness i) (ht i) z) = norm2 z :=
    (inner_le_map_and_norm_map (f i) (hWitness i) (ht i) z z).2
  have hd := tendsto_dist_of_finite_range_approx (F := fun i => map2 (f i) (hWitness i) (ht i))
    (fun i z w => by simpa using (lipschitz_map (f i) (hWitness i) (ht i)).dist_le_mul z w)
    (fun z w hz hw => by
      have h := (((tendsto_gram_map_sub f hWitness ht lim hz hw).const_mul 2).const_sub
        (dist z w ^ 2)).congr fun i => show _ = dist (map2 (f i) (hWitness i) (ht i) z)
          (map2 (f i) (hWitness i) (ht i) w) ^ 2 by simp only [MetricCone.pairing2, hn]; ring
      simpa [Real.sqrt_sq dist_nonneg] using h.sqrt) x y
  exact (((hd.pow 2).const_sub (norm2 x ^ 2 + norm2 y ^ 2)).div_const 2).congr fun i => by
    simp only [MetricCone.pairing2, hn]
end ValuationPreservingMaps

end Filtration2
end AuxiliaryTheory
