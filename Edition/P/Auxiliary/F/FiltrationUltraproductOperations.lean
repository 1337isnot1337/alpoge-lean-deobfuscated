/- Reading edition
Shows convergence of pairings, distances, first moments, and continuous quadratic-growth
integrals for ultraproduct filtrations, and closure under box sum, continuous admissible
composition, convergent scaling, shift, and valuation-preserving limit maps.
-/

module

public import P.Auxiliary.F.FiltrationUltraproductConstruction
public import P.Auxiliary.F.FiltrationFirstMomentIntegrals

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.FiltrationUltraproduct
universe u
open MetricCone Filtration2

section One
variable {L : Type*} [CompleteValuedLattice L]

theorem integral_eq_jointMeasure_fst (x : Filtration2 L) {f : ℝ → ℝ} (hf : Continuous f) : ∫ a, f a ∂x.marginalMeasure = ∫ p, f p.1 ∂jointMeasure x x := by
  rw [← map_fst_jointMeasure x x, integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]

theorem admissible_id : MonotoneWithLinearGrowth id := ⟨monotone_id, 1, fun a => by simp⟩

theorem admissible_mul_left (t : ℝ≥0) : MonotoneWithLinearGrowth fun a => t * a :=
  ⟨monotone_id.const_mul t.coe_nonneg, t, fun a => by
    rw [abs_mul, NNReal.abs_eq]; exact mul_le_mul_of_nonneg_left (by linarith) t.coe_nonneg⟩

theorem admissible_clamp (A : ℝ≥0) : MonotoneWithLinearGrowth fun a => max (-A) (min A a) :=
  ⟨monotone_const.max (monotone_const.min monotone_id), A, fun a => by
    have h : |max (-(A : ℝ)) (min A a)| ≤ A :=
      abs_le.2 ⟨le_max_left _ _, max_le (neg_le_self A.coe_nonneg) (min_le_left _ _)⟩
    nlinarith [mul_nonneg A.coe_nonneg (abs_nonneg a)]⟩

theorem dist_sq_comp_eq_integral {φ : ℝ → ℝ} (h : MonotoneWithLinearGrowth φ) (x y : Filtration2 L) :
    dist (comp φ h x) y ^ 2 = ∫ p, (φ p.1 - p.2) ^ 2 ∂jointMeasure x y := by
  have hm := h.mono.measurable
  conv_lhs => rw [← comp_id2 admissible_id y]
  rw [dist_sq_eq_integral_sq_sub, jointMeasure_comp, integral_map (by fun_prop) (by fun_prop)]
  rfl

theorem dist_translate_le (x : Filtration2 L) (c d : ℝ) : dist (x.translate2 c) (x.translate2 d) ≤ |c - d| * √(mass2 L) :=
  dist_le_of_le_translate (abs_nonneg _) (fun a => x.anti (by linarith [le_abs_self (c - d)]))
    fun a => x.anti (by linarith [neg_abs_le (c - d)])

theorem norm_sq_box_eq_gram_add (x y : Filtration2 L) : norm2 (x ⊞₂ y) ^ 2 = pairing2 (x ⊞₂ y) x + pairing2 (x ⊞₂ y) y := by
  have h₁ := dist_self_box x y
  have h₂ := dist_self_box y x
  rw [box_comm y x] at h₂
  rw [pairing2, pairing2, dist_comm _ x, dist_comm _ y, h₁, h₂]
  ring
end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteValuedLattice (L i)] {N : Type u} [CompleteValuedLattice N]
  {U : CompleteValuedLattice.UltraLimit 𝒰 L N} {x y : ∀ i, Filtration2 (L i)} {z w : Filtration2 N}

namespace isUltraproductFiltration

theorem tendsto_integral_distribution (hx : isUltraproductFiltration U x z) {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ a, |f a| ≤ C * (1 + a ^ 2)) :
    Tendsto (fun i => ∫ a, f a ∂(x i).marginalMeasure) 𝒰 (𝓝 (∫ a, f a ∂z.marginalMeasure)) := by
  have hCNonneg : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  simp only [integral_eq_jointMeasure_fst _ hf]
  exact hx.tendsto_integral_jointMeasure hx (hf.comp continuous_fst) (C := C) fun p =>
    (hC p.1).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hCNonneg)

theorem tendsto_scaled_inner (hx : isUltraproductFiltration U x z) (hy : isUltraproductFiltration U y w) : Tendsto (fun i => pairing2 (x i) (y i)) 𝒰 (𝓝 (pairing2 z w)) := by
  simp only [inner_eq_integral_mul]
  refine hx.tendsto_integral_jointMeasure hy (by fun_prop) (C := 1) fun p => abs_le.2 ⟨?_, ?_⟩
  · nlinarith [sq_nonneg (p.1 + p.2), sq_nonneg p.1, sq_nonneg p.2]
  · nlinarith [sq_nonneg (p.1 - p.2), sq_nonneg p.1, sq_nonneg p.2]

theorem tendsto_scaled_norm (hx : isUltraproductFiltration U x z) : Tendsto (fun i => norm2 (x i)) 𝒰 (𝓝 (norm2 z)) := by
  simpa only [inner_self, Real.sqrt_sq (normOf_nonneg _)] using (hx.tendsto_scaled_inner hx).sqrt

theorem tendsto_dist_ultraproduct (hx : isUltraproductFiltration U x z) (hy : isUltraproductFiltration U y w) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist z w)) := by
  simpa only [inner_self, ← dist_sq_eq_norm_sq_sub_inner, Real.sqrt_sq dist_nonneg] using
    (((hx.tendsto_scaled_inner hx).add (hy.tendsto_scaled_inner hy)).sub ((hx.tendsto_scaled_inner hy).const_mul 2)).sqrt

theorem tendsto_firstMoment_ultraproduct (hx : isUltraproductFiltration U x z) : Tendsto (fun i => (x i).firstMoment) 𝒰 (𝓝 z.firstMoment) :=
  hx.tendsto_integral_distribution continuous_id' (C := 1) fun a => by
    rw [← sq_abs a]; nlinarith [sq_nonneg (|a| - 1)]

theorem congr (hx : isUltraproductFiltration U x z) (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : isUltraproductFiltration U y z :=
  ⟨hx.uniformlyApproximable.congr h, fun a => (hx.step a).trans <| iInf_congr fun b => iInf_congr fun _ =>
    U.class_eq_of_eventually_eq (h.mono fun i hi => by rw [hi])⟩

theorem of_step_eq (hx : uniformlyApproximableAlong 𝒰 x) (h : ∀ a, forwardStep U x a = z.step a) : isUltraproductFiltration U x z :=
  ⟨hx, fun a => by simp only [leftLimitStep, h, ← z.left]⟩

theorem of_dist_tendsto_zero (hx : isUltraproductFiltration U x z) (h : Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 0)) : isUltraproductFiltration U y z := by
  obtain ⟨w, hy⟩ := exists_ultraproduct_filtration U (x := y) <| uniformlyApproximableAlong.of_uniform_approx fun ε hε =>
    ⟨x, hx.uniformlyApproximable, (h.eventually (ge_mem_nhds hε)).mono fun i hi => dist_comm (x i) _ ▸ hi⟩
  rwa [dist_eq_zero.1 (tendsto_nhds_unique (hx.tendsto_dist_ultraproduct hy) h)]

theorem indicator2 (U : CompleteValuedLattice.UltraLimit 𝒰 L N) (S : ∀ i, L i) : isUltraproductFiltration U (fun i => indicator2 (S i)) (indicator2 (U.cls S)) := by
  refine of_step_eq (uniformlyApproximableAlong.of_bounded (R := 1) (.of_forall fun i => ⟨fun a ha => step_indicator_of_nonpos _ (by linarith),
    fun a ha => step_indicator_of_one_lt _ ha⟩)) fun a => ?_
  simp only [forwardStep, step_indicator]
  split_ifs
  exacts [U.class_top, rfl, U.class_bot]

theorem const (U : CompleteValuedLattice.UltraLimit 𝒰 L N) (c : ℝ) : isUltraproductFiltration U (fun _ => const c) (const c) := by
  refine of_step_eq (uniformlyApproximableAlong.of_bounded (R := |c|) (.of_forall fun i =>
    ⟨fun a ha => step_const_of_le (ha.trans (neg_abs_le c)),
      fun a ha => step_const_of_lt ((le_abs_self c).trans_lt ha)⟩)) fun a => ?_
  simp only [forwardStep, step_const]
  split_ifs
  exacts [U.class_top, U.class_bot]

theorem box (hx : isUltraproductFiltration U x z) (hy : isUltraproductFiltration U y w) : isUltraproductFiltration U (fun i => x i ⊞₂ y i) (z ⊞₂ w) := by
  obtain ⟨v, hWitness⟩ := exists_ultraproduct_filtration U (hx.uniformlyApproximable.box hy.uniformlyApproximable)
  have norm : norm2 v ^ 2 = norm2 (z ⊞₂ w) ^ 2 := by
    refine tendsto_nhds_unique (hWitness.tendsto_scaled_norm.pow 2) ?_
    simp only [normOf_box_sq]
    exact ((hx.tendsto_scaled_norm.pow 2).add (hy.tendsto_scaled_norm.pow 2)).add ((hx.tendsto_scaled_inner hy).const_mul 2)
  have prod : norm2 v ^ 2 = pairing2 v z + pairing2 v w := by
    refine tendsto_nhds_unique (hWitness.tendsto_scaled_norm.pow 2) ?_
    simp only [norm_sq_box_eq_gram_add]
    exact (hWitness.tendsto_scaled_inner hx).add (hWitness.tendsto_scaled_inner hy)
  rwa [← eq_add_of_norm_le ((sq_le_sq₀ (normOf_nonneg _) (normOf_nonneg _)).1 norm.le) (norm.symm.trans prod).le]

theorem comp (hx : isUltraproductFiltration U x z) {φ : ℝ → ℝ} (h : MonotoneWithLinearGrowth φ) (hc : Continuous φ) :
    isUltraproductFiltration U (fun i => (x i).comp φ h) (z.comp φ h) := by
  obtain ⟨v, hWitness⟩ := exists_ultraproduct_filtration U (hx.uniformlyApproximable.comp h)
  obtain ⟨C, hC⟩ := h.linear_growth
  have lim := hx.tendsto_integral_jointMeasure hWitness (f := fun p => (φ p.1 - p.2) ^ 2) (by fun_prop) (C := 4 * C ^ 2 + 2) fun p => by
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) (hC p.1) 2
    have h₂ : (1 + |p.1|) ^ 2 ≤ 2 * (1 + p.1 ^ 2) := by rw [← sq_abs p.1]; nlinarith [sq_nonneg (|p.1| - 1)]
    have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg C)
    rw [sq_abs, mul_pow] at h₁
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (φ p.1 + p.2), sq_nonneg p.1, mul_nonneg (sq_nonneg C) (sq_nonneg p.2)]
  simp only [← dist_sq_comp_eq_integral h, dist_self] at lim
  rwa [dist_eq_zero.1 ((sq_eq_sq₀ dist_nonneg le_rfl).1 (tendsto_nhds_unique lim tendsto_const_nhds))]

theorem truncate2 (hx : isUltraproductFiltration U x z) (A : ℝ≥0) : isUltraproductFiltration U (fun i => (x i).truncate2 A) (z.truncate2 A) := by
  simpa only [truncate_eq_comp A (admissible_clamp A)] using hx.comp (admissible_clamp A) (by fun_prop)

theorem smul (hx : isUltraproductFiltration U x z) {t : I → ℝ≥0} {τ : ℝ≥0} (ht : Tendsto t 𝒰 (𝓝 τ)) :
    isUltraproductFiltration U (fun i => t i • x i) (τ • z) := by
  have fixed : isUltraproductFiltration U (fun i => τ • x i) (τ • z) := by
    simpa only [smul_eq_comp τ (admissible_mul_left τ)] using hx.comp (admissible_mul_left τ) (by fun_prop)
  refine fixed.of_dist_tendsto_zero ?_
  simpa only [MetricCone.dist_scale, sub_self, abs_zero, zero_mul, norm2] using
    ((NNReal.tendsto_coe.2 ht).const_sub (τ : ℝ)).abs.mul hx.tendsto_scaled_norm

theorem translate2 (hx : isUltraproductFiltration U x z) {c : I → ℝ} {γ : ℝ} (hc : Tendsto c 𝒰 (𝓝 γ)) :
    isUltraproductFiltration U (fun i => (x i).translate2 (c i)) (z.translate2 γ) := by
  have fixed : isUltraproductFiltration U (fun i => (x i).translate2 γ) (z.translate2 γ) := by
    simpa only [box_const] using hx.box (const U γ)
  refine fixed.of_dist_tendsto_zero (squeeze_zero (fun _ => dist_nonneg) (fun i => dist_translate_le _ _ _) ?_)
  simpa only [sub_self, abs_zero, zero_mul] using (hc.const_sub γ).abs.mul U.tendsto_mass.sqrt

theorem map2 {L' : I → Type u} [∀ i, CompleteValuedLattice (L' i)] {N' : Type u} [CompleteValuedLattice N'] (U' : CompleteValuedLattice.UltraLimit 𝒰 L' N')
    (f : ∀ i, L i →o L' i) (hval : ∀ i a, val (f i a) = val a) (ht : ∀ i, f i ⊤ = ⊤) (F : N →o N')
    (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤) (hF : ∀ a, F (U.cls a) = U'.cls fun i => f i (a i))
    (hx : isUltraproductFiltration U x z) : isUltraproductFiltration U' (fun i => map2 (f i) (hval i) (ht i) (x i)) (map2 F hV hT z) := by
  refine ⟨hx.uniformlyApproximable.of_eventually_measure_eq (.of_forall fun i => distribution_map _ _ _ _), fun a => ?_⟩
  have dir : Directed (· ≥ ·) fun b : Iio a => forwardStep U x b :=
    Antitone.directed_ge fun _ _ h => antitone_forwardStep U x h
  rw [step_map, hx.step, leftLimitStep, leftLimitStep, iInf_subtype', iInf_subtype',
    CompleteValuedLattice.map_iInf_directed F.mono (C := 1) (fun a b _ => by rw [hV, hV, one_mul]) dir]
  exact iInf_congr fun b => hF _

theorem transfer5 {L₀ : Type*} [CompleteValuedLattice L₀] (f : ∀ i, L₀ →o L i) (hval : ∀ i a, val (f i a) = val a)
    (ht : ∀ i, f i ⊤ = ⊤) (F : L₀ →o N) (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤)
    (hF : ∀ a, F a = U.cls fun i => f i a) (z : Filtration2 L₀) :
    isUltraproductFiltration U (fun i => Filtration2.map2 (f i) (hval i) (ht i) z) (Filtration2.map2 F hV hT z) :=
  of_step_eq (uniformlyApproximableAlong.of_eventually_const_measure (.of_forall fun _ => distribution_map _ _ _ _)) fun _ => (hF _).symm

end isUltraproductFiltration
end AuxiliaryTheory.FiltrationUltraproduct
