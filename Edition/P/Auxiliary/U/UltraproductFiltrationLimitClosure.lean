/- Reading edition
Shows that limits of filtrations along an ultraproduct of valued lattices are preserved
under box sums, admissible compositions, truncation, scaling, translation, eventual
equality, vanishing distance and compatible lattice maps.
-/

module

public import P.Auxiliary.U.UltraproductFiltrationConstruction
public import P.Auxiliary.F.FirstMomentIntegralFormula

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.Ultralimit3
universe u
open MetricCone Filtration2

section One
variable {L : Type*} [CompleteValuedLattice L]

theorem integral_eq_jointMeasure_fst (x : Filtration2 L) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ a, f a ∂x.extendedGroupLaw = ∫ p, f p.1 ∂jointMeasure x x := by
  rw [← Filtration2.map_fst_jointMeasure x x, integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]

theorem admissible_id : MonotoneWithLinearGrowth id :=
  ⟨monotone_id, 1, fun a => by simp⟩

theorem nonneg_scalar_mul (t : ℝ≥0) : MonotoneWithLinearGrowth fun a => t * a :=
  ⟨fun _ _ h => mul_le_mul_of_nonneg_left h t.2, t, fun a => by
    rw [abs_mul, NNReal.abs_eq]
    gcongr
    linarith⟩

theorem admissible_clamp (A : ℝ≥0) : MonotoneWithLinearGrowth fun a => max (-A) (min A a) :=
  ⟨fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h), A, fun a =>
    (abs_le.2 ⟨le_max_left _ _, max_le (by linarith [A.2]) (min_le_left _ _)⟩).trans
      (le_mul_of_one_le_right A.2 (by linarith [abs_nonneg a]))⟩

theorem dist_sq_comp_eq_integral {φ : ℝ → ℝ} (h : MonotoneWithLinearGrowth φ) (x y : Filtration2 L) :
    dist (comp φ h x) y ^ 2 = ∫ p, (φ p.1 - p.2) ^ 2 ∂jointMeasure x y := by
  have hφ : Measurable φ := h.mono.measurable
  have e := Filtration2.jointMeasure_comp φ id h admissible_id x y
  simp only [Filtration2.comp_id2, id_eq] at e
  rw [Filtration2.dist_sq_eq_integral_shiftOverlap, e, integral_map (by fun_prop) (by fun_prop)]

theorem dist_translate_le (x : Filtration2 L) (c d : ℝ) :
    dist (x.translate2 c) (x.translate2 d) ≤ |c - d| * √(mass2 L) := by
  refine Filtration2.dist_le_of_le_translate (abs_nonneg _) ?_ ?_ <;> intro a <;>
    simp only [Filtration2.step_translate] <;> apply x.anti <;>
    linarith [le_abs_self (c - d), neg_abs_le (c - d)]

theorem norm_sq_box_eq_gram_add (x y : Filtration2 L) : norm2 (x ⊞₂ y) ^ 2 = pairing2 (x ⊞₂ y) x + pairing2 (x ⊞₂ y) y := by
  have h1 := dist_sq_eq_norm_sq_sub_inner x (x ⊞₂ y)
  have h2 := dist_sq_eq_norm_sq_sub_inner y (y ⊞₂ x)
  rw [dist_self_box] at h1 h2
  rw [box_comm] at h2
  linarith [inner_comm (x ⊞₂ y) x, inner_comm (x ⊞₂ y) y]
end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteValuedLattice (L i)] {N : Type u} [CompleteValuedLattice N]
  {U : CompleteValuedLattice.UltraLimit 𝒰 L N} {x y : ∀ i, Filtration2 (L i)} {z w : Filtration2 N}

namespace isUltraproductFiltration

theorem tendsto_integral_distribution (hx : isUltraproductFiltration U x z) {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ a, |f a| ≤ C * (1 + a ^ 2)) :
    Tendsto (fun i => ∫ a, f a ∂(x i).extendedGroupLaw) 𝒰 (𝓝 (∫ a, f a ∂z.extendedGroupLaw)) := by
  simp only [integral_eq_jointMeasure_fst _ hf]
  exact hx.tendsto_integral_jointMeasure hx (f := fun p => f p.1) (hf.comp continuous_fst) (C := C) fun p => by
    nlinarith [hC p.1, (abs_nonneg _).trans (hC 0), sq_nonneg p.2]

theorem tendsto_scaled_inner (hx : isUltraproductFiltration U x z) (hy : isUltraproductFiltration U y w) :
    Tendsto (fun i => pairing2 (x i) (y i)) 𝒰 (𝓝 (pairing2 z w)) := by
  simp only [Filtration2.inner_eq_integral_mul]
  exact hx.tendsto_integral_jointMeasure hy (f := fun p => p.1 * p.2) (by fun_prop) (C := 1) fun p => by
    rw [abs_mul]; nlinarith [abs_mul_abs_self p.1, abs_mul_abs_self p.2, sq_nonneg (|p.1| - |p.2|)]

theorem tendsto_scaled_norm (hx : isUltraproductFiltration U x z) : Tendsto (fun i => norm2 (x i)) 𝒰 (𝓝 (norm2 z)) := by
  simpa only [inner_self, Real.sqrt_sq (normOf_nonneg _)] using (hx.tendsto_scaled_inner hx).sqrt

theorem tendsto_dist_ultraproduct (hx : isUltraproductFiltration U x z) (hy : isUltraproductFiltration U y w) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist z w)) := by
  simpa only [← dist_sq_eq_norm_sq_sub_inner, Real.sqrt_sq dist_nonneg] using (((hx.tendsto_scaled_norm.pow 2).add
    (hy.tendsto_scaled_norm.pow 2)).sub ((hx.tendsto_scaled_inner hy).const_mul 2)).sqrt

theorem tendsto_degree_ultraproduct (hx : isUltraproductFiltration U x z) : Tendsto (fun i => (x i).mean2) 𝒰 (𝓝 z.mean2) := by
  simp only [Filtration2.mean2]
  exact hx.tendsto_integral_distribution (f := fun a => a) continuous_id (C := 1) fun a => by
    nlinarith [abs_mul_abs_self a, sq_nonneg (|a| - 1)]

theorem congr (hx : isUltraproductFiltration U x z) (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : isUltraproductFiltration U y z := by
  have hc : forwardStep U x = forwardStep U y :=
    funext fun b => U.class_eq_of_eventually_eq (h.mono fun i hi => congrArg (·.step b) hi)
  exact ⟨hx.uniformlyApproximable.congr h, fun a => by rw [hx.step a, leftLimitStep, leftLimitStep, hc]⟩

theorem of_step_eq (hx : uniformlyApproximableAlong 𝒰 x) (h : ∀ a, forwardStep U x a = z.step a) : isUltraproductFiltration U x z :=
  ⟨hx, fun a => by rw [z.left a, leftLimitStep]; simp only [h]⟩

theorem of_dist_le3 (hx : isUltraproductFiltration U x z) (h : Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 0)) :
    isUltraproductFiltration U y z := by
  have hy : uniformlyApproximableAlong 𝒰 y := uniformlyApproximableAlong.of_uniform_approx fun ε hε =>
    ⟨x, hx.uniformlyApproximable, (h.eventually (ge_mem_nhds hε)).mono fun i hi => by rwa [dist_comm]⟩
  obtain ⟨v, hWitness⟩ := exists_ultraproduct_filtration U hy
  have e : dist z v = 0 := tendsto_nhds_unique (hx.tendsto_dist_ultraproduct hWitness) h
  rwa [dist_eq_zero.1 e]

theorem indicator2 (U : CompleteValuedLattice.UltraLimit 𝒰 L N) (S : ∀ i, L i) :
    isUltraproductFiltration U (fun i => indicator2 (S i)) (indicator2 (U.cls S)) := by
  refine of_step_eq (uniformlyApproximableAlong.of_bounded (R := 1) (.of_forall fun i => ?_)) fun a => ?_
  · refine bounded_of_const_bounds ?_ ?_ <;> intro a <;> simp only [Filtration2.step_const, Filtration2.step_indicator] <;>
      split_ifs <;> simp <;> linarith
  simp only [forwardStep, Filtration2.step_indicator]
  split_ifs <;> first | exact U.class_top | exact U.class_bot | rfl

theorem const (U : CompleteValuedLattice.UltraLimit 𝒰 L N) (c : ℝ) : isUltraproductFiltration U (fun _ => const c) (const c) := by
  refine of_step_eq (uniformlyApproximableAlong.of_bounded (R := |c|) (.of_forall fun i => ?_)) fun a => ?_
  · refine bounded_of_const_bounds ?_ ?_ <;> intro a <;> simp only [Filtration2.step_const] <;> split_ifs <;>
      simp <;> linarith [neg_abs_le c, le_abs_self c]
  simp only [forwardStep, Filtration2.step_const]
  split_ifs <;> first | exact U.class_top | exact U.class_bot

theorem box (hx : isUltraproductFiltration U x z) (hy : isUltraproductFiltration U y w) : isUltraproductFiltration U (fun i => x i ⊞₂ y i) (z ⊞₂ w) := by
  obtain ⟨v, hWitness⟩ := exists_ultraproduct_filtration U (hx.uniformlyApproximable.box hy.uniformlyApproximable)
  have e1 : norm2 v ^ 2 = norm2 (z ⊞₂ w) ^ 2 := tendsto_nhds_unique (hWitness.tendsto_scaled_norm.pow 2) (by
    simpa only [normOf_box_sq] using
      ((hx.tendsto_scaled_norm.pow 2).add (hy.tendsto_scaled_norm.pow 2)).add ((hx.tendsto_scaled_inner hy).const_mul 2))
  have e2 : pairing2 v z + pairing2 v w = norm2 v ^ 2 :=
    tendsto_nhds_unique ((hWitness.tendsto_scaled_inner hx).add (hWitness.tendsto_scaled_inner hy))
      (Tendsto.congr (fun i => norm_sq_box_eq_gram_add (x i) (y i)) (hWitness.tendsto_scaled_norm.pow 2))
  have hn := (pow_left_inj₀ (normOf_nonneg v) (normOf_nonneg _) two_ne_zero).1 e1
  exact (eq_add_of_norm_le hn.le (e1.symm.trans e2.symm).le) ▸ hWitness

theorem comp (hx : isUltraproductFiltration U x z) {φ : ℝ → ℝ} (h : MonotoneWithLinearGrowth φ) (hc : Continuous φ) :
    isUltraproductFiltration U (fun i => (x i).comp φ h) (z.comp φ h) := by
  obtain ⟨v, hWitness⟩ := exists_ultraproduct_filtration U (hx.uniformlyApproximable.comp h)
  obtain ⟨K, hK⟩ := h.linear_growth
  have hb : ∀ p : ℝ × ℝ, |(φ p.1 - p.2) ^ 2| ≤ (4 * K ^ 2 + 2) * (1 + p.1 ^ 2 + p.2 ^ 2) :=
      fun p => by
    have := sq_le_sq' (abs_le.1 (hK p.1)).1 (abs_le.1 (hK p.1)).2
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (φ p.1 + p.2), mul_nonneg (sq_nonneg K) (sq_nonneg (|p.1| - 1)),
      abs_mul_abs_self p.1, mul_nonneg (sq_nonneg K) (sq_nonneg p.2), sq_nonneg p.1]
  have lim := hx.tendsto_integral_jointMeasure hWitness (f := fun p => (φ p.1 - p.2) ^ 2) (by fun_prop) hb
  simp only [← dist_sq_comp_eq_integral h, dist_self] at lim
  have e : dist (z.comp φ h) v ^ 2 = 0 ^ 2 := tendsto_nhds_unique lim tendsto_const_nhds
  rwa [dist_eq_zero.1 ((pow_left_inj₀ dist_nonneg le_rfl two_ne_zero).1 e)]

theorem truncate2 (hx : isUltraproductFiltration U x z) (A : ℝ≥0) : isUltraproductFiltration U (fun i => (x i).truncate2 A) (z.truncate2 A) := by
  simp only [Filtration2.truncate_eq_comp A (admissible_clamp A)]
  exact hx.comp (admissible_clamp A) (by fun_prop)

theorem smul (hx : isUltraproductFiltration U x z) {t : I → ℝ≥0} {τ : ℝ≥0} (ht : Tendsto t 𝒰 (𝓝 τ)) :
    isUltraproductFiltration U (fun i => t i • x i) (τ • z) := by
  have h1 : isUltraproductFiltration U (fun i => τ • x i) (τ • z) := by
    simp only [Filtration2.smul_eq_comp τ (nonneg_scalar_mul τ)]
    exact hx.comp (nonneg_scalar_mul τ) (by fun_prop)
  refine h1.of_dist_le3 ?_
  have e : ∀ i, dist (τ • x i) (t i • x i) = |(τ : ℝ) - t i| * norm2 (x i) :=
    fun i => MetricCone.dist_scale _ _ _
  simp only [e]
  simpa using
    ((tendsto_const_nhds (x := (τ : ℝ))).sub (NNReal.tendsto_coe.2 ht)).abs.mul hx.tendsto_scaled_norm

theorem translate2 (hx : isUltraproductFiltration U x z) {c : I → ℝ} {γ : ℝ} (hc : Tendsto c 𝒰 (𝓝 γ)) :
    isUltraproductFiltration U (fun i => (x i).translate2 (c i)) (z.translate2 γ) := by
  have h1 : isUltraproductFiltration U (fun i => (x i).translate2 γ) (z.translate2 γ) := by
    simpa only [Filtration2.box_const] using hx.box (isUltraproductFiltration.const U γ)
  refine h1.of_dist_le3
    (squeeze_zero (fun i => dist_nonneg) (fun i => dist_translate_le (x i) γ (c i)) ?_)
  simpa using ((tendsto_const_nhds (x := γ)).sub hc).abs.mul U.tendsto_mass.sqrt

private theorem of_step_le_of_tendsto_first_moment {M : I → Type u} [∀ i, CompleteValuedLattice (M i)] {N' : Type u} [CompleteValuedLattice N']
    {U' : CompleteValuedLattice.UltraLimit 𝒰 M N'} {x' : ∀ i, Filtration2 (M i)} {u v : Filtration2 N'} (hWitness : isUltraproductFiltration U' x' v)
    (hm : Tendsto (fun i => (x' i).mean2) 𝒰 (𝓝 u.mean2)) (hle : ∀ a, u.step a ≤ v.step a) :
    isUltraproductFiltration U' x' u := by
  have hLimitComparison := distribution_eq_of_step_le_of_moment_ge hle (tendsto_nhds_unique hWitness.tendsto_degree_ultraproduct hm).le
  exact Filtration2.ext (funext fun a => eq_of_le_of_not_lt (hle a) fun hlt =>
    (ValuedLattice.strict hlt).ne (by rw [← Filtration2.distribution_Ici, ← Filtration2.distribution_Ici, hLimitComparison])) ▸ hWitness

theorem map2 {L' : I → Type u} [∀ i, CompleteValuedLattice (L' i)] {N' : Type u} [CompleteValuedLattice N']
    (U' : CompleteValuedLattice.UltraLimit 𝒰 L' N')
    (f : ∀ i, L i →o L' i) (hWitness : ∀ i a, val (f i a) = val a) (ht : ∀ i, f i ⊤ = ⊤) (F : N →o N')
    (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤) (hF : ∀ a, F (U.cls a) = U'.cls fun i => f i (a i))
    (hx : isUltraproductFiltration U x z) :
    isUltraproductFiltration U' (fun i => map2 (f i) (hWitness i) (ht i) (x i)) (map2 F hV hT z) := by
  obtain ⟨v, hUltra3⟩ :=
    exists_ultraproduct_filtration U' (hx.uniformlyApproximable.of_eventually_measure_eq (Eventually.of_forall fun i => Filtration2.distribution_map _ _ _ _))
  refine hUltra3.of_step_le_of_tendsto_first_moment (by simpa only [Filtration2.degree_map2] using hx.tendsto_degree_ultraproduct) fun a => ?_
  rw [Filtration2.step_map, hUltra3.step a, hx.step a, leftLimitStep]
  exact le_iInf₂ fun b hb => (F.monotone (leftLimitStep_le_forwardStep U x hb)).trans_eq (hF _)

theorem map_of_pointwise_ultraproduct {L₀ : Type*} [CompleteValuedLattice L₀] (f : ∀ i, L₀ →o L i) (hWitness : ∀ i a, val (f i a) = val a)
    (ht : ∀ i, f i ⊤ = ⊤) (F : L₀ →o N) (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤)
    (hF : ∀ a, F a = U.cls fun i => f i a) (z : Filtration2 L₀) :
    isUltraproductFiltration U (fun i => Filtration2.map2 (f i) (hWitness i) (ht i) z) (Filtration2.map2 F hV hT z) := by
  obtain ⟨v, hUltra3⟩ := exists_ultraproduct_filtration U (uniformlyApproximableAlong.of_eventually_const_measure (μ := z.extendedGroupLaw)
    (Eventually.of_forall fun i => Filtration2.distribution_map (f i) (hWitness i) (ht i) z))
  refine hUltra3.of_step_le_of_tendsto_first_moment (by simp only [Filtration2.degree_map2]; exact tendsto_const_nhds) fun a => ?_
  rw [Filtration2.step_map, hUltra3.step a, leftLimitStep]
  exact le_iInf₂ fun b hb => (F.monotone (z.anti (le_of_lt hb))).trans_eq (hF _)

end isUltraproductFiltration
end AuxiliaryTheory.Ultralimit3
