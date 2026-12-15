import RationalAbc.LocalEstimate.JointLimits

/-!
# Operations on limits of filtrations

Pairings and distances converge by testing the joint measure against
quadratic functions. The candidate limit of a sum has the right norm,
and its self-pairing is the sum of its pairings with each limiting
summand. This characterizes the sum in the metric cone.

For continuous monotone transforms of linear growth, test the squared
difference of the transformed first coordinate and the second. Its
integral is zero. The last lemmas treat compatible order maps that
preserve values and top and commute with the ultraproduct class maps.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Filter Topology MeasureTheory Set
open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open scoped NNReal ENNReal
noncomputable section
namespace RationalAbcReading.LocalGeometry.LinearSystems.FiltrationLimits
universe u
open LatticeFiltration

-- Project 11 · P.M96917 · lines 15–31
section One
variable {L : Type*} [CompleteValuedLattice L]

theorem integral_self_joint (x : LatticeFiltration L) {f : ℝ → ℝ} (hf : Continuous f) : ∫ a, f a ∂x.distribution = ∫ p, f p.1 ∂jointMeasure x x := by
  rw [← map_fst_jointMeasure x x, integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]

theorem growth_id : MonotoneLinearGrowth id := ⟨monotone_id, 1, fun a => by simp⟩

theorem growth_smul (t : ℝ≥0) : MonotoneLinearGrowth fun a => t * a :=
  ⟨monotone_id.const_mul t.coe_nonneg, t, fun a => by
    rw [abs_mul, NNReal.abs_eq]; exact mul_le_mul_of_nonneg_left (by linarith) t.coe_nonneg⟩

theorem growth_clamp (A : ℝ≥0) : MonotoneLinearGrowth fun a => max (-A) (min A a) :=
  ⟨monotone_const.max (monotone_const.min monotone_id), A, fun a => by
    have h : |max (-(A : ℝ)) (min A a)| ≤ A :=
      abs_le.2 ⟨le_max_left _ _, max_le (neg_le_self A.coe_nonneg) (min_le_left _ _)⟩
    nlinarith [mul_nonneg A.coe_nonneg (abs_nonneg a)]⟩

-- Project 11 · P.M96917 · lines 33–50
theorem dist_comp_sq {φ : ℝ → ℝ} (h : MonotoneLinearGrowth φ) (x y : LatticeFiltration L) :
    dist (comp φ h x) y ^ 2 = ∫ p, (φ p.1 - p.2) ^ 2 ∂jointMeasure x y := by
  have hm := h.mono.measurable
  conv_lhs => rw [← comp_id growth_id y]
  rw [dist_sq_eq_joint_integral, jointMeasure_comp, integral_map (by fun_prop) (by fun_prop)]
  rfl

theorem dist_translate_le (x : LatticeFiltration L) (c d : ℝ) : dist (x.translate c) (x.translate d) ≤ |c - d| * √(totalValue L) :=
  dist_le_of_le_shift (abs_nonneg _) (fun a => x.anti (by linarith [le_abs_self (c - d)]))
    fun a => x.anti (by linarith [neg_abs_le (c - d)])

theorem box_norm_sq_pairing (x y : LatticeFiltration L) : coneNorm (x ⊞₂ y) ^ 2 = coneInner (x ⊞₂ y) x + coneInner (x ⊞₂ y) y := by
  have h₁ := dist_self_box x y
  have h₂ := dist_self_box y x
  rw [box_comm y x] at h₂
  rw [coneInner, coneInner, dist_comm _ x, dist_comm _ y, h₁, h₂]
  ring
end One

-- Project 11 · P.M96917 · lines 52–63
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteValuedLattice (L i)] {N : Type u} [CompleteValuedLattice N]
  {U : CompleteValuedLattice.Ultraproduct 𝒰 L N} {x y : ∀ i, LatticeFiltration (L i)} {z w : LatticeFiltration N}

namespace IsLimit

theorem tendsto_integral (hx : IsLimit U x z) {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ a, |f a| ≤ C * (1 + a ^ 2)) :
    Tendsto (fun i => ∫ a, f a ∂(x i).distribution) 𝒰 (𝓝 (∫ a, f a ∂z.distribution)) := by
  have nonneg : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  simp only [integral_self_joint _ hf]
  exact hx.tendsto_joint_integral hx (hf.comp continuous_fst) (C := C) fun p =>
    (hC p.1).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) nonneg)

-- Project 11 · P.M96917 · lines 64–81
theorem tendsto_inner (hx : IsLimit U x z) (hy : IsLimit U y w) : Tendsto (fun i => coneInner (x i) (y i)) 𝒰 (𝓝 (coneInner z w)) := by
  simp only [coneInner_eq_integral]
  refine hx.tendsto_joint_integral hy (by fun_prop) (C := 1) fun p => abs_le.2 ⟨?_, ?_⟩
  · nlinarith [sq_nonneg (p.1 + p.2), sq_nonneg p.1, sq_nonneg p.2]
  · nlinarith [sq_nonneg (p.1 - p.2), sq_nonneg p.1, sq_nonneg p.2]

theorem tendsto_norm (hx : IsLimit U x z) : Tendsto (fun i => coneNorm (x i)) 𝒰 (𝓝 (coneNorm z)) := by
  simpa only [coneInner_self, Real.sqrt_sq (coneNorm_nonneg _)] using (hx.tendsto_inner hx).sqrt

theorem tendsto_dist (hx : IsLimit U x z) (hy : IsLimit U y w) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist z w)) := by
  simpa only [coneInner_self, ← dist_sq_eq, Real.sqrt_sq dist_nonneg] using
    (((hx.tendsto_inner hx).add (hy.tendsto_inner hy)).sub ((hx.tendsto_inner hy).const_mul 2)).sqrt

theorem tendsto_firstMoment (hx : IsLimit U x z) : Tendsto (fun i => (x i).firstMoment) 𝒰 (𝓝 z.firstMoment) :=
  hx.tendsto_integral continuous_id' (C := 1) fun a => by
    rw [← sq_abs a]; nlinarith [sq_nonneg (|a| - 1)]

-- Project 11 · P.M96917 · lines 82–93
theorem congr (hx : IsLimit U x z) (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : IsLimit U y z :=
  ⟨hx.tails.congr h, fun a => (hx.step a).trans <| iInf_congr fun b => iInf_congr fun _ =>
    U.cls_eq_of_eventuallyEq (h.mono fun i hi => by rw [hi])⟩

theorem of_pointwise (hx : UniformTails 𝒰 x) (h : ∀ a, pointwiseStep U x a = z.step a) : IsLimit U x z :=
  ⟨hx, fun a => by simp only [limitStep, h, ← z.left]⟩

theorem of_dist_zero (hx : IsLimit U x z) (h : Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 0)) : IsLimit U y z := by
  obtain ⟨w, hy⟩ := exists_limit U (x := y) <| UniformTails.of_approximation fun ε hε =>
    ⟨x, hx.tails, (h.eventually (ge_mem_nhds hε)).mono fun i hi => dist_comm (x i) _ ▸ hi⟩
  rwa [dist_eq_zero.1 (tendsto_nhds_unique (hx.tendsto_dist hy) h)]

-- Project 11 · P.M96917 · lines 94–108
theorem indicator (U : CompleteValuedLattice.Ultraproduct 𝒰 L N) (S : ∀ i, L i) : IsLimit U (fun i => indicatorFiltration (S i)) (indicatorFiltration (U.cls S)) := by
  refine of_pointwise (UniformTails.of_bounded (R := 1) (.of_forall fun i => ⟨fun a ha => step_indicator_of_nonpos _ (by linarith),
    fun a ha => step_indicator_of_one_lt _ ha⟩)) fun a => ?_
  simp only [pointwiseStep, step_indicator]
  split_ifs
  exacts [U.cls_top, rfl, U.cls_bot]

theorem const (U : CompleteValuedLattice.Ultraproduct 𝒰 L N) (c : ℝ) : IsLimit U (fun _ => const c) (const c) := by
  refine of_pointwise (UniformTails.of_bounded (R := |c|) (.of_forall fun i =>
    ⟨fun a ha => step_const_of_le (ha.trans (neg_abs_le c)),
      fun a ha => step_const_of_lt ((le_abs_self c).trans_lt ha)⟩)) fun a => ?_
  simp only [pointwiseStep, step_const]
  split_ifs
  exacts [U.cls_top, U.cls_bot]

-- Project 11 · P.M96917 · lines 109–120
theorem box (hx : IsLimit U x z) (hy : IsLimit U y w) : IsLimit U (fun i => x i ⊞₂ y i) (z ⊞₂ w) := by
  obtain ⟨v, hv⟩ := exists_limit U (hx.tails.box hy.tails)
  have norm : coneNorm v ^ 2 = coneNorm (z ⊞₂ w) ^ 2 := by
    refine tendsto_nhds_unique (hv.tendsto_norm.pow 2) ?_
    simp only [coneNorm_box_sq]
    exact ((hx.tendsto_norm.pow 2).add (hy.tendsto_norm.pow 2)).add ((hx.tendsto_inner hy).const_mul 2)
  have prod : coneNorm v ^ 2 = coneInner v z + coneInner v w := by
    refine tendsto_nhds_unique (hv.tendsto_norm.pow 2) ?_
    simp only [box_norm_sq_pairing]
    exact (hv.tendsto_inner hx).add (hv.tendsto_inner hy)
  rwa [← eq_box_of_coneNorm_le_of_coneInner ((sq_le_sq₀ (coneNorm_nonneg _) (coneNorm_nonneg _)).1 norm.le) (norm.symm.trans prod).le]

-- Project 11 · P.M96917 · lines 121–137
theorem comp (hx : IsLimit U x z) {φ : ℝ → ℝ} (h : MonotoneLinearGrowth φ) (hc : Continuous φ) :
    IsLimit U (fun i => (x i).comp φ h) (z.comp φ h) := by
  obtain ⟨v, hv⟩ := exists_limit U (hx.tails.comp h)
  obtain ⟨C, hC⟩ := h.linearGrowth
  have lim := hx.tendsto_joint_integral hv (f := fun p => (φ p.1 - p.2) ^ 2) (by fun_prop) (C := 4 * C ^ 2 + 2) fun p => by
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) (hC p.1) 2
    have h₂ : (1 + |p.1|) ^ 2 ≤ 2 * (1 + p.1 ^ 2) := by rw [← sq_abs p.1]; nlinarith [sq_nonneg (|p.1| - 1)]
    have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg C)
    rw [sq_abs, mul_pow] at h₁
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (φ p.1 + p.2), sq_nonneg p.1, mul_nonneg (sq_nonneg C) (sq_nonneg p.2)]
  simp only [← dist_comp_sq h, dist_self] at lim
  rwa [dist_eq_zero.1 ((sq_eq_sq₀ dist_nonneg le_rfl).1 (tendsto_nhds_unique lim tendsto_const_nhds))]

theorem truncate (hx : IsLimit U x z) (A : ℝ≥0) : IsLimit U (fun i => (x i).truncate A) (z.truncate A) := by
  simpa only [truncate_eq_comp A (growth_clamp A)] using hx.comp (growth_clamp A) (by fun_prop)

-- Project 11 · P.M96917 · lines 138–152
theorem smul (hx : IsLimit U x z) {t : I → ℝ≥0} {τ : ℝ≥0} (ht : Tendsto t 𝒰 (𝓝 τ)) :
    IsLimit U (fun i => t i • x i) (τ • z) := by
  have fixed : IsLimit U (fun i => τ • x i) (τ • z) := by
    simpa only [smul_eq_comp τ (growth_smul τ)] using hx.comp (growth_smul τ) (by fun_prop)
  refine fixed.of_dist_zero ?_
  simpa only [MetricCone.dist_smul_ray, sub_self, abs_zero, zero_mul, coneNorm] using
    ((NNReal.tendsto_coe.2 ht).const_sub (τ : ℝ)).abs.mul hx.tendsto_norm

theorem translate (hx : IsLimit U x z) {c : I → ℝ} {γ : ℝ} (hc : Tendsto c 𝒰 (𝓝 γ)) :
    IsLimit U (fun i => (x i).translate (c i)) (z.translate γ) := by
  have fixed : IsLimit U (fun i => (x i).translate γ) (z.translate γ) := by
    simpa only [box_const] using hx.box (const U γ)
  refine fixed.of_dist_zero (squeeze_zero (fun _ => dist_nonneg) (fun i => dist_translate_le _ _ _) ?_)
  simpa only [sub_self, abs_zero, zero_mul] using (hc.const_sub γ).abs.mul U.tendsto_totalValue.sqrt

-- Project 11 · P.M96917 · lines 153–170
theorem mapPreserving {L' : I → Type u} [∀ i, CompleteValuedLattice (L' i)] {N' : Type u} [CompleteValuedLattice N'] (U' : CompleteValuedLattice.Ultraproduct 𝒰 L' N')
    (f : ∀ i, L i →o L' i) (hv : ∀ i a, val (f i a) = val a) (ht : ∀ i, f i ⊤ = ⊤) (F : N →o N')
    (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤) (hF : ∀ a, F (U.cls a) = U'.cls fun i => f i (a i))
    (hx : IsLimit U x z) : IsLimit U' (fun i => mapPreserving (f i) (hv i) (ht i) (x i)) (mapPreserving F hV hT z) := by
  refine ⟨hx.tails.of_same_law (.of_forall fun i => distribution_mapPreserving _ _ _ _), fun a => ?_⟩
  have dir : Directed (· ≥ ·) fun b : Iio a => pointwiseStep U x b :=
    Antitone.directed_ge fun _ _ h => pointwiseStep_anti U x h
  rw [step_map, hx.step, limitStep, limitStep, iInf_subtype', iInf_subtype',
    CompleteValuedLattice.map_iInf_directed F.mono (C := 1) (fun a b _ => by rw [hV, hV, one_mul]) dir]
  exact iInf_congr fun b => hF _

theorem diagonal {L₀ : Type*} [CompleteValuedLattice L₀] (f : ∀ i, L₀ →o L i) (hv : ∀ i a, val (f i a) = val a)
    (ht : ∀ i, f i ⊤ = ⊤) (F : L₀ →o N) (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤)
    (hF : ∀ a, F a = U.cls fun i => f i a) (z : LatticeFiltration L₀) :
    IsLimit U (fun i => LatticeFiltration.mapPreserving (f i) (hv i) (ht i) z) (LatticeFiltration.mapPreserving F hV hT z) :=
  of_pointwise (UniformTails.of_constant_law (.of_forall fun _ => distribution_mapPreserving _ _ _ _)) fun _ => (hF _).symm

end IsLimit

end RationalAbcReading.LocalGeometry.LinearSystems.FiltrationLimits
