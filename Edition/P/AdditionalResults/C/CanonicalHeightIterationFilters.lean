/- Reading edition
Develops canonical log-heights for homogeneous polynomial maps, showing scaling
invariance, nonnegativity and multiplication by dᵏ under iteration, and relates iterated
substitution, homogeneous ideals and affine slices X_o = 1.
-/

import P.AdditionalResults.V.VolumeFiberMeasureAndInterpolationLemmas
import P.AdditionalResults.D.DenseSmallAndPreperiodicPoints
import P.AdditionalResults.A.AdmissibleWeightsAndEquilibriumMeasures
import P.AdditionalResults.P.PolynomialGrowthAndNormalization

set_option autoImplicit false
noncomputable section
namespace Bound2.HeightIterates
open MvPolynomial MeasureTheory Filter Topology Bound2.A BoundContext
open scoped ENNReal BoundedContinuousFunction

theorem exists_level_measure (r : ℕ) : ∃ (ν : Measure (Fin r → ℂ)) (c : ℝ), LevelFunction ν c := by
  let S : Set (Fin r → ℂ) := Set.univ.pi fun _ => {t | 1 < ‖t‖ ∧ ‖t‖ < 2}
  have o : IsOpen S := isOpen_set_pi Set.finite_univ fun _ _ =>
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have b : volume S ≠ ⊤ := ((measure_mono fun t h => mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_two).2
    fun i => (h i trivial).2.le)).trans_lt (measure_closedBall_lt_top (x := 0) (r := 2))).ne
  have n : volume S ≠ 0 := (o.measure_pos _ ⟨fun _ => 3 / 2, fun _ _ => by norm_num⟩).ne'
  have pr := ProbabilityTheory.cond_isProbabilityMeasure_of_finite n b
  refine ⟨ProbabilityTheory.cond volume S, r, pr, ProbabilityTheory.cond_absolutelyContinuous, fun θ h => ?_, ?_, Nat.cast_nonneg _⟩
  · have m : MeasurePreserving (θ * ·) volume volume := volume_preserving_pi fun i =>
      (rotation ⟨θ i, mem_sphere_zero_iff_norm.2 (h i)⟩).measurePreserving
    have e : (θ * ·) ⁻¹' S = S := by ext t; simp [S, h]
    have := (m.restrict_preimage o.measurableSet).map_eq
    rw [e] at this
    rw [ProbabilityTheory.cond, Measure.map_smul, this]
    exact m.measurable.aemeasurable
  · refine (lintegral_mono_ae (g := fun _ => .ofReal r) ?_).trans (by simp)
    filter_upwards [ProbabilityTheory.ae_cond_mem o.measurableSet] with t ht
    refine ENNReal.ofReal_le_ofReal ((Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp))
    have := ht i trivial
    rw [abs_of_nonneg (Real.log_nonneg this.1.le)]
    exact (Real.log_le_sub_one_of_pos (by linarith [this.1])).trans (by linarith [this.2])

variable {ι : Type}
theorem eval_smul_of_homogeneous38 {P : Place2 ι} {m : ℕ} (h : P.IsHomogeneous m) (c : ℂ) (x : ι → ℂ) : eval (c • x) P = c ^ m * eval x P := by
  have := NoetherNormalizationBounds.hom h c x
  rwa [mul_comm, show (fun i => x i * c) = c • x from funext fun i => mul_comm _ _] at this
theorem small {d : ℕ} (hd : 2 ≤ d) {a c : ℝ} (h : ∀ l, (d : ℝ) ^ l * a ≤ c) : a ≤ 0 := le_of_not_gt fun a0 => by
  obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt (c / a) (show (1 : ℝ) < d by exact_mod_cast hd)
  exact (h l).not_gt ((div_lt_iff₀ a0).1 hl)

section cn
variable {d : ℕ} (A : HeightStructureWithFiniteness) (C : HomogeneousConeEndomorphism d) {x : C.κ → ℂ}
theorem iterate_mem_zeroLocus_ne_zero (m : x ∈ zeroLocus6 C.J) (n : x ≠ 0) (l : ℕ) : (ev C.F)^[l] x ∈ zeroLocus6 C.J ∧ (ev C.F)^[l] x ≠ 0 := by
  induction l with
  | zero => exact ⟨m, n⟩
  | succ l h => rw [Function.iterate_succ_apply']; exact ⟨C.maps h.1, fun z => h.2 (C.nz _ h.1 z)⟩
theorem iterate_ev_smul (c : ℂ) (l : ℕ) : (ev C.F)^[l] (c • x) = c ^ d ^ l • (ev C.F)^[l] x := by
  induction l with
  | zero => simp
  | succ l h =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h, pow_succ d, pow_mul]
    exact funext fun k => eval_smul_of_homogeneous38 (C.hom k) (c ^ d ^ l) ((ev C.F)^[l] x)
theorem logHeight_smul_eq (h0 : HeightBasicProperties) (m : x ∈ zeroLocus6 C.J) (n : x ≠ 0) {c : ℂ} (c0 : c ≠ 0) : logHeight2 A C (c • x) = logHeight2 A C x := by
  unfold logHeight2
  congr 1
  funext l
  rw [iterate_ev_smul, (h0 A.toHeightStructure _ Unit _ (iterate_mem_zeroLocus_ne_zero C m n l).2).2.2.1 _ (pow_ne_zero _ c0)]
theorem logHeight_nonneg2 (h0 : HeightBasicProperties) (h : CanonicalHeightAndIterateProperties) (hd : 2 ≤ d) (m : x ∈ zeroLocus6 C.J) (n : x ≠ 0) : 0 ≤ logHeight2 A C x := by
  obtain ⟨c, hc⟩ := (h d C hd).1 A
  refine neg_nonpos.1 (small hd (c := c) fun l => ?_)
  linarith [(abs_le.1 ((hc x m n).1 l)).2, (h0 A.toHeightStructure _ Unit _ (iterate_mem_zeroLocus_ne_zero C m n l).2).2.1]
theorem logHeight_iterate_eq_pow_mul (h : CanonicalHeightAndIterateProperties) (hd : 2 ≤ d) (m : x ∈ zeroLocus6 C.J) (n : x ≠ 0) (k : ℕ) : logHeight2 A C ((ev C.F)^[k] x) = d ^ k * logHeight2 A C x := by
  obtain ⟨c, hc⟩ := (h d C hd).1 A
  have e : ∀ l, |(d : ℝ) ^ l * (logHeight2 A C ((ev C.F)^[k] x) - d ^ k * logHeight2 A C x)| ≤ 2 * c := fun l => by
    have h1 := abs_le.1 ((hc x m n).1 (l + k))
    have h2 := abs_le.1 ((hc _ (iterate_mem_zeroLocus_ne_zero C m n k).1 (iterate_mem_zeroLocus_ne_zero C m n k).2).1 l)
    rw [Function.iterate_add_apply, pow_add] at h1
    exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (small hd (c := 2 * c) fun l => ?_))
  simpa [abs_mul] using e l
abbrev smallPointsFilter (p : Ideal (Place2 C.κ)) := scaleChain A p (fun _ : Unit => C) fun _ => X
theorem ev_X_eq_id : ev (X : ι → Place2 ι) = id := by ext x k; simp [ev]
theorem small_points_filter_eq_inf_comap (p : Ideal (Place2 C.κ)) : smallPointsFilter A C p = gen p ⊓ Filter.comap (logHeight2 A C) (𝓝 0) := by simp [smallPointsFilter, scaleChain, ev_X_eq_id]
theorem neBot_iff_frequently_small_height (p : Ideal (Place2 C.κ)) : (smallPointsFilter A C p).NeBot ↔ ∀ ε > 0, ∃ᶠ x in gen p, |logHeight2 A C x| < ε := by
  rw [small_points_filter_eq_inf_comap, inf_comm, (Metric.nhds_basis_ball.comap _).inf_neBot_iff]
  simp only [frequently_iff]
  exact forall₂_congr fun ε _ => forall₂_congr fun s _ => exists_congr fun x => by simp [and_comm]
end cn

theorem eventually_mem_locus_and_eval_ne_zero {p : Ideal (Place2 ι)} {g : Place2 ι} (h : g ∉ p) : ∀ᶠ x in gen p, x ∈ zeroLocus6 p ∧ eval x g ≠ 0 :=
  mem_iInf_of_mem g (mem_iInf_of_mem h (mem_principal_self _))
def iterateSubst (F : ι → Place2 ι) (n : ℕ) (k : ι) : Place2 ι := (bind₁ F)^[n] (X k)
theorem bind_iterateSubst_eq_iterate (F : ι → Place2 ι) (n : ℕ) (P : Place2 ι) : bind₁ (iterateSubst F n) P = (bind₁ F)^[n] P := by
  rw [← AlgHom.coe_pow]
  exact DFunLike.congr_fun (algHom_ext fun k => by rw [bind₁_X_right, AlgHom.coe_pow]; rfl) P
theorem comap_iterate_eq_comap_iterateSubst (F : ι → Place2 ι) (n : ℕ) (p : Ideal (Place2 ι)) : (Ideal.comap (bind₁ F))^[n] p = p.comap (bind₁ (iterateSubst F n)) := by
  ext P
  rw [Ideal.mem_comap, bind_iterateSubst_eq_iterate]
  induction n generalizing P with
  | zero => rfl
  | succ n h => rw [Function.iterate_succ_apply', Ideal.mem_comap, h, Function.iterate_succ_apply]
theorem eval_bind_eq_eval_ev {κ : Type} (a : κ → Place2 ι) (x : ι → ℂ) (P : Place2 κ) : eval x (bind₁ a P) = eval (ev a x) P := aeval_bind₁ x a P
theorem ev_iterate_subst (F : ι → Place2 ι) (n : ℕ) (x : ι → ℂ) : ev (iterateSubst F n) x = (ev F)^[n] x := by
  induction n generalizing x with
  | zero => exact congrFun ev_X_eq_id x
  | succ n h =>
    rw [Function.iterate_succ_apply, ← h]
    funext k
    rw [ev, iterateSubst, Function.iterate_succ_apply', eval_bind_eq_eval_ev]; rfl
theorem iterateSubst_isHomogeneous {F : ι → Place2 ι} {d : ℕ} (h : ∀ k, (F k).IsHomogeneous d) (n : ℕ) (k : ι) : (iterateSubst F n k).IsHomogeneous (d ^ n) := by
  induction n with
  | zero => exact isHomogeneous_X _ _
  | succ n ih => rw [iterateSubst, Function.iterate_succ_apply', pow_succ']; exact ih.aeval F h
theorem comap_homogeneous_of_homogeneous {κ : Type} {a : κ → Place2 ι} {e : ℕ} (e0 : 0 < e) (h : ∀ k, (a k).IsHomogeneous e) {p : Ideal (Place2 ι)} (hp : Hom p) :
    Hom (p.comap (bind₁ a)) := fun P m j => by
  have := hp _ m (e * j)
  have H : ∀ i, bind₁ a (homogeneousComponent i P) ∈ homogeneousSubmodule ι ℂ (e * i) := fun i => (homogeneousComponent_isHomogeneous i P).aeval a h
  rw [← sum_homogeneousComponent P, map_sum, map_sum, Finset.sum_eq_single j] at this
  · rwa [homogeneousComponent_of_mem (H j), ite_eq_left rfl] at this
  · intro i _ n
    rw [homogeneousComponent_of_mem (H i), ite_eq_right fun z => n (Nat.eq_of_mul_eq_mul_left e0 z).symm]
  · intro n
    rw [homogeneousComponent_eq_zero j P (by simpa using n), map_zero, map_zero]

abbrev affineChart3 (p : Ideal (Place2 ι)) (o : ι) : Ideal (Place2 ι) := p ⊔ .span {X o - 1}
theorem X_sub_one_mem_affine_chart (p : Ideal (Place2 ι)) (o : ι) : X o - 1 ∈ affineChart3 p o := Ideal.mem_sup_right (Ideal.subset_span rfl)
theorem exists_homogeneous_mem_iff_on_chart (o : ι) (P : Place2 ι) : ∃ (D : ℕ) (H : Place2 ι), H.IsHomogeneous D ∧ ∀ q : Ideal (Place2 ι), X o - 1 ∈ q → (H ∈ q ↔ P ∈ q) := by
  obtain ⟨D, H, h, e⟩ := NoetherNormalizationBounds.exists_homogeneous_map_eq_of_map_X_eq_one o P
  refine ⟨D, H, h, fun q m => ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem, e _ _ ((Ideal.Quotient.eq.2 m).trans (map_one _))]
theorem eq_slice_of_homogeneous_agree {p q : Ideal (Place2 ι)} {o : ι} (hp : Hom p) (m : X o - 1 ∈ q) (h : ∀ e (P : Place2 ι), P.IsHomogeneous e → (P ∈ q ↔ P ∈ p)) :
    q = affineChart3 p o := by
  refine le_antisymm (fun P n => ?_) (sup_le (fun P n => ?_) ((Ideal.span_singleton_le_iff_mem _).2 m))
  · obtain ⟨D, H, hH, e⟩ := exists_homogeneous_mem_iff_on_chart o P
    exact (e _ (X_sub_one_mem_affine_chart p o)).1 (Ideal.mem_sup_left ((h _ _ hH).1 ((e q m).2 n)))
  · rw [← sum_homogeneousComponent P]
    exact sum_mem fun j _ => (h _ _ (homogeneousComponent_isHomogeneous j P)).2 (hp P n j)
theorem homogeneous_mem_vanishing_div_iff {Ω : Type} [Field Ω] [Algebra ℂ Ω] {y : ι → Ω} {c : Ω} (n : c ≠ 0) {e : ℕ} {P : Place2 ι} (h : P.IsHomogeneous e) :
    P ∈ defectIdeal ℂ (fun k => y k / c) ↔ P ∈ defectIdeal ℂ y := by
  simp only [defectIdeal, RingHom.mem_ker, div_eq_mul_inv]
  rw [NoetherNormalizationBounds.hom h, mul_eq_zero, or_iff_left (pow_ne_zero _ (inv_ne_zero n))]
theorem exists_field_point_defect_ideal_eq {p : Ideal (Place2 ι)} (h : p.IsPrime) : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (y : ι → Ω), defectIdeal ℂ y = p := by
  let f := (IsScalarTower.toAlgHom ℂ (Place2 ι ⧸ p) (FractionRing (Place2 ι ⧸ p))).comp (Ideal.Quotient.mkₐ ℂ p)
  refine ⟨_, inferInstance, inferInstance, f ∘ X, Ideal.ext fun P => ?_⟩
  rw [defectIdeal, RingHom.mem_ker, ← aeval_unique f]
  exact (map_eq_zero_iff _ (IsFractionRing.injective (Place2 ι ⧸ p) (FractionRing (Place2 ι ⧸ p)))).trans Ideal.Quotient.eq_zero_iff_mem
theorem zeroLocus_slice_eq (τ : ComplexRingAut) (p : Ideal (Place2 ι)) (o : ι) : zeroLocus6 (conjIdeal τ (affineChart3 p o)) = {x ∈ zeroLocus6 (conjIdeal τ p) | x o = 1} := by
  ext x
  simp [zeroLocus6, conjIdeal, Ideal.map_sup, Ideal.map_span, defectIdeal, sub_eq_zero]
theorem special_linear_of_affine_prime {d : ℕ} (C : HomogeneousConeEndomorphism d) {q : Ideal (Place2 C.κ)} (h : q.IsPrime) {o : C.κ} (m : X o - 1 ∈ q) :
    HasDominatingPower q (toTensor2 (fun _ : Unit => C) (fun _ => X) 0) := by
  refine ⟨0, 1, 1, one_ne_zero, ?_, ⟨{1}, by simp [Submodule.one_eq_span]⟩, ?_⟩
  · rw [Submodule.one_eq_span, Ne, Submodule.span_singleton_eq_bot]; exact one_ne_zero
  rw [← Submodule.one_eq_span, one_mul, mul_one, mul_one, zero_add, pow_one]
  refine Submodule.span_mono ?_
  rintro _ ⟨_ | k, rfl⟩
  · exact ⟨fun _ => o, by simpa [toTensor2, affineCoordinates4] using Ideal.Quotient.eq.2 m⟩
  · exact ⟨fun _ => k, by simp [toTensor2, affineCoordinates4]⟩
theorem density_zero_of_subset {S T : Set ℕ} (l : S ⊆ T) (h : A.HasNaturalDensityZero T) : A.HasNaturalDensityZero S := squeeze_zero (fun _ => by positivity) (fun n =>
  div_le_div_of_nonneg_right (Nat.cast_le.2 (Set.ncard_le_ncard (Set.inter_subset_inter_left _ l) ((Set.finite_Iio n).inter_of_right _)))
    (Nat.cast_nonneg _)) h
theorem limit_property_congr_ae {A : HeightStructureWithFiniteness} {p : Ideal (Place2 ι)} {𝓕 : Filter (ι → ℂ)} {μ μ' : ConjugateMeasureFamily ι} (h : IsEquidistributionLimit A p 𝓕 μ) (e : ∀ᵐ τ ∂A.P, μ' τ = μ τ) :
    IsEquidistributionLimit A p 𝓕 μ' := by
  refine ⟨⟨?_, fun ψ => (h.1.2.1 ψ).congr (e.mono fun τ z => by simp only [z]), fun g n => ?_⟩, fun χ ψ w => (h.2 χ ψ w).congr fun y => ?_⟩
  · filter_upwards [h.1.1, e] with τ a b using b ▸ a
  · filter_upwards [h.1.2.2 g n, e] with τ a b using b ▸ a
  · exact integral_congr_ae (e.mono fun τ z => by simp only [z])
end Bound2.HeightIterates
