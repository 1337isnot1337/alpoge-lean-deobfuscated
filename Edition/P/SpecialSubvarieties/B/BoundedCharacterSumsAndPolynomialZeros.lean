/- Reading edition
Relates zero sets of bounded character sums to frame evaluations and converts homogeneous
polynomial evaluations into forms of controlled weight and character bounds.
-/

import P.Shimura.P.PoincareSeriesSeparateAutomorphicPoints
import P.AdditionalResults.E.ExplicitOptimalSubvarietyBounds
import P.MixedShimura.P.ProjectiveLociAndLieDomainTools

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace ShimuraComponentBounds.HasBoundedDenominator
open Matrix PureShimura2 PureShimura2.L MixedShimura3 MixedShimura3.productCoeff Set Filter MvPolynomial
open MixedShimura2 (local_rules)
open GrowthBounds (CoordDual)
theorem exists_finite_nonvanishing_subfamily {ι κ : Type} [Finite κ] (P : ι → MvPolynomial κ ℂ) :
    ∃ T : Finset ι, ∀ x i, eval x (P i) ≠ 0 → ∃ j ∈ T, eval x (P j) ≠ 0 := by
  classical
  obtain ⟨T, t, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (IsNoetherian.noetherian (Ideal.span (range P)))
  obtain ⟨T, -, rfl⟩ := Finset.subset_set_image_iff.1 (t.trans_eq image_univ.symm)
  exact ⟨T, fun x i n => by_contra fun u => n ((e.le.trans (Ideal.span_le (I := RingHom.ker (eval x)).2 fun f w =>
    let ⟨j, a, b⟩ := Finset.mem_image.1 w; b ▸ not_not.1 fun z => u ⟨j, a, z⟩)) (Ideal.subset_span ⟨i, rfl⟩))⟩
variable {n : ℕ} {D : ActionCompatibilityData n} {μ₀ : Vec2 n ℂ} {Γ : Subgroup (IntGL n)} {k c : ℕ} {F : Frame2 D μ₀ → ℂ}
  {H : ℕ → Vec2 n ℚ → Prop}
variable (D μ₀ Γ H) in
def auxiliaryForms (k c : ℕ) : Submodule ℂ (Frame2 D μ₀ → ℂ) := .span ℂ {F | ∃ χ, H c χ ∧ IsForm2 D μ₀ Γ k χ F}
variable (D μ₀ Γ H) in
def hHDetermined (δ : ℕ) : Set (Vec2 n ℂ → ℂ) := {F | ∃ k ≤ δ, ∃ (s : Finset (Vec2 n ℚ)) (f : Vec2 n ℚ → Frame2 D μ₀ → ℂ),
  (∀ χ ∈ s, H δ χ ∧ IsForm2 D μ₀ Γ k χ (f χ) ∧ ∀ χ' ∈ s, ∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x) ∧
    ∀ μ B, IsAdaptedFrame2 D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ s, f χ B = 0)}
theorem eventually_mem_bounded_form_span (ht : ∀ χ, ∀ᶠ c in atTop, H c χ) {χ} (h : F ∈ formSpan D μ₀ Γ k χ) : ∀ᶠ c in atTop, F ∈ auxiliaryForms D μ₀ Γ H k c := by
  induction h using Submodule.span_induction with
  | mem F h => exact h.elim fun χ u => (ht χ).mono fun _ v => Submodule.subset_span ⟨χ, v, u.1⟩
  | zero => exact .of_forall fun _ => zero_mem _
  | add _ _ _ _ h h' => exact (h.and h').mono fun _ u => add_mem u.1 u.2
  | smul z _ _ h => exact h.mono fun _ => Submodule.smul_mem _ z
theorem exists_zero_test_of_mem_form_span (x : KernelTestBounds D μ₀) (h : F ∈ auxiliaryForms D μ₀ Γ H k c) (l : k ≤ c) :
    ∃ Φ ∈ hHDetermined D.trivialValue2 μ₀ Γ H c, ∀ μ B, IsAdaptedFrame2 D μ₀ μ B → (Φ μ = 0 ↔ F B = 0) := by
  classical
  obtain ⟨s, f, p, rfl⟩ : ∃ (s : Finset (Vec2 n ℚ)) (f : Vec2 n ℚ → Frame2 D μ₀ → ℂ), (∀ χ ∈ s, H c χ ∧ IsForm2 D μ₀ Γ k χ (f χ)) ∧
      F = ∑ χ ∈ s, f χ := by
    induction h using Submodule.span_induction with
    | mem F h => exact h.elim fun χ u => ⟨{χ}, fun _ => F, by simpa using u, by simp⟩
    | zero => exact ⟨∅, 0, by simp, by simp⟩
    | smul z F _ h =>
      obtain ⟨s, f, p, rfl⟩ := h
      exact ⟨s, fun χ => z • f χ, fun χ u => ⟨(p χ u).1, by simpa using isForm_linear_comb (p χ u).2 (p χ u).2 z 0⟩, Finset.smul_sum⟩
    | add F F' _ _ h h' =>
      obtain ⟨s, f, p, rfl⟩ := h
      obtain ⟨s', f', p', rfl⟩ := h'
      refine ⟨s ∪ s', fun χ => (if χ ∈ s then f χ else 0) + if χ ∈ s' then f' χ else 0, fun χ u => ?_, by simp [Finset.sum_add_distrib]⟩
      by_cases v : χ ∈ s <;> by_cases v' : χ ∈ s' <;> simp only [v, v', if_true, if_false, add_zero, zero_add]
      exacts [⟨(p χ v).1, by simpa using isForm_linear_comb (p χ v).2 (p' χ v').2 1 1⟩, p χ v, p' χ v', ((Finset.mem_union.1 u).elim v v').elim]
  have q : ∀ μ B, IsAdaptedFrame2 D μ₀ μ B → ((if ∀ B, IsAdaptedFrame2 D μ₀ μ B → ∑ χ ∈ s, f χ B = 0 then 0 else 1 : ℂ) = 0 ↔ ∑ χ ∈ s, f χ B = 0) :=
    fun μ B u => ⟨fun e => by_contra fun z => by rw [if_neg fun y => z (y B u)] at e; exact one_ne_zero e, fun e => if_pos fun B' u' => by
      obtain ⟨g, d, rfl⟩ := x.two μ B' B u' u
      rw [← Finset.sum_congr rfl fun χ v => (p χ v).2.wt μ B' u' g d, ← Finset.sum_mul]
      exact mul_eq_zero_of_left e _⟩
  exact ⟨_, ⟨k, l, s, f, fun χ o => ⟨(p χ o).1, ⟨(p χ o).2.1, (p χ o).2.2, (p χ o).2.3, (p χ o).2.4, (p χ o).2.5⟩, fun _ _ y v => by
    rw [(Submodule.mem_bot _).1 v, dotProduct_zero, dotProduct_zero]⟩, q⟩, fun μ B u => (q μ B u).trans (by rw [Finset.sum_apply])⟩
variable {κ : Type} [Fintype κ] {G : κ → Frame2 D μ₀ → ℂ}
theorem form_mul_multiset_prod (h : ∀ i, ∃ χ, G i ∈ formSpan D μ₀ Γ k χ) (i₀) (α : Multiset κ) : ∃ χ, G i₀ * (α.map G).prod ∈ formSpan D μ₀ Γ (k * (α.card + 1)) χ := by
  induction α using Multiset.induction with
  | empty => simpa using h i₀
  | cons i α ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm, mul_comm (G i), Multiset.card_cons, mul_add_one]
    exact ih.elim fun _ u => (h i).elim fun _ v => ⟨_, mul_mem_form_space u v⟩
theorem eventually_homogeneous_eval_mem_span (ht : ∀ χ, ∀ᶠ c in atTop, H c χ) (h : ∀ i, ∃ χ, G i ∈ formSpan D μ₀ Γ k χ) (i₀) (d : ℕ) : ∀ᶠ c in atTop, ∀ P : MvPolynomial κ ℂ, P.IsHomogeneous d →
    (fun B => G i₀ B * eval (G · B) P) ∈ auxiliaryForms D μ₀ Γ H (k * (d + 1)) c := by
  classical
  refine ((eventually_all_finite (Finsupp.finite_of_degree_eq d)).2 fun α _ => (form_mul_multiset_prod h i₀ α.toMultiset).elim fun _ => eventually_mem_bounded_form_span ht).mono
    fun c u P p => ?_
  have d' : ∀ α ∈ P.support, α.degree = d := fun α v => by_contra fun z => mem_support_iff.1 v (p.coeff_eq_zero z)
  convert sum_mem fun α v => Submodule.smul_mem _ (P.coeff α) (show _ ∈ auxiliaryForms D μ₀ Γ H (k * (d + 1)) c by
    have := u α (d' α v); rwa [Finsupp.card_toMultiset, show α.sum (fun _ => id) = d from d' α v] at this) using 1
  ext B
  simp [eval_eq, Finset.mul_sum, Finset.prod_multiset_map_count, mul_left_comm]
variable {B₀ : Frame2 D μ₀} {k₀ χ₀ E} (K : FrameSeparationInputs B₀ k₀ χ₀ E) (A : IsArithmeticSubgroup D μ₀ Γ) {Θ : Vec2 n ℂ → κ → ℂ}
  (hFinMod : ∀ i, ∃ χ f, IsWeightedFrameForm D μ₀ 0 χ f ∧ ∀ μ B, IsAdaptedFrame2 D μ₀ μ B → f B = Θ μ i) (ne : ∀ μ ∈ hermitianDomain2 D μ₀, Θ μ ≠ 0)
  (pa : ∀ γ ∈ Γ, ∀ μ ∈ hermitianDomain2 D μ₀, Siegel2.NonzeroScalarProportional (Θ μ) (Θ (hgZero2 ℂ γ *ᵥ μ)))
include K A hFinMod ne pa
theorem embed2 {μ B} (y : IsAdaptedFrame2 D μ₀ μ B) : ∃ (k : ℕ) (i₀ : κ) (G : κ → Frame2 D μ₀ → ℂ), (∀ i, ∃ χ, G i ∈ formSpan D μ₀ Γ k χ) ∧ G i₀ B ≠ 0 ∧
    ∀ μ B, IsAdaptedFrame2 D μ₀ μ B → G i₀ B ≠ 0 → Siegel2.NonzeroScalarProportional (Θ μ) (G · B) := by
  choose χ f p q using hFinMod
  obtain ⟨i₀, hNeAt⟩ := Function.ne_iff.1 (ne μ y.1)
  obtain ⟨c, S⟩ := K.scaleChain A ((finite_range χ).insert χ₀)
  obtain ⟨μ₁, y₁⟩ := K.fr
  obtain ⟨m, g⟩ := (eventually_all.2 fun i => K.eventually_mem_growth_space (Γ := Γ) (𝒳 := insert χ₀ (range χ)) ⟨coeffSpace_of_strong (p i), (p i).tagCoordMap μ₁ B₀ y₁⟩
    (AddSubmonoid.subset_closure (.inr ⟨i, rfl⟩)) fun _ _ => rfl).exists
  have G := fun i => K.pow_mul_pow_mem_of_order_le (c := c) (m := 2 * c + m) (mem_insert _ _) (g i) (by omega) 0
  simp only [zero_add, pow_one] at G
  choose Φ a1 a2 using fun j i => K.tensorEval A (S _ K.fr) (K.mem_of_order_le (K.mul_mem4 (K.pow_mem_growth_space (G i₀) j) (G i)) (le_add_of_nonneg_left (by positivity)))
  obtain ⟨j, n⟩ : ∃ j, Φ j i₀ B ≠ 0 := by_contra fun c => by
    have := eq_zero_of_powerSums_eq_of_max (z' := fun i : Empty => i.elim) (by simpa only [pow_zero, one_mul] using (a2 0 i₀ B ⟨μ, y⟩).summable.norm) .of_finite
      (fun j => (a2 j i₀ B ⟨μ, y⟩).tsum_eq.trans ((not_not.1 fun v => c ⟨j, v⟩).trans tsum_empty.symm)) (1 : Γ) fun i => i.elim
    have i := (K.invariant_and_linear_approach_of_mem (G i₀) K.fr).1.cosetFrameAction A ⟨μ, y⟩ 1
    rw [this, Subgroup.coe_one, cast_integral_matrix_one, complexify_one, modular_action_one2, Pi.mul_apply, q _ _ _ y] at i
    exact mul_ne_zero hNeAt (pow_ne_zero _ (K.ne B ⟨μ, y⟩)) i.symm
  refine ⟨_, i₀, Φ j, fun i => ⟨_, a1 j i⟩, n, fun μ B y n => ?_⟩
  have e : ∀ i, Φ j i B * Θ μ i₀ = Φ j i₀ B * Θ μ i := fun i => ((a2 j i B ⟨μ, y⟩).mul_right _).unique (by
    convert (a2 j i₀ B ⟨μ, y⟩).mul_right _ using 2 with t
    obtain ⟨μ', v, rfl, -⟩ := exists_frame_of_translate A y t
    obtain ⟨s, -, w⟩ := pa _ t.out.2 _ v.1
    simp only [w, Pi.mul_apply, q _ _ _ v, Pi.smul_apply, smul_eq_mul]
    ring)
  have z : Θ μ i₀ ≠ 0 := fun z => ne μ y.1 (funext fun i => (mul_eq_zero.1 ((e i).symm.trans (mul_eq_zero_of_right _ z))).resolve_left n)
  exact ⟨_, div_ne_zero n z, funext fun i => by rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_right₀ _ z]⟩
theorem hRowEq (ht : ∀ χ, ∀ᶠ c in atTop, H c χ) (hNonvanish14 : ∀ c, ∀ Φ ∈ hHDetermined D.trivialValue2 μ₀ Γ H c, ∀ p ∈ hermitianDomain2 D μ₀, Φ p ≠ 0 → ∃ P : MvPolynomial κ ℂ, eval (Θ p) P ≠ 0 ∧
    ∀ μ ∈ hermitianDomain2 D μ₀, Φ μ = 0 → eval (Θ μ) P = 0) (δ : ℕ) : ∀ᶠ c in atTop, ∀ P, CoordDual univ δ P → ∀ p ∈ hermitianDomain2 D μ₀, eval (Θ p) P ≠ 0 →
      ∃ Φ ∈ hHDetermined D.trivialValue2 μ₀ Γ H c, Φ p ≠ 0 ∧ ∀ μ ∈ hermitianDomain2 D μ₀, eval (Θ μ) P = 0 → Φ μ = 0 := by
  choose! β y using K.ex
  choose k i₀ G g1 g2 hVanish44 using fun p : hermitianDomain2 D μ₀ => embed2 K A hFinMod ne pa (y p p.2)
  choose Q cartanForm_map_one complement_mul_add using fun p : hermitianDomain2 D μ₀ => show ∃ P : MvPolynomial κ ℂ, eval (Θ p) P ≠ 0 ∧ ∀ μ ∈ hermitianDomain2 D μ₀, G p (i₀ p) (β μ) = 0 →
      eval (Θ μ) P = 0 by
    obtain ⟨c, u, l⟩ := (((g1 p (i₀ p)).elim fun _ => eventually_mem_bounded_form_span ht).and (eventually_ge_atTop (k p))).exists
    obtain ⟨Φ, v, w⟩ := exists_zero_test_of_mem_form_span K.toKernelTestBounds u l
    exact (hNonvanish14 c Φ v p p.2 (mt (w _ _ (y p p.2)).1 (g2 p))).imp fun P t => ⟨t.1, fun μ m z => t.2 μ m ((w _ _ (y μ m)).2 z)⟩
  obtain ⟨T, t⟩ := exists_finite_nonvanishing_subfamily Q
  refine (T.eventually_all.2 fun j _ => (eventually_all_finite (finite_le_nat δ)).2 fun d _ => (eventually_homogeneous_eval_mem_span ht (g1 j) (i₀ j) d).and
    (eventually_ge_atTop (k j * (d + 1)))).mono fun c u P ⟨⟨d, l, h⟩, _⟩ p m z => ?_
  obtain ⟨j, hJMem, hSum⟩ := t _ ⟨p, m⟩ (cartanForm_map_one _)
  obtain ⟨Φ, v, w⟩ := exists_zero_test_of_mem_form_span K.toKernelTestBounds ((u j hJMem d l).1 P h) (u j hJMem d l).2
  have e : ∀ μ ∈ hermitianDomain2 D μ₀, Φ μ = 0 ↔ G j (i₀ j) (β μ) ≠ 0 → eval (Θ μ) P = 0 := fun μ m => by
    rw [w _ _ (y μ m), mul_eq_zero, or_iff_not_imp_left]
    refine imp_congr_right fun z => ?_
    obtain ⟨s, s0, e⟩ := hVanish44 j _ _ (y μ m) z
    rw [e, MixedShimura2.toFiltration_smul2 h, mul_eq_zero_iff_left (pow_ne_zero _ s0)]
  exact ⟨Φ, v, fun w => z ((e p m).1 w (mt (complement_mul_add j p m) hSum)), fun μ m z => (e μ m).2 fun _ => z⟩
end ShimuraComponentBounds.HasBoundedDenominator
