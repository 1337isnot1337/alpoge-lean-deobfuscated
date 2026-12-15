/- Reading edition
Establishes closure rules for complex functions whose real and imaginary parts have
bounded degree over a function list, covering sums, products, determinants and adjugates,
and extends lists to include inverses of nonvanishing functions.
-/

import P.AdditionalResults.T.TowerZeroBoundsForFunctionExtensions
import P.AdditionalResults.A.AnalyticCalculusAndBlockMatrices

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace GrowthBounds.GraphParametrization
open Finset Matrix PfaffianCounting PfaffianCounting.A
open scoped ContDiff Real
variable {ι : Type} {L L' : List (hasGraphSizeBound ι)} {D D' : ℕ} {f f' : ComplexFunction ι}

theorem complexDegreeBound_const (D : ℕ) (z : ℂ) : ComplexDegreeBound L D fun _ => z := ⟨const_mem_pow _, const_mem_pow _⟩
theorem complexDegreeBound_ofReal {u : hasGraphSizeBound ι} (h : u ∈ W L ^ D) : ComplexDegreeBound L D fun x => (u x : ℂ) := ⟨h, const_mem_pow 0⟩
theorem complexDegreeBound_mono_degree (h : ComplexDegreeBound L D f) (hD : D ≤ D') : ComplexDegreeBound L D' f := ⟨up hD h.1, up hD h.2⟩
theorem complexDegreeBound_mono_list (hL : ∀ u ∈ L, u ∈ L') (h : ComplexDegreeBound L D f) : ComplexDegreeBound L' D f := ⟨sub2 hL h.1, sub2 hL h.2⟩
theorem complexDegreeBound_add (h : ComplexDegreeBound L D f) (h' : ComplexDegreeBound L D f') : ComplexDegreeBound L D fun x => f x + f' x := ⟨add_mem h.1 h'.1, add_mem h.2 h'.2⟩
theorem neg3 (h : ComplexDegreeBound L D f) : ComplexDegreeBound L D fun x => -f x := ⟨neg_mem h.1, neg_mem h.2⟩
theorem complexDegreeBound_mul (h : ComplexDegreeBound L D f) (h' : ComplexDegreeBound L D' f') : ComplexDegreeBound L (D + D') fun x => f x * f' x :=
  ⟨Set.mem_of_eq_of_mem (funext fun _ => Complex.mul_re _ _) (sub_mem (A.mul_mem_pow_add3 h.1 h'.1) (A.mul_mem_pow_add3 h.2 h'.2)),
    Set.mem_of_eq_of_mem (funext fun _ => Complex.mul_im _ _) (add_mem (A.mul_mem_pow_add3 h.1 h'.2) (A.mul_mem_pow_add3 h.2 h'.1))⟩
theorem complexDegreeBound_const_mul (z : ℂ) (h : ComplexDegreeBound L D f) : ComplexDegreeBound L D fun x => z * f x := complexDegreeBound_mono_degree (complexDegreeBound_mul (complexDegreeBound_const 0 z) h) (zero_add D).le

theorem complexDegreeBound_sum {κ : Type} (s : Finset κ) {F : κ → ComplexFunction ι} (h : ∀ i, ComplexDegreeBound L D (F i)) : ComplexDegreeBound L D fun x => ∑ i ∈ s, F i x := by
  induction s using cons_induction with
  | empty => exact complexDegreeBound_const D 0
  | cons a s _ ih => simp only [sum_cons]; exact complexDegreeBound_add (h a) ih

theorem complexDegreeBound_prod {κ : Type} (s : Finset κ) {F : κ → ComplexFunction ι} (h : ∀ i, ComplexDegreeBound L D (F i)) :
    ComplexDegreeBound L (s.card * D) fun x => ∏ i ∈ s, F i x := by
  induction s using cons_induction with
  | empty => exact complexDegreeBound_const _ 1
  | cons a s _ ih => simp only [prod_cons, card_cons]; exact complexDegreeBound_mono_degree (complexDegreeBound_mul (h a) ih) (by rw [add_one_mul, add_comm])

theorem complexDegreeBound_matrix_mul {l m n : Type} [Fintype m] {P : (ι → ℝ) → Matrix l m ℂ} {Q : (ι → ℝ) → Matrix m n ℂ}
    (h : ∀ i j, ComplexDegreeBound L D fun x => P x i j) (h' : ∀ i j, ComplexDegreeBound L D' fun x => Q x i j) (i : l) (j : n) :
    ComplexDegreeBound L (D + D') fun x => (P x * Q x) i j := by
  simp only [Matrix.mul_apply]
  exact complexDegreeBound_sum _ fun k => complexDegreeBound_mul (h i k) (h' k j)

section
variable {n : Type} [Fintype n] [DecidableEq n] {P : (ι → ℝ) → Matrix n n ℂ}

theorem complexDegreeBound_det (h : ∀ i j, ComplexDegreeBound L D fun x => P x i j) : ComplexDegreeBound L (Fintype.card n * D) fun x => (P x).det := by
  simp only [det_apply']
  exact complexDegreeBound_sum _ fun σ => complexDegreeBound_const_mul _ (complexDegreeBound_prod _ fun i => h _ i)

theorem complexDegreeBound_adjugate (h : ∀ i j, ComplexDegreeBound L D fun x => P x i j) (i j : n) : ComplexDegreeBound L (Fintype.card n * D) fun x => (P x).adjugate i j := by
  simp only [adjugate_apply]
  refine complexDegreeBound_det fun a b => ?_
  rcases eq_or_ne a j with rfl | e
  · simp only [updateRow_self]; exact complexDegreeBound_const _ _
  · simp only [updateRow_ne e]; exact h a b
end

theorem complexDegreeBound_periodPoint {g : ℕ} (p : IsSplitGadget g) : ComplexDegreeBound (LocalUniformization g) 3 fun t => signMatrix t p :=
  complexDegreeBound_add (complexDegreeBound_ofReal (up (by norm_num) (pow_span_arctan_le_chart (scaled_arctan_mem_W_pow_one (.inl p)))))
    (complexDegreeBound_mul (complexDegreeBound_ofReal (sub2 (List.subset_append_right _ (hCoordBounds g)) (mem_pow_three p.1.1 p.1.2))) (complexDegreeBound_const 0 _))

theorem complexDegreeBound_exp_periodPoint {g : ℕ} (p : IsSplitGadget g) : ComplexDegreeBound (LocalUniformization g) 7 fun t => Complex.exp (2 * π * Complex.I * signMatrix t p) := by
  simp only [signMatrix, leftParameter, cexp_period_coordinate_eq]
  have a : ComplexDegreeBound (LocalUniformization g) 1 fun t => 1 + Complex.I * (t (.inl p) : ℝ) :=
    complexDegreeBound_add (complexDegreeBound_const 1 1) (complexDegreeBound_const_mul _ (complexDegreeBound_ofReal ((pow_one (W _)).ge (coord_mem_span2 _))))
  have w : ComplexDegreeBound (LocalUniformization g) 1 fun t => (((1 + t (.inl p) * t (.inl p))⁻¹ : ℝ) : ℂ) :=
    complexDegreeBound_ofReal (pow_span_arctan_le_chart (mem_W_pow_one_of_mem (List.mem_append_right _ (mem_append_map_univ (fun l (t : KernelTestBounds g → ℝ) => (1 + t l * t l)⁻¹) (.inl p)))))
  have e : ComplexDegreeBound (LocalUniformization g) 1 fun t => ((Real.exp (-(2 * π) * gramEntry p.1.1 p.1.2 t) : ℝ) : ℂ) :=
    complexDegreeBound_ofReal (mem_W_pow_one_of_mem (mem_append_map_univ (fun (p : IsSplitGadget g) t => Real.exp (-(2 * π) * gramEntry p.1.1 p.1.2 t)) p))
  have q := complexDegreeBound_mul (complexDegreeBound_mul a a) w
  exact complexDegreeBound_mul (complexDegreeBound_mul q q) e

variable [Fintype ι]

theorem contDiff_of_complexDegreeBound (hL : ∀ f ∈ L, ContDiff ℝ ω f) (h : ComplexDegreeBound L D f) : ContDiff ℝ ω f := contDiff_of_re_im (contDiff_of_mem_pow_span hL h.1) (contDiff_of_mem_pow_span hL h.2)

variable [DecidableEq ι]

theorem hasBoundedPartials_mono (h : HasBoundedPartials D L) (hD : D ≤ D') : HasBoundedPartials D' L := fun f hf => ⟨(h f hf).1, fun j => up hD ((h f hf).2 j)⟩

theorem smooth_and_partial_bound (degreeHyp : ComplexDegreeClosureRules) (h : ComplexDegreeBound L D f) (hL : HasBoundedPartials D' L) : IsSmoothComplexFunction f ∧ ∀ j, ComplexDegreeBound L (D + D') (complexPartial j f) :=
  ((degreeHyp ι L D 0 f 0).2.2.1 h).2.2.2.2.2 D' hL

theorem exists_extension_with_inverse (adj : AlgebraicExtensionZeroBound) (degreeHyp : ComplexDegreeClosureRules) {c B : ℕ} (hB : 16 ≤ B) (hD : D ≤ B) (h : ComplexDegreeBound L D f) (h0 : ∀ x, f x ≠ 0)
    (hL : HasBoundedPartials D L) (hK : TowerZeroBound L c B) :
    ∃ L', (∀ u ∈ L, u ∈ L') ∧ (ComplexDegreeBound L' 1 fun x => (f x)⁻¹) ∧ HasBoundedPartials (2 + (D + D)) L' ∧ TowerZeroBound L' (c + 1) B := by
  obtain ⟨L', a1, a2, a3, hLSpec⟩ := (degreeHyp ι L (2 + (D + D)) 0 0 0).2.2.2.2 Unit fun _ x => (f x)⁻¹
  have d := smooth_and_partial_bound degreeHyp h hL
  have hInvProp : IsSmoothComplexFunction fun x => (f x)⁻¹ := fun k => (d.1 k).inv h0
  obtain ⟨B, rfl⟩ : ∃ n, B = n + 1 := ⟨B - 1, by omega⟩
  refine ⟨L', a2, a3 (), hLSpec (hasBoundedPartials_mono hL (by omega)) fun _ => ⟨hInvProp, fun j => ?_⟩,
    adj ι L L' c _ Unit _ (fun _ k => k.casesOn (fun _ => -1) fun k => k.casesOn f fun _ _ => 0) hB hK
      (fun u hu => (hL u hu).1) (by simp) (fun _ => hInvProp) (fun _ k => ?_) (fun _ x => ?_) (fun _ => ?_) a1⟩
  · rw [show complexPartial j (fun x => (f x)⁻¹) = _ from funext fun x => fderiv_inv_apply ((d.1 1).differentiable one_ne_zero x) (h0 x)]
    exact complexDegreeBound_const_mul _ (complexDegreeBound_mul (complexDegreeBound_mul (a3 ()) (a3 ())) (complexDegreeBound_mono_list a2 (d.2 j)))
  · rcases k with _ | _ | k
    exacts [complexDegreeBound_const _ _, complexDegreeBound_mono_degree h hD, complexDegreeBound_const _ _]
  · simp [sum_range_succ', h0 x]
  · exact dense_univ.mono fun x _ => by simp [sum_range_succ', h0 x]

end GrowthBounds.GraphParametrization
