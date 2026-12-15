/- Reading edition
Defines weighted automorphic forms with polynomial growth, their spans by weight, and the
induced algebra of weight zero functions, proving closure under products, powers,
translations and automorphism pullbacks.
-/

import P.Shimura.L.LocalizedSubalgebraOrbitCutOut
import P.Shimura.F.FrameActionAndModularFormSpaces
import P.Shimura.G.GradedAutomorphismsOfHermitianDomain

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.Sc
open Matrix Complex PureShimura2 PureShimura2.L MixedShimura3.S MixedShimura3.productCoeff Set Filter Topology
open MixedShimura2 (hIdem4 local_rules)
variable {n : ℕ} {D : ActionCompatibilityData n} {μ₀ μ : Vec2 n ℂ} {k k' : ℕ} {χ χ' : Vec2 n ℚ} {f f' : Frame2 D μ₀ → ℂ} {F : Vec2 n ℂ → ℂ} {b : SquareMatrix n ℝ}
variable (D μ₀) in
def polynomialGrowthOnAut : Subalgebra ℂ (SquareMatrix n ℝ → ℂ) where
  carrier := {φ | ∃ (C : ℝ) (N : ℕ), ∀ a, IsAut2 D μ₀ a → ‖φ a‖ ≤ C * matrixSize a ^ N}
  mul_mem' := fun ⟨C, N, h⟩ ⟨C', N', h'⟩ => ⟨C * C', N + N', fun a u => ((norm_mul_le _ _).trans
    (mul_le_mul (h a u) (h' a u) (norm_nonneg _) ((norm_nonneg _).trans (h a u)))).trans_eq (by ring)⟩
  add_mem' := fun ⟨C, N, h⟩ ⟨C', N', h'⟩ => ⟨|C| + |C'|, N + N', fun a u => by
    have k : ∀ (C : ℝ) (j : ℕ), j ≤ N + N' → C * matrixSize a ^ j ≤ |C| * matrixSize a ^ (N + N') := fun C j l =>
      mul_le_mul (le_abs_self C) (pow_le_pow_right₀ (one_le_entryNorm a) l) (pow_nonneg (zero_le_one.trans (one_le_entryNorm a)) _) (abs_nonneg C)
    exact (norm_add_le _ _).trans ((add_le_add ((h a u).trans (k C N (by omega))) ((h' a u).trans (k C' N' (by omega)))).trans_eq
      (add_mul _ _ _).symm)⟩
  algebraMap_mem' := fun c => ⟨‖c‖, 0, fun _ _ => by simp⟩
theorem mk (h : coefficientSpace D μ₀ k χ f) (g : ∀ μ B, IsAdaptedFrame2 D μ₀ μ B → (fun a => f (productCoeff.modularAction (local_rules a) B)) ∈ polynomialGrowthOnAut D μ₀) : IsWeightedFrameForm D μ₀ k χ f :=
  ⟨h.holo, fun μ B u => h.wt B ⟨μ, u⟩, fun s v μ B u => h.index s v B ⟨μ, u⟩, g⟩
theorem weightedForm_mul (h : IsWeightedFrameForm D μ₀ k χ f) (h' : IsWeightedFrameForm D μ₀ k' χ' f') : IsWeightedFrameForm D μ₀ (k + k') (χ + χ') (f * f') :=
  mk ((coeffSpace_of_strong h).mul (coeffSpace_of_strong h')) fun μ B u => (polynomialGrowthOnAut D μ₀).mul_mem (h.tagCoordMap μ B u) (h'.tagCoordMap μ B u)
theorem weightedForm_const (z : ℂ) : IsWeightedFrameForm D μ₀ 0 0 fun _ => z := mk (coefficientSpace.c z) fun _ _ _ => (polynomialGrowthOnAut D μ₀).algebraMap_mem z
theorem add11 (h : IsWeightedFrameForm D μ₀ k χ f) (h' : IsWeightedFrameForm D μ₀ k χ f') : IsWeightedFrameForm D μ₀ k χ (f + f') :=
  ⟨h.holo.add h'.holo, fun μ B u g v => (add_mul _ _ _).trans (congrArg₂ (· + ·) (h.wt μ B u g v) (h'.wt μ B u g v)),
    fun s v μ B u => (congrArg₂ (· + ·) (h.index s v μ B u) (h'.index s v μ B u)).trans (mul_add _ _ _).symm,
    fun μ B u => (polynomialGrowthOnAut D μ₀).add_mem (h.tagCoordMap μ B u) (h'.tagCoordMap μ B u)⟩
variable (D μ₀) in
def weightSpan (k : ℕ) : Submodule ℂ (Frame2 D μ₀ → ℂ) := Submodule.span ℂ {f | ∃ χ, IsWeightedFrameForm D μ₀ k χ f}
theorem mem_weightSpan_of_form (h : IsWeightedFrameForm D μ₀ k χ f) : f ∈ weightSpan D μ₀ k := Submodule.subset_span ⟨χ, h⟩
theorem weightSpan_induction_map (T : (Frame2 D μ₀ → ℂ) →ₗ[ℂ] Frame2 D μ₀ → ℂ) (t : ∀ χ f, IsWeightedFrameForm D μ₀ k χ f → T f ∈ weightSpan D μ₀ k') (h : f ∈ weightSpan D μ₀ k) :
    T f ∈ weightSpan D μ₀ k' := (Submodule.span_le (p := (weightSpan D μ₀ k').comap T)).2 (fun f u => u.elim fun χ => t χ f) h
theorem weightSpan_mul_mem (h : f ∈ weightSpan D μ₀ k) (h' : f' ∈ weightSpan D μ₀ k') : f * f' ∈ weightSpan D μ₀ (k + k') :=
  weightSpan_induction_map (LinearMap.mulRight ℂ f') (fun _ f u => weightSpan_induction_map (LinearMap.mulLeft ℂ f) (fun _ _ v => mem_weightSpan_of_form (weightedForm_mul u v)) h') h
theorem weightSpan_pow_mem (h : f ∈ weightSpan D μ₀ k) (q : ℕ) : f ^ q ∈ weightSpan D μ₀ (k * q) := by
  induction q with
  | zero => exact mem_weightSpan_of_form (weightedForm_const 1)
  | succ q ih => rw [pow_succ]; exact weightSpan_mul_mem ih h
theorem exists_finset_sum_of_mem_weightSpan (h : f ∈ weightSpan D μ₀ k) : ∃ (s : Finset (Vec2 n ℚ)) (g : Vec2 n ℚ → Frame2 D μ₀ → ℂ),
    (∀ χ ∈ s, IsWeightedFrameForm D μ₀ k χ (g χ)) ∧ f = ∑ χ ∈ s, g χ := by
  classical
  induction h using Submodule.span_induction with
  | mem F h => exact h.elim fun χ' u => ⟨{χ'}, fun _ => F, by simpa using u, by simp⟩
  | zero => exact ⟨∅, 0, by simp, by simp⟩
  | smul z F _ h =>
    obtain ⟨s, f, p, rfl⟩ := h
    exact ⟨s, fun χ => z • f χ, fun χ u => by
      have := weightedForm_mul (weightedForm_const z) (p χ u)
      rw [zero_add, zero_add] at this
      exact this, Finset.smul_sum⟩
  | add F F' _ _ h h' =>
    obtain ⟨s, f, p, rfl⟩ := h
    obtain ⟨s', f', p', rfl⟩ := h'
    refine ⟨s ∪ s', fun χ => (if χ ∈ s then f χ else 0) + if χ ∈ s' then f' χ else 0, fun χ u => ?_, by
      simp [Finset.sum_add_distrib]⟩
    by_cases v : χ ∈ s <;> by_cases v' : χ ∈ s' <;> simp only [v, v', if_true, if_false, add_zero, zero_add]
    exacts [add11 (p χ v) (p' χ v'), p χ v, p' χ v', ((Finset.mem_union.1 u).elim v v').elim]
variable (D μ₀) in
def weightZeroFrameFunctions : Subalgebra ℂ (Vec2 n ℂ → ℂ) where
  carrier := {F | ∃ f ∈ weightSpan D μ₀ 0, ∀ μ B, IsAdaptedFrame2 D μ₀ μ B → f B = F μ}
  mul_mem' := fun ⟨_, a, h⟩ ⟨_, a', h'⟩ => ⟨_, (weightSpan_mul_mem a a' :), fun μ B u => congrArg₂ (· * ·) (h μ B u) (h' μ B u)⟩
  add_mem' := fun ⟨_, a, h⟩ ⟨_, a', h'⟩ => ⟨_, add_mem a a', fun μ B u => congrArg₂ (· + ·) (h μ B u) (h' μ B u)⟩
  algebraMap_mem' := fun c => ⟨_, mem_weightSpan_of_form (weightedForm_const c), fun _ _ _ => rfl⟩
theorem weightedForm_map_bot (h : IsWeightedFrameForm D μ₀ k χ f) : IsWeightedFrameForm D.trivialValue2 μ₀ k χ f := ⟨h.1, h.2, h.3, h.4⟩
theorem weightZeroFunction_mem_forms (h : F ∈ weightZeroFrameFunctions D μ₀) : F ∈ polynomialGrowthFunctions D.trivialValue2 μ₀ := by
  obtain ⟨f, a, h⟩ := h
  obtain ⟨s, g, p, rfl⟩ := exists_finset_sum_of_mem_weightSpan a
  exact ⟨0, s, g, fun χ o => ⟨weightedForm_map_bot (p χ o), fun _ _ x v => by
    rw [(Submodule.mem_bot _).1 v, dotProduct_zero, dotProduct_zero]⟩, fun μ B u => Eq.congr_left ((h μ B u).symm.trans (Finset.sum_apply _ _ _))⟩
theorem weightZeroFunction_analyticAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ν : E → Vec2 n ℂ} {L : E → Frame2 D μ₀} {v : E} (h : F ∈ weightZeroFrameFunctions D μ₀)
    (a : AnalyticAt ℂ L v) (e : ∀ᶠ w in 𝓝 v, IsAdaptedFrame2 D μ₀ (ν w) (L w)) : AnalyticAt ℂ (fun w => F (ν w)) v := by
  obtain ⟨f, m, h⟩ := h
  obtain ⟨s, g, p, rfl⟩ := exists_finset_sum_of_mem_weightSpan m
  refine AnalyticAt.congr (f := fun w => ∑ χ ∈ s, g χ (L w)) (Finset.analyticAt_fun_sum s fun χ t => analyticWithinAt_univ.1 ?_)
    (e.mono fun w t => (Finset.sum_apply _ _ _).symm.trans (h _ _ t))
  exact (((p χ t).holo _ ⟨_, e.self_of_nhds⟩).comp (s := {w | IsAdaptedFrame2 D μ₀ (ν w) (L w)}) a.analyticWithinAt
    fun w t => ⟨_, t⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds e)
variable (c : KernelTestBounds D μ₀)
include c
theorem exists_weightZeroFunction_of_mem (h : f ∈ weightSpan D μ₀ 0) : ∃ F ∈ weightZeroFrameFunctions D μ₀, ∀ μ B, IsAdaptedFrame2 D μ₀ μ B → f B = F μ := by
  choose! B₁ h₁ using c.ex
  have k : ∀ μ B, IsAdaptedFrame2 D μ₀ μ B → f B = f (B₁ μ) := fun μ B u => by
    obtain ⟨s, g, p, rfl⟩ := exists_finset_sum_of_mem_weightSpan h
    obtain ⟨t, d, rfl⟩ := c.two μ _ _ (h₁ μ u.1) u
    rw [Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun χ v => (mul_one _).symm.trans ((p χ v).wt μ _ (h₁ μ u.1) t d)
  exact ⟨_, ⟨f, h, k⟩, k⟩
theorem weightedForm_comp_aut (u : IsAut2 D μ₀ b) (h : IsWeightedFrameForm D μ₀ k χ f) : IsWeightedFrameForm D μ₀ k χ (f ∘ productCoeff.modularAction (local_rules b)) :=
  mk ⟨(coeffSpace_of_strong h).holo.comp (fun B _ => (analyticAt_modularAction _ B).analyticWithinAt) fun _ => modularAction_mem_frameDomain u,
    fun B m g d => (congrArg (f · * _) (modularAction_rightMul_comm _)).trans ((coeffSpace_of_strong h).wt _ (modularAction_mem_frameDomain u m) g d), fun s v B m =>
      (congrArg f (by rw [productCoeff.actOn_mul, productCoeff.actOn_mul, aut_commutes_unipotent u v])).trans ((coeffSpace_of_strong h).index s v _ (modularAction_mem_frameDomain u m))⟩ fun μ B m => by
    obtain ⟨C, N, g⟩ := h.tagCoordMap μ B m
    refine ⟨|C| * matrixSize b ^ N, N, fun a w => ?_⟩
    show ‖f (productCoeff.modularAction (local_rules b) (productCoeff.modularAction (local_rules a) B))‖ ≤ _
    rw [productCoeff.actOn_mul, ← complexify_mul, mul_assoc, ← mul_pow, mul_comm (matrixSize b)]
    have p := zero_le_one.trans (one_le_entryNorm (a * b))
    exact (g _ (c.grp a b w u).1).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ p (matrix_size_mul_le a b) N) (pow_nonneg p N) (abs_nonneg C))
theorem weightZeroFunction_translate_mem {Γ : Subgroup (IntGL n)} (A : IsArithmeticSubgroup D μ₀ Γ) {γ} (u : γ ∈ Γ) (h : F ∈ weightZeroFrameFunctions D μ₀) :
    (fun μ => F (hgZero2 ℂ γ *ᵥ μ)) ∈ weightZeroFrameFunctions D μ₀ := by
  obtain ⟨f, m, h⟩ := h
  have a : IsAut2 D μ₀ (hgZero2 ℝ γ⁻¹) := A.1 _ (inv_mem u)
  refine ⟨_, weightSpan_induction_map (LinearMap.funLeft ℂ ℂ (productCoeff.modularAction (local_rules (hgZero2 ℝ γ⁻¹)))) (fun _ _ v => mem_weightSpan_of_form (weightedForm_comp_aut c a v)) m, fun μ B v => h (hgZero2 ℂ γ *ᵥ μ)
    (productCoeff.modularAction (local_rules (hgZero2 ℝ γ⁻¹)) B) (isFrame_modularAction (preservesLie_complexify a.2.1) (aut_complexify_det_ne_zero a) (complexify_intMatrix γ ▸ aut_mulVec_mem_domain (A.1 γ u) v.1) ?_)⟩
  rwa [complexify_intMatrix, mulVec_mulVec, (cast_integral_matrix_inv_products (R := ℂ) γ).2, one_mulVec]
variable {σ : MvPolynomial (Fin n × Fin (complexDimension2 D μ₀)) ℂ} {q : ℕ}
omit c in
def evalFrame (σ : MvPolynomial (Fin n × Fin (complexDimension2 D μ₀)) ℂ) (B : Frame2 D μ₀) : ℂ := MvPolynomial.eval (fun p => B p.1 p.2) σ
theorem curveParamPoint_invariant_grade_two (d : ∀ μ B, IsAdaptedFrame2 D μ₀ μ B → evalFrame σ B ≠ 0) {s} (u : s ∈ G D ℂ 2) {B} (m : IsAdaptedFrame2 D μ₀ μ B) :
    evalFrame σ (productCoeff.modularAction (nu2 D s) B) = evalFrame σ B := by
  obtain ⟨p, e⟩ : ∃ p : Polynomial ℂ, ∀ t, p.eval t = evalFrame σ (productCoeff.modularAction (nu2 D (t • s)) B) :=
    ⟨σ.eval₂ Polynomial.C fun i => .C (B i.1 i.2) + .X * .C (productCoeff.modularAction (ad D.L ℂ s) B i.1 i.2), fun t => by
      rw [MvPolynomial.polynomial_eval_eval₂, show (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ from
        RingHom.ext fun _ => Polynomial.eval_C]
      refine congrArg (fun x => MvPolynomial.eval x σ) (funext fun i => ?_)
      simp [productCoeff.modularAction, nu2, ad_smul, transpose_add, Matrix.add_mul, mul_comm t]⟩
  have := Polynomial.eq_C_of_degree_le_zero (p := p) (not_lt.1 fun l => (exists_root l).elim fun t r =>
    d _ _ (c.isFrame_unipotent_shift ((G D ℂ 2).smul_mem t u) m) ((e t).symm.trans r))
  have e1 := e 1
  have e0 := e 0
  rw [this, Polynomial.eval_C] at e1 e0
  rw [one_smul] at e1
  rw [← e1, e0, zero_smul, unipotent_zero, productCoeff.modular_action_one2]
theorem pow_mul_curveParam_weight_zero (d1 : ∀ B g, evalFrame σ (frameRightMul B g) = g.det ^ q * evalFrame σ B) (d : ∀ μ B, IsAdaptedFrame2 D μ₀ μ B → evalFrame σ B ≠ 0) (h : f ∈ weightSpan D μ₀ k) :
    f ^ q * evalFrame σ ^ k ∈ weightSpan D μ₀ 0 := by
  refine weightSpan_induction_map (LinearMap.mulRight ℂ (evalFrame σ ^ k)) (fun χ f h => mem_weightSpan_of_form (χ := χ) (mk ⟨h.holo.mul fun B _ => (AnalyticAt.pow ?_ k).analyticWithinAt,
    fun B m g z => ?_, fun s v B ⟨μ, m⟩ => ?_⟩ fun μ B m => (polynomialGrowthOnAut D μ₀).mul_mem (h.tagCoordMap μ B m) (pow_mem (eval_mvPolynomial_mem (R := polynomialGrowthOnAut D μ₀)
      (a := fun a (p : Fin n × Fin (complexDimension2 D μ₀)) => productCoeff.modularAction (local_rules a) B p.1 p.2) (fun i => ?_) σ) k))) (weightSpan_pow_mem h q)
  · exact AnalyticAt.comp (g := fun x => MvPolynomial.eval x σ) (f := fun (B : Frame2 D μ₀) p => B p.1 p.2)
      (AnalyticOnNhd.eval_mvPolynomial σ _ (mem_univ _)) (AnalyticAt.pi fun i => analyticAt_entry B i.1 i.2)
  · show f _ * evalFrame σ _ ^ k * _ = f B * evalFrame σ B ^ k
    rw [d1, ← (coeffSpace_of_strong h).wt B m g z]; ring
  · show f _ * evalFrame σ _ ^ k = _ * (f B * evalFrame σ B ^ k)
    rw [curveParamPoint_invariant_grade_two c d v m, (coeffSpace_of_strong h).index s v B ⟨μ, m⟩, mul_assoc]
  · have : (fun a : SquareMatrix n ℝ => productCoeff.modularAction (local_rules a) B i.1 i.2) = ∑ j, fun a : SquareMatrix n ℝ => (a j i.1 : ℂ) * B j i.2 := funext fun a => by
      rw [Finset.sum_apply]; rfl
    refine this ▸ sum_mem fun j _ => (polynomialGrowthOnAut D μ₀).mul_mem (x := fun a => (a j i.1 : ℂ)) (y := algebraMap ℂ _ (B j i.2))
      ⟨1, 1, fun a _ => ?_⟩ ((polynomialGrowthOnAut D μ₀).algebraMap_mem _)
    simpa using abs_entry_le_matrix_size a j i.1
open Siegel4.FiniteIndexZilberPink (closed_iff2)
variable {Γ Λ : Subgroup (IntGL n)} {A W : Set (Vec2 n ℂ)}
omit c in
theorem unipotentStable_saturate (a : IsArithmeticSubgroup D μ₀ Γ) (h : IsUnipotentStable D W) : IsUnipotentStable D (hbMem Γ W) := fun s u _ ⟨γ, v, p, w, e⟩ => ⟨γ, v, _, h s u p w, by
  rw [e, mulVec_mulVec, mulVec_mulVec, ← complexify_intMatrix]
  exact congrArg (· *ᵥ p) (aut_commutes_unipotent (a.1 γ v) (mem_weightTwo_of_mem_span u)).symm⟩
omit c in
theorem add_le_max (m : μ ∈ hermitianDomain2 D μ₀) {s} (u : s ∈ G D ℂ 2) : (1 + ad D.L ℂ s) *ᵥ μ = μ + s := by
  obtain ⟨J, v, t, a, b, c, (rfl : μ = periodPoint D J v t)⟩ := connectedComponentIn_subset _ _ m
  rw [one_add_ad_mulVec_liftPair c u, liftPair_expansion a b c, liftPair_expansion a b (add_mem u c)]
  abel
theorem exists_representing_function (d1 : ∀ B g, evalFrame σ (frameRightMul B g) = g.det ^ q * evalFrame σ B)
    (d : ∀ μ B, IsAdaptedFrame2 D μ₀ μ B → evalFrame σ B ≠ 0) {s : Finset (Vec2 n ℚ)} {f : Vec2 n ℚ → Frame2 D μ₀ → ℂ} (h : ∀ χ ∈ s, IsForm2 D μ₀ Γ k χ (f χ)) :
    ∃ ψ ∈ weightZeroFrameFunctions D μ₀, ∀ μ B, IsAdaptedFrame2 D μ₀ μ B → ψ μ = (∑ χ ∈ s, f χ B) ^ q * evalFrame σ B ^ k :=
  (exists_weightZeroFunction_of_mem c (pow_mul_curveParam_weight_zero c d1 d (sum_mem fun χ u => mem_weightSpan_of_form (strong_of_isForm (h χ u))))).imp fun _ u =>
    ⟨u.1, fun μ B v => by rw [← u.2 μ B v, Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, Finset.sum_apply]⟩
theorem gen (hInvExt2 : invariantCoordinateExtension) (hOrderAux : formClosureAndSeparation) (h₀ : μ₀ ∈ periodPoints2 D) {G : FunctionalTranscendence.ActionDatum} {ν : FunctionalTranscendence.Point3 G → Vec2 n ℂ} (k : AnalyticCoverData D μ₀ Γ A (weightZeroFrameFunctions D μ₀) ν) (idealUnit : domainAutomorphismProperties)
    (q0 : 0 < q) (d1 : ∀ B g, evalFrame σ (frameRightMul B g) = g.det ^ q * evalFrame σ B)
    (d : ∀ μ B, IsAdaptedFrame2 D μ₀ μ B → evalFrame σ B ≠ 0) (ne : A.Nonempty) (us : IsUnipotentStable D A) (a : IsArithmeticSubgroup D μ₀ Λ) :
    Siegel2.F.Subvariety2 (hermitianDomain2 D μ₀) (forms2 D μ₀ Λ) (MixedShimura2.hull2 (Eqv D Λ) A) := by
  obtain ⟨Λ', le, a', -⟩ := (idealUnit n D μ₀ h₀).2.2 Λ Γ a k.ar
  have hUpMono := up (fun _ u _ => weightZeroFunction_translate_mem c a u) a a' (le.trans inf_le_left)
    (dropUnit (fun _ u _ => weightZeroFunction_translate_mem c k.ar u) hInvExt2 hOrderAux h₀ k a' (le.trans inf_le_right))
  have z : ∀ Y, Siegel2.F.Closed2 (hermitianDomain2 D μ₀) (forms2 D μ₀ Λ) Y → ¬ MixedShimura2.hull2 (Eqv D Λ) A ⊆ Y →
      ∃ ψ ∈ weightZeroFrameFunctions D μ₀, (∃ v ∈ G.X, ψ (ν v) ≠ 0) ∧ ∀ p ∈ Y, ψ p = 0 := fun Y y u => by
    obtain ⟨_, ⟨p, w, r⟩, u⟩ := not_subset.1 u
    obtain ⟨F, ⟨j, s, f, f1, hfSpec⟩, f2, hFBound⟩ := (closed_iff2.1 y).2 p (k.im.2.2 w) fun i => u ((c.hull2 a y).le ⟨p, i, r⟩)
    obtain ⟨ψ, p1, p2⟩ := exists_representing_function c d1 d fun χ i => (f1 χ i).1
    replace p2 : ∀ μ ∈ hermitianDomain2 D μ₀, ψ μ = 0 ↔ F μ = 0 := fun μ m => by
      obtain ⟨B, b⟩ := c.ex μ m
      simp [p2 μ B b, hfSpec μ B b, d μ B b, q0.ne']
    obtain ⟨v, i, rfl⟩ := k.im.2.1.ge w
    exact ⟨ψ, p1, ⟨v, i, mt (p2 _ (k.im.2.2 w)).1 f2⟩, fun p i => (p2 p ((closed_iff2.1 y).1 i)).2 (hFBound p i)⟩
  rw [hull_eq_gammaOrbit_of_stable us] at z ⊢
  refine ⟨(c.closed_iff_bot_closed_and_hull a _).2 ⟨((hOrderAux n D.trivialValue2 μ₀ h₀ Λ a).1 _).2 ⟨closed_iff2.2 ⟨fun _ ⟨γ, u, p, w, e⟩ => e ▸ gl_mulVec_mem_domain a u (k.im.2.2 w), fun q m y =>
    (hUpMono q m y).imp fun F u => ⟨weightZeroFunction_mem_forms u.1, u.2⟩⟩, (hull_eq_gammaOrbit_of_stable isUnipotentStable_bot).trans gammaOrbit_gammaOrbit⟩, (hull_eq_gammaOrbit_of_stable (unipotentStable_saturate a us)).trans gammaOrbit_gammaOrbit⟩, ne.mono subset_gammaOrbit,
      fun Y Z y y' u => by_contra fun t => ?_⟩
  obtain ⟨ψ, p1, p2, hPsiSpec⟩ := z Y y fun i => t (.inl i)
  obtain ⟨ψ', p1', p2', hPsiPrimeSpec⟩ := z Z y' fun i => t (.inr i)
  obtain ⟨v, i, j⟩ := eq_zero_of_zsmul_eq_zero G.op k.im.1.isPreconnected (k.hAnalytic2 ψ p1) (k.hAnalytic2 ψ' p1') p2 p2'
  exact j (mul_eq_zero.2 ((u (subset_gammaOrbit (k.im.2.1.le ⟨v, i, rfl⟩))).imp (hPsiSpec _) (hPsiPrimeSpec _)))
end MixedShimura3.Sc
