/- Reading edition
Defines Wirtinger-type partial derivatives and first-order operators Σ Aₛ∂ₛ built from
them, proving smoothness, linearity, Leibniz rules, commutator and anticommutator
identities, and that the operator squares to zero under Clifford anticommutation.
-/

import P.Varieties.F.FormModelAxiomsAndEstimates
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open scoped ContDiff

namespace ProjectiveVarieties2.OperatorModel
namespace delBarIds
variable {n : ℕ} {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace ℂ F'] [IsScalarTower ℝ ℂ F']

def wirtingerComponent (c : ℂ) (j : Fin n) : (E n →L[ℝ] F) →L[ℝ] F :=
  (1 / 2 : ℂ) • (ContinuousLinearMap.apply ℝ F (Pi.single j 1) + c • ContinuousLinearMap.apply ℝ F (Pi.single j I))
theorem wirtinger_functional_apply (c : ℂ) (j : Fin n) (L : E n →L[ℝ] F) : wirtingerComponent c j L = (1 / 2 : ℂ) • (L (Pi.single j 1) + c • L (Pi.single j I)) := rfl
def wirtingerDeriv (c : ℂ) (j : Fin n) (f : E n → F) (y : E n) : F := wirtingerComponent c j (fderiv ℝ f y)

variable {c c' : ℂ} {j k : Fin n} {f : E n → F} {y : E n}

theorem hasFDerivAt_of_contDiffAt {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : E n → X} (h : ContDiffAt ℝ ∞ f y) : HasFDerivAt f (fderiv ℝ f y) y :=
  (h.differentiableAt (by simp)).hasFDerivAt
theorem cont_diff_at_fderiv_of_smooth {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : E n → X} (h : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (fderiv ℝ f) y :=
  h.fderiv_right (m := ∞) le_rfl
theorem cont_diff_at_clm_comp (T : F →L[ℂ] F') (h : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (fun z => T (f z)) y :=
  (T.restrictScalars ℝ).contDiff.contDiffAt.comp y h
theorem cont_diff_at_smul {φ : E n → ℂ} (hφ : ContDiffAt ℝ ∞ φ y) (h : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (fun z => φ z • f z) y := hφ.smul h
theorem cont_diff_at_wirtinger (h : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (wirtingerDeriv c j f) y :=
  (wirtingerComponent (F := F) c j).contDiff.contDiffAt.comp y (cont_diff_at_fderiv_of_smooth h)

theorem wirtinger_clm_comp (T : F →L[ℂ] F') (h : ContDiffAt ℝ ∞ f y) : wirtingerDeriv c j (fun z => T (f z)) y = T (wirtingerDeriv c j f y) := by
  have e : fderiv ℝ (fun z => T (f z)) y = (T.restrictScalars ℝ).comp (fderiv ℝ f y) :=
    ((T.restrictScalars ℝ).hasFDerivAt.comp y (hasFDerivAt_of_contDiffAt h)).fderiv
  rw [wirtingerDeriv, e, wirtingerDeriv, wirtinger_functional_apply, wirtinger_functional_apply, map_smul, map_add, map_smul]
  rfl

theorem wirtingerDeriv_sum {J : Type} [Fintype J] {g : J → E n → F} (h : ∀ s, ContDiffAt ℝ ∞ (g s) y) :
    wirtingerDeriv c j (fun z => ∑ s, g s z) y = ∑ s, wirtingerDeriv c j (g s) y := by
  rw [wirtingerDeriv, (HasFDerivAt.fun_sum fun s _ => hasFDerivAt_of_contDiffAt (h s)).fderiv, map_sum]
  rfl

theorem wirtingerDeriv_smul {φ : E n → ℂ} (hφ : ContDiffAt ℝ ∞ φ y) (h : ContDiffAt ℝ ∞ f y) :
    wirtingerDeriv c j (fun z => φ z • f z) y = φ y • wirtingerDeriv c j f y + wirtingerDeriv c j φ y • f y := by
  rw [wirtingerDeriv, ((hasFDerivAt_of_contDiffAt hφ).fun_smul (hasFDerivAt_of_contDiffAt h)).fderiv]
  simp only [wirtingerDeriv, wirtinger_functional_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  module

theorem wirtingerDeriv_comm [CompleteSpace F] (h : ContDiffAt ℝ ∞ f y) : wirtingerDeriv c j (wirtingerDeriv c' k f) y = wirtingerDeriv c' k (wirtingerDeriv c j f) y := by
  have e : ∀ c j, fderiv ℝ (wirtingerDeriv c j f) y = (wirtingerComponent c j).comp (fderiv ℝ (fderiv ℝ f) y) := fun c j =>
    ((wirtingerComponent (F := F) c j).hasFDerivAt.comp y (hasFDerivAt_of_contDiffAt (cont_diff_at_fderiv_of_smooth h))).fderiv
  have s := (h.isSymmSndFDerivAt (by simp)).eq
  rw [wirtingerDeriv, e, wirtingerDeriv, e]
  simp only [wirtinger_functional_apply, ContinuousLinearMap.comp_apply]
  rw [s (Pi.single k 1) (Pi.single j 1), s (Pi.single k 1) (Pi.single j I), s (Pi.single k I) (Pi.single j 1), s (Pi.single k I) (Pi.single j I)]
  module

theorem eq_wirtinger_decomposition (L : E n →L[ℝ] F) (X : E n) : L X = ∑ j, X j • wirtingerComponent (-I) j L + ∑ j, starRingEnd ℂ (X j) • wirtingerComponent I j L := by
  have e : X = ∑ j, ((X j).re • (Pi.single j 1 : E n) + (X j).im • (Pi.single j I : E n)) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply, Finset.sum_add_distrib]
  conv_lhs => rw [e, map_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_add, map_smul, map_smul, wirtinger_functional_apply, wirtinger_functional_apply, ← algebraMap_smul ℂ (X j).re, ← algebraMap_smul ℂ (X j).im]
  match_scalars <;> apply Complex.ext <;> simp <;> ring

theorem eq_sum_coordinateForms (ξ : E n →L[ℝ] ℂ) : ξ = ∑ j, wirtingerComponent (-I) j ξ • coordProj2 j + ∑ j, wirtingerComponent I j ξ • conjForm (coordProj2 j) := by
  refine ContinuousLinearMap.ext fun X => ?_
  rw [eq_wirtinger_decomposition ξ X]
  simp [coordProj2, conjForm, mul_comm]

theorem coord_comp_antiPart (X : E n →L[ℝ] E n) (j : Fin n) : coordProj2 j ∘L complexLinearPart3 X = ∑ k, wirtingerComponent I k (coordProj2 j ∘L X) • conjForm (coordProj2 k) := by
  have a1 : ∀ k : Fin n, I • (Pi.single k 1 : E n) = Pi.single k I := fun k => by rw [← Pi.single_smul', smul_eq_mul, mul_one]
  have a2 : ∀ k : Fin n, I • (Pi.single k I : E n) = -Pi.single k 1 := fun k => by rw [← Pi.single_smul', smul_eq_mul, I_mul_I, Pi.single_neg]
  have a3 : ∀ w, (coordProj2 j ∘L complexLinearPart3 X) w = (1 / 2 : ℂ) * (X w j + I * X (I • w) j) := fun w => by simp [coordProj2, complexLinearPart3, complexStructure3]; ring
  have hCompApply : ∀ w, (coordProj2 j ∘L X) w = X w j := fun _ => rfl
  have h1 : ∀ k, wirtingerComponent (-I) k (coordProj2 j ∘L complexLinearPart3 X) = 0 := fun k => by
    rw [wirtinger_functional_apply, a3, a3, a1, a2, map_neg, Pi.neg_apply]
    simp only [smul_eq_mul]
    linear_combination (1 / 4 * X (Pi.single k 1) j) * I_mul_I
  have h2 : ∀ k, wirtingerComponent I k (coordProj2 j ∘L complexLinearPart3 X) = wirtingerComponent I k (coordProj2 j ∘L X) := fun k => by
    rw [wirtinger_functional_apply, wirtinger_functional_apply, a3, a3, hCompApply, hCompApply, a1, a2, map_neg, Pi.neg_apply]
    simp only [smul_eq_mul]
    linear_combination (-1 / 4 * X (Pi.single k 1) j) * I_mul_I
  rw [eq_sum_coordinateForms (coordProj2 j ∘L complexLinearPart3 X)]
  simp only [h1, h2, zero_smul, Finset.sum_const_zero, zero_add]

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
theorem sum_sum_eq_zero_of_antisymm {J : Type} [Fintype J] (u : J → J → F) (h : ∀ s t, u s t = -u t s) : ∑ s, ∑ t, u s t = 0 := by
  have e : ∑ s, ∑ t, u s t = -∑ s, ∑ t, u s t := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun t _ => h t s
  have e2 : (2 : ℂ) • ∑ s, ∑ t, u s t = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.2 e
  exact (smul_eq_zero.1 e2).resolve_left two_ne_zero

section gen
variable {J : Type} [Fintype J] (A : J → F →L[ℂ] F) (κ : J → ℂ) (ι : J → Fin n)
def wirtingerOperator (f : E n → F) (y : E n) : F := ∑ s, A s (wirtingerDeriv (κ s) (ι s) f y)

theorem cont_diff_at_dirac_op (h : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (wirtingerOperator A κ ι f) y := ContDiffAt.sum fun s _ => cont_diff_at_clm_comp (A s) (cont_diff_at_wirtinger h)
theorem dirac_op_clm_comp (T : F →L[ℂ] F) (h : ContDiffAt ℝ ∞ f y) : wirtingerOperator A κ ι (fun z => T (f z)) y = ∑ s, A s (T (wirtingerDeriv (κ s) (ι s) f y)) :=
  Finset.sum_congr rfl fun s _ => by rw [wirtinger_clm_comp T h]
theorem dirac_op_sum {J' : Type} [Fintype J'] {g : J' → E n → F} (h : ∀ s, ContDiffAt ℝ ∞ (g s) y) :
    wirtingerOperator A κ ι (fun z => ∑ s, g s z) y = ∑ s, wirtingerOperator A κ ι (g s) y := by
  simp only [wirtingerOperator, wirtingerDeriv_sum h, map_sum]
  exact Finset.sum_comm
theorem wirtingerOperator_smul {φ : E n → ℂ} (hφ : ContDiffAt ℝ ∞ φ y) (h : ContDiffAt ℝ ∞ f y) :
    wirtingerOperator A κ ι (fun z => φ z • f z) y = φ y • wirtingerOperator A κ ι f y + ∑ s, wirtingerDeriv (κ s) (ι s) φ y • A s (f y) := by
  simp only [wirtingerOperator, wirtingerDeriv_smul hφ h, map_add, map_smul, Finset.sum_add_distrib, Finset.smul_sum]
theorem dirac_op_congr_eventually {g : E n → F} (h : f =ᶠ[𝓝 y] g) : wirtingerOperator A κ ι f y = wirtingerOperator A κ ι g y := by
  simp only [wirtingerOperator, wirtingerDeriv, h.fderiv_eq]
theorem dirac_op_commutator_of_bracket (T : F →L[ℂ] F) (w : ℂ) (hT : ∀ s, T * A s - A s * T = w • A s) (h : ContDiffAt ℝ ∞ f y) :
    T (wirtingerOperator A κ ι f y) - wirtingerOperator A κ ι (fun z => T (f z)) y = w • wirtingerOperator A κ ι f y := by
  rw [dirac_op_clm_comp A κ ι T h, wirtingerOperator, map_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
  exact Finset.sum_congr rfl fun s _ => congrArg (fun S : F →L[ℂ] F => S (wirtingerDeriv (κ s) (ι s) f y)) (hT s)
theorem dirac_op_anticommutator (T : F →L[ℂ] F) (w : J → ℂ) (hT : ∀ s, A s * T + T * A s = w s • 1) (h : ContDiffAt ℝ ∞ f y) :
    T (wirtingerOperator A κ ι f y) + wirtingerOperator A κ ι (fun z => T (f z)) y = ∑ s, w s • wirtingerDeriv (κ s) (ι s) f y := by
  rw [dirac_op_clm_comp A κ ι T h, wirtingerOperator, map_sum, add_comm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => congrArg (fun S : F →L[ℂ] F => S (wirtingerDeriv (κ s) (ι s) f y)) (hT s)
theorem dirac_op_anticommuting_clm (T : F →L[ℂ] F) (hT : ∀ s, A s * T + T * A s = 0) (h : ContDiffAt ℝ ∞ f y) :
    wirtingerOperator A κ ι (fun z => T (f z)) y = -T (wirtingerOperator A κ ι f y) := by
  have := dirac_op_anticommutator A κ ι T 0 (fun s => by rw [hT, Pi.zero_apply, zero_smul]) h
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at this
  exact eq_neg_of_add_eq_zero_right this
theorem dirac_op_sq_eq_zero [CompleteSpace F] (hA : ∀ s t, A s * A t + A t * A s = 0) (h : ContDiffAt ℝ ∞ f y) : wirtingerOperator A κ ι (wirtingerOperator A κ ι f) y = 0 := by
  have e := dirac_op_sum A κ ι (g := fun s z => A s (wirtingerDeriv (κ s) (ι s) f z)) fun s => cont_diff_at_clm_comp (A s) (cont_diff_at_wirtinger h)
  refine e.trans ?_
  simp only [fun s => dirac_op_clm_comp A κ ι (A s) (cont_diff_at_wirtinger (c := κ s) (j := ι s) h)]
  refine sum_sum_eq_zero_of_antisymm _ fun s t => ?_
  rw [wirtingerDeriv_comm h]
  exact eq_neg_of_add_eq_zero_left (congrArg (fun S : F →L[ℂ] F => S _) (hA t s))
theorem dirac_op_wirtinger_clifford_sum (hA : ∀ s t, A s * A t + A t * A s = 0) {φ : E n → ℂ} (hφ : ContDiffAt ℝ ∞ φ y) (h : ContDiffAt ℝ ∞ f y) :
    wirtingerOperator A κ ι (fun z => ∑ t, wirtingerDeriv (κ t) (ι t) φ z • A t (f z)) y = -∑ t, wirtingerDeriv (κ t) (ι t) φ y • A t (wirtingerOperator A κ ι f y) := by
  rw [dirac_op_sum A κ ι fun t => cont_diff_at_smul (cont_diff_at_wirtinger hφ) (cont_diff_at_clm_comp (A t) h)]
  have e : ∀ t, wirtingerOperator A κ ι (fun z => wirtingerDeriv (κ t) (ι t) φ z • A t (f z)) y =
      -(wirtingerDeriv (κ t) (ι t) φ y • A t (wirtingerOperator A κ ι f y)) + ∑ s, wirtingerDeriv (κ s) (ι s) (wirtingerDeriv (κ t) (ι t) φ) y • A s (A t (f y)) := fun t => by
    rw [wirtingerOperator_smul A κ ι (cont_diff_at_wirtinger hφ) (cont_diff_at_clm_comp (A t) h), dirac_op_anticommuting_clm A κ ι (A t) (fun s => hA s t) h, smul_neg]
  refine (Finset.sum_congr rfl fun t _ => e t).trans ?_
  rw [Finset.sum_add_distrib, sum_sum_eq_zero_of_antisymm, add_zero, Finset.sum_neg_distrib]
  intro s t
  rw [wirtingerDeriv_comm hφ, ← smul_neg]
  congr 1
  exact eq_neg_of_add_eq_zero_left (congrArg (fun S : F →L[ℂ] F => S _) (hA t s))
end gen

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : FormFiberModel n V)
def coordinateForm2 : Fin n ⊕ Fin n → E n →L[ℝ] ℂ := Sum.elim coordProj2 fun j => conjForm (coordProj2 j)
def wirtingerSign : Fin n ⊕ Fin n → ℂ := Sum.elim (fun _ => -I) fun _ => I
theorem del_eq_wirtingerOperator : G.delOp = wirtingerOperator G.a (fun _ => -I) id := by
  funext f y
  exact Finset.sum_congr rfl fun j _ => by rw [wirtingerDeriv, wirtinger_functional_apply, holomorphicPartial, neg_smul, sub_eq_add_neg]; rfl
theorem reduce_eq_wirtingerOperator : G.zerothOrderOp = wirtingerOperator G.b (fun _ => I) id := rfl
theorem standardPencil_eq_sum : G.fullOperator = wirtingerOperator (fun s => G.e (coordinateForm2 s)) wirtingerSign (Sum.elim id id) := by
  funext f y
  rw [FormFiberModel.fullOperator, del_eq_wirtingerOperator, reduce_eq_wirtingerOperator, wirtingerOperator, wirtingerOperator, wirtingerOperator, Fintype.sum_sum_type]
  rfl
theorem fderiv_action_decomp (φ : E n → ℂ) (z : E n) (u : V) : G.e (fderiv ℝ φ z) u = ∑ t, wirtingerDeriv (wirtingerSign t) (Sum.elim id id t) φ z • G.e (coordinateForm2 t) u := by
  conv_lhs => rw [eq_sum_coordinateForms (fderiv ℝ φ z)]
  rw [Fintype.sum_sum_type]
  simp only [map_add, map_sum, map_smul, add_apply, sum_apply, smul_apply]
  rfl
theorem clifford_contraction_fderiv_expand {W : E n → E n} {z : E n} (h : DifferentiableAt ℝ W z) (u : V) :
    G.endoAction (fderiv ℝ W z) u = ∑ j, ∑ k, wirtingerDeriv I k (fun z => W z j) z • G.b k (G.a' j u) := by
  rw [FormFiberModel.endoAction, sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : fderiv ℝ (fun z => W z j) z = coordProj2 j ∘L fderiv ℝ W z := ((coordProj2 j).hasFDerivAt.comp z h.hasFDerivAt).fderiv
  rw [coord_comp_antiPart, ← e]
  simp only [map_sum, map_smul, mul_apply_eq_comp, sum_apply, smul_apply]
  rfl
end delBarIds
open delBarIds

theorem del_bar_identities_of_contractions : ComplexLinearPullFacts → ContractionIdentities → DelBarIdentities := by
  intro _ hSetup n V _ _ _ G f y h
  have := FiniteDimensional.complete ℂ V
  obtain ⟨d1, -, -, -, -, -, wt, -⟩ := hSetup n V G
  have wedge_anticomm : ∀ s t : Fin n ⊕ Fin n, G.e (coordinateForm2 s) * G.e (coordinateForm2 t) + G.e (coordinateForm2 t) * G.e (coordinateForm2 s) = 0 := fun s t => G.wedge_anticomm _ _
  have hBAnticomm : ∀ s t, G.b s * G.b t + G.b t * G.b s = 0 := fun s t => G.wedge_anticomm _ _
  have hBAPrimeAnticomm : ∀ j k, G.b k * G.a' j + G.a' j * G.b k = 0 := fun j k => by
    refine (d1 (conjForm (coordProj2 k)) (Pi.single j 1)).1.trans ?_
    have : conjForm (coordProj2 k) (Pi.single j 1) - I * conjForm (coordProj2 k) (I • Pi.single j 1) = 0 := by
      simp [conjForm, coordProj2, ← mul_assoc]
    rw [this, mul_zero, zero_smul]
  have n1 : G.N (G.delOp f y) - G.delOp (fun z => G.N (f z)) y = G.delOp f y := by
    rw [del_eq_wirtingerOperator, dirac_op_commutator_of_bracket _ _ _ G.N 1 (fun j => (wt j).1) h, one_smul]
  have hNReduceEq : G.N (G.zerothOrderOp f y) - G.zerothOrderOp (fun z => G.N (f z)) y = -G.zerothOrderOp f y := by
    rw [reduce_eq_wirtingerOperator, dirac_op_commutator_of_bracket _ _ _ G.N (-1) (fun j => (wt j).2.1) h, neg_one_smul]
  refine ⟨by rw [del_eq_wirtingerOperator]; exact cont_diff_at_dirac_op _ _ _ h, cont_diff_at_dirac_op G.b (fun _ => I) id h, by rw [standardPencil_eq_sum]; exact dirac_op_sq_eq_zero _ _ _ wedge_anticomm h, dirac_op_sq_eq_zero G.b (fun _ => I) id hBAnticomm h,
    ?_, n1, hNReduceEq, ?_, fun X => ?_, fun φ hφ => ⟨?_, ?_⟩, fun φ hφ => wirtingerOperator_smul G.b (fun _ => I) id hφ h, fun W hW => ?_⟩
  · rw [FormFiberModel.fullOperator, FormFiberModel.fullOperator, map_add, add_sub_add_comm, n1, hNReduceEq, sub_eq_add_neg]
  · rw [standardPencil_eq_sum, dirac_op_commutator_of_bracket _ _ _ G.h 1 (fun s => ?_) h, one_smul]
    rcases s with j | j
    · exact (wt j).2.2.2.2.1
    · exact (wt j).2.2.2.2.2.1
  · rw [standardPencil_eq_sum, dirac_op_anticommutator _ _ _ (G.i X) (fun s => coordinateForm2 s X) (fun s => G.anticomm_eq_smul_one _ _) h, eq_wirtinger_decomposition (fderiv ℝ f y) X, Fintype.sum_sum_type]
    rfl
  · rw [standardPencil_eq_sum, wirtingerOperator_smul _ _ _ hφ h, fderiv_action_decomp]
  · simp only [fderiv_action_decomp G φ]
    rw [standardPencil_eq_sum]
    exact dirac_op_wirtinger_clifford_sum _ _ _ wedge_anticomm hφ h
  · have hj : ∀ j, ContDiffAt ℝ ∞ (fun z => W z j) y := fun j => (coordProj2 j).contDiff.contDiffAt.comp y hW
    have a0 : ∀ j, wirtingerOperator G.b (fun _ => I) id (fun z => G.a' j (f z)) y = -G.a' j (wirtingerOperator G.b (fun _ => I) id f y) := fun j =>
      dirac_op_anticommuting_clm _ _ _ _ (hBAPrimeAnticomm j) h
    have conjLinearPart : ∀ w u, G.conjLinearPart w u = ∑ j, w j • G.a' j u := fun w u => by
      rw [(d1 0 w).2.2.2, sum_apply]; rfl
    rw [reduce_eq_wirtingerOperator, clifford_contraction_fderiv_expand G (hasFDerivAt_of_contDiffAt hW).differentiableAt, clifford_contraction_fderiv_expand G (hasFDerivAt_of_contDiffAt hW).differentiableAt]
    constructor
    · simp only [conjLinearPart]
      rw [dirac_op_sum _ _ _ fun j => cont_diff_at_smul (hj j) (cont_diff_at_clm_comp (G.a' j) h), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e := wirtingerOperator_smul G.b (fun _ => I) id (hj j) (cont_diff_at_clm_comp (G.a' j) h)
      rw [a0, smul_neg] at e
      exact (congrArg (· + _) e).trans (neg_add_cancel_comm _ _)
    · have ev : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ W z :=
        ((hW.of_le (m := 1) (by exact_mod_cast le_top)).eventually (by simp)).mono fun z hz => hz.differentiableAt one_ne_zero
      rw [dirac_op_congr_eventually _ _ _ (ev.mono fun z hz => clifford_contraction_fderiv_expand G hz (f z)),
        dirac_op_sum _ _ _ fun j => ContDiffAt.sum fun k _ => cont_diff_at_smul (cont_diff_at_wirtinger (hj j)) (cont_diff_at_clm_comp (G.b k) (cont_diff_at_clm_comp (G.a' j) h))]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine (dirac_op_wirtinger_clifford_sum G.b (fun _ => I) id hBAnticomm (hj j) (cont_diff_at_clm_comp (G.a' j) h)).trans ?_
      simp only [a0, map_neg, smul_neg, Finset.sum_neg_distrib, neg_neg]
      rfl

end ProjectiveVarieties2.OperatorModel
