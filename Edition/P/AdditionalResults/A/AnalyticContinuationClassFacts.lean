/- Reading edition
Uses differentiability of Möbius actions and branches with the identity theorem on
uncountable zero sets to prove overlap, fibre countability, exceptional set and
translation invariance steps.
-/

import Mathlib
import P.AdditionalResults.M.ModularLieAlgebraUniformizationSteps
import P.AdditionalResults.S.SectorPiecesInUpperHalfPlane
import P.AdditionalResults.C.CauchyTaylorFoundations

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.I.AnalyticContinuationFacts

open Metric Topology Filter
open scoped MatrixGroups

theorem denom_ne_zero4 (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ upperHalf) :
    (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := by
  intro h
  have hz' : 0 < z.im := hz
  have hImEq := congrArg Complex.im h
  have hReEq := congrArg Complex.re h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im, Complex.add_re, Complex.mul_re, Complex.zero_re, sub_zero] at hImEq hReEq
  have hc : (g 1 0 : ℝ) = 0 := by
    rcases mul_eq_zero.1 hImEq with h1 | h1
    · exact h1
    · linarith
  have hc' : g 1 0 = 0 := by exact_mod_cast hc
  rw [hc, zero_mul, zero_add] at hReEq
  have hd : g 1 1 = 0 := by exact_mod_cast hReEq
  have hDet := Matrix.SpecialLinearGroup.det_coe g
  rw [Matrix.det_fin_two, hc', hd] at hDet
  simp at hDet

theorem changeCoordinates_mem_upper (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ upperHalf) : mobius_action g z ∈ upperHalf := by
  have h : mobius_action g z = ((g • (⟨z, hz⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) :=
    ModularUnlikelyIntersections.I.changeCoordinates_eq_smul g ⟨z, hz⟩
  show 0 < (mobius_action g z).im
  rw [h]
  exact UpperHalfPlane.im_pos _

theorem changeCoordinates_injective (g : SL(2, ℤ)) {z w : ℂ} (hz : z ∈ upperHalf) (hw : w ∈ upperHalf) (h : mobius_action g z = mobius_action g w) :
    z = w := by
  have h1 : mobius_action g z = ((g • (⟨z, hz⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) :=
    ModularUnlikelyIntersections.I.changeCoordinates_eq_smul g ⟨z, hz⟩
  have h2 : mobius_action g w = ((g • (⟨w, hw⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) :=
    ModularUnlikelyIntersections.I.changeCoordinates_eq_smul g ⟨w, hw⟩
  rw [h1, h2] at h
  have h3 := (smul_left_cancel_iff g).1 (UpperHalfPlane.ext h)
  exact congrArg UpperHalfPlane.coe h3

theorem changeCoordinates_differentiableAt (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ upperHalf) : DifferentiableAt ℂ (mobius_action g) z := by
  show DifferentiableAt ℂ
    (fun w : ℂ => ((g 0 0 : ℂ) * w + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * w + (g 1 1 : ℂ))) z
  exact DifferentiableAt.div (by fun_prop) (by fun_prop) (denom_ne_zero4 g hz)

theorem arithmetic_action_mem_upper_half_planes {n : ℕ} (γ : Fin n → SL(2, ℤ)) {z : Fin n → ℂ} (hz : z ∈ upperHalfProduct n) :
    act2 γ z ∈ upperHalfProduct n :=
  Set.mem_univ_pi.2 fun k => changeCoordinates_mem_upper (γ k) (Set.mem_univ_pi.1 hz k)

theorem arithmeticAction_differentiableOn {n : ℕ} (γ : Fin n → SL(2, ℤ)) : DifferentiableOn ℂ (act2 γ) (upperHalfProduct n) := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  rw [differentiableAt_pi]
  intro k
  exact (changeCoordinates_differentiableAt (γ k) (Set.mem_univ_pi.1 hz k)).comp z (differentiableAt_apply k z)

theorem differentiable_exp_two_pi_i : Differentiable ℂ expTwoPiI := fun u => by unfold expTwoPiI; fun_prop

theorem branch_differentiableAt {n : ℕ} (P : UpperHalfPlaneParametrization n) {u : ℂ} (hu : u ∈ upperHalf) (k : Fin n) :
    DifferentiableAt ℂ (fun u => P.β u k) u := by
  have h1 : DifferentiableAt ℂ (P.φ k) (expTwoPiI u) :=
    (P.diff k).differentiableAt (isOpen_ball.mem_nhds (ModularUnlikelyIntersections.P.SectorCovers.exp_two_pi_i_mem_unit_ball2 hu))
  show DifferentiableAt ℂ (fun u => (P.e k : ℂ) * u + P.φ k (expTwoPiI u)) u
  exact (differentiableAt_id.const_mul _).add (h1.comp u (differentiable_exp_two_pi_i u))

theorem actedBranch_differentiableAt {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : UpperHalfPlaneParametrization n) {u : ℂ} (hu : u ∈ upperHalf) :
    DifferentiableAt ℂ (actedBranch γ P) u := by
  rw [differentiableAt_pi]
  intro k
  exact (changeCoordinates_differentiableAt (γ k) (ModularUnlikelyIntersections.P.SectorCovers.sector_mem_upper P hu k)).comp u (branch_differentiableAt P hu k)

theorem actedBranch_mem_product {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : UpperHalfPlaneParametrization n) {u : ℂ} (hu : u ∈ upperHalf) :
    actedBranch γ P u ∈ upperHalfProduct n :=
  Set.mem_univ_pi.2 fun k => changeCoordinates_mem_upper (γ k) (ModularUnlikelyIntersections.P.SectorCovers.sector_mem_upper P hu k)

theorem differentiable_on_comp_parametrization {n : ℕ} {C : AlgebraicCurveData n} {α : ℂ → Fin n → ℂ} (hα : IsModularCurveFamily C α)
    {F : (Fin n → ℂ) → ℂ} (hF : DifferentiableOn ℂ F (upperHalfProduct n)) :
    DifferentiableOn ℂ (fun u => F (α u)) upperHalf := by
  obtain ⟨γ, P, _, rfl⟩ := hα
  exact hF.comp (fun u hu => (actedBranch_differentiableAt γ P hu).differentiableWithinAt)
    (fun u hu => actedBranch_mem_product γ P hu)

theorem eq_zero_of_uncountable_zeros {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f upperHalf) {T : Set ℂ}
    (hT : T ⊆ upperHalf) (hUncountable : ¬ T.Countable) (h0 : ∀ u ∈ T, f u = 0) : ∀ u ∈ upperHalf, f u = 0 := by
  by_contra h
  push Not at h
  obtain ⟨p, hp, hfp⟩ := h
  have hsub : T ⊆ {u | u ∈ upperHalf ∧ f u = 0} := fun u hu => ⟨hT hu, h0 u hu⟩
  exact hUncountable ((ModularUnlikelyIntersections.A.AnalyticFoundations.zeros_countable_upper f hf p hp hfp).mono hsub)

theorem vanishing_transfers_of_overlap {n : ℕ} {C : AlgebraicCurveData n} {α α' : ℂ → Fin n → ℂ} (hα' : IsModularCurveFamily C α')
    (hI : ¬ (α '' upperHalf ∩ α' '' upperHalf).Countable) (F : (Fin n → ℂ) → ℂ)
    (hF : DifferentiableOn ℂ F (upperHalfProduct n)) (h : ∀ u ∈ upperHalf, F (α u) = 0) :
    ∀ u ∈ upperHalf, F (α' u) = 0 := by
  refine eq_zero_of_uncountable_zeros (differentiable_on_comp_parametrization hα' hF) (T := {u | u ∈ upperHalf ∧ α' u ∈ α '' upperHalf})
    (fun u hu => hu.1) ?_ ?_
  · intro hc
    apply hI
    refine (hc.image α').mono ?_
    rintro z ⟨⟨v, hWitness, hvEq⟩, ⟨u, hu, rfl⟩⟩
    exact ⟨u, ⟨hu, v, hWitness, hvEq⟩, rfl⟩
  · rintro u ⟨_, v, hWitness, hvu⟩
    rw [← hvu]
    exact h v hWitness

theorem coordinate_fibre_countable {n : ℕ} {C : AlgebraicCurveData n} (γ : Fin n → SL(2, ℤ)) (P : UpperHalfPlaneParametrization n) (hP : Over P C)
    {i : Fin n} (hi : i ∈ C.S) (z : ℂ) : {u | u ∈ upperHalf ∧ actedBranch γ P u i = z}.Countable := by
  by_cases hNonzero : {u | u ∈ upperHalf ∧ actedBranch γ P u i = z}.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.1 hNonzero]
    exact Set.countable_empty
  obtain ⟨u0, hu0, hz⟩ := hNonzero
  have hex : ∃ p ∈ upperHalf, P.β p i - P.β u0 i ≠ 0 := by
    by_contra h
    push Not at h
    exact hP.2.2 i hi ⟨P.β u0 i, fun u hu => sub_eq_zero.1 (h u hu)⟩
  obtain ⟨p, hp, hpne⟩ := hex
  refine (ModularUnlikelyIntersections.A.AnalyticFoundations.zeros_countable_upper (fun u => P.β u i - P.β u0 i) ?_ p hp hpne).mono ?_
  · intro u hu
    exact ((branch_differentiableAt P hu i).sub_const _).differentiableWithinAt
  · rintro u ⟨hu, huProp⟩
    refine ⟨hu, ?_⟩
    show P.β u i - P.β u0 i = 0
    rw [sub_eq_zero]
    exact changeCoordinates_injective (γ i) (ModularUnlikelyIntersections.P.SectorCovers.sector_mem_upper P hu i)
      (ModularUnlikelyIntersections.P.SectorCovers.sector_mem_upper P hu0 i) (huProp.trans hz.symm)

theorem countable_parametrization_fiber {n : ℕ} {C : AlgebraicCurveData n} {α : ℂ → Fin n → ℂ} (hα : IsModularCurveFamily C α)
    (hS : C.S.Nonempty) (z : Fin n → ℂ) : {u | u ∈ upperHalf ∧ α u = z}.Countable := by
  obtain ⟨γ, P, hP, rfl⟩ := hα
  obtain ⟨i, hi⟩ := hS
  have hsub : {u | u ∈ upperHalf ∧ actedBranch γ P u = z} ⊆ {u | u ∈ upperHalf ∧ actedBranch γ P u i = z i} :=
    fun u hu => ⟨hu.1, congrFun hu.2 i⟩
  exact (coordinate_fibre_countable γ P hP hi (z i)).mono hsub

theorem changeCoordinates_mul_T_zpow (g : SL(2, ℤ)) (m : ℤ) (z : ℂ) :
    mobius_action (g * ModularGroup.T ^ m) z = mobius_action g (z + m) := by
  simp only [mobius_action, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  push_cast
  congr 1 <;> ring

theorem actedBranch_shift_T {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : UpperHalfPlaneParametrization n) (u : ℂ) :
    actedBranch (fun k => γ k * ModularGroup.T ^ (P.e k : ℤ)) P u = actedBranch γ P (u + 1) := by
  funext k
  show mobius_action (γ k * ModularGroup.T ^ (P.e k : ℤ)) (P.β u k) = mobius_action (γ k) (P.β (u + 1) k)
  rw [changeCoordinates_mul_T_zpow, UpperHalfPlaneParametrization.beta_add_one]
  push_cast
  rfl

end ModularUnlikelyIntersections.I.AnalyticContinuationFacts

namespace ModularUnlikelyIntersections.I

open ModularUnlikelyIntersections.I.AnalyticContinuationFacts

theorem overlap_determines_class : OverlapDeterminesClass := by
  intro n C α0 α α' hα hα' hI
  have hI' : ¬ (α' '' upperHalf ∩ α '' upperHalf).Countable := by rwa [Set.inter_comm]
  have key : ∀ F : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ F (upperHalfProduct n) →
      ((∀ u ∈ upperHalf, F (α u) = 0) ↔ ∀ u ∈ upperHalf, F (α' u) = 0) :=
    fun F hF => ⟨vanishing_transfers_of_overlap hα' hI F hF, vanishing_transfers_of_overlap hα hI' F hF⟩
  exact ⟨fun h F hF => (key F hF).symm.trans (h F hF), fun h F hF => (key F hF).trans (h F hF)⟩

theorem fibres_countable : FibresCountable := fun _ _ _ hα hS z => countable_parametrization_fiber hα hS z

theorem countable_exceptional_set : CountableExceptionalSet := by
  intro n C α0 α hS hα hg ι _ A hA W O pick hW hO hPick
  have hT : ∀ m ∈ {m : ι | ¬ Good α0 (A m)}, {u | u ∈ upperHalf ∧ α u ∈ A m '' upperHalf}.Countable := by
    intro m hm
    by_contra hc
    apply hm
    refine (overlap_determines_class n C α0 α (A m) hα (hA m) ?_).1 hg
    intro hI
    apply hc
    refine (hI.biUnion fun z _ => countable_parametrization_fiber hα hS z).mono ?_
    intro u hu
    exact Set.mem_biUnion (x := α u) ⟨⟨u, hu.1, rfl⟩, hu.2⟩ ⟨hu.1, rfl⟩
  have hUnionCountable : (⋃ z ∈ W, {u | u ∈ upperHalf ∧ α u = z}).Countable :=
    hW.biUnion fun z _ => countable_parametrization_fiber hα hS z
  have hBc : (⋃ m ∈ {m : ι | ¬ Good α0 (A m)}, {u | u ∈ upperHalf ∧ α u ∈ A m '' upperHalf}).Countable :=
    (Set.to_countable _).biUnion hT
  refine (hUnionCountable.union hBc).mono ?_
  rintro u ⟨huMem, hu⟩
  by_cases hMemW3 : α u ∈ W
  · exact Or.inl (Set.mem_biUnion hMemW3 ⟨hO huMem, rfl⟩)
  · have hNotPick : ¬ Good α0 (A (pick u)) := hu.resolve_left hMemW3
    obtain ⟨v, hWitness, hvu⟩ := hPick u huMem hMemW3
    exact Or.inr (Set.mem_biUnion (x := pick u) hNotPick ⟨hO huMem, v, hWitness, hvu⟩)

theorem single_translate_invariance : SingleTranslateInvariance := by
  intro n α0 γ α hα hAlphaProp α' hα' F hF
  have hF' : DifferentiableOn ℂ (fun z => F (act2 γ z)) (upperHalfProduct n) :=
    hF.comp (arithmeticAction_differentiableOn γ) (fun z hz => arithmetic_action_mem_upper_half_planes γ hz)
  exact ((hα' _ hF').trans (hα _ hF').symm).trans (hAlphaProp F hF)

theorem shift_T_preserves_class : ShiftByTPreservesClass := by
  intro n α0 γ P h F hF
  refine Iff.trans ?_ (h F hF)
  constructor
  · intro h1 u hu
    have hu' : u - 1 ∈ upperHalf := by
      show 0 < (u - 1).im
      simp only [Complex.sub_im, Complex.one_im, sub_zero]
      exact hu
    have := h1 (u - 1) hu'
    rwa [actedBranch_shift_T, sub_add_cancel] at this
  · intro h1 u hu
    rw [actedBranch_shift_T]
    have hu' : u + 1 ∈ upperHalf := by
      show 0 < (u + 1).im
      simp only [Complex.add_im, Complex.one_im, add_zero]
      exact hu
    exact h1 (u + 1) hu'

end ModularUnlikelyIntersections.I
