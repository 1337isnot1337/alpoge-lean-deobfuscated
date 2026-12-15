/- Reading edition
Records countability of SL2(ℤ), continuity and group-action facts for Möbius maps, builds
lifts with prescribed coordinate matrix, and derives extreme stabilizing fields and
stabilizer surjectivity.
-/

import Mathlib
import P.AdditionalResults.M.ModularLieAlgebraUniformizationSteps
import P.AdditionalResults.S.StabilizerLieSubalgebra
import P.AdditionalResults.T.TranslationFieldStabilizesIdeal
import P.AdditionalResults.U.UniformizationAssemblyFromSteps
import P.AdditionalResults.S.SectorPiecesInUpperHalfPlane

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.I.StabilizerAlgebra

open Filter Topology Metric
open scoped MatrixGroups

noncomputable section

theorem sl2z_countable : Countable SL(2, ℤ) := by
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

theorem is_open_upper_half_plane2 : IsOpen ModularUnlikelyIntersections.upperHalf := by
  show IsOpen {u : ℂ | 0 < u.im}
  exact isOpen_lt continuous_const Complex.continuous_im

theorem not_countable_of_open_nonempty {O : Set ℂ} (h : IsOpen O) (hNonzero : O.Nonempty) : ¬ O.Countable :=
  fun hc => (h.measure_pos MeasureTheory.volume hNonzero).ne' (hc.measure_zero MeasureTheory.volume)

theorem changeCoordinates_mem_upper (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ ModularUnlikelyIntersections.upperHalf) : ModularUnlikelyIntersections.mobius_action g z ∈ ModularUnlikelyIntersections.upperHalf := by
  let τ : UpperHalfPlane := ⟨z, hz⟩
  show ModularUnlikelyIntersections.mobius_action g (τ : ℂ) ∈ ModularUnlikelyIntersections.upperHalf
  rw [ModularUnlikelyIntersections.I.changeCoordinates_eq_smul]
  exact (g • τ).2

theorem change_coordinates_mul (g h : SL(2, ℤ)) {z : ℂ} (hz : z ∈ ModularUnlikelyIntersections.upperHalf) :
    ModularUnlikelyIntersections.mobius_action (g * h) z = ModularUnlikelyIntersections.mobius_action g (ModularUnlikelyIntersections.mobius_action h z) := by
  let τ : UpperHalfPlane := ⟨z, hz⟩
  show ModularUnlikelyIntersections.mobius_action (g * h) (τ : ℂ) = ModularUnlikelyIntersections.mobius_action g (ModularUnlikelyIntersections.mobius_action h (τ : ℂ))
  rw [ModularUnlikelyIntersections.I.changeCoordinates_eq_smul, ModularUnlikelyIntersections.I.changeCoordinates_eq_smul, ModularUnlikelyIntersections.I.changeCoordinates_eq_smul, mul_smul]

theorem changeCoordinates_one (z : ℂ) : ModularUnlikelyIntersections.mobius_action 1 z = z := by
  simp [ModularUnlikelyIntersections.mobius_action]

theorem changeCoordinates_inv_cancel (h : SL(2, ℤ)) {w : ℂ} (hw : w ∈ ModularUnlikelyIntersections.upperHalf) : ModularUnlikelyIntersections.mobius_action h (ModularUnlikelyIntersections.mobius_action h⁻¹ w) = w := by
  rw [← change_coordinates_mul _ _ hw, mul_inv_cancel, changeCoordinates_one]

theorem changeCoordinates_continuousOn (g : SL(2, ℤ)) : ContinuousOn (ModularUnlikelyIntersections.mobius_action g) ModularUnlikelyIntersections.upperHalf := by
  unfold ModularUnlikelyIntersections.mobius_action
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro z hz
  exact denominator_ne_zero_of_im_pos g hz

theorem branch_continuousOn {n : ℕ} (P : ModularUnlikelyIntersections.UpperHalfPlaneParametrization n) (k : Fin n) :
    ContinuousOn (fun u => P.β u k) ModularUnlikelyIntersections.upperHalf := by
  have hee : Continuous ModularUnlikelyIntersections.expTwoPiI := by
    unfold ModularUnlikelyIntersections.expTwoPiI
    fun_prop
  have h2 : ContinuousOn (fun u => P.φ k (ModularUnlikelyIntersections.expTwoPiI u)) ModularUnlikelyIntersections.upperHalf :=
    (P.diff k).continuousOn.comp hee.continuousOn (fun u hu => ModularUnlikelyIntersections.P.SectorCovers.exp_two_pi_i_mem_unit_ball2 hu)
  show ContinuousOn (fun u => (P.e k : ℂ) * u + P.φ k (ModularUnlikelyIntersections.expTwoPiI u)) ModularUnlikelyIntersections.upperHalf
  exact (by fun_prop : Continuous fun u : ℂ => (P.e k : ℂ) * u).continuousOn.add h2

theorem actedBranch_continuousOn {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : ModularUnlikelyIntersections.UpperHalfPlaneParametrization n) (i : Fin n) :
    ContinuousOn (fun u => ModularUnlikelyIntersections.I.actedBranch γ P u i) ModularUnlikelyIntersections.upperHalf := by
  show ContinuousOn (fun u => ModularUnlikelyIntersections.mobius_action (γ i) (P.β u i)) ModularUnlikelyIntersections.upperHalf
  exact (changeCoordinates_continuousOn (γ i)).comp (branch_continuousOn P i)
    (fun u hu => ModularUnlikelyIntersections.P.SectorCovers.sector_mem_upper P hu i)

theorem exists_lift_with_prescribed_coordinate (hJ1 : ModularUnlikelyIntersections.P.JInvariantProperties) (hFiniteCover2 : ModularUnlikelyIntersections.P.CuspParametrization) (hIdeal9 : ModularUnlikelyIntersections.I.CountableExceptionalSet) (h2 : ModularUnlikelyIntersections.I.GrowthCoordinateDensity)
    {n : ℕ} (X : ModularUnlikelyIntersections.I.MarkedCurveParametrization n) (i : Fin n) (hi : i ∈ X.S0) (h : SL(2, ℤ)) :
    ∃ (γ : Fin n → SL(2, ℤ)) (P : ModularUnlikelyIntersections.UpperHalfPlaneParametrization n) (m : ℤ), ModularUnlikelyIntersections.Over P X.C ∧
      ModularUnlikelyIntersections.I.Good X.α0 (ModularUnlikelyIntersections.I.actedBranch γ P) ∧ 0 < P.e i ∧ γ i = h * ModularGroup.T ^ m := by
  classical
  have hiS : i ∈ X.C.S := X.indicesSubset hi
  obtain ⟨Y, B, hYCond, hBSpec, hCover11, -⟩ := hFiniteCover2 n X.C i hiS
  let U : Set ℂ := ModularUnlikelyIntersections.upperHalf ∩ ModularUnlikelyIntersections.mobius_action h⁻¹ ⁻¹' {w | Y < w.im}
  have hUo : IsOpen U := (changeCoordinates_continuousOn h⁻¹).isOpen_inter_preimage is_open_upper_half_plane2
    (isOpen_lt continuous_const Complex.continuous_im)
  let t : ℂ := ((|Y| + 1 : ℝ) : ℂ) * Complex.I
  have ht : t ∈ ModularUnlikelyIntersections.upperHalf := by
    show 0 < t.im
    simp only [t, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, zero_mul, add_zero]
    positivity
  have hw0 : ModularUnlikelyIntersections.mobius_action h t ∈ U := by
    refine ⟨changeCoordinates_mem_upper h ht, ?_⟩
    show Y < (ModularUnlikelyIntersections.mobius_action h⁻¹ (ModularUnlikelyIntersections.mobius_action h t)).im
    rw [← change_coordinates_mul _ _ ht, inv_mul_cancel, changeCoordinates_one]
    simp only [t, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, zero_mul, add_zero]
    linarith [le_abs_self Y]
  have hMemClosure := h2 n X i hiS (changeCoordinates_mem_upper h ht)
  obtain ⟨z, hzMem, hz⟩ := mem_closure_iff.1 hMemClosure U hUo hw0
  simp only [Set.mem_iUnion, Set.mem_image] at hz
  obtain ⟨α, ⟨hAlphaRep, hAlphaCond⟩, u0, hu0, rfl⟩ := hz
  obtain ⟨paramData, betaData, hRepSpec3, rfl⟩ := hAlphaRep
  let O : Set ℂ := ModularUnlikelyIntersections.upperHalf ∩ (fun v => ModularUnlikelyIntersections.I.actedBranch paramData betaData v i) ⁻¹' U
  have hOo : IsOpen O := (actedBranch_continuousOn paramData betaData i).isOpen_inter_preimage is_open_upper_half_plane2 hUo
  have hOUncountable : ¬ O.Countable := not_countable_of_open_nonempty hOo ⟨u0, hu0, hzMem⟩
  have hExistsPair : ∀ v ∈ O, ∃ x : (Fin n → SL(2, ℤ)) × B,
      x.1 i ∈ Subgroup.zpowers ModularGroup.T ∧ ∃ v' ∈ ModularUnlikelyIntersections.upperHalf,
        ModularUnlikelyIntersections.I.actedBranch (Function.update x.1 i (h * x.1 i)) x.2.1 v' = ModularUnlikelyIntersections.I.actedBranch paramData betaData v := by
    intro v hWitness
    have hvMem : v ∈ ModularUnlikelyIntersections.upperHalf := hWitness.1
    have ha : ∀ k, ModularUnlikelyIntersections.I.actedBranch paramData betaData v k ∈ ModularUnlikelyIntersections.upperHalf :=
      fun k => changeCoordinates_mem_upper _ (ModularUnlikelyIntersections.P.SectorCovers.sector_mem_upper betaData hvMem k)
    let z' : Fin n → ℂ :=
      Function.update (ModularUnlikelyIntersections.I.actedBranch paramData betaData v) i (ModularUnlikelyIntersections.mobius_action h⁻¹ (ModularUnlikelyIntersections.I.actedBranch paramData betaData v i))
    have hz' : ∀ k, z' k ∈ ModularUnlikelyIntersections.upperHalf := by
      intro k
      by_cases hk : k = i
      · rw [hk]
        simp only [z', Function.update_self]
        exact changeCoordinates_mem_upper _ (ha i)
      · simp only [z', Function.update_of_ne hk]
        exact ha k
    have hValueEq : ModularUnlikelyIntersections.jMap z' = ModularUnlikelyIntersections.jMap (betaData.β v) := by
      funext k
      by_cases hk : k = i
      · rw [hk]
        simp only [ModularUnlikelyIntersections.jMap, z', Function.update_self]
        rw [ModularUnlikelyIntersections.P.SectorCovers.jComplex_mobius_invariant hJ1 _ (ha i)]
        exact ModularUnlikelyIntersections.P.SectorCovers.jComplex_mobius_invariant hJ1 _ (ModularUnlikelyIntersections.P.SectorCovers.sector_mem_upper betaData hvMem i)
      · simp only [ModularUnlikelyIntersections.jMap, z', Function.update_of_ne hk]
        exact ModularUnlikelyIntersections.P.SectorCovers.jComplex_mobius_invariant hJ1 _ (ModularUnlikelyIntersections.P.SectorCovers.sector_mem_upper betaData hvMem k)
    have hzV : ModularUnlikelyIntersections.jMap z' ∈ X.C.V := by
      rw [hValueEq]
      exact hRepSpec3.1 v hvMem
    have hYLtIm : Y < (z' i).im := by
      simp only [z', Function.update_self]
      exact hWitness.2.2
    obtain ⟨β, hβ, u', hu', γ', hγ', hzeq⟩ := hCover11 z' hz' hzV hYLtIm
    have huPrimeMem2 : u' ∈ ModularUnlikelyIntersections.upperHalf := ModularUnlikelyIntersections.fundStrip_subset_upper hu'
    refine ⟨(γ', ⟨β, hβ⟩), hγ', u', huPrimeMem2, ?_⟩
    funext k
    have e1 : z' k = ModularUnlikelyIntersections.mobius_action (γ' k) (β.β u' k) := congrFun hzeq k
    by_cases hk : k = i
    · rw [hk] at e1 ⊢
      simp only [z', Function.update_self] at e1
      show ModularUnlikelyIntersections.mobius_action (Function.update γ' i (h * γ' i) i) (β.β u' i) = ModularUnlikelyIntersections.I.actedBranch paramData betaData v i
      rw [Function.update_self, change_coordinates_mul _ _ (ModularUnlikelyIntersections.P.SectorCovers.sector_mem_upper β huPrimeMem2 i), ← e1,
        changeCoordinates_inv_cancel h (ha i)]
    · simp only [z', Function.update_of_ne hk] at e1
      show ModularUnlikelyIntersections.mobius_action (Function.update γ' i (h * γ' i) k) (β.β u' k) = ModularUnlikelyIntersections.I.actedBranch paramData betaData v k
      rw [Function.update_of_ne hk, ← e1]
  have : Countable SL(2, ℤ) := sl2z_countable
  have : Countable B := hYCond.countable.to_subtype
  obtain ⟨x0, -⟩ := hExistsPair u0 ⟨hu0, hzMem⟩
  have : Nonempty ((Fin n → SL(2, ℤ)) × B) := ⟨x0⟩
  let spec : ℂ → (Fin n → SL(2, ℤ)) × B → Prop := fun v x =>
    x.1 i ∈ Subgroup.zpowers ModularGroup.T ∧ ∃ v' ∈ ModularUnlikelyIntersections.upperHalf,
      ModularUnlikelyIntersections.I.actedBranch (Function.update x.1 i (h * x.1 i)) x.2.1 v' = ModularUnlikelyIntersections.I.actedBranch paramData betaData v
  let pick : ℂ → (Fin n → SL(2, ℤ)) × B := fun v =>
    if hWitness : ∃ x, spec v x then Classical.choose hWitness else Classical.arbitrary _
  have hPickSpec : ∀ v ∈ O, spec v (pick v) := by
    intro v hWitness
    have hex : ∃ x, spec v x := hExistsPair v hWitness
    simp only [pick, dif_pos hex]
    exact Classical.choose_spec hex
  let A : (Fin n → SL(2, ℤ)) × B → ℂ → Fin n → ℂ := fun x =>
    ModularUnlikelyIntersections.I.actedBranch (Function.update x.1 i (h * x.1 i)) x.2.1
  have hA : ∀ x, ModularUnlikelyIntersections.I.IsModularCurveFamily X.C (A x) := fun x => ⟨_, x.2.1, (hBSpec x.2.1 x.2.2).1, rfl⟩
  have hIndexCondition := hIdeal9 n X.C X.α0 (ModularUnlikelyIntersections.I.actedBranch paramData betaData) ⟨i, hiS⟩ ⟨paramData, betaData, hRepSpec3, rfl⟩ hAlphaCond
    ((Fin n → SL(2, ℤ)) × B) A hA ∅ O pick Set.countable_empty (fun v hWitness => hWitness.1)
    (fun v hWitness _ => (hPickSpec v hWitness).2)
  obtain ⟨v, hvMem2, hGrowth16⟩ : ∃ v ∈ O, ModularUnlikelyIntersections.I.Good X.α0 (A (pick v)) := by
    by_contra hcon
    push Not at hcon
    apply hOUncountable
    refine Set.Countable.mono ?_ hIndexCondition
    intro v hWitness
    exact ⟨hWitness, Or.inr (hcon v hWitness)⟩
  obtain ⟨hT, -⟩ := hPickSpec v hvMem2
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 hT
  refine ⟨Function.update (pick v).1 i (h * (pick v).1 i), (pick v).2.1, m,
    (hBSpec _ (pick v).2.2).1, hGrowth16, (hBSpec _ (pick v).2.2).2, ?_⟩
  rw [Function.update_self, hm]

end

end ModularUnlikelyIntersections.I.StabilizerAlgebra

namespace ModularUnlikelyIntersections.I

open scoped MatrixGroups

theorem extreme_fields_of_inputs (hJ1 : ModularUnlikelyIntersections.P.JInvariantProperties) (hFiniteCover2 : ModularUnlikelyIntersections.P.CuspParametrization) (hIdeal9 : ModularUnlikelyIntersections.I.CountableExceptionalSet) (h2 : ModularUnlikelyIntersections.I.GrowthCoordinateDensity) :
    ModularUnlikelyIntersections.I.ExtremeFieldsExist := by
  intro n X i hi
  constructor
  · obtain ⟨γ, P, m, hOver6, hg, he, hγ⟩ := StabilizerAlgebra.exists_lift_with_prescribed_coordinate hJ1 hFiniteCover2 hIdeal9 h2 X i hi 1
    refine ⟨γ, P, hOver6, hg, (P.e i : ℚ), by exact_mod_cast he, ?_⟩
    simp only [ModularUnlikelyIntersections.I.translationField]
    rw [hγ, one_mul, ModularGroup.coe_T_zpow]
    ext j
    fin_cases j <;> simp [ModularUnlikelyIntersections.I.exists_lattice_matrix_factorization]
  · obtain ⟨γ, P, m, hOver6, hg, he, hγ⟩ :=
      StabilizerAlgebra.exists_lift_with_prescribed_coordinate hJ1 hFiniteCover2 hIdeal9 h2 X i hi ModularGroup.S
    refine ⟨γ, P, hOver6, hg, (P.e i : ℚ), by exact_mod_cast he, ?_⟩
    simp only [ModularUnlikelyIntersections.I.translationField]
    rw [hγ, Matrix.SpecialLinearGroup.coe_mul,
      ModularGroup.coe_S, ModularGroup.coe_T_zpow]
    ext j
    fin_cases j <;> simp [ModularUnlikelyIntersections.I.exists_lattice_matrix_factorization, Matrix.mul_apply, Fin.sum_univ_two]

theorem stabilizer_surjective_of_extremes (hSplit18 : ModularUnlikelyIntersections.I.ExtremeFieldsExist) : ModularUnlikelyIntersections.I.StabilizerSurjectiveAll :=
  ModularUnlikelyIntersections.I.stabilizer_surjective_all_of_steps ModularUnlikelyIntersections.I.stabilizer_is_lie_subalgebra ModularUnlikelyIntersections.I.translation_field_stabilizes hSplit18

end ModularUnlikelyIntersections.I
