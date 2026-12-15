/- Reading edition
Proves graded jet spaces are monotone in the family, invariant under shifting the cell
data and under row-scaled coordinate changes, and computes them for constant families and
trivial data.
-/

module
public import P.Auxiliary.G.GradedJetSpaceCellDecomposition

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace SubmoduleModel SubmoduleModel.Sub
namespace LocalModels.GradedJet
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K}

theorem gradedJetSpace_mono {𝔟 otherFamily4 : SaturatedFamily M} (h : 𝔟 ≤ otherFamily4) (g : Matrix (Fin 2) (Fin 2) K) (c : CellDecomposition M) :
    𝔟.gradedJetSpace g c ≤ otherFamily4.gradedJetSpace g c := by
  unfold SaturatedFamily.gradedJetSpace SaturatedFamily.leadingCoefficientSpace
  exact iSup_mono fun j => inf_le_inf_right _ <| sup_le_sup_right
    (SubmoduleModel.Sub.map_mono2 _ (inf_le_inf_right _ (SaturatedFamily.jets_mono h g _))) _

private theorem sigmaTensor_map_proj {n : ℕ} (A : Fin n → M.Sub Unit) (j : Fin n) :
    (productSub A).map (coord2 K n j) = A j := by
  refine le_antisymm (le_of_toSubmodule_le fun w hw => ?_) (le_of_toSubmodule_le fun w hw => ?_)
  · obtain ⟨x, hx, rfl⟩ := mem_map_toSubmodule.1 hw
    rw [coordinate_action_eq_apply]; exact (mem_sigmaTensor_iff A x).1 hx j
  · refine mem_map_toSubmodule.2
      ⟨Pi.single j w, (mem_sigmaTensor_iff A _).2 fun i => ?_, by rw [coordinate_action_eq_apply, Pi.single_eq_same]⟩
    rcases eq_or_ne i j with rfl | hi
    · rw [Pi.single_eq_same]; exact hw
    · rw [Pi.single_eq_of_ne hi]; exact (A i).1.zero_mem

theorem gradedJetSpace_const (hg : g.det ≠ 0) (c : CellDecomposition M) (S : M.Sub Unit) : (SaturatedFamily.const S).gradedJetSpace g c =
    c.cellClosure Unit S := by
  set f : ℤ → M.Sub Unit := fun m => ((S ⊓ intStep c.z m) ⊔ intStep c.z (m + 1)) ⊓ intStep c.z' (-m) with hf
  have hcell (j : Fin (2 * c.R + 1)) : (SaturatedFamily.const S).leadingCoefficientSpace g c.z c.R j ⊓ intStep c.z' (-(c.R - j)) =
      f (c.R - j) := by
    unfold SaturatedFamily.leadingCoefficientSpace
    rw [SaturatedFamily.jet_const S hg, sigmaTensor_inf, sigmaTensor_map_proj]
    simp [hf, intStep]
  rw [gradedJetSpace_eq_iSup_intStep, gradedSubobject_eq_iSup, iSup_congr hcell]
  refine le_antisymm (iSup_le fun j => le_iSup f _) (iSup_le fun m => ?_)
  by_cases hm : -(c.R : ℤ) ≤ m ∧ m ≤ c.R
  · refine le_iSup_of_le ⟨(c.R - m).toNat, by omega⟩ (le_of_eq (congrArg f ?_))
    simp; omega
  · rcases not_and_or.1 hm with hm | hm
    · simp only [hf]; rw [intStep_eq_bot_of_lt c.boundedBy_dual (by omega)]; simp
    · simp only [hf]; rw [intStep_eq_bot_of_lt c.int (by omega), intStep_eq_bot_of_lt c.int (by omega)]; simp

section Cells
variable {c c' : CellDecomposition M} {m : ℤ} (hz : c'.z = c.z.translate2 m) (hz' : c'.z' = c.z'.translate2 (-m))
include hz hz'

omit hz' in
private theorem intStep_shift_left (k : ℤ) : intStep c'.z k = intStep c.z (k - m) := by
  simp only [intStep, hz, Filtration2.step_translate, Int.cast_sub]

omit hz in
private theorem intStep_shift_right (k : ℤ) : intStep c'.z' k = intStep c.z' (k + m) := by
  simp only [intStep, hz', Filtration2.step_translate, Int.cast_add, sub_neg_eq_add]

omit hz hz' in
private theorem joinShiftedUnit_congr {s s' : ℤ → M.Sub Unit} {n : ℕ} {N N' : ℤ}
    (h : ∀ i : ℕ, s (N - i) = s' (N' - i)) :
    joinShiftedUnit s n N = joinShiftedUnit s' n N' := by
  unfold joinShiftedUnit; congr 1; funext i; exact h i

theorem jetSum_shift_invariant (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M) : gradedMatrixAction 𝔟 g c' = gradedMatrixAction 𝔟 g c := by
  have key (n : ℕ) (N : ℤ) (h₀ : (c'.R : ℤ) ≤ N) (h₁ : N + c'.R < n) (h₂ : (c.R : ℤ) ≤ N - m)
      (h₃ : N - m + c.R < n) : gradedMatrixAction 𝔟 g c' = gradedMatrixAction 𝔟 g c := by
    rw [← lead_eq_stable_lead 𝔟 hg h₀ h₁, ← lead_eq_stable_lead 𝔟 hg h₂ h₃]
    have e (k : ℤ) : joinShiftedUnit (intStep c'.z) n k = joinShiftedUnit (intStep c.z) n (k - m) :=
      joinShiftedUnit_congr fun i => by rw [intStep_shift_left hz]; congr 1; ring
    have e₃ : diagonal2 c' n N = diagonal2 c n (N - m) :=
      joinShiftedUnit_congr fun i => by simp only [intStep_shift_left hz, intStep_shift_right hz']; ring_nf
    unfold lead filteredWindow; rw [e, e, e₃, add_sub_right_comm]
  exact key (2 * (c'.R + c.R + m.natAbs) + 1) (c'.R + c.R + m.natAbs)
      (by omega) (by omega) (by omega) (by omega)

theorem swap_subobject_shift_invariant (S : M.Sub Unit) : (swap c').cellClosure Unit S = (swap c).cellClosure Unit S := by
  rw [gradedSubobject_eq_iSup, gradedSubobject_eq_iSup]
  refine ((Equiv.addRight m).iSup_congr fun k => ?_)
  simp only [swap, Equiv.coe_addRight, intStep_shift_left hz, intStep_shift_right hz']
  ring_nf

theorem gradedJetSpace_shift_invariant (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M) : 𝔟.gradedJetSpace g c' = 𝔟.gradedJetSpace g c := by
  rw [gradedJetSpace_eq_graded_jetLead, gradedJetSpace_eq_graded_jetLead, jetSum_shift_invariant hz hz' hg, swap_subobject_shift_invariant hz hz']
end Cells

theorem gradedJetSpace_congr (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M) {c c' : CellDecomposition M} (hz : c'.z = c.z)
    (hz' : c'.z' = c.z') :
    𝔟.gradedJetSpace g c' = 𝔟.gradedJetSpace g c :=
  gradedJetSpace_shift_invariant (m := 0) (by simp [hz]) (by simp [hz']) hg 𝔟

theorem gradedJetSpace_of_zero (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M) {c : CellDecomposition M} (hz : c.z = 0) : 𝔟.gradedJetSpace g c =
    𝔟.eval2 (kernelVector g) := by
  obtain ⟨c₀, h₁, h₂, h₃⟩ : ∃ c₀ : CellDecomposition M, c₀.z = c.z ∧ c₀.z' = c.z' ∧ c₀.R = 0 :=
    ⟨⟨c.z, c.z', 0, c.of_equiv2, by rw [hz]; exact IsIntegerStep.topPath⟩, rfl, rfl, rfl⟩
  rw [gradedJetSpace_congr hg 𝔟 (c := c₀) (c' := c) h₁.symm h₂.symm]
  obtain ⟨z, z', R, hRadius, hi⟩ := c₀
  have hi' := CellDecomposition.boundedBy_dual ⟨z, z', R, hRadius, hi⟩
  simp only at h₃ hi'; subst h₃
  have t₀' : z'.step 0 = ⊤ := by simpa using hi'.2.1
  have e₀ := coordinate_action_eq_apply (M := M) (0 : Fin 1)
  simp only [Fin.val_zero] at e₀
  have hcell : 𝔟.leadingCoefficientSpace g z 0 0 = 𝔟.eval2 (kernelVector g) := by
    rw [← SaturatedFamily.map_first_coord_jet_eq_eval 𝔟 hg]
    refine le_antisymm (le_of_toSubmodule_le fun w hw => ?_) (le_of_toSubmodule_le fun w hw => ?_)
    · obtain ⟨x, hx, -, hw⟩ := (mem_leadingCoefficientSpace (j := ⟨0, by omega⟩)).1 hw
      rw [intStep_eq_bot_of_lt hi (by simp), mem_bot_toSubmodule_iff, sub_eq_zero] at hw
      exact mem_map_toSubmodule.2 ⟨x, hx, by rw [e₀]; exact hw.symm⟩
    · obtain ⟨x, hx, rfl⟩ := mem_map_toSubmodule.1 hw
      refine (mem_leadingCoefficientSpace (j := ⟨0, by omega⟩)).2 ⟨x, hx, fun i => ?_, ?_⟩
      · rw [intStep_eq_top_of_le_neg hi (by simp)]; exact mem_top_toSubmodule _
      · rw [intStep_eq_bot_of_lt hi (by simp), mem_bot_toSubmodule_iff, e₀]; exact sub_self _
  unfold SaturatedFamily.gradedJetSpace; dsimp only
  refine le_antisymm (iSup_le fun ⟨j, hj⟩ => ?_) (le_iSup_of_le ⟨0, by omega⟩ ?_)
  · obtain rfl : j = 0 := by omega
    simp [t₀', hcell]
  · simp [t₀', hcell]

section Basic2
variable {e : ℕ} {T : Matrix (Fin e) (Fin e) K} (hT : ∀ i k, i < k → T i k = 0) {y : Fin e → M.W}
  {U : Submodule K M.W} {i : Fin e}
include hT

private theorem action_sub_diag_mem (h : ∀ k < i, y k ∈ U) : act2 M.W T y i - T i i • y i ∈ U := by
  rw [arithmeticAction_apply, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_cancel_right]
  refine U.sum_mem fun k hk => ?_
  rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hk) with hk | hk
  · exact U.smul_mem _ (h k hk)
  · rw [hT i k hk, zero_smul]; exact U.zero_mem

private theorem action_mem_of_lower (h : ∀ k ≤ i, y k ∈ U) : act2 M.W T y i ∈ U := by
  simpa using U.add_mem (action_sub_diag_mem hT fun k hk => h k hk.le) (U.smul_mem (T i i) (h i le_rfl))
end Basic2

private theorem symPowMatrix_lowerTriangular {τ : Matrix (Fin 2) (Fin 2) K} (h : τ 0 1 = 0) (e : ℕ) (i k : Fin e) :
    symPowMatrix τ e i k = if (k : ℕ) ≤
        i then τ 0 0 ^ (k : ℕ) * (linearForm τ 1 ^ (e - 1 - k)).coeff (i - k) else 0 := by
  have hl : linearForm τ 0 = C (τ 0 0) * X := by simp [linearForm, h]
  simp only [symPowMatrix, hl, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp

private theorem leadingSpace_mul_lower_le {τ : Matrix (Fin 2) (Fin 2) K} (h : τ 0 1 = 0) (hτ : τ.det ≠ 0)
    (hg : g.det ≠ 0)
    (𝔟 : SaturatedFamily M) (z : M.F) {R : ℕ} (j : Fin (2 * R + 1)) : 𝔟.leadingCoefficientSpace (τ * g) z R j ≤ 𝔟.leadingCoefficientSpace g z R j :=
        by
  have hDetMulNeZero : (τ * g).det ≠ 0 := by simp [hτ, hg]
  simp [Matrix.det_fin_two, h] at hτ
  conv_lhs => unfold SaturatedFamily.leadingCoefficientSpace
  refine sup_le ?_ le_sup_right
  have hmono := SaturatedFamily.monotone_jet_truncated_images 𝔟 hDetMulNeZero (2 * R + 1)
  rw [SaturatedFamily.jets, inf_comm, CompleteValuedLattice.inf_iSup_directed hmono.directed_le, FiniteRankModel.map_iSup2]
  refine iSup_le fun e => (SubmoduleModel.Sub.map_mono2 _
      (inf_le_inf_left _ (hmono (Nat.le_add_right e (2 * R + 1))))).trans ?_
  have hE : 2 * R + 1 ≤ e + (2 * R + 1) := Nat.le_add_left _ _
  refine le_of_toSubmodule_le fun w hw => ?_
  obtain ⟨x, ⟨hxD, a, ha, rfl⟩, rfl⟩ := mem_map_toSubmodule.1 hw
  set T := symPowMatrix τ (e + (2 * R + 1)) with hTDef2
  replace ha : act2 M.W (symPowMatrix g _) (act2 M.W T a) ∈ (𝔟.b _).1 := by rwa [arithmeticAction_comp_apply, ← symPowMatrix_mul]
  have hT : ∀ i k, i < k → T i k = 0 :=
      fun i k hik => by simp [hTDef2, symPowMatrix_lowerTriangular h, not_le.2 hik]
  set J : Fin (e + (2 * R + 1)) := Fin.castLE hE j
  set c := T J J with hcEq8
  have hc : c ≠ 0 := by
    simp [hcEq8, hTDef2, symPowMatrix_lowerTriangular h, coeff_zero_eq_eval_zero, linearForm, hτ]
  have hx : ∀ i : Fin (2 * R + 1), act2 M.W (trunc K _ _) a i = a (Fin.castLE hE i) :=
      fun i => by rw [trunc_action_eq_restrict hE]
  have hMemStep : ∀ i :
      Fin (2 * R + 1), a (Fin.castLE hE i) ∈ (z.step (R - i + if (i : ℕ) < j then 1 else 0)).toSubmodule2 :=
    fun i => by rw [← hx]; exact (mem_sigmaTensor_iff _ _).1 hxD i
  have hStepIndexAntitone : ∀ k i : ℕ, k ≤ i → (R - i + if i < (j : ℕ) then 1 else 0 : ℝ) ≤ R - k + if k <
      (j : ℕ) then 1 else 0 := by
    intro k i hki; have : (k : ℝ) ≤ i := Nat.cast_le.2 hki
    split_ifs <;> linarith
  have hA : ∀ i : Fin (2 * R + 1), act2 M.W (trunc K _ _) (act2 M.W T a) i ∈
      (z.step (R - i + if (i : ℕ) < j then 1 else 0)).toSubmodule2 := fun i => by
    rw [trunc_action_eq_restrict hE]; beta_reduce
    refine action_mem_of_lower hT fun k hk => ?_
    exact toSubmodule_mono (z.anti (hStepIndexAntitone k i hk)) (hMemStep ⟨k, lt_of_le_of_lt hk i.2⟩)
  have hB : act2 M.W T a J - c • a J ∈ (z.step (R - j + 1)).toSubmodule2 := by
    refine action_sub_diag_mem hT fun k hk => ?_
    have hk' : (k : ℕ) < j := hk
    have := hMemStep ⟨k, by have := j.2; omega⟩
    simp only [hk', ↓reduceIte] at this
    exact toSubmodule_mono (z.anti (by have : (k : ℝ) < j := Nat.cast_lt.2 hk'; linarith)) this
  have hy : act2 M.W (trunc K _ _) (act2 M.W T a) ∈ (𝔟.jets g (2 * R + 1)).1 := by
    rw [SaturatedFamily.jets]
    exact SubmoduleModel.Sub.le_iff_pointwise.1 (le_iSup (fun e' => ((𝔟.b e').comap2 (symPowMatrix g e')).map (trunc K _ e'))
      (e + (2 * R + 1))) (SubmoduleModel.Sub.mem_map2.2 ⟨_, SubmoduleModel.Sub.mem_comap2.2 ha, rfl⟩)
  unfold SaturatedFamily.leadingCoefficientSpace
  rw [coordinate_action_eq_apply, hx]
  refine mem_sup_toSubmodule_iff_sub.2 ⟨act2 M.W (coord2 K _ j) (c⁻¹ • act2 M.W (trunc K _ _) (act2 M.W T a)) (),
    mem_map_toSubmodule.2 ⟨_,
        ⟨Submodule.smul_mem _ _ hy, (mem_sigmaTensor_iff _ _).2 fun i => Submodule.smul_mem _ c⁻¹ (hA i)⟩,
            rfl⟩, ?_⟩
  rw [coordinate_action_eq_apply, Pi.smul_apply, trunc_action_eq_restrict hE]
  convert Submodule.smul_mem _ (-c⁻¹) hB using 1
  simp [smul_sub, smul_smul, hc]
  abel

theorem gradedJetSpace_of_row_proportional (hg : g.det ≠ 0) {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K}
    (h : g' 0 = a • g 0) (𝔟 : SaturatedFamily M) (c : CellDecomposition M) : 𝔟.gradedJetSpace g' c = 𝔟.gradedJetSpace g c := by
  have hMatrixAux {u v : Matrix (Fin 2) (Fin 2) K} {b : K} (hu : u.det ≠ 0) (hWitness : v.det ≠ 0)
      (hvu : v 0 = b • u 0)
      (j : Fin (2 * c.R + 1)) : 𝔟.leadingCoefficientSpace v c.z c.R j ≤ 𝔟.leadingCoefficientSpace u c.z c.R j := by
    have hu' := hu.isUnit
    have e : v * u⁻¹ * u = v := Matrix.nonsing_inv_mul_cancel_right _ _ hu'
    have hMulInvEntryZero : (v * u⁻¹) 0 1 = 0 := by
      have hFirstRowScaled : ∀ k, v 0 k = b * u 0 k := fun k => by rw [hvu]; rfl
      rw [Matrix.mul_apply]
      simp_rw [hFirstRowScaled, mul_assoc, ← Finset.mul_sum, ← Matrix.mul_apply, Matrix.mul_nonsing_inv _ hu']
      simp
    have hDetMulInvNeZero : (v * u⁻¹).det ≠ 0 := left_ne_zero_of_mul (b := u.det) (by rwa [← Matrix.det_mul, e])
    simpa [e] using leadingSpace_mul_lower_le hMulInvEntryZero hDetMulInvNeZero hu 𝔟 c.z j
  have ha : a ≠ 0 := by
    rintro rfl; apply hg'
    simp [Matrix.det_fin_two, congrFun h 0, congrFun h 1]
  have h' : g 0 = a⁻¹ • g' 0 := by simp [h, smul_smul, ha]
  unfold SaturatedFamily.gradedJetSpace
  exact iSup_congr fun j => congrArg (· ⊓ _) (le_antisymm (hMatrixAux hg hg' h j) (hMatrixAux hg' hg h' j))

end LocalModels.GradedJet
end AuxiliaryTheory
