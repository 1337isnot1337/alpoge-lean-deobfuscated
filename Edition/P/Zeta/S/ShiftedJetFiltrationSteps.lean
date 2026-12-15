/- Reading edition
Computes steps of the shifted jet filtration built from an integer step filtration. Steps
are top below −R and bottom above R + 1, are invariant under ceiling, and equal shifted
jet subspaces at integers.
-/

module
public import P.Zeta.S.ShiftedJetSpaceDefinition
public import P.Auxiliary.C.CoordinateFiltrationsAndIntegerSteps
public import P.Auxiliary.S.SaturatedFamilyJetPairingLimits
public import P.Auxiliary.S.SubmoduleSystemMembershipBasics
public import P.Auxiliary.F.FiltrationConeAndOppositePairs
public import P.Auxiliary.F.FiltrationConstructionsAndMaps

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.JetComparison.Preliminaries

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem step_eq_bot_of_ge {z : M.F} {radius8 : ℕ} (hz : IsIntegerStep z radius8) {a : ℝ} (ha : (radius8 : ℝ) + 1 ≤ a) :
    z.step a = ⊥ := by
  have h := z.anti ha
  rw [hz.2.2] at h
  exact le_bot_iff.1 h

theorem step_eq_top_of_le {z : M.F} {radius8 : ℕ} (hz : IsIntegerStep z radius8) {a : ℝ} (ha : a ≤ -(radius8 : ℝ)) :
    z.step a = ⊤ := by
  have h := z.anti ha
  rw [hz.2.1] at h
  exact top_le_iff.1 h

theorem shiftedJetFiltration_step_eq (z : M.F) (radius8 q : ℕ) (a : ℝ) :
    (shiftedJetFiltration (z.translate2 radius8) q).step a = productSub fun i : Fin q => z.step (a - (i : ℕ) - radius8) := by
  rw [shiftedJetFiltration_step]
  congr 1

theorem mult_matrix_x_pow_apply (k e q : ℕ) (y : Fin e → M.W) (i : Fin q) :
    act2 M.W (multMatrix ((X : K[X]) ^ k) e q) y i =
      if h : k ≤ (i : ℕ) ∧ (i : ℕ) - k < e then y ⟨(i : ℕ) - k, h.2⟩ else 0 := by
  rw [arithmeticAction_apply]
  simp only [multMatrix, ← pow_add, coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨(i : ℕ) - k, h.2⟩]
    · rw [if_pos (by simp only; omega), one_smul]
    · intro j _ hj
      rw [if_neg, zero_smul]
      intro hij
      apply hj
      ext
      simp only
      omega
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg, zero_smul]
    intro hij
    exact h ⟨by omega, by have := j.isLt; omega⟩

theorem eq_zero_of_mem_bot {S : M.Sub Unit} (hS : S = ⊥) {w : M.W} (hw : (fun _ : Unit => w) ∈ S.1) :
    w = 0 := by
  subst hS
  exact congrFun (SubmoduleModel.Sub.mem_bot2.1 hw) ()

theorem shiftedJetFiltration_step_natCast {z : M.F} {radius8 : ℕ} (hz : IsIntegerStep z radius8) {q c : ℕ} (hc : 2 * radius8 ≤ c) (hCLeQ : c ≤ q) :
    (shiftedJetFiltration (z.translate2 radius8) q).step (c : ℝ) = shiftedJetSpace q radius8 (c - 2 * radius8) (jetStepSpace z radius8) := by
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 2 * radius8 := ⟨c - 2 * radius8, by omega⟩
  rw [Nat.add_sub_cancel]
  unfold shiftedJetSpace jetStepSpace
  rw [shiftedJetFiltration_step_eq, shiftedJetFiltration_step]
  apply SubmoduleModel.Sub.ext2
  intro x
  rw [LocalModels.mem_sigmaTensor_iff, SubmoduleModel.Sub.mem_sup2]
  constructor
  · intro hx
    refine ⟨act2 M.W (multMatrix ((X : K[X]) ^ k) (2 * radius8) q)
      (fun j => if h : k + (j : ℕ) < q then x ⟨k + j, h⟩ else 0), ?_,
      fun i => if k + 2 * radius8 ≤ (i : ℕ) then x i else 0, ?_, ?_⟩
    · refine Submodule.mem_map_of_mem ((LocalModels.mem_sigmaTensor_iff _ _).2 fun j => ?_)
      have h : k + (j : ℕ) < q := by have := j.isLt; omega
      have hj := hx ⟨k + j, h⟩
      have e : ((k + 2 * radius8 : ℕ) : ℝ) - (((⟨k + j, h⟩ : Fin q) : ℕ) : ℝ) - radius8 = radius8 - ((j : ℕ) : ℝ) := by
        push_cast
        ring
      rw [e] at hj
      simpa only [dif_pos h] using hj
    · rw [LocalModels.mem_sigmaTensor_iff]
      intro i
      by_cases hi : k + 2 * radius8 ≤ (i : ℕ)
      · have hle : ((k + 2 * radius8 : ℕ) : ℝ) - ((i : ℕ) : ℝ) ≤ 0 := by
          have : ((k + 2 * radius8 : ℕ) : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hi
          linarith
        rw [Filtration2.zero_step, if_pos hle]
        exact SubmoduleModel.Sub.mem_top2 _
      · simp only [if_neg hi]
        exact Submodule.zero_mem _
    · funext i
      rw [Pi.add_apply, mult_matrix_x_pow_apply]
      by_cases hi : k + 2 * radius8 ≤ (i : ℕ)
      · rw [dif_neg (by omega), if_pos hi, zero_add]
      · rw [if_neg hi, add_zero]
        by_cases hk : k ≤ (i : ℕ)
        · rw [dif_pos ⟨hk, by omega⟩, dif_pos (by omega)]
          congr 1
          ext
          simp only
          omega
        · rw [dif_neg (by omega)]
          refine (eq_zero_of_mem_bot (step_eq_bot_of_ge hz ?_) (hx i)).symm
          have : ((i : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : (i : ℕ) + 1 ≤ k)
          push_cast
          linarith
  · rintro ⟨u, hu, w, hw, rfl⟩ i
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hu
    rw [LocalModels.mem_sigmaTensor_iff] at hy hw
    have hsplit : (fun _ : Unit => (act2 M.W (multMatrix ((X : K[X]) ^ k) (2 * radius8) q) y + w) i) =
        (fun _ : Unit => act2 M.W (multMatrix ((X : K[X]) ^ k) (2 * radius8) q) y i) + fun _ : Unit => w i := rfl
    rw [hsplit]
    refine Submodule.add_mem _ ?_ ?_
    · rw [mult_matrix_x_pow_apply]
      split_ifs with h
      · have hYi := hy ⟨(i : ℕ) - k, h.2⟩
        have e : (radius8 : ℝ) - (((⟨(i : ℕ) - k, h.2⟩ : Fin (2 * radius8)) : ℕ) : ℝ) =
            ((k + 2 * radius8 : ℕ) : ℝ) - ((i : ℕ) : ℝ) - radius8 := by
          simp only [Nat.cast_sub h.1]
          push_cast
          ring
        rw [e] at hYi
        exact hYi
      · exact Submodule.zero_mem _
    · have hle : (0 : M.F).step (((k + 2 * radius8 : ℕ) : ℝ) - ((i : ℕ) : ℝ)) ≤
          z.step (((k + 2 * radius8 : ℕ) : ℝ) - ((i : ℕ) : ℝ) - radius8) := by
        rw [Filtration2.zero_step]
        split_ifs with h0
        · rw [step_eq_top_of_le hz (by linarith)]
        · exact bot_le
      exact SubmoduleModel.Sub.le_iff_mem.1 hle _ (hw i)

theorem shiftedJetFiltration_step_ceil {z : M.F} {radius8 : ℕ} (hz : IsIntegerStep z radius8) (q : ℕ) (a : ℝ) :
    (shiftedJetFiltration (z.translate2 radius8) q).step a = (shiftedJetFiltration (z.translate2 radius8) q).step ((⌈a⌉ : ℤ) : ℝ) := by
  rw [shiftedJetFiltration_step_eq, shiftedJetFiltration_step_eq]
  congr 1
  funext i
  rw [hz.1 (a - ((i : ℕ) : ℝ) - radius8), hz.1 (((⌈a⌉ : ℤ) : ℝ) - ((i : ℕ) : ℝ) - radius8)]
  simp only [Int.ceil_sub_natCast, Int.ceil_intCast]

end ZetaTheory.Probabilistic.JetComparison.Preliminaries
