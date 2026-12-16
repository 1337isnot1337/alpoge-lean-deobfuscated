/- Reading edition
Transfers uniform residues from split to updated families. For α ≠ γ, positive depth, a
joint box law, admissible paths and interlacing tails, replacing Z α by Z α + u • Z γ at
finite places or u • Z α + Z γ at infinite places preserves W.ν at admissible places.
-/

module

public import P.Auxiliary.H.HeightLowerBoundsAndValuationInvariance

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.GrowthScaleModels.PairSplit

open HeightModel

variable {R : GrowthScale} {a b c : ℕ → ℕ} (W : HeightEstimateModel R a b c)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntegerProcess} {z : σ → ℕ → ℝ} {α γ : σ} {u : ℕ → ℕ}

theorem independent_update_of_split (hDataZ : R.JointBoxLaw Z z) (hNe : α ≠ γ) {L Y : IntegerProcess} (hL : ∀ i,
    Loc (L i)) (hY : ∀ i, Loc (Y i))
    {p q : ℝ} (h : R.UniformResiduesBelowDepth (Sum.elim (fun _ : Unit => L) (Sum.elim (fun _ : Unit =>
        Y) fun δ : RemainingIndex α γ => Z δ))
      (Sum.elim (fun _ => p) (Sum.elim (fun _ => q) fun δ => R.budget (z δ)))) :
    R.UniformResiduesBelowDepth (Function.update (Function.update Z γ Y) α L)
      (Function.update (Function.update (fun δ => R.budget (z δ)) γ q) α p) := by
  rw [← sum_elim_split_eq_update hNe, ← sum_elim_split_eq_update hNe]
  refine h.comp ?_ _
  rintro (_ | _ | δ)
  exacts [hL, hY, hDataZ.1 δ]

theorem valuation_fin_transvect (hn : 0 < R.n) (h : (Place2.fin u).IsAdmissiblePlace R) (hDataZ : R.JointBoxLaw Z z) (hNe : α ≠ γ)
    (hP : R.AdmissiblePathPair (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : RemainingIndex α γ => Z δ) (z α) (z γ) (fun δ => z δ) u)
    {w : σ × Fin R.n → ℝ≥0} (hw : InterlacingTails (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν (.fin u) (W.K (Function.update Z α (Z α + asIntegerSequence u • Z γ)) w) = W.ν (.fin u) (W.K Z w) := by
  obtain ⟨hdt, hBudgetRel, -, hUpdateBound⟩ := hP.budget_relations
  have hL := hP.box_law_add_smul_right ()
  have hStruct := (BoxLawsWithUniformResidues.of_joint_box_law hDataZ).row_update hNe (β := 1) (χ :=
      asIntegerSequence u) (GrowthScale.exponential_bound_const 1) (by simp)
    ⟨_, by rwa [one_smul]⟩
  rw [one_smul] at hStruct
  refine valuation_update_eq W hn h hP.depth hDataZ hNe (hP.eventually_eq_add_log.mono fun _ h =>
      h.ge) hBudgetRel hdt hw hL hUpdateBound (hDataZ.coordinate2 γ) rfl
    (by rw [Function.update_eq_self]; rfl) hStruct.2 ?_ rfl
  have un := independent_update_of_split hDataZ hNe (hL.1 ()) (hDataZ.1 γ) hP.mod_equidist_add_smul_right
  rwa [Function.update_eq_self] at un

theorem valuation_inf_transvect (hn : 0 < R.n) (h : (Place2.inf u).IsAdmissiblePlace R) (hDataZ : R.JointBoxLaw Z z) (hNe : α ≠ γ)
    (hP : R.AdmissiblePathPair (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : RemainingIndex α γ => Z δ) (z α) (z γ) (fun δ => z δ) u)
    {w : σ × Fin R.n → ℝ≥0} (hw : InterlacingTails (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν (.inf u) (W.K (Function.update Z α (asIntegerSequence u • Z α + Z γ)) w) = W.ν (.inf u) (W.K Z w) := by
  obtain ⟨hdt, hBudgetRel, hUpdateBound, -⟩ := hP.budget_relations
  have hL := hP.box_law_smul_left_add ()
  have hStruct : BoxLawsWithUniformResidues R (Function.update (Function.update Z γ (Z α)) α (asIntegerSequence u • Z α + Z γ)) := by
    have hSwapStruct := ((BoxLawsWithUniformResidues.of_joint_box_law hDataZ).comp (Equiv.swap α γ).toEmbedding).row_update
        hNe (β := 1) (χ := asIntegerSequence u)
      (GrowthScale.exponential_bound_const 1) (by simp) ⟨_, by simpa [add_comm] using hL⟩
    convert hSwapStruct using 1
    funext δ
    by_cases h₁ : δ = α
    · simp [h₁, add_comm]
    · by_cases h₂ : δ = γ
      · simp [h₂, hNe.symm]
      · simp [h₁, h₂, Equiv.swap_apply_of_ne_of_ne]
  refine valuation_update_eq W hn h hP.depth hDataZ hNe (hP.eventually_eq_add_log.mono fun _ h =>
      h.ge) hBudgetRel hdt hw hL hUpdateBound (hDataZ.coordinate2 α) hBudgetRel
    rfl hStruct.2 (independent_update_of_split hDataZ hNe (hL.1 ()) (hDataZ.1 α) hP.mod_equidist_smul_left_add) ?_
  have hUpdateEq := W.combination_update_elementary _ γ α (-asIntegerSequence u) 1 w hNe.symm hStruct.1
      hStruct.2 h.2.1.neg2 (GrowthScale.exponential_bound_const 1)
    (h.1.mono fun i (hi : 2 ≤ u i) => by simp; omega) ⟨_, by simpa [hNe.symm] using hDataZ.coordinate2 γ⟩ fun l => (hw l).1
  refine Eq.trans (congrArg (W.K · w) ?_) hUpdateEq
  rw [Function.update_comm hNe, Function.update_idem]
  simp [hNe.symm, Place2.combineProcesses]

end AuxiliaryTheory.GrowthScaleModels.PairSplit
