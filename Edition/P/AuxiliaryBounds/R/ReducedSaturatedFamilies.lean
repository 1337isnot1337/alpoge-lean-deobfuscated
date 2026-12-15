/- Reading edition
Reduces a saturated graded family modulo a prime, shows the reduction stays shift stable,
monotone and of finite degree with the same growth rate, and builds the resulting reduced
filtration on generic fibers.
-/

module

public import P.AuxiliaryBounds.P.PrimeWeightingsAndDigitCones
public import P.ZeroEstimates.U.UnipotentShearMatrix
public import P.Auxiliary.S.SupportFiltrationTransformationsPart2
public import P.Auxiliary.L.LocalPairingProperties
public import P.Auxiliary.G.GenericFiberFrobeniusScaling
public import P.Auxiliary.P.ProjectiveFiltrationLocalPairing
public import P.Auxiliary.L.LocalMapDefectsAndReduction
public import P.Auxiliary.E.EvaluationRowsAndTruncation
public import P.Auxiliary.T.TwistedRelativeRankIdentities
public import P.Auxiliary.O.OffsetEvaluationSlopeEstimates
public import P.ZeroEstimates.F.FiltrationInvariantDeterminedByStepValues

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone LocalModels

variable {A : ArithmeticModel} (P : Nat.Primes)

def reducedGradedFamily (𝔟 : SaturatedFamily A.M) : StructuralData (A.res P).M := fun e => A.red P (𝔟.b e)

theorem reducedGradedFamily_shiftStable (𝔟 : SaturatedFamily A.M) : (reducedGradedFamily P 𝔟).IsShiftStable := by
  intro α β e
  have hcast : ∀ (R : Type) [CommRing R] (a b : ℤ), intMatrixCast R (shiftMatrix a b e) = shiftMatrix (a : R) (b : R) e := by
    intro R _ a b
    ext i j
    simp only [intMatrixCast, Matrix.map_apply, shiftMatrix]
    split_ifs <;> simp
  have key : ∀ a b : ℤ,
      (A.red P (𝔟.b e)).map (shiftMatrix (a : algClosureZMod P) (b : algClosureZMod P) e) ≤ A.red P (𝔟.b (e + 1)) := by
    intro a b
    have h1 := (A.red_shift_bounds P (shiftMatrix a b e) (𝔟.b e)).1
    rw [hcast] at h1
    refine h1.trans ((A.red P).monotone ?_)
    rw [hcast]
    exact 𝔟.sat.mul _ _ e
  have hsplit : shiftMatrix α β e = α • shiftMatrix (1 : algClosureZMod P) 0 e + β • shiftMatrix (0 : algClosureZMod P) 1 e := by
    ext i j
    simp only [shiftMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  show (A.red P (𝔟.b e)).map (shiftMatrix α β e) ≤ A.red P (𝔟.b (e + 1))
  rw [hsplit]
  refine (EvaluationDefects.map_add_le_sup _ _ _).trans (sup_le ?_ ?_)
  · refine (SubmoduleModel.Sub.map_smul_matrix_le _ _ _).trans ?_
    simpa using key 1 0
  · refine (SubmoduleModel.Sub.map_smul_matrix_le _ _ _).trans ?_
    simpa using key 0 1

def reducedSaturatedFamily (𝔟 : SaturatedFamily A.M) : SaturatedFamily (A.res P).M := SaturatedFamily.gen (reducedGradedFamily P 𝔟) (reducedGradedFamily_shiftStable P 𝔟)

theorem dim_map_le_of_shiftStable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {a : StructuralData M} (h : a.IsShiftStable) {ρ : ℝ}
    (hlg : ∀ e : ℕ, FiniteRankModel.size2 (a e) ≤ e * ρ) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    FiniteRankModel.size2 (M := M) ((a e).map (evalRow p e)) ≤ ρ := by
  set L := FiniteRankModel.size2 (M := M) ((a e).map (evalRow p e))
  have step : ∀ j : ℕ, FiniteRankModel.size2 (a (e + j)) + L ≤ FiniteRankModel.size2 (a (e + j + 1)) := by
    intro j
    have h1 := LinearProducts.dim_eq_eval_add_comap_shift (M := M) hp (a (e + j + 1))
    have h2 : a (e + j) ≤ (a (e + j + 1)).comap2 (shiftMatrix p.2 (-p.1) (e + j)) :=
      SubmoduleModel.Sub.map_le_iff_le_comap2.1 (h _ _ _)
    have h3 : (a e).map (evalRow p e) ≤ (a (e + j + 1)).map (evalRow p (e + j + 1)) :=
      LinearProducts.monotone_eval_image h hp (by omega)
    have h4 := FiniteRankModel.dim_mono h2
    have h5 := FiniteRankModel.dim_mono h3
    linarith
  have ind : ∀ j : ℕ, j * L + FiniteRankModel.size2 (a e) ≤ FiniteRankModel.size2 (a (e + j)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := step j
      have h' : FiniteRankModel.size2 (a (e + (j + 1))) = FiniteRankModel.size2 (a (e + j + 1)) := rfl
      push_cast
      linarith
  have hj : ∀ j : ℕ, (j : ℝ) * L ≤ (e + j) * ρ := by
    intro j
    have := ind j
    have := hlg (e + j)
    have := FiniteRankModel.dim_nonneg (a e)
    push_cast at *
    linarith
  by_contra hc
  push_neg at hc
  obtain ⟨j, hj'⟩ := exists_nat_gt ((e * ρ) / (L - ρ))
  have hpos : 0 < L - ρ := by linarith
  have := hj j
  rw [div_lt_iff₀ hpos] at hj'
  nlinarith

theorem reducedSaturated_finiteDegree {𝔟 : SaturatedFamily A.M} (h : 𝔟.HasFiniteDegree) :
    (reducedSaturatedFamily P 𝔟).HasFiniteDegree ∧ (reducedSaturatedFamily P 𝔟).growthRate = 𝔟.growthRate ∧ (reducedSaturatedFamily P 𝔟).degree4 ≤ 𝔟.degree4 ∧
      ∀ e, reducedGradedFamily P 𝔟 e ≤ (reducedSaturatedFamily P 𝔟).b e := by
  have h0 : FiniteRankModel.size2 (𝔟.b 0) = 0 := LinearProducts.dim_fin_zero _
  have hle : ∀ e : ℕ, FiniteRankModel.size2 (reducedGradedFamily P 𝔟 e) ≤ e * 𝔟.growthRate := by
    intro e
    have := 𝔟.monotone_growth_deficit (Nat.zero_le e)
    simp only [reducedGradedFamily, A.dim_red]
    simp only [Nat.cast_zero, zero_mul, h0] at this
    linarith
  have hMappedBound : ∀ s e, FiniteRankModel.size2 (M := (A.res P).M) ((reducedGradedFamily P 𝔟 e).map (evalRow (point2 s) e)) ≤ 𝔟.growthRate :=
    fun s e => dim_map_le_of_shiftStable (reducedGradedFamily_shiftStable P 𝔟) hle (pointToModel_ne_zero s) e
  have hlg : ∀ e : ℕ, e * 𝔟.growthRate - 𝔟.degree4 ≤ FiniteRankModel.size2 (reducedGradedFamily P 𝔟 e) := by
    intro e
    simp only [reducedGradedFamily, A.dim_red]
    have := le_ciSup h e
    unfold SaturatedFamily.degree4
    linarith
  obtain ⟨h1, h2, h3, h4, -⟩ := SaturatedFamily.gen_finiteDegree_of_linear_bounds (reducedGradedFamily_shiftStable P 𝔟) 𝔟.growthRate 𝔟.degree4 hMappedBound hlg
  exact ⟨h1, h2, h3, h4⟩

theorem reducedSaturated_mono {𝔟 otherFamily4 : SaturatedFamily A.M} (h : 𝔟 ≤ otherFamily4) : reducedSaturatedFamily P 𝔟 ≤ reducedSaturatedFamily P otherFamily4 := by
  rw [SaturatedFamily.le_iff_pointwise]
  intro e
  show (reducedGradedFamily P 𝔟).saturation2 e ≤ (reducedGradedFamily P otherFamily4).saturation2 e
  rw [LinearProducts.saturation_eq_iSup_comap, LinearProducts.saturation_eq_iSup_comap]
  refine iSup_mono fun x => ?_
  exact SubmoduleModel.Sub.comap_mono2 _ ((A.red P).monotone (SaturatedFamily.le_iff_pointwise.1 h _))

theorem genericFiber_reduced_monotone (p : algClosureZMod P × algClosureZMod P) : Monotone fun 𝔟 : SaturatedFamily A.M => (reducedSaturatedFamily P 𝔟).eval2 p :=
  fun _ _ h => SaturatedFamily.eval_mono (reducedSaturated_mono P h) p

theorem genericFiber_reduced_top {p : algClosureZMod P × algClosureZMod P} (hp : p ≠ 0) :
    (reducedSaturatedFamily P (SaturatedFamily.const (⊤ : A.M.Sub Unit))).eval2 p = ⊤ := by
  obtain ⟨-, hrk, -, -⟩ := reducedSaturated_finiteDegree P (SaturatedFamily.const_finiteDegree_and_degree_zero (⊤ : A.M.Sub Unit)).1
  apply Truncation.eq_of_le_of_dim_le2 le_top
  rw [(reducedSaturatedFamily P _).dim_eval_eq_growthRate hp, hrk, SaturatedFamily.growthRate_const, ← A.dim_red P (⊤ : A.M.Sub Unit), ArithmeticModel.red_top]

theorem genericFiber_reduced_bot (p : algClosureZMod P × algClosureZMod P) : (reducedSaturatedFamily P (SaturatedFamily.const (⊥ : A.M.Sub Unit))).eval2 p = ⊥ := by
  obtain ⟨-, hrk, -, -⟩ := reducedSaturated_finiteDegree P (SaturatedFamily.const_finiteDegree_and_degree_zero (⊥ : A.M.Sub Unit)).1
  rw [SaturatedFamily.growthRate_const, FiniteRankModel.dim_bot] at hrk
  have hb : ∀ e, (reducedSaturatedFamily P (SaturatedFamily.const (⊥ : A.M.Sub Unit))).b e = ⊥ := by
    intro e
    have := (reducedSaturatedFamily P (SaturatedFamily.const (⊥ : A.M.Sub Unit))).monotone_growth_deficit (Nat.zero_le e)
    have h0 := LinearProducts.dim_fin_zero (M := (A.res P).M) ((reducedSaturatedFamily P (SaturatedFamily.const (⊥ : A.M.Sub Unit))).b 0)
    simp only [Nat.cast_zero, zero_mul, h0, hrk, mul_zero] at this
    exact (Truncation.eq_of_le_of_dim_le2 bot_le (by rw [FiniteRankModel.dim_bot]; linarith)).symm
  simp [SaturatedFamily.eval2, hb]

open Classical in
def filtrationFiber (c : SaturatedFiltration A.M) (p : algClosureZMod P × algClosureZMod P) : (A.res P).M.F :=
  if hp : p ≠ 0 then (c.map_steps_form_filtration _ (genericFiber_reduced_monotone P p) (genericFiber_reduced_top P hp) (genericFiber_reduced_bot P p)).toFiltration3 else 0

theorem reducedFiltration_step (c : SaturatedFiltration A.M) {p : algClosureZMod P × algClosureZMod P} (hp : p ≠ 0) (a : ℝ) :
    (filtrationFiber P c p).step a = (reducedSaturatedFamily P (c.step a)).eval2 p := by
  simp [filtrationFiber, hp]

theorem reducedFiltration_groupLaw_eq (c : SaturatedFiltration A.M) {p : algClosureZMod P × algClosureZMod P} (hp : p ≠ 0) {p' : ℚ × ℚ} (hp' : p' ≠ 0) :
    (filtrationFiber P c p).extendedGroupLaw = (c.eval2 p').extendedGroupLaw := by
  apply invariant_eq_of_val_step_eq
  intro a
  rw [reducedFiltration_step P c hp a, FiniteRankModel.val_eq_dim, FiniteRankModel.val_eq_dim, (reducedSaturatedFamily P _).dim_eval_eq_growthRate hp,
    (reducedSaturated_finiteDegree P (c.deg a)).2.1, show (c.eval2 p').step a = (c.step a).eval2 p' from IsFiltration.toFiltration_step _ a,
    (c.step a).dim_eval_eq_growthRate hp']

end ZeroEstimates
