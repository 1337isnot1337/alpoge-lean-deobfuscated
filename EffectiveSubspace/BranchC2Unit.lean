import EffectiveSubspace.BranchC2Helpers

/-!
# Effective Subspace Branch C2 Unit-Form Target Reductions

Reading edition of project 11 UnitForm Spine-C target modules:
- `P.M62122` (lines 14–473): `unitForm_weightedEvalReduction_of_specs` and
  `unitForm_weightedEvalReduction` (`UnitFormWeightedEvalReduction`)
- `P.M98537` (lines 41–361): `unitFormUnitProdPoly` and `unitForm_evalDivisibilityReduction`
  (`UnitFormEvalDivisibilityReduction`)
- `P.M17407` (lines 8–186): `unitForm_binaryFormReductionAssembly`
  (`UnitFormBinaryFormReductionAssembly`)
-/

open scoped BigOperators
open MvPolynomial
open RationalAbcReading
open RationalAbcReading.Auxiliary
open RationalAbcReading.Certificates
open RationalAbcReading.Membership
open RationalAbcReading.Preliminary
open RationalAbcReading.WeightedCount.Support
open RationalAbcReading.WeightedPoint

noncomputable section

namespace EffectiveSubspaceReading

/-! ## Weighted Evaluation Reduction (`P.M62122`) -/

section WeightedEval62122

variable {p : ℕ} [Fact p.Prime] (N q d t u : ℕ) {R : Type} [CommRing R]

-- Project 11 · P.M62122 · lines 14–243
theorem evalWitt_unitFormRowCombination_mem_weightAtMost_one (hL : LinearCombinationWeightSpec)
    (i : Fin d) (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p))
    {P : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : Fin N => auxWittDepth N q t + 1}
    {γ : ℝ} (hP : P ∈ weightAtMost p _ (PrimeFieldClosure p) 1 γ) :
    evalWitt (PrimeFieldClosure p) (fun _ : Fin N => auxWittDepth N q t + 1)
        (unitFormRowCombination p N q d (auxWittDepth N q t + 1) i a) P ∈
      weightAtMost p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) (PrimeFieldClosure p) 1 γ := by
  have h := evalWitt_mem_weightAtMost_of_scaled (fun _ : Fin N => auxWittDepth N q t + 1)
    (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
    (unitFormRowCombination p N q d (auxWittDepth N q t + 1) i a) zero_le_one
    (fun l j hj => mem_weightAtMost_iff.2 fun a' ha' => by
      obtain ⟨_, hd⟩ := hL p (PrimeFieldClosure p) _ (auxWittDepth N q t + 1) (Fin (N - 1)) a
        (fun b => (ElimVar.y b l, i)) j hj a' ha'
      rw [hd, one_mul]) hP
  rwa [one_mul] at h

private theorem fin_cases_one_one_eq_one {N : ℕ} : (Fin.cases 1 (fun _ => 1) : Fin (N + 1) → ℝ) = 1 := by
  funext l
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩ <;> simp

theorem unitForm_weightedEval_twisted_diff_mem (hL : LinearCombinationWeightSpec)
    (hS : HomogenizedSlotDegreeSpec) (hF : InverseSubstitutionSpec)
    (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ)
    (j₁ j₂ : Fin N) (i ρ₀ : Fin d) (cn : Fin d → ℕ) (W : ℕ)
    (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p))
    (P : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : Fin N => auxWittDepth N q t + 1)
    (γ : ℝ) (hDet : (σ i (B (frameSel ρ₀)).det).coeff 0 ≠ 0)
    (hP : P ∈ exactWeight p _ (PrimeFieldClosure p) 1 γ) (_hγ0 : 0 ≤ γ)
    (hγ : γ ≤ auxPolyDegreeBound N q d t) (hW : (W : ℝ) = γ * (p : ℝ) ^ auxWittDepth N q t)
    (hWs : ∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] (z : WittFamily p (Fin N) S) (x : S),
      evalWitt (PrimeFieldClosure p) (fun _ : Fin N => auxWittDepth N q t + 1)
          (fun j => WittVector.teichmuller p x * z j) P =
        x ^ W * evalWitt (PrimeFieldClosure p) (fun _ : Fin N => auxWittDepth N q t + 1) z P)
    (hCount : (auxWittDepth N q t + 1) * auxPolyDegreeBound N q d t + auxInitialExponent N q d t ≤ cn ρ₀)
    (hsum : ∑ ρ, cn ρ = auxScaleExponent N q d t * auxInitialExponent N q d t) :
    (∏ ρ, liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
          (PrimeFieldClosure p) (X (ElimVar.scale ρ, i)) ^ cn ρ) *
        liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
          (PrimeFieldClosure p) (X (ElimVar.baseScale, i)) ^ auxInitialExponent N q d t *
        evalWitt (PrimeFieldClosure p) (fun _ : Fin N => auxWittDepth N q t + 1)
          (unitFormRowCombination p N q d (auxWittDepth N q t + 1) i a) P -
      unitTwistedLowWeightTerm N q d t σ B frameSel M M₀ s j₁ j₂ i ρ₀ cn W a P ∈
      relationSpace p (PrimeFieldClosure p) (auxWittDepth N q t + 1) (auxPrimeCutoff N q d t u)
          (unitFormRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (auxWittDepth N q t + 1)) *
        weightAtMost p _ (PrimeFieldClosure p) 1 (unitFormEvalWeightBound N q d t) := by
  classical
  have hTLe : auxInitialExponent N q d t ≤ cn ρ₀ := by omega
  have hWLe : (auxWittDepth N q t + 1) * W ≤ p ^ auxWittDepth N q t * (cn ρ₀ - auxInitialExponent N q d t) := by
    have h1 : (W : ℝ) ≤ auxPolyDegreeBound N q d t * (p : ℝ) ^ auxWittDepth N q t := by
      rw [hW]; exact mul_le_mul_of_nonneg_right hγ (by positivity)
    have h2 : W ≤ auxPolyDegreeBound N q d t * p ^ auxWittDepth N q t := by exact_mod_cast h1
    have h3 : (auxWittDepth N q t + 1) * auxPolyDegreeBound N q d t ≤ cn ρ₀ - auxInitialExponent N q d t := by omega
    calc (auxWittDepth N q t + 1) * W
        ≤ (auxWittDepth N q t + 1) * (auxPolyDegreeBound N q d t * p ^ auxWittDepth N q t) :=
          Nat.mul_le_mul_left _ h2
      _ = p ^ auxWittDepth N q t * ((auxWittDepth N q t + 1) * auxPolyDegreeBound N q d t) := by ring
      _ ≤ p ^ auxWittDepth N q t * (cn ρ₀ - auxInitialExponent N q d t) := Nat.mul_le_mul_left _ h3
  have hFrobX : liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
        (PrimeFieldClosure p) (X (ElimVar.scale ρ₀, i)) =
      X (zerothCoordIdx (auxWittDepth N q t) (ElimVar.scale ρ₀, i)) ^ p ^ auxWittDepth N q t :=
    liftForm_X_eq_zerothCoordIdx_pow _ _
  have hExp : p ^ auxWittDepth N q t * cn ρ₀ =
      (p ^ auxWittDepth N q t * (cn ρ₀ - auxInitialExponent N q d t) - (auxWittDepth N q t + 1) * W) +
        (auxWittDepth N q t + 1) * W + p ^ auxWittDepth N q t * auxInitialExponent N q d t := by
    rw [Nat.sub_add_cancel hWLe, ← Nat.mul_add, Nat.sub_add_cancel hTLe]
  have hsplit : (∏ ρ, liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
          (PrimeFieldClosure p) (X (ElimVar.scale ρ, i)) ^ cn ρ) *
        liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
          (PrimeFieldClosure p) (X (ElimVar.baseScale, i)) ^ auxInitialExponent N q d t *
        evalWitt (PrimeFieldClosure p) (fun _ : Fin N => auxWittDepth N q t + 1)
          (unitFormRowCombination p N q d (auxWittDepth N q t + 1) i a) P =
      ((∏ ρ ∈ Finset.univ.erase ρ₀,
          liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
            (PrimeFieldClosure p) (X (ElimVar.scale ρ, i)) ^ cn ρ) *
        X (zerothCoordIdx (auxWittDepth N q t) (ElimVar.scale ρ₀, i)) ^
          (p ^ auxWittDepth N q t * (cn ρ₀ - auxInitialExponent N q d t) - (auxWittDepth N q t + 1) * W)) *
      ((liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
            (PrimeFieldClosure p) (X (ElimVar.scale ρ₀, i)) *
          liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
            (PrimeFieldClosure p) (X (ElimVar.baseScale, i))) ^ auxInitialExponent N q d t *
        (X (zerothCoordIdx (auxWittDepth N q t) (ElimVar.scale ρ₀, i)) ^ ((auxWittDepth N q t + 1) * W) *
          evalWitt (PrimeFieldClosure p) (fun _ : Fin N => auxWittDepth N q t + 1)
            (unitFormRowCombination p N q d (auxWittDepth N q t + 1) i a) P)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ρ₀), mul_pow, hFrobX, ← pow_mul,
      ← pow_mul, hExp, pow_add, pow_add]
    ring
  have hchain := evalWitt_unitHomog_eq N q d t hF σ B frameSel M M₀ s j₁ j₂ i ρ₀ hDet a P W hWs
  have hHomog := evalWitt_homogenized_mem_exactWeight hS
    (evalWitt_wittMatrixFamily_mem_exactWeight hL (inverseMappedMatrix p N q d σ B i (frameSel ρ₀)) hP)
  have hMulGamma : ((auxWittDepth N q t : ℝ) + 1) * γ ≤ auxPrimeCutoff N q d t u := by
    have h1 : (((auxWittDepth N q t + 1) * auxPolyDegreeBound N q d t : ℕ) : ℝ) ≤ auxPrimeCutoff N q d t u := by
      exact_mod_cast auxWittDepth_succ_mul_polyDegreeBound_le_cutoff N q d t u
    push_cast at h1
    nlinarith
  have hRowMem : ∀ j, ∀ l < auxWittDepth N q t + 1, (unitHomogRowFamily p N q d t i ρ₀ a j).coeff l ∈
      weightAtMost p _ (PrimeFieldClosure p) 1 (1 * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (auxWittDepth N q t + 1))) := by
    intro j l hl
    have h := unitHomogRowFamily_coeff_mem N q d t hL i ρ₀ a 1 1 (fun _ => 1) rfl (fun _ _ => rfl) j l hl
    rwa [fin_cases_one_one_eq_one] at h
  have hE : ∀ j, ∀ l < auxWittDepth N q t + 1, (unitHomogCorrBase p N q d t i ρ₀ a j).coeff l ∈
      exactWeight p _ (PrimeFieldClosure p) 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (auxWittDepth N q t + 1)) := by
    intro j l hl
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · simp only [unitHomogCorrBase, Fin.cases_zero, WittVector.zero_coeff]
      exact Submodule.zero_mem _
    · simp only [unitHomogCorrBase, Fin.cases_succ]
      exact mem_exactWeight_iff.2 fun a' ha' =>
        (hL p (PrimeFieldClosure p) _ (auxWittDepth N q t + 1) (Fin (N - 1)) (fun b => -a b)
          (fun b => ((.inl (ρ₀, k, b) : ElimEqIdx N q d), i)) l hl a' ha').2
  have hEval := evalWitt_add_sub_lowOrder_mem_relationSpace_mul
    (unitHomogMatrixTransform p N q d t σ B i (frameSel ρ₀) P) hHomog hMulGamma zero_le_one
    (unitHomogRowFamily p N q d t i ρ₀ a)
    (unitHomogCorrFamily p N q d t σ B frameSel M M₀ s j₁ j₂ i ρ₀ a)
    (unitFormRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (auxWittDepth N q t + 1))
    (unitHomogCorrBase p N q d t i ρ₀ a) hRowMem hE (fun _ => rfl)
  have hProdEq : (∏ ρ, liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
          (PrimeFieldClosure p) (X (ElimVar.scale ρ, i)) ^ cn ρ) *
        liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
          (PrimeFieldClosure p) (X (ElimVar.baseScale, i)) ^ auxInitialExponent N q d t *
        evalWitt (PrimeFieldClosure p) (fun _ : Fin N => auxWittDepth N q t + 1)
          (unitFormRowCombination p N q d (auxWittDepth N q t + 1) i a) P -
      unitTwistedLowWeightTerm N q d t σ B frameSel M M₀ s j₁ j₂ i ρ₀ cn W a P =
      ((∏ ρ ∈ Finset.univ.erase ρ₀,
          liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
            (PrimeFieldClosure p) (X (ElimVar.scale ρ, i)) ^ cn ρ) *
        X (zerothCoordIdx (auxWittDepth N q t) (ElimVar.scale ρ₀, i)) ^
          (p ^ auxWittDepth N q t * (cn ρ₀ - auxInitialExponent N q d t) - (auxWittDepth N q t + 1) * W)) *
      (((liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
            (PrimeFieldClosure p) (X (ElimVar.scale ρ₀, i)) *
          liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
            (PrimeFieldClosure p) (X (ElimVar.baseScale, i))) ^ auxInitialExponent N q d t -
        liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
          (PrimeFieldClosure p) (X (ElimVar.scaledScalar ρ₀, i)) ^ auxInitialExponent N q d t) *
        (X (zerothCoordIdx (auxWittDepth N q t) (ElimVar.scale ρ₀, i)) ^ ((auxWittDepth N q t + 1) * W) *
          evalWitt (PrimeFieldClosure p) (fun _ : Fin N => auxWittDepth N q t + 1)
            (unitFormRowCombination p N q d (auxWittDepth N q t + 1) i a) P)) +
      (((∏ ρ ∈ Finset.univ.erase ρ₀,
          liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
            (PrimeFieldClosure p) (X (ElimVar.scale ρ, i)) ^ cn ρ) *
        X (zerothCoordIdx (auxWittDepth N q t) (ElimVar.scale ρ₀, i)) ^
          (p ^ auxWittDepth N q t * (cn ρ₀ - auxInitialExponent N q d t) - (auxWittDepth N q t + 1) * W)) *
        liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
          (PrimeFieldClosure p) (X (ElimVar.scaledScalar ρ₀, i)) ^ auxInitialExponent N q d t) *
      (evalWitt (PrimeFieldClosure p) (fun _ : Fin (N + 1) => auxWittDepth N q t + 1)
          (unitHomogRowFamily p N q d t i ρ₀ a +
            unitHomogCorrFamily p N q d t σ B frameSel M M₀ s j₁ j₂ i ρ₀ a)
          (unitHomogMatrixTransform p N q d t σ B i (frameSel ρ₀) P) -
        unitLowOrderExpansion p N q d t σ B frameSel M M₀ s j₁ j₂ i ρ₀ a P) := by
    rw [hsplit, unitTwistedLowWeightTerm, ← hchain]
    ring
  rw [hProdEq]
  have hpPos : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hRem := natCast_sub_div_pow_eq (p := p) hW hTLe hWLe hpPos
  have hProdBound : (∏ ρ ∈ Finset.univ.erase ρ₀,
        liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
          (PrimeFieldClosure p) (X (ElimVar.scale ρ, i)) ^ cn ρ) *
      X (zerothCoordIdx (auxWittDepth N q t) (ElimVar.scale ρ₀, i)) ^
        (p ^ auxWittDepth N q t * (cn ρ₀ - auxInitialExponent N q d t) - (auxWittDepth N q t + 1) * W) ∈
      weightAtMost p _ (PrimeFieldClosure p) 1
        (((auxScaleExponent N q d t * auxInitialExponent N q d t : ℕ) : ℝ) - auxInitialExponent N q d t -
          ((auxWittDepth N q t : ℝ) + 1) * γ) := by
    have h1 := prod_mem_weightAtMost_sum' (p := p) (K := PrimeFieldClosure p) (ω := 1)
      (Finset.univ.erase ρ₀)
      (fun ρ => liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
        (PrimeFieldClosure p) (X (ElimVar.scale ρ, i)) ^ cn ρ)
      (fun ρ => (cn ρ : ℝ) * 1)
      (fun ρ _ => pow_mem_weightAtMost (liftForm_X_mem_weightAtMost_of_const (auxWittDepth N q t) 1 _) (cn ρ))
    have h2 := X_zero_pow_mem_weightAtMost (p := p) (K := PrimeFieldClosure p)
      (ι := ElimVar N q d × Fin d) (auxWittDepth N q t) 1 (ElimVar.scale ρ₀, i)
      (p ^ auxWittDepth N q t * (cn ρ₀ - auxInitialExponent N q d t) - (auxWittDepth N q t + 1) * W)
    refine mem_weightAtMost_of_le (mul_mem_weightAtMost h1 h2) (le_of_eq ?_)
    have hs : (∑ ρ ∈ Finset.univ.erase ρ₀, (cn ρ : ℝ)) =
        ((auxScaleExponent N q d t * auxInitialExponent N q d t : ℕ) : ℝ) - cn ρ₀ := by
      have := Finset.sum_erase_add Finset.univ cn (Finset.mem_univ ρ₀)
      rw [hsum] at this
      have h' : ((∑ ρ ∈ Finset.univ.erase ρ₀, cn ρ : ℕ) : ℝ) + cn ρ₀ =
          ((auxScaleExponent N q d t * auxInitialExponent N q d t : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at h' ⊢
      linarith
    have e1 : ((p ^ auxWittDepth N q t * (cn ρ₀ - auxInitialExponent N q d t) -
          (auxWittDepth N q t + 1) * W : ℕ) : ℝ) *
        ((1 : ElimVar N q d × Fin d → ℝ) (ElimVar.scale ρ₀, i) / (p : ℝ) ^ auxWittDepth N q t) =
        (cn ρ₀ : ℝ) - auxInitialExponent N q d t - ((auxWittDepth N q t : ℝ) + 1) * γ := by
      rw [Pi.one_apply, mul_one_div, hRem]
    rw [e1]
    simp only [mul_one, hs]
    push_cast
    ring
  have hBoundLe := evalWeightBound_lower N q d t
  have hBoundLeR : (auxInitialExponent N q d t : ℝ) * (auxScaleExponent N q d t + 1) +
      auxPolyDegreeBound N q d t + 1 ≤ unitFormEvalWeightBound N q d t := by
    exact_mod_cast hBoundLe
  have hOneLeT : (1 : ℝ) ≤ auxInitialExponent N q d t := by
    have := four_add_four_mul_le_auxInitialExponent N q d t
    have h4 : 1 ≤ auxInitialExponent N q d t := by omega
    exact_mod_cast h4
  have hCastMul : ((auxScaleExponent N q d t * auxInitialExponent N q d t : ℕ) : ℝ) =
      (auxScaleExponent N q d t : ℝ) * auxInitialExponent N q d t := by
    push_cast; ring
  refine add_mem ?_ ?_
  · have hx : liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
          (PrimeFieldClosure p) (X (ElimVar.scale ρ₀, i)) *
        liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
          (PrimeFieldClosure p) (X (ElimVar.baseScale, i)) ∈
        weightAtMost p _ (PrimeFieldClosure p) 1 2 := by
      have h := mul_mem_weightAtMost
        (liftForm_X_mem_weightAtMost_of_const (p := p) (K := PrimeFieldClosure p)
          (ι := ElimVar N q d × Fin d) (auxWittDepth N q t) 1 (ElimVar.scale ρ₀, i))
        (liftForm_X_mem_weightAtMost_of_const (p := p) (K := PrimeFieldClosure p)
          (ι := ElimVar N q d × Fin d) (auxWittDepth N q t) 1 (ElimVar.baseScale, i))
      refine mem_weightAtMost_of_le h (le_of_eq ?_)
      simp only [Pi.one_apply]; norm_num
    have hy : liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
          (PrimeFieldClosure p) (X (ElimVar.scaledScalar ρ₀, i)) ∈
        weightAtMost p _ (PrimeFieldClosure p) 1 2 :=
      mem_weightAtMost_of_le
        (liftForm_X_mem_weightAtMost_of_const (p := p) (K := PrimeFieldClosure p)
          (ι := ElimVar N q d × Fin d) (auxWittDepth N q t) 1 _)
        (by simp only [Pi.one_apply]; norm_num)
    have hXPowMul : X (zerothCoordIdx (auxWittDepth N q t) (ElimVar.scale ρ₀, i)) ^
          ((auxWittDepth N q t + 1) * W) *
        evalWitt (PrimeFieldClosure p) (fun _ : Fin N => auxWittDepth N q t + 1)
          (unitFormRowCombination p N q d (auxWittDepth N q t + 1) i a) P ∈
        weightAtMost p _ (PrimeFieldClosure p) 1 (((auxWittDepth N q t : ℝ) + 1) * γ + γ) := by
      refine mem_weightAtMost_of_le (mul_mem_weightAtMost
        (X_zero_pow_mem_weightAtMost (p := p) (K := PrimeFieldClosure p)
          (ι := ElimVar N q d × Fin d) (auxWittDepth N q t) 1
          (ElimVar.scale ρ₀, i) ((auxWittDepth N q t + 1) * W))
        (evalWitt_unitFormRowCombination_mem_weightAtMost_one N q d t hL i a
          (exactWeight_implies_upper_bound hP))) (le_of_eq ?_)
      have hp : (p : ℝ) ^ auxWittDepth N q t ≠ 0 := pow_ne_zero _
        (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
      rw [Pi.one_apply, Nat.cast_mul, hW]
      push_cast
      field_simp
    have hrel : liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
          (PrimeFieldClosure p) (X (ElimVar.scale ρ₀, i)) *
        liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
          (PrimeFieldClosure p) (X (ElimVar.baseScale, i)) -
        liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
          (PrimeFieldClosure p) (X (ElimVar.scaledScalar ρ₀, i)) ∈
        relationSpace p (PrimeFieldClosure p) (auxWittDepth N q t + 1) (auxPrimeCutoff N q d t u)
          (unitFormRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (auxWittDepth N q t + 1)) := by
      rw [← neg_sub]
      exact neg_mem (liftForm_unitScaledScalar_sub_mem N q d t u σ B frameSel M M₀ s j₁ j₂ i ρ₀)
    have h := mul_mem_mul_weightAtMost_left_one _
      (pow_sub_pow_mul_mem_mul_weightAtMost _ (by norm_num) hx hy hXPowMul hrel
        (auxInitialExponent N q d t)) hProdBound
    refine mem_mul_weightAtMost_of_le _ h ?_
    nlinarith [hCastMul, hBoundLeR, hγ, hOneLeT]
  · have hMem := pow_mem_weightAtMost (liftForm_X_mem_weightAtMost_of_const (p := p)
      (K := PrimeFieldClosure p) (ι := ElimVar N q d × Fin d) (auxWittDepth N q t) 1 (ElimVar.scaledScalar ρ₀, i))
      (auxInitialExponent N q d t)
    have h := mul_mem_mul_weightAtMost_left_one _ hEval (mul_mem_weightAtMost hProdBound hMem)
    refine mem_mul_weightAtMost_of_le _ h ?_
    simp only [Pi.one_apply, mul_one, one_mul]
    nlinarith [hCastMul, hBoundLeR, hγ, hOneLeT]

end WeightedEval62122

section MainWeightedEval62122

variable {p : ℕ} [Fact p.Prime]

-- Project 11 · P.M62122 · lines 248–473
theorem weightAtMost_of_exactWeight_and_slot_bounds {m N : ℕ}
    {P' : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : Fin N => m + 1} {D L S0 w : ℝ}
    (c : Fin N → ℝ) (hP' : P' ∈ exactWeight p _ (PrimeFieldClosure p) 1 D)
    (hfr : ∀ k, P' ∈ weightAtLeast p _ (PrimeFieldClosure p) (indicatorWeight {k}) L)
    (hD : D ≤ N * L + S0) (hc1 : ∀ k, c k ≤ 1) :
    P' ∈ weightAtMost p _ (PrimeFieldClosure p) (fun k => w + c k) (w * D + (L * ∑ k, c k + S0)) := by
  refine mem_weightAtMost_iff.2 fun b hb => ?_
  have hd : ∀ k, L ≤ indexWeight p (indicatorWeight {k}) b := fun k =>
    mem_weightAtLeast_iff.1 (hfr k) b hb
  have hSumWeights : ∑ k, indexWeight p (indicatorWeight {k}) b = D := by
    rw [← mem_exactWeight_iff.1 hP' b hb, indexWeight_eq_sum_indicator 1 b]
    simp
  rw [indexWeight_eq_sum_indicator]
  have hk : ∀ k, (w + c k) * indexWeight p (indicatorWeight {k}) b ≤
      w * indexWeight p (indicatorWeight {k}) b + (c k * L + (indexWeight p (indicatorWeight {k}) b - L)) :=
    fun k => by nlinarith [hd k, hc1 k]
  refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hSumWeights, Finset.sum_add_distrib, ← Finset.sum_mul,
    Finset.sum_sub_distrib, hSumWeights, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith

theorem unitForm_weightedEvalReduction_of_specs (hL : LinearCombinationWeightSpec)
    (hS : HomogenizedSlotDegreeSpec) (hR : RelationSlotDegreeSpec)
    (hT : ExactWeightHomogeneitySpec) (hF : InverseSubstitutionSpec) :
    UnitFormWeightedEvalReduction := by
  intro N q d t u hN hd p _ hpk R _ σ B frameSel M M₀ s j₁ j₂ hDet c h' hc hh' i a P γ hP hγ hfr
  classical
  by_cases hP0 : P = 0
  · refine ⟨0, Submodule.zero_mem _, Submodule.zero_mem _, ?_⟩
    rw [hP0, unitFormScaledEval, map_zero, mul_zero, sub_zero]
    exact Submodule.zero_mem _
  obtain ⟨W, hWCast, hWs⟩ := hT p (PrimeFieldClosure p) N (auxWittDepth N q t) P γ hP
  have hWCast := hWCast hP0
  have hγ0 : 0 ≤ γ := by
    obtain ⟨b, hb⟩ := Finset.nonempty_of_ne_empty (mt MvPolynomial.support_eq_empty.1 hP0)
    rw [← mem_exactWeight_iff.1 hP b hb]
    exact indexWeight_nonneg (fun _ => zero_le_one) b
  have hForallChoices : ∀ f : Fin (auxScaleExponent N q d t * auxInitialExponent N q d t) → Fin d,
      ∑ ρ, (Finset.univ.filter fun k => f k = ρ).card =
        auxScaleExponent N q d t * auxInitialExponent N q d t := fun f => by
    rw [← Finset.card_eq_sum_card_fiberwise (fun k _ => Finset.mem_univ (f k))]
    simp
  have hExistsRho : ∀ f : Fin (auxScaleExponent N q d t * auxInitialExponent N q d t) → Fin d, ∃ ρ,
      (auxWittDepth N q t + 1) * auxPolyDegreeBound N q d t + auxInitialExponent N q d t ≤
        (Finset.univ.filter fun k => f k = ρ).card := by
    intro f
    by_contra hcon
    push Not at hcon
    have h1 : ∑ ρ, (Finset.univ.filter fun k => f k = ρ).card <
        ∑ _ρ : Fin d, ((auxWittDepth N q t + 1) * auxPolyDegreeBound N q d t + auxInitialExponent N q d t) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun ρ _ => hcon ρ
    rw [hForallChoices f, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      auxScaleExponent_mul_auxInitialExponent] at h1
    exact lt_irrefl _ h1
  choose ρ₀ hCountLe using hExistsRho
  have he1 := one_le_auxScaleExponent N q d t hd
  have heR : (0 : ℝ) < auxScaleExponent N q d t := by exact_mod_cast he1
  have hTLower : (4 : ℝ) + 4 * d * N ≤ auxInitialExponent N q d t := by
    exact_mod_cast four_add_four_mul_le_auxInitialExponent N q d t
  have hBoundLe := evalWeightBound_lower N q d t
  have hBoundLeR : (auxInitialExponent N q d t : ℝ) * (auxScaleExponent N q d t + 1) +
      auxPolyDegreeBound N q d t + 1 ≤ unitFormEvalWeightBound N q d t := by
    exact_mod_cast hBoundLe
  have hγUpper : γ ≤ auxPolyDegreeBound N q d t := hγ
  have hPolyCast : (auxPolyDegreeBound N q d t : ℝ) =
      N * (frameSeriesShift N q t + frameOverheadParam N q) * auxInitialExponent N q d t := by
    unfold auxPolyDegreeBound; push_cast; ring
  refine ⟨∑ f, unitTwistedLowWeightTerm N q d t σ B frameSel M M₀ s j₁ j₂ i (ρ₀ f)
    (fun ρ => (Finset.univ.filter fun k => f k = ρ).card) W a P, ?_, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun f _ => ?_
    have hLow := unitLowOrderExpansion_mem_weightAtMost N q d t hL hR σ B frameSel M M₀ s j₁ j₂ i (ρ₀ f) a P
      1 1 (fun _ => 1) 2 1 1 (((auxWittDepth N q t : ℝ) + 1) * γ) rfl (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ => by norm_num) (by norm_num) (by norm_num)
      (fun l => by rw [fin_cases_one_one_eq_one]; simp) (by norm_num)
      (by
        rw [fin_cases_one_one_eq_one]
        exact exactWeight_implies_upper_bound
          (evalWitt_homogenized_mem_exactWeight hS (evalWitt_wittMatrixFamily_mem_exactWeight hL _ hP)))
    have h := unitTwistedLowWeightTerm_mem_weightAtMost N q d t σ B frameSel M M₀ s j₁ j₂ i (ρ₀ f) _ W a P
      1 1 1 _ (fun _ => rfl) rfl hLow (hForallChoices f)
    refine mem_weightAtMost_of_le h ?_
    have hTLe : auxInitialExponent N q d t ≤ (Finset.univ.filter fun k => f k = ρ₀ f).card := by
      have := hCountLe f; omega
    have hWLe : (auxWittDepth N q t + 1) * W ≤
        p ^ auxWittDepth N q t * ((Finset.univ.filter fun k => f k = ρ₀ f).card - auxInitialExponent N q d t) := by
      have h1 : (W : ℝ) ≤ auxPolyDegreeBound N q d t * (p : ℝ) ^ auxWittDepth N q t := by
        rw [hWCast]; exact mul_le_mul_of_nonneg_right hγ (by positivity)
      have h2 : W ≤ auxPolyDegreeBound N q d t * p ^ auxWittDepth N q t := by exact_mod_cast h1
      have h3 : (auxWittDepth N q t + 1) * auxPolyDegreeBound N q d t ≤
          (Finset.univ.filter fun k => f k = ρ₀ f).card - auxInitialExponent N q d t := by
        have := hCountLe f; omega
      calc (auxWittDepth N q t + 1) * W
          ≤ (auxWittDepth N q t + 1) * (auxPolyDegreeBound N q d t * p ^ auxWittDepth N q t) :=
            Nat.mul_le_mul_left _ h2
        _ = p ^ auxWittDepth N q t * ((auxWittDepth N q t + 1) * auxPolyDegreeBound N q d t) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h3
    have hpPos : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have hRem := natCast_sub_div_pow_eq (p := p) hWCast hTLe hWLe hpPos
    have e1 : ((p ^ auxWittDepth N q t * ((Finset.univ.filter fun k => f k = ρ₀ f).card -
          auxInitialExponent N q d t) - (auxWittDepth N q t + 1) * W : ℕ) : ℝ) *
        (1 / (p : ℝ) ^ auxWittDepth N q t) =
        ((Finset.univ.filter fun k => f k = ρ₀ f).card : ℝ) - auxInitialExponent N q d t -
          ((auxWittDepth N q t : ℝ) + 1) * γ := by
      rw [mul_one_div, hRem]
    rw [e1]
    push_cast
    nlinarith [hBoundLeR, hγUpper, hγ0]
  · refine Submodule.sum_mem _ fun f _ => ?_
    set A : ℝ := ((frameHeightScale N q d t : ℕ) : ℝ) with hA
    set t0 : ℝ := 1 / (2 * (auxScaleExponent N q d t : ℝ)) with ht0
    have hA1 : (1 : ℝ) ≤ A := by
      have h : 1 ≤ frameHeightScale N q d t := by unfold frameHeightScale; omega
      rw [hA]; exact_mod_cast h
    have htMul : t0 * auxScaleExponent N q d t = 1 / 2 := by rw [ht0]; field_simp
    have htPos : 0 < t0 := by rw [ht0]; positivity
    set weightBound : ℝ := ((auxWittDepth N q t : ℝ) + 1) * (2 * A + t0) * γ +
      ((frameSeriesShift N q t : ℝ) * auxInitialExponent N q d t * ∑ k, c (ρ₀ f) k +
        N * frameOverheadParam N q * auxInitialExponent N q d t) with hWeightBound
    have hP' := evalWitt_wittMatrixFamily_mem_exactWeight hL
      (inverseMappedMatrix p N q d σ B i (frameSel (ρ₀ f))) hP
    have hMemWeight : unitHomogMatrixTransform p N q d t σ B i (frameSel (ρ₀ f)) P ∈
        weightAtMost p _ (PrimeFieldClosure p)
          (Fin.cases (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0) : Fin (N + 1) → ℝ) weightBound := by
      refine evalWitt_homogenized_mem_weightAtMost hS _ ?_
      have hw : (fun k : Fin N => (auxWittDepth N q t : ℝ) *
            (Fin.cases (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0) : Fin (N + 1) → ℝ) 0 +
            (Fin.cases (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0) : Fin (N + 1) → ℝ) k.succ) =
          fun k => ((auxWittDepth N q t : ℝ) + 1) * (2 * A + t0) + c (ρ₀ f) k := by
        funext k; simp only [Fin.cases_zero, Fin.cases_succ]; ring
      rw [hw]
      have h := weightAtMost_of_exactWeight_and_slot_bounds
        (w := ((auxWittDepth N q t : ℝ) + 1) * (2 * A + t0)) (c (ρ₀ f)) hP'
        (L := (frameSeriesShift N q t : ℝ) * auxInitialExponent N q d t)
        (S0 := N * frameOverheadParam N q * auxInitialExponent N q d t)
        (fun k => hfr (frameSel (ρ₀ f)) k)
        (by rw [hPolyCast] at hγUpper; nlinarith) (fun k => (hc (ρ₀ f) k).2)
      refine mem_weightAtMost_of_le h (le_of_eq ?_)
      rw [hWeightBound]
    have hLow := unitLowOrderExpansion_mem_weightAtMost N q d t hL hR σ B frameSel M M₀ s j₁ j₂ i (ρ₀ f) a P
      (fun x => auxVarWeight N q d t c h' x.1) (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0)
      (2 * A + t0 + 2) 2 (2 * A + t0 - 2 * d * N) weightBound rfl (fun _ _ => rfl) (fun _ _ => rfl)
      (fun k => by linarith [(hc (ρ₀ f) k).2]) (le_refl _) (by linarith)
      (fun l => by
        rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
        · simp only [Fin.cases_zero]
          nlinarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) N]
        · simp only [Fin.cases_succ]; linarith [(hc (ρ₀ f) k).1])
      (by nlinarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) N]) hMemWeight
    have h := unitTwistedLowWeightTerm_mem_weightAtMost N q d t σ B frameSel M M₀ s j₁ j₂ i (ρ₀ f) _ W a P
      (fun x => auxVarWeight N q d t c h' x.1)
      (2 * A + t0) (3 * A - ((frameSeriesShift N q t : ℝ) * ∑ k, c (ρ₀ f) k +
        N * frameOverheadParam N q) + t0) _
      (fun _ => rfl) rfl hLow (hForallChoices f)
    refine mem_weightAtMost_of_le h ?_
    rw [auxStageTargetWeight_zero_div N q d t u hd h']
    have hTLe : auxInitialExponent N q d t ≤ (Finset.univ.filter fun k => f k = ρ₀ f).card := by
      have := hCountLe f; omega
    have hWLe : (auxWittDepth N q t + 1) * W ≤
        p ^ auxWittDepth N q t * ((Finset.univ.filter fun k => f k = ρ₀ f).card - auxInitialExponent N q d t) := by
      have h1 : (W : ℝ) ≤ auxPolyDegreeBound N q d t * (p : ℝ) ^ auxWittDepth N q t := by
        rw [hWCast]; exact mul_le_mul_of_nonneg_right hγ (by positivity)
      have h2 : W ≤ auxPolyDegreeBound N q d t * p ^ auxWittDepth N q t := by exact_mod_cast h1
      have h3 : (auxWittDepth N q t + 1) * auxPolyDegreeBound N q d t ≤
          (Finset.univ.filter fun k => f k = ρ₀ f).card - auxInitialExponent N q d t := by
        have := hCountLe f; omega
      calc (auxWittDepth N q t + 1) * W
          ≤ (auxWittDepth N q t + 1) * (auxPolyDegreeBound N q d t * p ^ auxWittDepth N q t) :=
            Nat.mul_le_mul_left _ h2
        _ = p ^ auxWittDepth N q t * ((auxWittDepth N q t + 1) * auxPolyDegreeBound N q d t) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h3
    have hpPos : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have hRem := natCast_sub_div_pow_eq (p := p) hWCast hTLe hWLe hpPos
    have e1 : ((p ^ auxWittDepth N q t * ((Finset.univ.filter fun k => f k = ρ₀ f).card -
          auxInitialExponent N q d t) - (auxWittDepth N q t + 1) * W : ℕ) : ℝ) *
        ((2 * A + t0) / (p : ℝ) ^ auxWittDepth N q t) =
        (((Finset.univ.filter fun k => f k = ρ₀ f).card : ℝ) - auxInitialExponent N q d t -
          ((auxWittDepth N q t : ℝ) + 1) * γ) * (2 * A + t0) := by
      rw [← hRem]; ring
    rw [e1, hWeightBound, ← hA]
    push_cast
    have hCastMul : (auxScaleExponent N q d t : ℝ) * auxInitialExponent N q d t * t0 =
        auxInitialExponent N q d t / 2 := by
      rw [mul_comm (auxScaleExponent N q d t : ℝ), mul_assoc,
        mul_comm (auxScaleExponent N q d t : ℝ) t0, htMul]; ring
    linarith [hCastMul, hTLower]
  · have hSumLifts : (∑ ρ, liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
          (PrimeFieldClosure p) (X (ElimVar.scale ρ, i))) ^
          (auxScaleExponent N q d t * auxInitialExponent N q d t) =
        ∑ f : Fin (auxScaleExponent N q d t * auxInitialExponent N q d t) → Fin d, ∏ ρ,
          liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
            (PrimeFieldClosure p) (X (ElimVar.scale ρ, i)) ^
            (Finset.univ.filter fun k => f k = ρ).card := by
      rw [← Fin.prod_const, Finset.prod_univ_sum, Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.prod_fiberwise Finset.univ f]
      refine Finset.prod_congr rfl fun ρ _ => ?_
      rw [Finset.prod_congr rfl (fun k hk => by rw [(Finset.mem_filter.1 hk).2]), Finset.prod_const]
    have hProdEq : unitFormScaledEval p N q d t (auxWittDepth N q t + 1) i a P -
        ∑ f, unitTwistedLowWeightTerm N q d t σ B frameSel M M₀ s j₁ j₂ i (ρ₀ f)
          (fun ρ => (Finset.univ.filter fun k => f k = ρ).card) W a P =
        (liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
            (PrimeFieldClosure p) (X (ElimVar.powScale, i)) ^ auxInitialExponent N q d t -
          ((∑ ρ, liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
              (PrimeFieldClosure p) (X (ElimVar.scale ρ, i))) ^ auxScaleExponent N q d t *
            liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
              (PrimeFieldClosure p) (X (ElimVar.baseScale, i))) ^ auxInitialExponent N q d t) *
          evalWitt (PrimeFieldClosure p) (fun _ : Fin N => auxWittDepth N q t + 1)
            (unitFormRowCombination p N q d (auxWittDepth N q t + 1) i a) P +
        ∑ f : Fin (auxScaleExponent N q d t * auxInitialExponent N q d t) → Fin d,
          ((∏ ρ, liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
              (PrimeFieldClosure p) (X (ElimVar.scale ρ, i)) ^
              (Finset.univ.filter fun k => f k = ρ).card) *
            liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
              (PrimeFieldClosure p) (X (ElimVar.baseScale, i)) ^ auxInitialExponent N q d t *
            evalWitt (PrimeFieldClosure p) (fun _ : Fin N => auxWittDepth N q t + 1)
              (unitFormRowCombination p N q d (auxWittDepth N q t + 1) i a) P -
          unitTwistedLowWeightTerm N q d t σ B frameSel M M₀ s j₁ j₂ i (ρ₀ f)
            (fun ρ => (Finset.univ.filter fun k => f k = ρ).card) W a P) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← hSumLifts,
        unitFormScaledEval, mul_pow, ← pow_mul]
      ring
    rw [hProdEq]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ =>
      unitForm_weightedEval_twisted_diff_mem N q d t u hL hS hF σ B frameSel M M₀ s j₁ j₂ i
        (ρ₀ f) _ W a P γ (hDet i (frameSel (ρ₀ f))) hP hγ0 hγ hWCast hWs (hCountLe f) (hForallChoices f))
    have hx : liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
          (PrimeFieldClosure p) (X (ElimVar.powScale, i)) ∈
        weightAtMost p _ (PrimeFieldClosure p) 1 ((auxScaleExponent N q d t : ℝ) + 1) :=
      mem_weightAtMost_of_le
        (liftForm_X_mem_weightAtMost_of_const (p := p) (K := PrimeFieldClosure p) (auxWittDepth N q t) 1 _)
        (by simp only [Pi.one_apply]; linarith)
    have hs : ∑ ρ, liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
          (PrimeFieldClosure p) (X (ElimVar.scale ρ, i)) ∈
        weightAtMost p _ (PrimeFieldClosure p) 1 1 :=
      Submodule.sum_mem _ fun ρ _ =>
        mem_weightAtMost_of_le
          (liftForm_X_mem_weightAtMost_of_const (p := p) (K := PrimeFieldClosure p) (auxWittDepth N q t) 1 _)
          (by simp only [Pi.one_apply]; rfl)
    have hy : (∑ ρ, liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
            (PrimeFieldClosure p) (X (ElimVar.scale ρ, i))) ^ auxScaleExponent N q d t *
          liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
            (PrimeFieldClosure p) (X (ElimVar.baseScale, i)) ∈
        weightAtMost p _ (PrimeFieldClosure p) 1 ((auxScaleExponent N q d t : ℝ) + 1) :=
      mem_weightAtMost_of_le
        (mul_mem_weightAtMost (pow_mem_weightAtMost hs (auxScaleExponent N q d t))
          (liftForm_X_mem_weightAtMost_of_const (p := p) (K := PrimeFieldClosure p)
            (auxWittDepth N q t) 1 (ElimVar.baseScale, i)))
        (by simp only [Pi.one_apply, mul_one]; rfl)
    have h := pow_sub_pow_mul_mem_mul_weightAtMost _ (by positivity) hx hy
      (evalWitt_unitFormRowCombination_mem_weightAtMost_one N q d t hL i a
        (exactWeight_implies_upper_bound hP))
      (liftForm_unitPowScale_sub_mem N q d t u σ B frameSel M M₀ s j₁ j₂ i) (auxInitialExponent N q d t)
    refine mem_mul_weightAtMost_of_le _ h ?_
    nlinarith [hBoundLeR, hγUpper, hγ0]

theorem unitForm_weightedEvalReduction : UnitFormWeightedEvalReduction :=
  unitForm_weightedEvalReduction_of_specs linearCombinationWeight_spec homogenizedSlotDegree_spec
    relationSlotDegree_spec exactWeightHomogeneity_spec inverseSubstitution_spec

end MainWeightedEval62122

/-! ## Evaluation Divisibility Reduction (`P.M98537`) -/

section EvalDivisibility98537

-- Project 11 · P.M98537 · lines 41–77
private theorem unitForm_divisibility_numeric_bound (N q d t : ℕ) :
    (auxPowerParam N q t + 1) * (auxPolyDegreeBound N q d t + 1) +
      (auxUnitIndexCard N q t + 1) * auxInitialExponent N q d t *
        (1 + auxUnitIndexCard N q t * auxTotalShiftBound N q t) +
      auxInitialExponent N q d t ≤ unitFormEvalWeightBound N q d t := by
  unfold unitFormEvalWeightBound
  have hr : auxPowerParam N q t + 1 ≤ auxInitialExponent N q d t := by
    unfold auxInitialExponent
    nlinarith [Nat.zero_le ((4 * auxWittDepth N q t + 3) * (auxWittDepth N q t + 1) * (auxPowerParam N q t + 1)),
      Nat.zero_le (auxWittDepth N q t)]
  set T := auxInitialExponent N q d t
  set A := auxPolyDegreeBound N q d t
  set G := auxTotalShiftBound N q t
  set x := auxUnitIndexCard N q t
  set e := auxScaleExponent N q d t
  set B := T * (e + 1) + A + G + x + 4 with hB
  have hTB : T ≤ B := by nlinarith [Nat.zero_le (T * e)]
  have hxB : x + 1 ≤ B := by omega
  have hgB : G + 1 ≤ B := by omega
  have hSumB : A + x + 3 ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have hBB3 : B ≤ B ^ 3 := by nlinarith [Nat.one_le_pow 2 B hB1]
  have h1 : (auxPowerParam N q t + 1) * (A + 1) ≤ B ^ 3 * (A + 1) :=
    Nat.mul_le_mul_right _ ((hr.trans hTB).trans hBB3)
  have h2 : (x + 1) * T * (1 + x * G) ≤ B ^ 3 * (x + 1) := by
    have e1 : 1 + x * G ≤ (x + 1) * (G + 1) := by nlinarith
    have e2 : T * ((x + 1) * (G + 1)) ≤ B * (B * B) := Nat.mul_le_mul hTB (Nat.mul_le_mul hxB hgB)
    calc (x + 1) * T * (1 + x * G) ≤ (x + 1) * (T * ((x + 1) * (G + 1))) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e1)
      _ ≤ (x + 1) * (B * (B * B)) := Nat.mul_le_mul_left _ e2
      _ = B ^ 3 * (x + 1) := by ring
  have h3 : T ≤ B ^ 3 := hTB.trans hBB3
  calc (auxPowerParam N q t + 1) * (A + 1) + (x + 1) * T * (1 + x * G) + T
      ≤ B ^ 3 * (A + 1) + B ^ 3 * (x + 1) + B ^ 3 := Nat.add_le_add (Nat.add_le_add h1 h2) h3
    _ = B ^ 3 * (A + x + 3) := by ring
    _ ≤ B ^ 3 * B := Nat.mul_le_mul_left _ hSumB
    _ = B ^ 4 := by ring

private theorem auxPolyDegreeBound_le_auxPrimeCutoff (N q d t u : ℕ) :
    auxPolyDegreeBound N q d t ≤ auxPrimeCutoff N q d t u := by
  unfold auxPrimeCutoff
  refine le_trans ?_ (Nat.le_self_pow (by norm_num) _)
  omega

-- Project 11 · P.M98537 · lines 90–120
def unitFormUnitProdPoly (p : ℕ) [Fact p.Prime] (N q d t : ℕ) (i : Fin d) (g : Fin q) :
    WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1 :=
  ∏ k, liftForm p _ (PrimeFieldClosure p) (X (ElimVar.unitDenom g k, i)) ^ auxUnitPower N q t

section UnitDivRel

variable (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) {R : Type} [CommRing R]
  (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
  (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ) (j₁ j₂ : Fin N) (i : Fin d)

private theorem unitForm_prodScale_sub_mem :
    liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) (PrimeFieldClosure p)
        (X (ElimVar.prodScale, i)) -
      liftForm p _ (PrimeFieldClosure p) (X (ElimVar.powScale, i)) *
        ∏ g, unitFormUnitProdPoly p N q d t i g ∈
      relationSpace p (PrimeFieldClosure p) (auxWittDepth N q t + 1) (auxPrimeCutoff N q d t u)
        (unitFormRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (auxWittDepth N q t + 1)) := by
  have h := unitForm_liftedRelationMembership N q d t u p R σ B frameSel M M₀ s j₁ j₂
    (.inr (.inr (.inl 1))) i (one_le_auxPrimeCutoff N q d t u)
  convert h using 1
  simp [unitFormSystem, unitFormElimEquations, unitFormProdPoly, unitFormUnitProdPoly,
    map_sub, map_mul, map_prod, map_pow]

private theorem unitForm_coprime_sum_sub_mem :
    (∑ g : Fin q, liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
          (PrimeFieldClosure p) (X (ElimVar.coprimeCoeff g, i)) *
        ∏ g' ∈ Finset.univ.erase g, unitFormUnitProdPoly p N q d t i g') -
      C ((M : PrimeFieldClosure p) ^ auxTotalShiftBound N q t) ∈
      relationSpace p (PrimeFieldClosure p) (auxWittDepth N q t + 1) (auxPrimeCutoff N q d t u)
        (unitFormRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (auxWittDepth N q t + 1)) := by
  have h := unitForm_liftedRelationMembership N q d t u p R σ B frameSel M M₀ s j₁ j₂
    (.inr (.inr (.inr (.inr 0)))) i (one_le_auxPrimeCutoff N q d t u)
  convert h using 1
  simp [unitFormSystem, unitFormElimEquations, unitFormProdPoly, unitFormUnitProdPoly,
    otherUnitFormProdPoly, map_sub, map_mul, map_prod, map_pow, map_sum]

end UnitDivRel

section PhiPow98537

variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

-- Project 11 · P.M98537 · lines 125–180
private theorem phi_pow_mem_span_sup (J : Submodule K (WittCoordinatePolynomial K dep))
    {φ' ψ' V : WittCoordinatePolynomial K dep} {S D : ℝ} (T : ℕ) (_hS : 0 ≤ S) (_hD : 0 ≤ D)
    (hφ : φ' ∈ weightAtMost p dep K 1 1) (hψ : ψ' ∈ weightAtMost p dep K 1 1)
    (hV : V ∈ weightAtMost p dep K 1 S) (hrel : φ' - ψ' * V ∈ J)
    {Z : WittCoordinatePolynomial K dep}
    (hZ : Z ∈ Submodule.span K {V ^ T} * weightAtMost p dep K 1 D ⊔ J * weightAtMost p dep K 1 D) :
    ψ' ^ T * Z ∈ Submodule.span K {φ' ^ T} * weightAtMost p dep K 1 (D + T * (1 + S)) ⊔
      J * weightAtMost p dep K 1 (D + T * (1 + S)) := by
  have hT0 : (0 : ℝ) ≤ T * (1 + S) := by positivity
  have hψPow : ψ' ^ T ∈ weightAtMost p dep K 1 T := by simpa using pow_mem_weightAtMost hψ T
  have hGeomSum : (∑ j ∈ Finset.range T, φ' ^ j * (ψ' * V) ^ (T - 1 - j)) ∈
      weightAtMost p dep K 1 (T * (1 + S)) := by
    refine Submodule.sum_mem _ fun j hj => ?_
    have hj' : j < T := Finset.mem_range.1 hj
    have h1 := mul_mem_weightAtMost (pow_mem_weightAtMost hφ j)
      (pow_mem_weightAtMost (mul_mem_weightAtMost hψ hV) (T - 1 - j))
    refine mem_weightAtMost_of_le h1 ?_
    have hLeT : (j : ℝ) + ((T - 1 - j : ℕ) : ℝ) ≤ T := by
      have : j + (T - 1 - j) ≤ T := by omega
      exact_mod_cast this
    have hj0 : (0 : ℝ) ≤ ((T - 1 - j : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hdiff : φ' ^ T - (ψ' * V) ^ T ∈ J * weightAtMost p dep K 1 (T * (1 + S)) := by
    rw [(geom_sum₂_mul φ' (ψ' * V) T).symm.trans (mul_comm _ _)]
    exact Submodule.mul_mem_mul hrel hGeomSum
  have hSpanLe : Submodule.span K {(ψ' * V) ^ T} ≤
      Submodule.span K {φ' ^ T} ⊔ J * weightAtMost p dep K 1 (T * (1 + S)) := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    have e : (ψ' * V) ^ T = φ' ^ T - (φ' ^ T - (ψ' * V) ^ T) := by ring
    rw [SetLike.mem_coe, e]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_right hdiff)
  have hle : Submodule.span K {ψ' ^ T} * (Submodule.span K {V ^ T} * weightAtMost p dep K 1 D ⊔
        J * weightAtMost p dep K 1 D) ≤
      Submodule.span K {φ' ^ T} * weightAtMost p dep K 1 (D + T * (1 + S)) ⊔
        J * weightAtMost p dep K 1 (D + T * (1 + S)) := by
    rw [Submodule.mul_sup, ← mul_assoc, Submodule.span_mul_span, Set.singleton_mul_singleton, ← mul_pow]
    refine sup_le ?_ ?_
    · calc Submodule.span K {(ψ' * V) ^ T} * weightAtMost p dep K 1 D
          ≤ (Submodule.span K {φ' ^ T} ⊔ J * weightAtMost p dep K 1 (T * (1 + S))) *
              weightAtMost p dep K 1 D :=
            mul_le_mul' hSpanLe le_rfl
        _ = Submodule.span K {φ' ^ T} * weightAtMost p dep K 1 D ⊔
              J * (weightAtMost p dep K 1 (T * (1 + S)) * weightAtMost p dep K 1 D) := by
            rw [Submodule.sup_mul, mul_assoc]
        _ ≤ _ := by
          refine sup_le_sup (mul_le_mul' le_rfl (weightAtMost_le_of_le (by linarith)))
            (mul_le_mul' le_rfl ?_)
          exact (weightAtMost_mul_le _ _).trans (weightAtMost_le_of_le (by linarith))
    · calc Submodule.span K {ψ' ^ T} * (J * weightAtMost p dep K 1 D) =
            J * (Submodule.span K {ψ' ^ T} * weightAtMost p dep K 1 D) := by
            rw [← mul_assoc, mul_comm (Submodule.span K {ψ' ^ T}) J, mul_assoc]
        _ ≤ J * weightAtMost p dep K 1 (T + D) := by
            refine mul_le_mul' le_rfl ((mul_le_mul' ?_ le_rfl).trans (weightAtMost_mul_le _ _))
            rw [Submodule.span_le, Set.singleton_subset_iff]
            exact hψPow
        _ ≤ _ := le_sup_of_le_right (mul_le_mul' le_rfl (weightAtMost_le_of_le (by nlinarith)))
  exact hle (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) hZ)

end PhiPow98537

section FrameDiv98537

variable (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) {R : Type} [CommRing R]
  (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
  (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ) (j₁ j₂ : Fin N)

-- Project 11 · P.M98537 · lines 189–293
private theorem evalWitt_unitInvScaledFamily_eq (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p))
    (Q : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : Fin N => auxWittDepth N q t + 1) :
    evalWitt (PrimeFieldClosure p) _ (unitInvScaledFamily p N q d t σ B M i g a) Q =
      evalWitt (PrimeFieldClosure p) (fun _ : Fin N => auxWittDepth N q t + 1)
          (fun k => wittVariables p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
            (PrimeFieldClosure p) (ElimVar.unitDenom g k, i) ^ auxPowerParam N q t *
            unitInvRowCombination p N q d t M i g a k)
        (evalWitt (PrimeFieldClosure p) _ (wittMatrixFamily p (PrimeFieldClosure p) (auxWittDepth N q t) N
          (inverseMappedMatrix p N q d σ B i g)) Q) := by
  rw [unitInvScaledFamily]
  simp only [AlgHom.toRingHom_eq_coe]
  rw [← map_evalWitt]

private theorem unitFormUnitProdPoly_mem_weightAtMost (i : Fin d) (g : Fin q) :
    unitFormUnitProdPoly p N q d t i g ∈
      weightAtMost p _ (PrimeFieldClosure p) 1 (auxTotalShiftBound N q t) := by
  classical
  refine mem_weightAtMost_of_le (prod_mem_weightAtMost_sum' Finset.univ
    (fun k => liftForm p _ (PrimeFieldClosure p) (X (ElimVar.unitDenom g k, i)) ^ auxUnitPower N q t)
    (fun _ => (auxUnitPower N q t : ℝ))
    (fun k _ => liftForm_X_pow_mem_weightAtMost (auxWittDepth N q t) _ _)) ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact_mod_cast (Nat.mul_le_mul_left N (Nat.mul_le_mul_right _ (Nat.sub_le _ _))).trans_eq
    (by unfold auxTotalShiftBound; ring)

private theorem unitForm_eval_mem_unitProd_span_sup (hPower : PowerSeriesSpec) (hFrame : FrameDerivativeSpec)
    (hN : 1 ≤ N) (hM : ¬ (p : ℤ) ∣ M) (hDet : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d)
    (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p))
    (P : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : Fin N => auxWittDepth N q t + 1)
    (γ : ℝ) (hP : P ∈ exactWeight p _ _ 1 γ) (_hγ0 : 0 ≤ γ) (hγ : γ ≤ auxPrimeCutoff N q d t u)
    (hfr : ∀ f j, evalWitt (PrimeFieldClosure p) _ (wittMatrixFamily p (PrimeFieldClosure p) (auxWittDepth N q t) N
        (inverseMappedMatrix p N q d σ B i f)) P ∈
      weightAtLeast p _ _ (indicatorWeight {j}) (frameSeriesShift N q t * auxInitialExponent N q d t + 1))
    (g : Fin q) :
    evalWitt (PrimeFieldClosure p) _ (unitFormRowCombination p N q d (auxWittDepth N q t + 1) i a) P ∈
      Submodule.span (PrimeFieldClosure p) {unitFormUnitProdPoly p N q d t i g ^ auxInitialExponent N q d t} *
          weightAtMost p _ _ 1 ((auxPowerParam N q t + 1) * (γ + 1)) ⊔
        relationSpace p (PrimeFieldClosure p) (auxWittDepth N q t + 1) (auxPrimeCutoff N q d t u)
          (unitFormRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (auxWittDepth N q t + 1)) *
          weightAtMost p _ _ 1 ((auxPowerParam N q t + 1) * (γ + 1)) := by
  classical
  have : CharP (PrimeFieldClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeFieldClosure p)).injective p
  have hr0 : (0 : ℝ) ≤ (auxPowerParam N q t : ℝ) + 1 := by positivity
  have hr1 : (0 : ℝ) ≤ (auxPowerParam N q t : ℝ) := Nat.cast_nonneg _
  have hx : evalWitt (PrimeFieldClosure p) _ (unitFormRowCombination p N q d (auxWittDepth N q t + 1) i a) P =
      evalWitt (PrimeFieldClosure p) _ (unitInvScaledFamily p N q d t σ B M i g a +
        unitRelCorrectionFamily p N q d t σ B frameSel M M₀ s j₁ j₂ i g a) P :=
    DFunLike.congr_fun (evalWitt_congr fun j =>
      truncate_unitFormRowCombination_eq_add_correction p N q d t σ B frameSel M M₀ s j₁ j₂ hM hDet i g a j) P
  have hsplit := evalWitt_add_sub_lowOrder_mem_relationSpace_mul (k := auxPrimeCutoff N q d t u) P hP hγ hr0
    (unitInvScaledFamily p N q d t σ B M i g a)
    (unitRelCorrectionFamily p N q d t σ B frameSel M M₀ s j₁ j₂ i g a)
    (unitFormRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (auxWittDepth N q t + 1))
    (unitRelCorrectionBase p N q d t σ B M i g a)
    (fun j l hl => unitInvScaledFamily_coeff_mem p N q d t σ B M i g a j hl)
    (fun j l hl => unitRelCorrectionBase_coeff_mem p N q d t σ B M i g a j hl) (fun _ => rfl)
  rw [hx, ← sub_add_cancel
    (evalWitt (PrimeFieldClosure p) _ (unitInvScaledFamily p N q d t σ B M i g a +
      unitRelCorrectionFamily p N q d t σ B frameSel M M₀ s j₁ j₂ i g a) P)
    (∑ I ∈ (expandAtSum p _ (PrimeFieldClosure p) P).support with indexWeight p 1 I < 1,
      evalWitt (PrimeFieldClosure p) _ (unitInvScaledFamily p N q d t σ B M i g a)
          (wittDerivative p (PrimeFieldClosure p) I P) *
        evalWitt (PrimeFieldClosure p) _
          (unitRelCorrectionFamily p N q d t σ B frameSel M M₀ s j₁ j₂ i g a) (monomial I 1))]
  refine Submodule.add_mem _ (Submodule.mem_sup_right ?_) (Submodule.mem_sup_left ?_)
  · exact mul_le_mul' le_rfl (weightAtMost_le_of_le (by nlinarith)) hsplit
  refine Submodule.sum_mem _ fun I hI => ?_
  have hI1 : indexWeight p 1 I < 1 := (Finset.mem_filter.1 hI).2
  have hI0 : 0 ≤ indexWeight p 1 I := indexWeight_nonneg (fun _ => zero_le_one) I
  have hDepthLe : auxWittDepth N q t ≤ auxPowerParam N q t :=
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by omega))).trans
      (Nat.le_mul_of_pos_right _ t.succ_pos)
  have hMatWeight := evalWitt_mem_weightAtMost_of_scaled (fun _ : Fin N => auxWittDepth N q t + 1)
    (fun _ : Fin N => auxWittDepth N q t + 1) _ zero_le_one
    (fun k l hl => by simpa using wittMatrixFamily_coeff_mem p N (inverseMappedMatrix p N q d σ B i g) k hl)
    (mem_weightAtMost_iff.2 fun b hb =>
      (mem_exactWeight_iff.1 (derivative_exactWeight I hP) b hb).le.trans (sub_le_self γ hI0))
  obtain ⟨Q', hQ'Mem, hQ'Eq⟩ := hPower p (PrimeFieldClosure p) _ N _ _
    (frameSeriesShift N q t * auxInitialExponent N q d t)
    (fun k => (ElimVar.unitDenom g k, i)) _ _ _ hDepthLe
    (fun k l hl => unitInvRowCombination_coeff_mem p N q d t M i g a k hl) hMatWeight fun k => by
      simpa using hFrame p (PrimeFieldClosure p) N _ _ P _ 1
        (inverseMappedMatrix_det_coeff_zero_ne_zero' p N q d σ B hDet i g)
        (hfr g) I hI1.le k
  have hbase : evalWitt (PrimeFieldClosure p) _ (unitInvScaledFamily p N q d t σ B M i g a)
        (wittDerivative p (PrimeFieldClosure p) I P) =
      unitFormUnitProdPoly p N q d t i g ^ auxInitialExponent N q d t * Q' := by
    rw [evalWitt_unitInvScaledFamily_eq, hQ'Eq, unitFormUnitProdPoly, ← Finset.prod_pow]
    simp only [← pow_mul, auxUnitPower, mul_assoc]
  have hCorrMem : evalWitt (PrimeFieldClosure p) _
        (unitRelCorrectionFamily p N q d t σ B frameSel M M₀ s j₁ j₂ i g a) (monomial I 1) ∈
      weightAtMost p _ (PrimeFieldClosure p) 1 (auxPowerParam N q t + 1) := by
    have hMonoMem : (monomial I (1 : PrimeFieldClosure p)) ∈
        weightAtMost p (fun _ : Fin N => auxWittDepth N q t + 1) (PrimeFieldClosure p) 1
          (indexWeight p 1 I) :=
      mem_weightAtMost_iff.2 fun b hb => by rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    have h := evalWitt_mem_weightAtMost_of_scaled (fun _ : Fin N => auxWittDepth N q t + 1)
      (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
      (unitRelCorrectionFamily p N q d t σ B frameSel M M₀ s j₁ j₂ i g a) hr0
      (fun j l hl => unitRelCorrectionFamily_coeff_mem p N q d t σ B frameSel M M₀ s j₁ j₂ i g a j hl)
      hMonoMem
    exact mem_weightAtMost_of_le h (by nlinarith)
  rw [hbase, mul_assoc]
  refine Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_
  exact mem_weightAtMost_of_le (mul_mem_weightAtMost hQ'Mem hCorrMem) (by nlinarith)

end FrameDiv98537

-- Project 11 · P.M98537 · lines 298–361
theorem unitForm_evalDivisibilityReduction : UnitFormEvalDivisibilityReduction := by
  intro hPower hFrame N q d t u hN hd p _ hkp R _ σ B frameSel M M₀ s j₁ j₂ hM hDet i a P γ hP hγ hfr
  classical
  have : CharP (PrimeFieldClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeFieldClosure p)).injective p
  by_cases hP0 : P = 0
  · rw [hP0, unitFormScaledEval, map_zero, mul_zero]
    exact zero_mem _
  have hγ0 : 0 ≤ γ := by
    obtain ⟨b, hb⟩ := MvPolynomial.ne_zero_iff.1 hP0
    rw [← mem_exactWeight_iff.1 hP b (mem_support_iff.2 hb)]
    exact indexWeight_nonneg (fun _ => zero_le_one) b
  have hγCut : γ ≤ auxPrimeCutoff N q d t u :=
    hγ.trans (by exact_mod_cast auxPolyDegreeBound_le_auxPrimeCutoff N q d t u)
  have hr0 : (0 : ℝ) ≤ (auxPowerParam N q t : ℝ) := Nat.cast_nonneg _
  set J := relationSpace p (PrimeFieldClosure p) (auxWittDepth N q t + 1) (auxPrimeCutoff N q d t u)
    (unitFormRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (auxWittDepth N q t + 1)) with hJ
  set D : ℝ := ((auxPowerParam N q t : ℝ) + 1) * (γ + 1) with hD
  have hPx : evalWitt (PrimeFieldClosure p) _
        (unitFormRowCombination p N q d (auxWittDepth N q t + 1) i a) P ∈
      weightAtMost p _ (PrimeFieldClosure p) 1 D := by
    have hPUpper : P ∈ weightAtMost p _ (PrimeFieldClosure p) 1 γ :=
      exactWeight_implies_upper_bound hP
    have h := evalWitt_mem_weightAtMost_of_scaled (fun _ : Fin N => auxWittDepth N q t + 1)
      (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
      (unitFormRowCombination p N q d (auxWittDepth N q t + 1) i a) zero_le_one
      (fun j l hl => by simpa using unitFormRowCombination_coeff_mem p N q d t i a j hl) hPUpper
    refine mem_weightAtMost_of_le h ?_
    nlinarith
  have hc : ((M : PrimeFieldClosure p) ^ auxTotalShiftBound N q t) ≠ 0 :=
    pow_ne_zero _ fun h => hM ((CharP.intCast_eq_zero_iff (PrimeFieldClosure p) p M).1 h)
  have h4 := mem_span_prod_pow_of_mem_each p J (unitFormUnitProdPoly p N q d t i)
    (fun g => liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
      (PrimeFieldClosure p) (X (ElimVar.coprimeCoeff g, i)))
    (fun _ => auxTotalShiftBound N q t) (auxInitialExponent N q d t) _ hc
    (unitFormUnitProdPoly_mem_weightAtMost p N q d t i)
    (fun g => liftForm_X_mem_weightAtMost_one _ _)
    (unitForm_coprime_sum_sub_mem p N q d t u σ B frameSel M M₀ s j₁ j₂ i) hPx
    (fun g => unitForm_eval_mem_unitProd_span_sup p N q d t u σ B frameSel M M₀ s j₁ j₂
      hPower hFrame (by omega) hM hDet i a P γ hP hγ0 hγCut hfr g)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.cast_mul] at h4
  have hS0 : (0 : ℝ) ≤ q * auxTotalShiftBound N q t :=
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hD0 : (0 : ℝ) ≤ D + q * auxInitialExponent N q d t * (1 + q * auxTotalShiftBound N q t) :=
    add_nonneg (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith))
  have hV : (∏ g, unitFormUnitProdPoly p N q d t i g) ∈
      weightAtMost p _ (PrimeFieldClosure p) 1 ((q : ℝ) * auxTotalShiftBound N q t) := by
    simpa using prod_mem_weightAtMost_sum' Finset.univ (unitFormUnitProdPoly p N q d t i)
      (fun _ => (auxTotalShiftBound N q t : ℝ))
      (fun g _ => unitFormUnitProdPoly_mem_weightAtMost p N q d t i g)
  have h5 := phi_pow_mem_span_sup p J (auxInitialExponent N q d t) hS0 hD0
    (liftForm_X_mem_weightAtMost_one _ _) (liftForm_X_mem_weightAtMost_one _ _)
    hV (unitForm_prodScale_sub_mem p N q d t u σ B frameSel M M₀ s j₁ j₂ i) h4
  rw [Submodule.sup_mul]
  refine SetLike.le_def.1
    (sup_le_sup (mul_le_mul' le_rfl (weightAtMost_le_of_le ?_))
      (mul_le_mul' le_rfl (weightAtMost_le_of_le ?_))) h5
  all_goals
    have hq : (q : ℝ) ≤ auxUnitIndexCard N q t := Nat.cast_le.2 (Nat.le_mul_of_pos_right q (by omega))
    have hNum : (((auxPowerParam N q t + 1) * (auxPolyDegreeBound N q d t + 1) +
        (auxUnitIndexCard N q t + 1) * auxInitialExponent N q d t *
          (1 + auxUnitIndexCard N q t * auxTotalShiftBound N q t) +
        auxInitialExponent N q d t : ℕ) : ℝ) ≤ unitFormEvalWeightBound N q d t := by
      exact_mod_cast unitForm_divisibility_numeric_bound N q d t
    push_cast at hNum
    rw [hD]
    have hT : (0 : ℝ) ≤ auxInitialExponent N q d t := Nat.cast_nonneg _
    have hn : (0 : ℝ) ≤ auxUnitIndexCard N q t := Nat.cast_nonneg _
    have h1 : ((auxPowerParam N q t : ℝ) + 1) * (γ + 1) ≤
        ((auxPowerParam N q t : ℝ) + 1) * (auxPolyDegreeBound N q d t + 1) := by
      have : γ ≤ auxPolyDegreeBound N q d t := hγ
      nlinarith
    have h2 : (q : ℝ) * auxInitialExponent N q d t * (1 + q * auxTotalShiftBound N q t) ≤
        auxUnitIndexCard N q t * auxInitialExponent N q d t *
          (1 + auxUnitIndexCard N q t * auxTotalShiftBound N q t) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hq hT)
        (by nlinarith [mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) (auxTotalShiftBound N q t))])
        (by positivity) (mul_nonneg hn hT)
    have h3 : (auxInitialExponent N q d t : ℝ) * (1 + q * auxTotalShiftBound N q t) ≤
        auxInitialExponent N q d t * (1 + auxUnitIndexCard N q t * auxTotalShiftBound N q t) :=
      mul_le_mul_of_nonneg_left
        (by nlinarith [mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) (auxTotalShiftBound N q t))]) hT
    nlinarith

end EvalDivisibility98537

/-! ## Binary Form Reduction Assembly (`P.M17407`) -/

section Assembly17407

-- Project 11 · P.M17407 · lines 8–66
private theorem unitForm_exists_auxiliary_poly (hAux : AuxiliarySpec) {N q : ℕ} (d t : ℕ)
    (hN : 2 ≤ N) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (B : Fin q → Matrix (Fin N) (Fin N) (WittVector p K)) :
    ∃ (P₀ : WittCoordinatePolynomial K fun _ : Fin N => auxWittDepth N q t + 1) (γ : ℝ),
      P₀ ≠ 0 ∧ P₀ ∈ exactWeight p _ K 1 γ ∧ γ ≤ auxPolyDegreeBound N q d t ∧
      ∀ f i, evalWitt K _ (wittMatrixFamily p K (auxWittDepth N q t) N (B f)) P₀ ∈
        weightAtLeast p _ K (indicatorWeight {i}) ((frameSeriesShift N q t + 1) * auxInitialExponent N q d t) := by
  have hT0 : (0 : ℝ) ≤ auxInitialExponent N q d t := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ auxWittDepth N q t := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ auxPowerParam N q t := Nat.cast_nonneg _
  have hProdM : (4 * auxWittDepth N q t + 4) * (auxWittDepth N q t + 1) * (auxPowerParam N q t + 1) ≤
      auxInitialExponent N q d t := by unfold auxInitialExponent; omega
  have hTm : ((4 * auxWittDepth N q t + 4) * (auxWittDepth N q t + 1) * (auxPowerParam N q t + 1) : ℝ) ≤
      auxInitialExponent N q d t := by exact_mod_cast hProdM
  have hb : 8 * (q + 1) * N ≤ 2 ^ frameLogParam N q := (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have hX : 16 ≤ auxXParam N t := by unfold auxXParam; nlinarith
  have hm : auxWittDepth N q t + 1 = auxXParam N t ^ 2 * (2 * frameLogParam N q) :=
    Nat.sub_add_cancel (Nat.mul_pos (pow_pos (by omega) 2) (by unfold frameLogParam; omega))
  have h16X : (16 : ℝ) ≤ auxXParam N t := by exact_mod_cast hX
  have hx : (0 : ℝ) < 1 - 1 / auxXParam N t := sub_pos.2 ((div_lt_one (by linarith)).2 (by linarith))
  have hShift0 : (0 : ℝ) ≤ frameSeriesShift N q t := Nat.cast_nonneg _
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, (auxWittDepth N q t + 1) * (1 - 1 / auxXParam N t) * θ =
      (frameSeriesShift N q t + 1) * auxInitialExponent N q d t :=
    ⟨_, mul_div_cancel₀ _ (by positivity)⟩
  have hEightN : 8 * (N : ℝ) ≤ θ := by
    have h₁ : (N : ℝ) * 2 ≤ auxPowerParam N q t := by
      have : 48 * N ≤ auxPowerParam N q t := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
        (Nat.le_mul_of_pos_right _ t.succ_pos)
      exact_mod_cast (by omega : N * 2 ≤ auxPowerParam N q t)
    refine le_of_mul_le_mul_left ?_ (show 0 < (auxWittDepth N q t + 1 : ℝ) * (1 - 1 / auxXParam N t) by positivity)
    calc _ ≤ (auxWittDepth N q t + 1 : ℝ) * 1 * ((4 * auxWittDepth N q t + 4) * (auxPowerParam N q t + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity))
            (by nlinarith only [h₁, hm0, hr0]) (by positivity) (by positivity)
      _ ≤ _ := by rw [hθ]; linarith only [mul_nonneg hShift0 hT0, hTm]
  obtain ⟨P₀, γ, h₀, h₁, h₂, h₃⟩ := hAux p K N q (frameLogParam N q) (auxXParam N t) (auxWittDepth N q t) θ B
    (by omega) hb hX hm hEightN
  refine ⟨P₀, γ, h₀, h₁, h₂.trans (le_of_mul_le_mul_left ?_ hx), hθ ▸ h₃⟩
  have hs : 8 ≤ frameOverheadParam N q := by unfold frameOverheadParam frameAuxParam; omega
  have key : (frameSeriesShift N q t + 1) * (auxXParam N t + 2) + (frameSeriesShift N q t + frameOverheadParam N q) ≤
      (frameSeriesShift N q t + frameOverheadParam N q) * auxXParam N t := by
    have y2 : 2 ≤ N * (t + 1) := hN.trans (Nat.le_mul_of_pos_right _ t.succ_pos)
    rw [frameSeriesShift, auxXParam, mul_assoc 64, mul_right_comm _ (frameOverheadParam N q), mul_assoc 16]
    generalize N * (t + 1) = y at y2
    nlinarith only [Nat.mul_le_mul_left y hs, Nat.mul_le_mul_right (frameOverheadParam N q) y2, hs]
  have hScaled : ((frameSeriesShift N q t : ℝ) + 1) * (1 + 2 / auxXParam N t) ≤
      (1 - 1 / auxXParam N t) * (frameSeriesShift N q t + frameOverheadParam N q) := by
    have : ((frameSeriesShift N q t : ℝ) + 1) * (auxXParam N t + 2) +
        (frameSeriesShift N q t + frameOverheadParam N q) ≤
        (frameSeriesShift N q t + frameOverheadParam N q) * auxXParam N t := by
      exact_mod_cast key
    refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < auxXParam N t by linarith)
    field_simp
    linarith
  calc _ = N * (1 + 2 / auxXParam N t) * ((auxWittDepth N q t + 1) * (1 - 1 / auxXParam N t) * θ) := by ring
    _ = N * auxInitialExponent N q d t * ((frameSeriesShift N q t + 1) * (1 + 2 / auxXParam N t)) := by
        rw [hθ]; ring
    _ ≤ N * auxInitialExponent N q d t *
          ((1 - 1 / auxXParam N t) * (frameSeriesShift N q t + frameOverheadParam N q)) :=
        mul_le_mul_of_nonneg_left hScaled (by positivity)
    _ = _ := by simp only [auxPolyDegreeBound]; push_cast; ring

-- Project 11 · P.M17407 · lines 67–186
theorem unitForm_binaryFormReductionAssembly : UnitFormBinaryFormReductionAssembly := by
  intro hAux hPower hFrame hMinor hRelMem hWeighted hDiv N q d t u hN hd p _ hp R _ σ B frameSel M M₀ s
    j₁ j₂ _ hj hM _ hDet c h' hc hh'
  classical
  obtain ⟨hk1, hk2, hk3, hk4, hDegBound, _, hkPos⟩ :=
    unitForm_weight_budget_ineqs (N := N) (q := q) (d := d) (t := t) (u := u) hN hd
  have hT0 : (0 : ℝ) ≤ auxInitialExponent N q d t := Nat.cast_nonneg _
  have hFourProd : (4 * auxWittDepth N q t + 4) * (auxWittDepth N q t + 1) * (auxPowerParam N q t + 1) ≤
      auxInitialExponent N q d t := by unfold auxInitialExponent; omega
  have hFourLe : (4 * auxWittDepth N q t + 4 : ℝ) ≤ auxInitialExponent N q d t := by
    have h1 : 4 * auxWittDepth N q t + 4 ≤
        (4 * auxWittDepth N q t + 4) * ((auxWittDepth N q t + 1) * (auxPowerParam N q t + 1)) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    rw [← mul_assoc] at h1
    exact_mod_cast h1.trans hFourProd
  choose P0 γ hP0Ne hP0Weight hds hFrameLower using fun i : Fin d =>
    unitForm_exists_auxiliary_poly hAux d t hN p (PrimeFieldClosure p) (inverseMappedMatrix p N q d σ B i)
  have hWeightNonneg : ∀ I : WittMultiIndex fun _ : Fin N => auxWittDepth N q t + 1, 0 ≤ indexWeight p 1 I :=
    fun I => indexWeight_nonneg (fun _ => zero_le_one) I
  have hframe : ∀ i f (I : WittMultiIndex fun _ : Fin N => auxWittDepth N q t + 1),
      indexWeight p 1 I ≤ 4 * (auxWittDepth N q t : ℝ) + 3 → ∀ j,
      evalWitt (PrimeFieldClosure p) (fun _ : Fin N => auxWittDepth N q t + 1)
          (wittMatrixFamily p (PrimeFieldClosure p) (auxWittDepth N q t) N (inverseMappedMatrix p N q d σ B i f))
          (wittDerivative p (PrimeFieldClosure p) I (P0 i)) ∈
        weightAtLeast p (fun _ : Fin N => auxWittDepth N q t + 1) (PrimeFieldClosure p) (indicatorWeight {j})
          (frameSeriesShift N q t * auxInitialExponent N q d t + 1) := by
    intro i f I hI j
    exact mem_weightAtLeast_of_le' (hFrame p (PrimeFieldClosure p) N _ _ (P0 i) _ _
      (inverseMappedMatrix_det_coeff_zero_ne_zero' p N q d σ B hDet i f) (hFrameLower i f) I hI j) (by linarith)
  have hWeightBound : ∀ i (I : WittMultiIndex fun _ : Fin N => auxWittDepth N q t + 1)
      (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p)),
      indexWeight p 1 I ≤ 4 * (auxWittDepth N q t : ℝ) + 3 →
      (∃ R' : WittCoordinatePolynomial (PrimeFieldClosure p)
          fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1,
        R' ∈ weightAtMost p _ _ 1 (unitFormEvalWeightBound N q d t) ∧
        R' ∈ weightAtMost p _ _ (fun x => auxVarWeight N q d t c h' x.1)
          (auxStageTargetWeight N q d t u h' 0 / d) ∧
        unitFormScaledEval p N q d t (auxWittDepth N q t + 1) i a
            (wittDerivative p (PrimeFieldClosure p) I (P0 i)) - R' ∈
          relationSpace p (PrimeFieldClosure p) (auxWittDepth N q t + 1) (auxPrimeCutoff N q d t u)
            (unitFormRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (auxWittDepth N q t + 1)) *
          weightAtMost p _ _ 1 (unitFormEvalWeightBound N q d t)) ∧
      unitFormScaledEval p N q d t (auxWittDepth N q t + 1) i a
          (wittDerivative p (PrimeFieldClosure p) I (P0 i)) ∈
        (Submodule.span (PrimeFieldClosure p)
            {liftForm p _ (PrimeFieldClosure p) (X (ElimVar.prodScale, i)) ^ auxInitialExponent N q d t} ⊔
          relationSpace p (PrimeFieldClosure p) (auxWittDepth N q t + 1) (auxPrimeCutoff N q d t u)
            (unitFormRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (auxWittDepth N q t + 1))) *
          weightAtMost p _ _ 1 (unitFormEvalWeightBound N q d t) ∧
      unitFormScaledEval p N q d t (auxWittDepth N q t + 1) i a
          (wittDerivative p (PrimeFieldClosure p) I (P0 i)) ∈
        weightAtMost p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) (PrimeFieldClosure p) 1
          (auxInitialExponent N q d t + (auxPolyDegreeBound N q d t : ℝ)) := by
    intro i I a hI
    have hWeightLe := derivative_exactWeight I (hP0Weight i)
    have hγ' : γ i - indexWeight p 1 I ≤ auxPolyDegreeBound N q d t := by linarith [hds i, hWeightNonneg I]
    exact ⟨hWeighted N q d t u hN hd p hp R σ B frameSel M M₀ s j₁ j₂ hDet c h' hc hh' i a _ _ hWeightLe hγ'
        (fun f j => mem_weightAtLeast_of_le' (hframe i f I hI j) (le_add_of_nonneg_right zero_le_one)),
      hDiv hPower hFrame N q d t u hN hd p hp R σ B frameSel M M₀ s j₁ j₂ hM hDet i a _ _ hWeightLe hγ'
        (fun f j => hframe i f I hI j),
      mem_weightAtMost_of_le (unitFormScaledEval_mem_weightAtMost i a hWeightLe) (by linarith [hWeightNonneg I])⟩
  choose R' hR1 hRHeight hRDiff using fun i I a hI => (hWeightBound i I a hI).1
  have hDegreeMulLe : (d : ℝ) * unitFormEvalWeightBound N q d t ≤ auxPrimeCutoff N q d t u := by exact_mod_cast hk1
  have hDegreeSumMulLe : (d : ℝ) * (auxInitialExponent N q d t + unitFormEvalWeightBound N q d t) ≤
      auxPrimeCutoff N q d t u := by exact_mod_cast hk2
  have hChoiceSpec : ∀ ch : Fin d → (WittMultiIndex (fun _ : Fin N => auxWittDepth N q t + 1) ×
      (Fin (N - 1) → WittVector p (PrimeFieldClosure p))),
      (∀ i, indexWeight p 1 (ch i).1 ≤ 4 * (auxWittDepth N q t : ℝ) + 3) →
      ∏ i, unitFormScaledEval p N q d t (auxWittDepth N q t + 1) i (ch i).2
          (wittDerivative p (PrimeFieldClosure p) (ch i).1 (P0 i)) ∈
        (unitFormNullSpace p N q d σ (auxWittDepth N q t + 1) (auxPrimeCutoff N q d t u)
            (unitFormSystem N q d t R B frameSel M M₀ s j₁ j₂)
            (auxVarWeight N q d t c h') (auxStageTargetWeight N q d t u h')
            (auxStageExponent N q d t u) 1 ⊔
          relationSpace p (PrimeFieldClosure p) (auxWittDepth N q t + 1) (auxPrimeCutoff N q d t u)
            (unitFormRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (auxWittDepth N q t + 1))) *
          weightAtMost p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
            (PrimeFieldClosure p) 1
            (d * (auxInitialExponent N q d t + (auxPolyDegreeBound N q d t : ℝ) +
              unitFormEvalWeightBound N q d t)) := by
    intro ch hch
    exact prod_mem_unitFormNullSpace_sup_relationSpace hd σ B frameSel M M₀ s j₁ j₂ c h'
      (Nat.cast_nonneg _) hDegreeMulLe hDegreeSumMulLe _
      (fun i => R' i (ch i).1 (ch i).2 (hch i)) (fun i => hR1 _ _ _ _) (fun i => hRHeight _ _ _ _)
      (fun i => hRDiff _ _ _ _) (fun i => (hWeightBound i _ _ (hch i)).2.1)
      (fun i => (hWeightBound i _ _ (hch i)).2.2)
  have hinj : ∀ i : Fin d,
      Function.Injective (fun x : Fin (N - 1) × Fin N => ((ElimVar.y x.1 x.2 : ElimVar N q d), i)) := by
    intro i x y hxy
    have h1 := congrArg Prod.fst hxy
    simp only [ElimVar.y, Sum.inl.injEq, Prod.mk.injEq] at h1
    exact Prod.ext h1.1 h1.2
  obtain ⟨h, hG, hHSpec⟩ := exists_binaryForm_prod_mem (p := p)
    (dep := fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) (K := PrimeFieldClosure p)
    (unitFormNullSpace p N q d σ (auxWittDepth N q t + 1) (auxPrimeCutoff N q d t u)
        (unitFormSystem N q d t R B frameSel M M₀ s j₁ j₂)
        (auxVarWeight N q d t c h') (auxStageTargetWeight N q d t u h')
        (auxStageExponent N q d t u) 1 ⊔
      relationSpace p (PrimeFieldClosure p) (auxWittDepth N q t + 1) (auxPrimeCutoff N q d t u)
        (unitFormRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (auxWittDepth N q t + 1)))
    (fun ch : WittMultiIndex (fun _ : Fin N => auxWittDepth N q t + 1) ×
        (Fin (N - 1) → WittVector p (PrimeFieldClosure p)) =>
      indexWeight p 1 ch.1 ≤ 4 * (auxWittDepth N q t : ℝ) + 3)
    (fun i => liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
      (PrimeFieldClosure p) (X (ElimVar.powScale, i)) ^ auxInitialExponent N q d t)
    (fun i ch => evalWitt (PrimeFieldClosure p) (fun _ : Fin N => auxWittDepth N q t + 1)
      (unitFormRowCombination p N q d (auxWittDepth N q t + 1) i ch.2)
      (wittDerivative p (PrimeFieldClosure p) ch.1 (P0 i)))
    (fun _ => {h | h ≠ 0 ∧ ∃ δ, h.IsHomogeneous δ ∧ δ ≤ auxMinorDegreeBound N q d t})
    (fun i h => liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
      (PrimeFieldClosure p)
      (aeval ![minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (ElimVar.y b j', i)) j₁,
        minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (ElimVar.y b j', i)) j₂] h))
    (δ₀ := d * (auxInitialExponent N q d t + (auxPolyDegreeBound N q d t : ℝ) +
      unitFormEvalWeightBound N q d t))
    (b := minorIdealWeightBound N (auxWittDepth N q t) (auxPolyDegreeBound N q d t))
    (fun ch hch => hChoiceSpec ch hch)
    ⟨(0, 0), by simp only [indexWeight, map_zero]; positivity⟩
    (fun i J hiMem => by
      obtain ⟨hb, δ', hNe, hHom, hDegLe, hbSpec⟩ := hMinor p (PrimeFieldClosure p)
        (ElimVar N q d × Fin d) N (auxWittDepth N q t)
        (auxPolyDegreeBound N q d t) (fun b j => (ElimVar.y b j, i)) hN (hinj i)
        (lt_of_le_of_lt hDegBound hp) (P0 i) (γ i) (hP0Ne i) (hP0Weight i) (hds i) J
        (fun a I hI => hiMem (I, a) hI) j₁ j₂ hj
      exact ⟨hb, ⟨hNe, δ', hHom, hDegLe⟩, hbSpec⟩)
  choose δ hDegree9 hHeight13 using fun i => (hG i).2
  refine ⟨fun i => shearBinaryForm (s : PrimeFieldClosure p) (h i), δ,
    fun i => ⟨shearBinaryForm_ne_zero _ (hG i).1, shearBinaryForm_isHomogeneous _ (hDegree9 i), hHeight13 i⟩, ?_⟩
  have key := unitForm_shear_product_mem hN σ B frameSel M M₀ s j₁ j₂ c h' hRelMem hkPos h δ
    hDegree9 hHeight13 hHSpec
  refine mem_mul_weightAtMost_of_le _ key ?_
  have hTotalDegreeBound : ((d * (auxInitialExponent N q d t + auxPolyDegreeBound N q d t +
        unitFormEvalWeightBound N q d t) +
      d * minorIdealWeightBound N (auxWittDepth N q t) (auxPolyDegreeBound N q d t) +
      d * auxMinorDegreeBound N q d t : ℕ) : ℝ) ≤ unitFormHalfCutoff N q d t u := by
    exact_mod_cast hk3
  have hSampleBound : ((d * ((N + 1) * auxMinorDegreeBound N q d t) +
      d * (auxInitialExponent N q d t + auxMinorDegreeBound N q d t) : ℕ) : ℝ) ≤
      unitFormHalfCutoff N q d t u := by
    exact_mod_cast hk4
  push_cast at hTotalDegreeBound hSampleBound
  exact max_le (by linarith) (by linarith)

end Assembly17407

end EffectiveSubspaceReading
