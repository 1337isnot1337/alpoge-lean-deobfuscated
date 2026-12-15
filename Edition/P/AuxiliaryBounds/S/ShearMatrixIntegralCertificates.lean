/- Reading edition
Defines integer shear matrices with unit upper corner and determinant one, bounds their
heights, and packages integer shear families into integral support data used for reduction
budget estimates.
-/

module

public import P.AuxiliaryBounds.R.RationalReductionNormSandwich
public import P.AuxiliaryBounds.P.PrimeWeightingMostPrimesApi
public import P.ZeroEstimates.U.UnipotentShearMatrix

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels

def shearMatrix6 (u : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -u; 0, 1]

def castPointsToClosure (P : Nat.Primes) {k : ℕ} (c : Fin k → ℤ) : Fin k → OnePoint (algClosureZMod P) :=
  fun v => ((c v : algClosureZMod P) : OnePoint (algClosureZMod P))

theorem shearMatrix_cast_eq (u : ℤ) : intMatrixCast ℚ (shearMatrix6 u) = shear6 u := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shearMatrix6, shear6, intMatrixCast, Matrix.map_apply]

theorem shearMatrix_det (u : ℤ) : (shearMatrix6 u).det = 1 := by
  simp [shearMatrix6, Matrix.det_fin_two]

theorem shearMatrix_form_vanishes_at_point (P : Nat.Primes) (u : ℤ) :
    evalFirstRow (shearMatrix6 u) (LocalModels.point2 (((u : algClosureZMod P) : OnePoint (algClosureZMod P)))) = 0 := by
  simp [evalFirstRow, shearMatrix6, LocalModels.point2]

theorem shearMatrix_height_le (u : ℤ) : matrixHeight (shearMatrix6 u) ≤ 1 + u.natAbs := by
  unfold matrixHeight
  refine Finset.sup_le fun q _ => ?_
  obtain ⟨i, j⟩ := q
  fin_cases i <;> fin_cases j <;> simp [shearMatrix6]

theorem natAbs_succ_le_floor_exp {u : ℤ} {T : ℝ} (h : Real.log (1 + |(u : ℝ)|) ≤ T ^ 2) :
    1 + u.natAbs ≤ ⌊Real.exp (T ^ 2)⌋₊ := by
  apply Nat.le_floor
  have hpos : (0 : ℝ) < 1 + |(u : ℝ)| := by positivity
  have := (Real.log_le_iff_le_exp hpos).mp h
  push_cast
  rw [Nat.cast_natAbs]
  simpa using this

theorem log_floor_exp_sq_le (T : ℝ) : Real.log (⌊Real.exp (T ^ 2)⌋₊ : ℕ) ≤ T ^ 2 := by
  have h1 : (1 : ℝ) ≤ ⌊Real.exp (T ^ 2)⌋₊ := by
    have : 1 ≤ ⌊Real.exp (T ^ 2)⌋₊ := Nat.le_floor (by simpa using Real.one_le_exp (sq_nonneg T))
    exact_mod_cast this
  calc Real.log (⌊Real.exp (T ^ 2)⌋₊ : ℕ) ≤ Real.log (Real.exp (T ^ 2)) :=
        Real.log_le_log (by linarith) (Nat.floor_le (Real.exp_pos _).le)
    _ = T ^ 2 := Real.log_exp _

def integralDataOfShears {A : ArithmeticModel} {k : ℕ} (c : Fin k → ℤ) (D : LocalModels.Data2 A.M k) (hg : ∀ v, D.g v = shear6 (c v))
    (hfin : ∀ v, A.isFiniteBasic (D.z v)) (H : ℕ) (hH : ∀ v, 1 + (c v).natAbs ≤ H) : ArithmeticModel.IntegralSupportData A k where
  toData2 := D
  mappedLift v := shearMatrix6 (c v)
  cast v := by rw [hg v, shearMatrix_cast_eq]
  one v := shearMatrix_det _
  fin := hfin
  H := H
  bound v := (shearMatrix_height_le _).trans (hH v)

def integralDataOfShearsSnoc {A : ArithmeticModel} {k : ℕ} (c : Fin k → ℤ) (g' : Matrix (Fin 2) (Fin 2) ℤ) (D' : LocalModels.Data2 A.M (k + 1))
    (hg : ∀ v : Fin k, D'.g v.castSucc = shear6 (c v)) (hgl : D'.g (Fin.last k) = intMatrixCast ℚ g')
    (hg' : g'.det = 1) (hfin : ∀ v, A.isFiniteBasic (D'.z v)) (H : ℕ) (hH : ∀ v, 1 + (c v).natAbs ≤ H)
    (hHeightLe37 : matrixHeight g' ≤ H) : ArithmeticModel.IntegralSupportData A (k + 1) where
  toData2 := D'
  mappedLift := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℤ) (fun v => shearMatrix6 (c v)) g'
  cast v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simp [hgl]
    · simp [hg v, shearMatrix_cast_eq]
  one v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simp [hg']
    · simp [shearMatrix_det]
  fin := hfin
  H := H
  bound v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simpa using hHeightLe37
    · simpa using (shearMatrix_height_le _).trans (hH v)

theorem reductionBudget_le_pow {A : ArithmeticModel} {d : DegreeTheory A} {k : ℕ} (E : ArithmeticModel.IntegralSupportData A k) {Y : ℝ} (hY : 100 ≤ Y)
    (hRadiusLe13 : (E.degree2 : ℝ) ≤ Y) (hD0 : 0 ≤ ∑ v, d.D (E.z v)) (hD : ∑ v, d.D (E.z v) ≤ Y)
    (hOneLeH : 1 ≤ E.H) (hH : Real.log E.H ≤ Y ^ 2) : 8 * reductionHeightBudget d E ≤ Y ^ 80 := by
  unfold reductionHeightBudget
  have hYNonneg : 0 ≤ Y := by linarith
  have hRadiusNonneg : (0 : ℝ) ≤ E.degree2 := Nat.cast_nonneg _
  have hPolyLePow : 96016 * Y ^ 5 ≤ Y ^ 80 := by
    have hConstLeYPow : (96016 : ℝ) ≤ Y ^ 75 := by
      have : (100 : ℝ) ^ 75 ≤ Y ^ 75 := pow_le_pow_left₀ (by norm_num) hY 75
      have h2 : (96016 : ℝ) ≤ 100 ^ 75 := by norm_num
      linarith
    have : Y ^ 80 = Y ^ 5 * Y ^ 75 := by ring
    rw [this]
    nlinarith [pow_nonneg hYNonneg 5]
  rcases Nat.eq_zero_or_pos E.degree2 with h0 | hpos
  · rw [h0]
    simp
    linarith [pow_nonneg hYNonneg 80]
  · have hOneLeRadius : (1 : ℝ) ≤ E.degree2 := by exact_mod_cast hpos
    have hOneLeH2 : (1 : ℝ) ≤ E.H := by exact_mod_cast hOneLeH
    have hL : Real.log (2 * E.H * E.degree2)  ≤ 3 * Y ^ 2 := by
      have e : (2 : ℝ) * E.H * E.degree2 =    (2 * E.degree2) * E.H := by ring
      rw [e, Real.log_mul (by positivity)     (by positivity)]
      have h1 := Real.log_le_sub_one_of_pos   (show (0 : ℝ) < 2 * E.degree2 by positivity)
      nlinarith
    have hLogNonneg : 0 ≤ Real.log (2 * E.H *    E.degree2) :=
      Real.log_nonneg (by nlinarith)
    have step : 2 * (E.degree2 : ℝ) * (∑ v,   d.D (E.z v) + 2000 * (E.degree2 : ℝ) ^ 2 * Real.log (2 * E.H * E.degree2)) ≤
        2 * Y * (Y + 2000 * Y ^ 2 * (3        * Y ^ 2)) := by
      have a1 : (E.degree2 : ℝ) ^ 2 * Real.log (2 * E.H * E.degree2) ≤ Y ^ 2 * (3 * Y ^ 2) :=
        mul_le_mul (pow_le_pow_left₀ hRadiusNonneg  hRadiusLe13 2) hL hLogNonneg (by positivity)
      have a2 : 0 ≤ ∑ v, d.D (E.z v) + 2000 * (E.degree2 : ℝ) ^ 2 * Real.log (2 * E.H * E.degree2) := by positivity
      have a3 : ∑ v, d.D (E.z v) + 2000 * (E.degree2 : ℝ) ^ 2 * Real.log (2 * E.H * E.degree2) ≤
          Y + 2000 * Y ^ 2 * (3 * Y ^ 2) := by nlinarith
      have := mul_le_mul hRadiusLe13 a3 a2 hYNonneg
      nlinarith
    have hYLeYFour : Y ≤ Y ^ 4 := by
      have : 1 ≤ Y ^ 3 := one_le_pow₀ (by linarith)
      nlinarith
    nlinarith [pow_nonneg hYNonneg 4, pow_nonneg hYNonneg 5]

open Classical in
theorem main_transfer_bound (w : Setup2) {ω : PrimeWeights2} {n : ℕ} {T ε e₁ R B τ : ℝ} {σ : Type} [Fintype σ]
    [DecidableEq σ] (b : σ → ℕ → ℝ → ℝ≥0) (V : σ → SampleDomain → ℤ) (i j : σ) {k : ℕ} (c : Fin k → ℤ)
    (D : LocalModels.Data2 w.A.M k) (hT : 1 ≤ T) (hk : 1 ≤ k) (hLogBound28 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (hg : ∀ v, D.g v = shear6 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.isFiniteBasic (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (hExistsApproximation : ∀ P ∈ ω.S, ∃ E : σ → SampleDomain → ZMod ((P : ℕ) ^ n), Bounds5 τ E V)
    (hCover18 : ∀ v, ω.ForMostGoodPrimes ε fun P => ∀ E : σ → SampleDomain → ZMod ((P : ℕ) ^ n), Bounds5 τ E V →
      dist (w.A.restrictValue P (D.z v)) (w.coneSum2 P n b (rowShear2 E i j (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (g' : Matrix (Fin 2) (Fin 2) ℤ) (hDetEq7 : g'.det = 1) (hHeightLe33 : (matrixHeight g' : ℝ) ≤ Real.exp (T ^ 2))
    (s' : ∀ P : Nat.Primes, OnePoint (algClosureZMod P)) (hs' : ∀ P, evalFirstRow g' (LocalModels.point2 (s' P)) = 0)
    (hMostPrimes3 : ω.ForMostGoodPrimes ε fun P => Function.Injective (Fin.snoc (α := fun _ => OnePoint (algClosureZMod P)) (castPointsToClosure P c) (s' P)))
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ)
    (D' : LocalModels.Data2 w.A.M (k + 1)) (hGCastSucc : ∀ v : Fin k, D'.g v.castSucc = D.g v)
    (hZCastSucc3 : ∀ v : Fin k, D'.z v.castSucc = D.z v) (hRCastSucc2 : ∀ v : Fin k, D'.R v.castSucc = D.R v)
    (hgl : D'.g (Fin.last k) = intMatrixCast ℚ g') (hLastRadiusLe : (D'.R (Fin.last k) : ℝ) ≤ R)
    (hfl : w.A.isFiniteBasic (D'.z (Fin.last k))) (hLastDLe : w.d.D (D'.z (Fin.last k)) ≤ B + R) :
    ∃ P ∈ ω.S, Function.Injective (Fin.snoc (α := fun _ => OnePoint (algClosureZMod P)) (castPointsToClosure P c) (s' P)) ∧
      (∃ E : σ → SampleDomain → ZMod ((P : ℕ) ^ n), Bounds5 τ E V) ∧
      (∀ v, ∀ E : σ → SampleDomain → ZMod ((P : ℕ) ^ n), Bounds5 τ E V →
        dist (w.A.restrictValue P (D.z v)) (w.coneSum2 P n b (rowShear2 E i j (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁) ∧
      (∀ z : OnePoint (algClosureZMod P) → (w.A.res P).M.F, (∀ v, z (castPointsToClosure P c v) = w.A.restrictValue P (D.z v)) →
        ∀ s, norm2 (D.supportFiltration.eval2 (0, 1)) ^ 2 ≤ norm2 (supportFiberLimit (P : ℕ) (Finset.univ.image (castPointsToClosure P c)) z s) ^ 2) ∧
      (∀ z : OnePoint (algClosureZMod P) → (w.A.res P).M.F,
        (∀ v, z (Fin.snoc (α := fun _ => OnePoint (algClosureZMod P)) (castPointsToClosure P c) (s' P) v) = w.A.restrictValue P (D'.z v)) → ∀ s,
        norm2 (supportFiberLimit (P : ℕ) (Finset.univ.image (Fin.snoc (α := fun _ => OnePoint (algClosureZMod P)) (castPointsToClosure P c) (s' P))) z s) ^ 2
          ≤ norm2 (D'.supportFiltration.eval2 (0, 1)) ^ 2 + 1) := by
  classical
  have hB : 0 ≤ B := (w.d.D_nonneg (hfin ⟨0, hk⟩)).trans (hD ⟨0, hk⟩)
  have hRNonneg : 0 ≤ R := (Nat.cast_nonneg _).trans (hR ⟨0, hk⟩)
  have hε0 : 0 ≤ ε := by
    have h := hMostPrimes3
    unfold PrimeWeights2.ForMostGoodPrimes at h
    exact (Finset.sum_nonneg fun P _ => ω.nonneg P).trans h
  have hH : ∀ v, 1 + (c v).natAbs ≤ ⌊Real.exp (T ^ 2)⌋₊ := fun v => natAbs_succ_le_floor_exp (hLogBound28 v)
  have hHeightLe37 : matrixHeight g' ≤ ⌊Real.exp (T ^ 2)⌋₊ := Nat.le_floor hHeightLe33
  have hGCastSucc2 : ∀ v : Fin k, D'.g v.castSucc = shear6 (c v) := fun v => (hGCastSucc v).trans (hg v)
  have hZMem : ∀ v, w.A.isFiniteBasic (D'.z v) := fun v => by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · exact hfl
    · rw [hZCastSucc3 v]; exact hfin v
  let E := integralDataOfShears c D hg hfin _ hH
  let E' := integralDataOfShearsSnoc c g' D' hGCastSucc2 hgl hDetEq7 hZMem _ hH hHeightLe37
  obtain ⟨hFirst, -⟩ := reduction_norm_sandwich w.additionLawsExistIff ω E
  obtain ⟨-, hCompare⟩ := reduction_norm_sandwich w.additionLawsExistIff ω E'
  obtain ⟨Y, hYDef⟩ : ∃ Y : ℝ, Y = (k + 2) * (R + B + T + 100) := ⟨_, rfl⟩
  rw [← hYDef] at hΛ
  have hKNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hTNonneg : (0 : ℝ) ≤ T := by linarith
  have hOneLeKTwo : (1 : ℝ) ≤ k + 2 := by linarith
  have hY : 100 ≤ Y := by
    rw [hYDef]
    calc (100 : ℝ) = 1 * 100 := by ring
      _ ≤ (k + 2) * (R + B + T + 100) := mul_le_mul hOneLeKTwo (by linarith) (by norm_num) (by linarith)
  have hTY : T ≤ Y := by
    rw [hYDef]
    calc T ≤ R + B + T + 100 := by linarith
      _ ≤ (k + 2) * (R + B + T + 100) := le_mul_of_one_le_left (by linarith) hOneLeKTwo
  have hRatioLeQuarter : 2 * reductionHeightBudget w.d E' / ω.Λ ≤ 1 / 4 := by
    have hRadiusLe13 : (E'.degree2 : ℝ) ≤ Y := by
      show ((∑ v, D'.R v : ℕ) : ℝ) ≤ Y
      push_cast
      rw [Fin.sum_univ_castSucc]
      have : ∑ v : Fin k, (D'.R v.castSucc : ℝ) ≤ k * R := by
        calc ∑ v : Fin k, (D'.R v.castSucc : ℝ) ≤ ∑ _v : Fin k, R :=
              Finset.sum_le_sum fun v _ => by rw [hRCastSucc2 v]; exact hR v
          _ = k * R := by simp
      linarith [mul_nonneg hKNonneg hB, mul_nonneg hKNonneg hTNonneg]
    have hDs : ∑ v, w.d.D (E'.z v) ≤ Y := by
      show ∑ v, w.d.D (D'.z v) ≤ Y
      rw [Fin.sum_univ_castSucc]
      have : ∑ v : Fin k, w.d.D (D'.z v.castSucc) ≤ k * B := by
        calc ∑ v : Fin k, w.d.D (D'.z v.castSucc) ≤ ∑ _v : Fin k, B :=
              Finset.sum_le_sum fun v _ => by rw [hZCastSucc3 v]; exact hD v
          _ = k * B := by simp
      linarith [mul_nonneg hKNonneg hRNonneg, mul_nonneg hKNonneg hTNonneg]
    have hD0 : 0 ≤ ∑ v, w.d.D (E'.z v) := Finset.sum_nonneg fun v _ => w.d.D_nonneg (hZMem v)
    have hOneLeH : 1 ≤ E'.H := Nat.le_floor (by simpa using Real.one_le_exp (sq_nonneg T))
    have hLogHLeYSq : Real.log E'.H ≤ Y ^ 2 := (log_floor_exp_sq_le T).trans (pow_le_pow_left₀ hTNonneg hTY 2)
    have hEstimate := reductionBudget_le_pow E' hY hRadiusLe13 hD0 hDs hOneLeH hLogHLeYSq
    have hLamPos := ω.lambda_pos2
    rw [div_le_iff₀ hLamPos]
    linarith
  clear hΛ
  have conjChain := ((hMostPrimes3.conj2 ω (ω.forMostGoodPrimes_finset_conj Finset.univ (fun _ => ε) _ fun v _ => hCover18 v)).conj2 ω hCompare).conj2 ω
    (ω.forMostGoodPrimes_zero_of_forall hExistsApproximation)
  have hsum : ε + ∑ _v : Fin k, ε + 2 * reductionHeightBudget w.d E' / ω.Λ + 0 < 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  obtain ⟨P, hP, ⟨⟨hinj, hPSupport⟩, hPSpec⟩, hPProp⟩ := conjChain.exists ω hsum
  have hnd : Function.Injective (castPointsToClosure P c) := by
    intro a a' h
    have := @hinj a.castSucc a'.castSucc (by simpa using h)
    exact Fin.castSucc_injective _ this
  have hOneNeZero : ((0, 1) : ℚ × ℚ) ≠ 0 := by simp
  refine ⟨P, hP, hinj, hPProp, fun v E hE => hPSupport v (Finset.mem_univ v) E hE, ?_, ?_⟩
  · intro z hz s
    exact hFirst P (castPointsToClosure P c) hnd (fun v => shearMatrix_form_vanishes_at_point P (c v)) z hz s (0, 1) hOneNeZero
  · intro z hz s
    refine hPSpec _ hinj (fun v => ?_) z hz s (0, 1) hOneNeZero
    refine Fin.lastCases ?_ (fun v => ?_) v
    · show evalFirstRow (Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℤ) (fun v => shearMatrix6 (c v)) g' (Fin.last k)) _ = 0
      simpa using hs' P
    · show evalFirstRow (Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℤ) (fun v => shearMatrix6 (c v)) g' v.castSucc) _ = 0
      simpa [castPointsToClosure] using shearMatrix_form_vanishes_at_point P (c v)

end ZeroEstimates
