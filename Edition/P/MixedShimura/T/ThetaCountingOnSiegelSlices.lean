/- Reading edition
Defines theta-type Fourier series with bounded coefficients, shows their pullbacks extend
analytically to closures of exponential images, and proves counting statements on
parametrized slices and reduced Siegel regions.
-/

import P.MixedShimura.C.CountingAnalyticGermsSlices

set_option autoImplicit false

noncomputable section
namespace MixedShimura2.scaleFactor5
open Matrix Filter Topology Siegel2.Count2 MvPolynomial

variable {g r K : ℕ}

def latticePoint (M : ℕ) (levelStepCount : Fin g → ℤ) (m : Fin r → ℤ) (n : Fin g → ℤ) : Fin (g + r) → ℂ :=
  Fin.addCases (fun i => (n i : ℂ) - levelStepCount i / M) fun j => (m j : ℂ)

def isThetaCharSeries (M : ℕ) (φ : ReducedFourVertexData (g + r) → ℂ) : Prop :=
  ∃ (levelStepCount : Fin g → ℤ) (m : Fin r → ℤ) (co : (Fin g → ℤ) → ℂ), (∀ j, m j = 0 ∨ m j = 1) ∧ (∀ n, ‖co n‖ ≤ 1) ∧
    ∀ T, φ T = ∑' n, co n * Complex.exp (2 * Real.pi * Complex.I * ((latticePoint M levelStepCount m n ⬝ᵥ T *ᵥ latticePoint M levelStepCount m n) / 2))

theorem theta_series_analytic_extension (ha : WronskianJacobianBound) (M : ℕ) (hM : 0 < M) (w : Fin K → Fin (g + r) → ℤ)
    (hw : ∀ j a, ((2 * M : ℕ) : ℤ) ∣ w j a) (levelStepCount : Fin g → ℤ) (m : Fin r → ℤ) (co : (Fin g → ℤ) → ℂ)
    (hCoeffNorm3 : ∀ n, ‖co n‖ ≤ 1) (c : ℝ) (hc : 0 < c) :
    ∃ F : (Fin K → ℂ) → ℂ, (∀ ζ, F (expMap ζ) = ∑' n, co n * Complex.exp
      (2 * Real.pi * Complex.I * ((latticePoint M levelStepCount m n ⬝ᵥ tau2 w ζ *ᵥ latticePoint M levelStepCount m n) / 2))) ∧
      ∀ q ∈ closure (expMap '' {ζ | ActiveKeysBounded c (tau2 w ζ)}), AnalyticAt ℂ F q := by
  classical
  obtain ⟨F, h1, h2⟩ := Siegel5.exists_analytic_theta_extension ha M hM w hw (Fin.addCases levelStepCount fun _ => 0)
    (fun n => if (fun j => n (Fin.natAdd g j)) = m then co fun i => n (Fin.castAdd r i) else 0)
    (fun n => by split_ifs; exacts [hCoeffNorm3 _, by simp]) c hc
  refine ⟨F, fun ζ => (h1 ζ).trans ?_, h2⟩
  have inj : Function.Injective fun n : Fin g → ℤ => (Fin.addCases n m : Fin (g + r) → ℤ) := fun n n' e =>
    funext fun i => by simpa using congrFun e (Fin.castAdd r i)
  rw [← inj.tsum_eq]
  · refine tsum_congr fun n => ?_
    have : (fun a => (((Fin.addCases n m : Fin (g + r) → ℤ) a : ℤ) : ℂ) -
        ((Fin.addCases levelStepCount fun _ => 0 : Fin (g + r) → ℤ) a : ℤ) / M) = latticePoint M levelStepCount m n := by
      funext a
      induction a using Fin.addCases <;> simp [latticePoint]
    rw [this]
    simp
  · intro n hn
    have : (fun j => n (Fin.natAdd g j)) = m := by
      by_contra k
      exact hn (by simp [k])
    refine ⟨fun i => n (Fin.castAdd r i), funext fun a => ?_⟩
    induction a using Fin.addCases <;> simp [← this]

def finiteIndex (K : ℕ) (p : Fin r × Fin r) : Fin (K + r * r) := Fin.natAdd K (finProdFinEquiv p)
def signMatrix (b : Bool) : ℤ := cond b 1 (-1)
def SampleDomain (s : Fin r × Fin r → Bool) (ζ : Fin (K + r * r) → ℂ) : ReducedFourVertexData r :=
  Matrix.of fun a b => (signMatrix (s (a, b)) : ℂ) * ζ (finiteIndex K (a, b))
def leadingCoords (ζ : Fin (K + r * r) → ℂ) : Fin K → ℂ := fun j => ζ (Fin.castAdd _ j)
def assembledMatrix (w : Fin K → Fin (g + r) → ℤ) (s : Fin r × Fin r → Bool) (ζ : Fin (K + r * r) → ℂ) : ReducedFourVertexData (g + r) :=
  tau2 w (leadingCoords ζ) + lowerRightEmbed g (SampleDomain s ζ + (SampleDomain s ζ)ᵀ)
def ScaledDiagonalCondition (k : ℕ) (w : Fin K → Fin (g + r) → ℤ) (s : Fin r × Fin r → Bool) (ζ : Fin (K + r * r) → ℂ) : Prop :=
  (∀ i j, tau2 w (leadingCoords ζ) (Fin.natAdd g i) (Fin.natAdd g j) = if i = j then scaledUpperTrace k (tau2 w (leadingCoords ζ)) else 0) ∧
    (SampleDomain s ζ).IsSymm

theorem signMatrix_mul_self (b : Bool) : (signMatrix b : ℂ) * signMatrix b = 1 := by cases b <;> simp [signMatrix]

theorem entries_intLinear (w : Fin K → Fin (g + r) → ℤ) (a b : Fin (g + r)) :
    isIntLinear fun ζ : Fin (K + r * r) → ℂ => tau2 w (leadingCoords ζ) a b := by
  have := isIntLinear_sum Finset.univ _ fun j => (isIntLinear_coord (K := K + r * r) (Fin.castAdd _ j)).mul (w j a * w j b)
  simpa [tau2, leadingCoords, mul_comm] using this

theorem signedMatrix_entries_intLinear (s : Fin r × Fin r → Bool) (a b : Fin r) : isIntLinear fun ζ : Fin (K + r * r) → ℂ => SampleDomain s ζ a b :=
  (isIntLinear_coord _).mul _

theorem counting_on_parametrized_slice (h0 : GermCountingHypothesis) (ha : WronskianJacobianBound) (M : ℕ) (hM : 0 < M) (δ : ℕ) (ι L κ β : Type) [Fintype ι] [Fintype L]
    [Fintype κ] [Fintype β] {α : Type} [Fintype α] (θ : ReducedFourVertexData (g + r) → α → ℂ) (hθ : ∀ k, isThetaCharSeries M fun T => θ T k)
    {ε : ℝ} (hε : 0 < ε) (w : Fin K → Fin (g + r) → ℤ) (hw : ∀ j a, ((2 * M : ℕ) : ℤ) ∣ w j a)
    (hi : Function.Injective (tau2 w)) (s : Fin r × Fin r → Bool) (k : ℕ) {c : ℝ} (hc : 0 < c) (B : ℝ) :
    SubringCounting δ ι L κ β θ ε (assembledMatrix w s '' {ζ | ScaledDiagonalCondition k w s ζ ∧ ActiveKeysBounded c (tau2 w (leadingCoords ζ)) ∧
      ∀ j, 0 ≤ (ζ j).im ∧ |(ζ j).re| ≤ B}) := by
  have l1 : ∀ p : Fin (g + r) × Fin (g + r), isIntLinear fun ζ => pairEntry (assembledMatrix w s ζ) p := by
    rintro ⟨a, b⟩
    refine (entries_intLinear w a b).add (ψ := fun ζ => lowerRightEmbed g (SampleDomain s ζ + (SampleDomain s ζ)ᵀ) a b) ?_
    induction a using Fin.addCases with
    | left a => simpa only [cornerEmbed_top_rows_zero] using isIntLinear_zero
    | right i =>
      induction b using Fin.addCases with
      | left b => simpa only [cornerEmbed_left_cols_zero] using isIntLinear_zero
      | right j =>
        simp only [cornerEmbed_corner_apply]
        exact (signedMatrix_entries_intLinear s i j).add (signedMatrix_entries_intLinear s j i)
  choose hSpecialLinear3 hB using l1
  choose C1 hOneLe2 using fun p : Fin r × Fin r => (entries_intLinear w (Fin.natAdd g p.1) (Fin.natAdd g p.2)).sub2
    ((isIntLinear_sum Finset.univ _ fun a : Fin g => entries_intLinear w (Fin.castAdd r a) (Fin.castAdd r a)).mul
      (if p.1 = p.2 then k else 0))
  choose hTwoLeC hCTwoLe using fun p : Fin r × Fin r => (signedMatrix_entries_intLinear (K := K) s p.2 p.1).sub2 (signedMatrix_entries_intLinear s p.1 p.2)
  have con : ∀ ζ, ratio_scalar_descends (Sum.elim C1 hTwoLeC) ζ =
      Sum.elim (fun p : Fin r × Fin r => if p.1 = p.2 then k * Complex.I else 0) 0 ↔ ScaledDiagonalCondition k w s ζ := by
    intro ζ
    rw [funext_iff, Sum.forall, ScaledDiagonalCondition, Matrix.IsSymm.ext_iff, Prod.forall, Prod.forall]
    refine and_congr (forall₂_congr fun i j => ?_) (forall₂_congr fun i j => ?_)
    · simp only [ratio_scalar_descends, Sum.elim_inl, ← hOneLe2, scaledUpperTrace]
      split_ifs
      · push_cast
        constructor <;> intro h <;> linear_combination h
      · simp
    · simp only [ratio_scalar_descends, Sum.elim_inr, ← hCTwoLe, Pi.zero_apply, sub_eq_zero]
  have hyPolar : ∀ ζ, (assembledMatrix w s ζ).IsSymm := fun ζ => by
    refine (tau_isSymm _ _).add (Matrix.IsSymm.ext fun a b => ?_)
    induction a using Fin.addCases with
    | left a => rw [cornerEmbed_top_rows_zero, cornerEmbed_left_cols_zero]
    | right i =>
      induction b using Fin.addCases with
      | left b => rw [cornerEmbed_top_rows_zero, cornerEmbed_left_cols_zero]
      | right j => simp [cornerEmbed_corner_apply, add_comm]
  refine counting_of_analytic_param h0 δ L κ β θ hε (assembledMatrix w s) hSpecialLinear3 (Sum.elim C1 hTwoLeC) _ (fun ζ => funext fun p => hB p ζ) hyPolar
    (fun ζ a ζ' b e => ?_) _ B (fun ζ h => ⟨(con ζ).2 h.1, h.2.2⟩) (fun x => ∏ p, x (finiteIndex K p))
    (fun q => Finset.analyticAt_fun_prod _ fun p _ =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (finiteIndex K p)).analyticAt q)
    (fun ζ => Finset.prod_ne_zero_iff.2 fun _ _ => Complex.exp_ne_zero _) fun j => ?_
  · obtain ⟨a1, a2⟩ := (con ζ).1 a
    obtain ⟨b1, b2⟩ := (con ζ').1 b
    have e1 : ∀ a b, tau2 w (leadingCoords ζ) (Fin.castAdd r a) b = tau2 w (leadingCoords ζ') (Fin.castAdd r a) b := fun a b => by
      simpa [assembledMatrix, cornerEmbed_top_rows_zero] using congrFun (congrFun e (Fin.castAdd r a)) b
    have e2 : tau2 w (leadingCoords ζ) = tau2 w (leadingCoords ζ') := by
      ext a b
      induction a using Fin.addCases with
      | left a => exact e1 a b
      | right i =>
        induction b using Fin.addCases with
        | left b => simpa [assembledMatrix, cornerEmbed_left_cols_zero] using congrFun (congrFun e (Fin.natAdd g i)) (Fin.castAdd r b)
        | right j => simp only [a1, b1, scaledUpperTrace, e1]
    funext j
    induction j using Fin.addCases with
    | left j => exact congrFun (hi e2) j
    | right j =>
      obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective j
      have hLowerBlockEntryEq := congrFun (congrFun e (Fin.natAdd g i)) (Fin.natAdd g j)
      simp only [assembledMatrix, e2, a2.eq, b2.eq, Matrix.add_apply, cornerEmbed_corner_apply] at hLowerBlockEntryEq
      simp only [SampleDomain, Matrix.of_apply] at hLowerBlockEntryEq
      show ζ (finiteIndex K (i, j)) = ζ' (finiteIndex K (i, j))
      linear_combination (signMatrix (s (i, j)) : ℂ) / 2 * hLowerBlockEntryEq - (ζ (finiteIndex K (i, j)) - ζ' (finiteIndex K (i, j))) * signMatrix_mul_self (s (i, j))
  · obtain ⟨levelStepCount, m, co, m1, c1, hT⟩ := hθ j
    obtain ⟨F, f1, f2⟩ := theta_series_analytic_extension ha M hM w hw levelStepCount m co c1 c hc
    have : ∀ p : Fin r × Fin r, ∃ n : ℕ, (n : ℂ) = 1 + m p.1 * m p.2 * signMatrix (s p) := fun p => by
      rcases m1 p.1 with a | a <;> rcases m1 p.2 with b | b <;> rw [a, b]
      · exact ⟨1, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨1, by simp⟩
      · cases s p
        · exact ⟨0, by simp [signMatrix]⟩
        · exact ⟨2, by simp [signMatrix]; norm_num⟩
    choose n hn using this
    have pf : ∀ q, AnalyticAt ℂ (leadingCoords : (Fin (K + r * r) → ℂ) → _) q := fun q => AnalyticAt.pi fun j =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (Fin.castAdd _ j)).analyticAt q
    refine ⟨fun x => F (leadingCoords x) * ∏ p, x (finiteIndex K p) ^ n p, fun ζ => ?_, fun q hq => AnalyticAt.fun_mul
      ((f2 _ (map_mem_closure (continuous_iff_continuousAt.2 fun q => (pf q).continuousAt) hq ?_)).comp (pf q))
      (Finset.analyticAt_fun_prod _ fun p _ =>
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (finiteIndex K p)).analyticAt q).fun_pow _)⟩
    · show F (expMap (leadingCoords ζ)) * _ = _
      rw [f1, show θ (assembledMatrix w s ζ) j = _ from hT _, ← tsum_mul_right, ← tsum_mul_right]
      refine tsum_congr fun a => ?_
      simp only [expMap, ← Complex.exp_nat_mul, ← Complex.exp_sum, mul_assoc (co a), ← Complex.exp_add, hn, assembledMatrix,
        add_mulVec, dotProduct_add, cornerEmbed_quadratic_form]
      congr 2
      have e : ∑ i, ∑ j, latticePoint M levelStepCount m a (Fin.natAdd g i) * (SampleDomain s ζ + (SampleDomain s ζ)ᵀ) i j * latticePoint M levelStepCount m a (Fin.natAdd g j) =
          2 * ∑ p : Fin r × Fin r, m p.1 * m p.2 * signMatrix (s p) * ζ (finiteIndex K p) := by
        simp only [latticePoint, Fin.addCases_right, Matrix.add_apply, transpose_apply, mul_add, add_mul,
          Finset.sum_add_distrib, SampleDomain, Matrix.of_apply, Fintype.sum_prod_type, two_mul]
        congr 1
        · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [e, add_div, mul_add, add_assoc, mul_div_cancel_left₀ _ two_ne_zero, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun p _ => by ring
    · rintro _ ⟨ζ, h, rfl⟩
      exact ⟨leadingCoords ζ, h.2.1, rfl⟩

theorem counting_on_reduced_region (h0 : GermCountingHypothesis) (hch : heightBound24) (ha : WronskianJacobianBound) (M : ℕ) (hM : 0 < M) (δ : ℕ) (ι L κ β : Type)
    [Fintype ι] [Fintype L] [Fintype κ] [Fintype β] {α : Type} [Fintype α] (θ : ReducedFourVertexData (g + r) → α → ℂ)
    (hθ : ∀ k, isThetaCharSeries M fun T => θ T k) {ε : ℝ} (hε : 0 < ε) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) :
    SubringCounting δ ι L κ β θ ε {T | ReducedSiegelBounds c B T} := by
  obtain ⟨k, hk⟩ := exists_nat_ge (2 * (g * r) / c + 1 : ℝ)
  have c1 : 0 < min (c / 2) 1 := by positivity
  have c2 : 0 < min c 1 := by positivity
  obtain ⟨n, K, w, B₁, h1, h2, h3⟩ := hch (g + r) (2 * M) _ ((g + 1) / c + k) (by omega) c1
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = B + k * (g * B) + 1 := ⟨_, rfl⟩
  have p1 : 0 ≤ k * (g * B) := by positivity
  have hDPos : 0 < D := by linarith
  refine subset_member_of_countable_cover _ (fun x : Fin n × (Fin r × Fin r → Bool) => counting_on_parametrized_slice h0 ha M hM δ ι L κ β θ hθ hε (w x.1)
    (h1 x.1) (h2 x.1) x.2 k (mul_pos c1 c2) (max (D * B₁) D)) _ fun T hT => ?_
  have hT : ReducedSiegelBounds c B T := hT
  let Ω : ReducedFourVertexData r := Matrix.of fun i j =>
    (T (Fin.natAdd g i) (Fin.natAdd g j) - if i = j then scaledUpperTrace k T else 0) / 2
  have hOmegaSymm : Ω.IsSymm := Matrix.IsSymm.ext fun i j => by simp [Ω, hT.hyPolar.apply, eq_comm]
  let T' := T - lowerRightEmbed g (Ω + Ωᵀ)
  have t1 : ∀ a b, T' (Fin.castAdd r a) b = T (Fin.castAdd r a) b := fun a b => by simp [T', cornerEmbed_top_rows_zero]
  have t2 : ∀ a b, T' a (Fin.castAdd r b) = T a (Fin.castAdd r b) := fun a b => by simp [T', cornerEmbed_left_cols_zero]
  have hScaleEq : scaledUpperTrace k T' = scaledUpperTrace k T := by simp only [scaledUpperTrace, t1]
  have hLowerBlockDiagonal : ∀ i j, T' (Fin.natAdd g i) (Fin.natAdd g j) = if i = j then scaledUpperTrace k T' else 0 := fun i j => by
    rw [hScaleEq]
    simp only [T', hOmegaSymm.eq, Matrix.sub_apply, cornerEmbed_corner_apply, Matrix.add_apply]
    simp [Ω]
  have hCoordFunctionEq : upperImagPart T' = upperImagPart T := by simp only [upperImagPart, t1]
  have hDiagonalRealBound : ∀ i j : Fin r, |(if i = j then scaledUpperTrace k T else 0).re| ≤ k * (g * B) := fun i j => by
    split_ifs
    · have : (scaledUpperTrace k T).re = k * ∑ a, (T (Fin.castAdd r a) (Fin.castAdd r a)).re := by simp [scaledUpperTrace]
      rw [this, abs_mul, Nat.abs_cast]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (Nat.cast_nonneg k)
      simpa using Finset.sum_le_sum (s := Finset.univ) fun (a : Fin g) _ => hT.re (Fin.castAdd r a) (Fin.castAdd r a)
    · simpa using p1
  have hTPrime : ReducedSiegelBounds c D T' := by
    refine ⟨Matrix.IsSymm.ext fun a b => ?_, fun a b => ?_, hCoordFunctionEq ▸ hT.lo, hCoordFunctionEq ▸ hT.off, hCoordFunctionEq ▸ hT.q, by
      simpa only [hCoordFunctionEq, t1] using hT.v⟩
    · induction a using Fin.addCases with
      | left a => rw [t1, t2, hT.hyPolar.apply]
      | right i =>
        induction b using Fin.addCases with
        | left b => rw [t1, t2, hT.hyPolar.apply]
        | right j => simp only [hLowerBlockDiagonal, eq_comm]
    · induction a using Fin.addCases with
      | left a => rw [t1]; linarith [hT.re (Fin.castAdd r a) b]
      | right i =>
        induction b using Fin.addCases with
        | left b => rw [t2]; linarith [hT.re (Fin.natAdd g i) (Fin.castAdd r b)]
        | right j => rw [hLowerBlockDiagonal, hScaleEq]; linarith [hDiagonalRealBound i j]
  obtain ⟨y, hOneLeY, y2, hYBound⟩ := imag_part_coercive hc k hk T' hTPrime hLowerBlockDiagonal
  have i0 := inv_pos.2 hDPos
  obtain ⟨i, ζ, hPolynomialBounds, hTopGram⟩ := h3 (((D⁻¹ : ℝ) : ℂ) • T') (fun a => D⁻¹ * y a) (hTPrime.hyPolar.smul _)
    (fun a => mul_pos i0 (c2.trans_le (hOneLeY a)))
    (fun a b => by
      rw [Matrix.smul_apply, smul_eq_mul, Complex.im_ofReal_mul, abs_mul, abs_of_pos i0, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (y2 a b) i0.le)
    (fun a b => by
      rw [Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul, abs_mul, abs_of_pos i0, inv_mul_le_iff₀ hDPos, mul_one]
      exact hTPrime.re a b)
    (fun m => by
      have := mul_le_mul_of_nonneg_left (hYBound m) i0.le
      simp only [Matrix.smul_apply, smul_eq_mul, Complex.im_ofReal_mul, Finset.mul_sum] at this ⊢
      convert this using 2 with a _ a _
      · ring
      · exact Finset.sum_congr rfl fun b _ => by ring)
  let s : Fin r × Fin r → Bool := fun p => decide (0 ≤ (Ω p.1 p.2).im)
  let ξ : Fin (K i + r * r) → ℂ := Fin.addCases (fun j => D * ζ j) fun j =>
    signMatrix (s (finProdFinEquiv.symm j)) * Ω (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  have x1 : tau2 (w i) (leadingCoords ξ) = T' := by
    ext a b
    have := congrFun (congrFun hPolynomialBounds a) b
    have D1 : (D : ℂ) ≠ 0 := by exact_mod_cast hDPos.ne'
    simp only [tau2, leadingCoords, ξ, Fin.addCases_left, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum, Complex.ofReal_inv] at this ⊢
    rw [this, mul_inv_cancel_left₀ D1]
  have hMatrixEqOmega : SampleDomain s ξ = Ω := by
    ext a b
    simp only [SampleDomain, ξ, finiteIndex, Fin.addCases_right, Matrix.of_apply, Equiv.symm_apply_apply, ← mul_assoc, signMatrix_mul_self, one_mul]
  refine ⟨(i, s), ξ, ⟨⟨x1 ▸ hLowerBlockDiagonal, hMatrixEqOmega ▸ hOmegaSymm⟩, fun m => ?_, fun j => ?_⟩, by simp only [assembledMatrix, x1, hMatrixEqOmega, T', sub_add_cancel]⟩
  · rw [x1, mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ c1.le) ((hYBound m).trans_eq ?_)
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hOneLeY a) (sq_nonneg _)
    · simp only [dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum, mul_assoc]
  · induction j using Fin.addCases with
    | left j =>
      simp only [ξ, Fin.addCases_left, Complex.im_ofReal_mul, Complex.re_ofReal_mul, abs_mul, abs_of_pos hDPos]
      exact ⟨mul_nonneg hDPos.le (hTopGram j).1, le_max_of_le_left (mul_le_mul_of_nonneg_left (hTopGram j).2 hDPos.le)⟩
    | right j =>
      simp only [ξ, Fin.addCases_right]
      generalize finProdFinEquiv.symm j = p
      have b : |(Ω p.1 p.2).re| ≤ max (D * B₁) D := by
        refine le_max_of_le_right ?_
        have b1 := abs_le.1 (hT.re (Fin.natAdd g p.1) (Fin.natAdd g p.2))
        have b2 := abs_le.1 (hDiagonalRealBound p.1 p.2)
        simp only [Ω, Matrix.of_apply, Complex.div_ofNat_re, Complex.sub_re]
        rw [abs_le]
        constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
      by_cases h : 0 ≤ (Ω p.1 p.2).im
      · have : signMatrix (s p) = 1 := by simp [s, signMatrix, h]
        rw [this, Int.cast_one, one_mul]
        exact ⟨h, b⟩
      · have : signMatrix (s p) = -1 := by simp [s, signMatrix, h]
        rw [this, Int.cast_neg, Int.cast_one, neg_one_mul, Complex.neg_im, Complex.neg_re, abs_neg]
        exact ⟨by linarith, b⟩

end MixedShimura2.scaleFactor5
