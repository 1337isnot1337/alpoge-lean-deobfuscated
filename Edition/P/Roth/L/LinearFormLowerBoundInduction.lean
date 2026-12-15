/- Reading edition
Proves lower bounds for linear forms in algebraic numbers at integer points by induction
on dimension. Combines the one-dimensional embedding norm bound with height, reduction and
pivot estimates.
-/

module
public import P.Roth.L.LinearFormReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

variable {A : ℕ → ℕ → ℕ → ℕ → ℕ}

theorem ring_hom_map_int_linear_combination {F : Type} [Field F] (σ : F →+* ℂ) {n : ℕ} (α : Fin n → F) (x : Fin n → ℤ) :
    σ (∑ i, α i * (x i : F)) = ∑ i, σ (α i) * (x i : ℂ) := by
  simp [map_sum, map_mul, map_intCast]

theorem uniform_counting_bound_one (hL : EmbeddingNormLowerBound) (hB : FormHeightAndSupNormLowerBounds) (d t : ℕ) : IntegerLinearFormLowerBound 1 d t d := by
  intro F _ _ hd σ α x hNonzero
  have hsum : ∑ i, σ (α i) * (x i : ℂ) = σ (α 0) * (x 0 : ℂ) := Fin.sum_univ_one _
  rw [hsum] at hNonzero ⊢
  have hα : α 0 ≠ 0 := by intro h; apply hNonzero; simp [h]
  have hx0 : x 0 ≠ 0 := by intro h; apply hNonzero; simp [h]
  have hx : x ≠ 0 := fun h => hx0 (by simp [h])
  have hs1 : 1 ≤ intSupNorm x := hB.2 1 x hx
  obtain ⟨_, hAlpha6⟩ := hB.1 F 1 α
  have hvProp := hL F σ (α 0) hα
  rw [hd] at hvProp
  have thetaLevel : (![α 0] : Fin 1 → F) = α := by ext i; fin_cases i; rfl
  rw [thetaLevel] at hvProp
  have hAbsXBound : (1 : ℝ) ≤ ‖((x 0 : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hx0
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have hPowBound8 : intSupNorm x ^ (-(((1 : ℕ) : ℝ) - 1 + 1 / ((t : ℝ) + 1))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hs1 (by push_cast; linarith)
  have hD : 0 ≤ formHeight2 α := (hB.1 F 1 α).1
  have hdm : (d : ℝ) * formHeight2 α ≤ (d : ℝ) * formHeightWithDiscriminant α :=
    mul_le_mul_of_nonneg_left (show formHeight2 α ≤ formHeightWithDiscriminant α by linarith) (Nat.cast_nonneg d)
  have hExp : Real.exp (-((d : ℝ) * formHeightWithDiscriminant α)) ≤ Real.exp (-((d : ℝ) * formHeight2 α)) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [norm_mul]
  calc Real.exp (-((d : ℝ) * formHeightWithDiscriminant α)) * intSupNorm x ^ (-(((1 : ℕ) : ℝ) - 1 + 1 / ((t : ℝ) + 1)))
      ≤ Real.exp (-((d : ℝ) * formHeightWithDiscriminant α)) * 1 := by gcongr
    _ ≤ Real.exp (-((d : ℝ) * formHeight2 α)) := by rw [mul_one]; exact hExp
    _ ≤ ‖σ (α 0)‖ := hvProp
    _ ≤ ‖σ (α 0)‖ * ‖((x 0 : ℤ) : ℂ)‖ := le_mul_of_one_le_right (norm_nonneg _) hAbsXBound

theorem uniform_counting_bound_succ (hQ : IntegerSubspaceGapWith A) (hL : EmbeddingNormLowerBound) (hC : IntegerLinearFormHeightBound) (hE : LinearFormDimensionReduction)
    (hF : PivotFormSystemStatement) (hB : FormHeightAndSupNormLowerBounds) (m d t : ℕ) (ih : IntegerLinearFormLowerBound (m + 1) d t (linearFormRecursiveBound A (m + 1) d t)) :
    IntegerLinearFormLowerBound (m + 2) d t (linearFormRecursiveBound A (m + 2) d t) := by
  intro F _ _ hd σ α x hNonzero
  have hBoundRec : linearFormRecursiveBound A (m + 2) d t =
      max (d * (m + 3 + A (m + 2) (m + 3) d t)) (linearFormRecursiveBound A (m + 1) d t * (2 + A (m + 2) (m + 3) d t)) := rfl
  set Q : ℕ := A (m + 2) (m + 3) d t with hQDef
  set a' : ℕ := linearFormRecursiveBound A (m + 1) d t with ha'
  set e : ℝ := 1 / ((t : ℝ) + 1) with he
  have he0 : 0 ≤ e := by positivity
  have hx : x ≠ 0 := by rintro rfl; simp at hNonzero
  have hs1 : 1 ≤ intSupNorm x := hB.2 _ x hx
  obtain ⟨hα0, hAlpha6⟩ := hB.1 F _ α
  set hh := formHeightWithDiscriminant α with hHeightBound3
  have hLower : 1 ≤ hh := by linarith
  obtain ⟨i₀, hi₀⟩ : ∃ i, α i ≠ 0 := by
    by_contra h; push_neg at h; apply hNonzero; simp [h]
  obtain ⟨hind, hHeightStep3, hProdBound⟩ := hF F (m + 2) α i₀ hi₀
  set GoodParams := ‖∑ i, σ (α i) * (x i : ℂ)‖ with hLogAux2
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hENonneg : 0 ≤ ((m + 2 : ℕ) : ℝ) - 1 + e := by push_cast; linarith
  have hpowle : intSupNorm x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hs1 (by linarith)
  have hBoundMulNonneg : (0 : ℝ) ≤ (linearFormRecursiveBound A (m + 2) d t : ℝ) * hh := by positivity
  by_cases hUpper : intSupNorm x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) ≤ GoodParams
  · have hOneLeExp : Real.exp (-((linearFormRecursiveBound A (m + 2) d t : ℝ) * hh)) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
    calc Real.exp (-((linearFormRecursiveBound A (m + 2) d t : ℝ) * hh)) * intSupNorm x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e))
        ≤ 1 * intSupNorm x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) := by gcongr
      _ ≤ GoodParams := by rw [one_mul]; exact hUpper
  push_neg at hUpper
  have hProdUpper : ∏ i : Fin (m + 2), ‖∑ j : Fin (m + 2), σ (augmentedCoordinateForms α (pivotFormIndex i₀ i) j) * (x j : ℂ)‖ ≤
      intSupNorm x ^ (-e) := by
    calc _ ≤ GoodParams * intSupNorm x ^ (m + 2 - 1) := hProdBound σ x
      _ ≤ intSupNorm x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) * intSupNorm x ^ (m + 2 - 1) :=
          mul_le_mul_of_nonneg_right hUpper.le (by positivity)
      _ = intSupNorm x ^ (-e) := by
          rw [show m + 2 - 1 = m + 1 from rfl, ← Real.rpow_natCast, ← Real.rpow_add (by linarith)]
          congr 1; push_cast; ring
  by_cases hPowLe : (Q : ℝ) * formsComplexity (augmentedCoordinateForms α) < Real.log (intSupNorm x)
  · obtain ⟨y, hy0, hyx, hQSpec25⟩ :=
      hQ (m + 2) (m + 3) d t (by omega) F hd σ (augmentedCoordinateForms α) (pivotFormIndex i₀) hind x hx hProdUpper hPowLe
    rw [hHeightStep3] at hQSpec25
    obtain ⟨α', x', hsum', hxPrimeSpec3, hα'⟩ := hE F (m + 1) α y x hy0 hyx
    have hVal2 : ∑ i, σ (α' i) * (x' i : ℂ) = ∑ i, σ (α i) * (x i : ℂ) := by
      rw [← ring_hom_map_int_linear_combination, ← ring_hom_map_int_linear_combination, hsum']
    have hne' : ∑ i, σ (α' i) * (x' i : ℂ) ≠ 0 := hVal2 ▸ hNonzero
    have hx' : x' ≠ 0 := by rintro rfl; simp at hne'
    have hSupport7 : 1 ≤ intSupNorm x' := hB.2 _ x' hx'
    have key := ih F hd σ α' x' hne'
    rw [hVal2] at key
    refine le_trans ?_ key
    obtain ⟨_, hBaseBound11⟩ := hB.1 F _ α'
    have hy1 : 1 ≤ intSupNorm y := hB.2 _ y hy0
    have hLogTwoLeOne : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have hTwo2 : Real.log (2 * intSupNorm y) = Real.log 2 + Real.log (intSupNorm y) :=
      Real.log_mul (by norm_num) (by linarith)
    have hhh' : formHeightWithDiscriminant α' ≤ (2 + (Q : ℝ)) * hh := by
      have hdiff : formHeightWithDiscriminant α' = hh + (formHeight2 α' - formHeight2 α) := by simp only [hHeightBound3, formHeightWithDiscriminant]; ring
      rw [hdiff]
      have hHerm : (0 : ℝ) ≤ Q * hh := by positivity
      nlinarith
    have hmax : (a' : ℝ) * (2 + Q) ≤ linearFormRecursiveBound A (m + 2) d t := by
      rw [hBoundRec]; exact_mod_cast le_max_right _ _
    have hExp : Real.exp (-((linearFormRecursiveBound A (m + 2) d t : ℝ) * hh)) ≤ Real.exp (-((a' : ℝ) * formHeightWithDiscriminant α')) := by
      apply Real.exp_le_exp.mpr
      have h1 : (a' : ℝ) * formHeightWithDiscriminant α' ≤ (a' : ℝ) * ((2 + Q) * hh) :=
        mul_le_mul_of_nonneg_left hhh' (by positivity)
      have h2 : (a' : ℝ) * (2 + Q) * hh ≤ (linearFormRecursiveBound A (m + 2) d t : ℝ) * hh :=
        mul_le_mul_of_nonneg_right hmax (by linarith)
      nlinarith
    have hPowBound8 : intSupNorm x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) ≤ intSupNorm x' ^ (-(((m + 1 : ℕ) : ℝ) - 1 + e)) := by
      calc intSupNorm x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) ≤ intSupNorm x ^ (-(((m + 1 : ℕ) : ℝ) - 1 + e)) :=
            Real.rpow_le_rpow_of_exponent_le hs1 (by push_cast; linarith)
        _ ≤ intSupNorm x' ^ (-(((m + 1 : ℕ) : ℝ) - 1 + e)) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) hxPrimeSpec3 (by push_cast; linarith)
    exact mul_le_mul hExp hPowBound8 (by positivity) (by positivity)
  · push_neg at hPowLe
    rw [hHeightStep3] at hPowLe
    have hβ : (∑ i, α i * (x i : F)) ≠ 0 := by
      intro h; apply hNonzero; rw [← ring_hom_map_int_linear_combination, h, map_zero]
    have hvProp := hL F σ _ hβ
    rw [ring_hom_map_int_linear_combination, hd] at hvProp
    have hStd := hC F (m + 2) α x hx
    have hLogN2 : Real.log (((m + 2 : ℕ) : ℝ) * intSupNorm x) =
        Real.log ((m + 2 : ℕ) : ℝ) + Real.log (intSupNorm x) := Real.log_mul (by positivity) (by linarith)
    rw [hLogN2] at hStd
    have hLogM : Real.log ((m + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hDecomp3 : ((m + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) * hh := le_mul_of_one_le_right (by positivity) hLower
    have hmax : ((d * (m + 3 + Q) : ℕ) : ℝ) ≤ linearFormRecursiveBound A (m + 2) d t := by
      rw [hBoundRec]; exact_mod_cast le_max_left _ _
    push_cast at hmax hLogM hDecomp3 hStd
    have h1 : formHeight2 ![∑ i, α i * (x i : F)] ≤ ((m : ℝ) + 3 + Q) * hh := by nlinarith
    have hb : (d : ℝ) * formHeight2 ![∑ i, α i * (x i : F)] ≤ (linearFormRecursiveBound A (m + 2) d t : ℝ) * hh := by
      calc (d : ℝ) * formHeight2 ![∑ i, α i * (x i : F)] ≤ d * (((m : ℝ) + 3 + Q) * hh) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (d * ((m : ℝ) + 3 + Q)) * hh := by ring
        _ ≤ (linearFormRecursiveBound A (m + 2) d t : ℝ) * hh := mul_le_mul_of_nonneg_right hmax (by linarith)
    calc Real.exp (-((linearFormRecursiveBound A (m + 2) d t : ℝ) * hh)) * intSupNorm x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e))
        ≤ Real.exp (-((linearFormRecursiveBound A (m + 2) d t : ℝ) * hh)) * 1 := by gcongr
      _ ≤ Real.exp (-((d : ℝ) * formHeight2 ![∑ i, α i * (x i : F)])) := by
          rw [mul_one]; exact Real.exp_le_exp.mpr (by linarith)
      _ ≤ GoodParams := hvProp

theorem linear_form_lower_bound_all_dims (hQ : IntegerSubspaceGapWith A) (hL : EmbeddingNormLowerBound) (hC : IntegerLinearFormHeightBound) (hE : LinearFormDimensionReduction)
    (hF : PivotFormSystemStatement) (hB : FormHeightAndSupNormLowerBounds) : UniformCountingBounds (linearFormRecursiveBound A) := by
  intro n d t
  cases n with
  | zero => intro F _ _ _ σ α x hNonzero; simp at hNonzero
  | succ m =>
    induction m with
    | zero => exact uniform_counting_bound_one hL hB d t
    | succ m ih => exact uniform_counting_bound_succ hQ hL hC hE hF hB m d t ih

end ArithmeticCore.Roth2.Subspace2
