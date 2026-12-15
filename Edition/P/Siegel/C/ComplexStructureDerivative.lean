/- Reading edition
Splits Siegel period rows into real and imaginary parts, computes their analyticity and
derivatives in coordinates, and shows the complex structure swaps them, yielding the
derivative formula for the complex structure.
-/

import Mathlib
import P.Siegel.A.AnalyticGeometryInputStatements

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace Siegel2.AnalyticUniformization

variable {g : ℕ}

private lemma exists_upper_index (i j : Fin g) : ∃ p : archimedeanSum g, ∀ y : Point3 g, sym y i j = y p := by
  by_cases h : i ≤ j
  · exact ⟨⟨(i, j), h⟩, fun y => by simp [sym, h]⟩
  · exact ⟨⟨(j, i), le_of_not_ge h⟩, fun y => by simp [sym, h]⟩

private def realPeriodRows (y : Point3 g) : Matrix (hNLeMul3 g) (Fin g) ℝ :=
  fromRows ((sym y).map re) (1 : Matrix (Fin g) (Fin g) ℝ)

private def imagPeriodRows (y : Point3 g) : Matrix (hNLeMul3 g) (Fin g) ℝ :=
  fromRows ((sym y).map im) (0 : Matrix (Fin g) (Fin g) ℝ)

private lemma fderiv_re_coord (p : archimedeanSum g) (v u : Point3 g) :
    fderiv ℝ (fun y : Point3 g => (y p).re) v u = (u p).re := by
  have h : (fun y : Point3 g => (y p).re) = ⇑(reCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)) := by
    ext y; simp
  rw [h, ContinuousLinearMap.fderiv]; simp

private lemma fderiv_im_coord (p : archimedeanSum g) (v u : Point3 g) :
    fderiv ℝ (fun y : Point3 g => (y p).im) v u = (u p).im := by
  have h : (fun y : Point3 g => (y p).im) = ⇑(imCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)) := by
    ext y; simp
  rw [h, ContinuousLinearMap.fderiv]; simp

private lemma analyticOn_re_coord (p : archimedeanSum g) (s : Set (Point3 g)) :
    AnalyticOnNhd ℝ (fun y : Point3 g => (y p).re) s := by
  have h : (fun y : Point3 g => (y p).re) = ⇑(reCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)) := by
    ext y; simp
  rw [h]; exact ContinuousLinearMap.analyticOnNhd _ s

private lemma analyticOn_im_coord (p : archimedeanSum g) (s : Set (Point3 g)) :
    AnalyticOnNhd ℝ (fun y : Point3 g => (y p).im) s := by
  have h : (fun y : Point3 g => (y p).im) = ⇑(imCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)) := by
    ext y; simp
  rw [h]; exact ContinuousLinearMap.analyticOnNhd _ s

private lemma analyticOn_realPeriodRows (s : Set (Point3 g)) : matrixAnalyticOn ℝ (realPeriodRows (g := g)) s := by
  intro i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := exists_upper_index i j
    simpa [realPeriodRows, hp] using analyticOn_re_coord p s
  · simpa [realPeriodRows] using analyticOnNhd_const

private lemma analyticOn_imagPeriodRows (s : Set (Point3 g)) : matrixAnalyticOn ℝ (imagPeriodRows (g := g)) s := by
  intro i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := exists_upper_index i j
    simpa [imagPeriodRows, hp] using analyticOn_im_coord p s
  · simpa [imagPeriodRows] using analyticOnNhd_const

private lemma matrixDeriv_realPeriodRows (v u : Point3 g) :
    hNoPrimeFactor ℝ realPeriodRows v u = fromRows ((sym u).map re) (0 : Matrix (Fin g) (Fin g) ℝ) := by
  ext i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := exists_upper_index i j
    simp [hNoPrimeFactor, realPeriodRows, hp, fderiv_re_coord]
  · simp [hNoPrimeFactor, realPeriodRows]

private lemma matrixDeriv_imagPeriodRows (v u : Point3 g) :
    hNoPrimeFactor ℝ imagPeriodRows v u = fromRows ((sym u).map im) (0 : Matrix (Fin g) (Fin g) ℝ) := by
  ext i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := exists_upper_index i j
    simp [hNoPrimeFactor, imagPeriodRows, hp, fderiv_im_coord]
  · simp [hNoPrimeFactor, imagPeriodRows]

private lemma fderiv_congr_eventually {m n : Type} {F G : Point3 g → Matrix m n ℝ} {v : Point3 g} (h : F =ᶠ[𝓝 v] G)
    (u : Point3 g) : hNoPrimeFactor ℝ F v u = hNoPrimeFactor ℝ G v u := by
  ext i j
  simp only [hNoPrimeFactor, of_apply]
  rw [Filter.EventuallyEq.fderiv_eq (h.mono fun y hy => congrFun (congrFun hy i) j)]

private lemma matrixDeriv_neg2 {m n : Type} (F : Point3 g → Matrix m n ℝ) (v u : Point3 g) :
    hNoPrimeFactor ℝ (fun y => -F y) v u = -hNoPrimeFactor ℝ F v u := by
  ext i j
  simp only [hNoPrimeFactor, of_apply, Matrix.neg_apply]
  rw [fderiv_fun_neg]
  rfl

private lemma fderiv_const_matrix2 {m n : Type} (c : Matrix m n ℝ) (v u : Point3 g) :
    hNoPrimeFactor ℝ (fun _ : Point3 g => c) v u = 0 := by
  ext i j
  simp [hNoPrimeFactor]

private lemma re_fromRows_eq (y : Point3 g) : (fromRows (sym y) (1 : CoordinateFamily g)).map re = realPeriodRows y := by
  ext i j
  rcases i with i | i <;> simp [realPeriodRows, one_apply, apply_ite]

private lemma im_fromRows_eq (y : Point3 g) : (fromRows (sym y) (1 : CoordinateFamily g)).map im = imagPeriodRows y := by
  ext i j
  rcases i with i | i <;> simp [imagPeriodRows, one_apply, apply_ite]

private lemma re_ofReal_mul2 {m n : Type} [Fintype m] (J : Matrix (hNLeMul3 g) m ℝ) (M : Matrix m n ℂ) :
    (J.map ofReal * M).map re = J * M.map re := by
  ext i j
  simp [mul_apply, re_sum]

private lemma im_ofReal_mul2 {m n : Type} [Fintype m] (J : Matrix (hNLeMul3 g) m ℝ) (M : Matrix m n ℂ) :
    (J.map ofReal * M).map im = J * M.map im := by
  ext i j
  simp [mul_apply, im_sum]

private lemma complexStructure_swaps_rows (y : Point3 g) (J : MatrixFamily g ℝ) (h : isComplexStructureAt (sym y) J) :
    J * realPeriodRows y = -imagPeriodRows y ∧ J * imagPeriodRows y = realPeriodRows y := by
  have hReEq := congrArg (fun M => M.map re) h
  have hImEq := congrArg (fun M => M.map im) h
  simp only [re_ofReal_mul2, im_ofReal_mul2, re_fromRows_eq, im_fromRows_eq] at hReEq hImEq
  constructor
  · rw [hReEq]; ext i j; simp [← im_fromRows_eq]
  · rw [hImEq]; ext i j; simp [← re_fromRows_eq]

private lemma re_sym_I_smul (w : Point3 g) :
    fromRows ((sym (I • w)).map re) (0 : Matrix (Fin g) (Fin g) ℝ) =
      -fromRows ((sym w).map im) (0 : Matrix (Fin g) (Fin g) ℝ) := by
  ext i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := exists_upper_index i j
    simp [hp]
  · simp

private lemma im_sym_I_smul (w : Point3 g) :
    fromRows ((sym (I • w)).map im) (0 : Matrix (Fin g) (Fin g) ℝ) =
      fromRows ((sym w).map re) (0 : Matrix (Fin g) (Fin g) ℝ) := by
  ext i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := exists_upper_index i j
    simp [hp]
  · simp

theorem complex_structure_deriv_from_inputs : ComplexStructureDerivFromInputs := by
  intro hStepLe hJ1 hJoint g v hVMem w
  obtain ⟨hopen, hNhdsSpec, -⟩ := hJoint g
  have hnhds : heightSubmodule g ∈ 𝓝 v := hopen.mem_nhds hVMem
  have hDerivPair := (hStepLe ℝ (Point3 g) (heightSubmodule g)).1
  have hDerivMul : ∀ u, hNoPrimeFactor ℝ (fun y => imagPartMatrix y * realPeriodRows y) v u =
      hNoPrimeFactor ℝ imagPartMatrix v u * realPeriodRows v + imagPartMatrix v * hNoPrimeFactor ℝ realPeriodRows v u := fun u =>
    (hDerivPair (hNLeMul3 g) (hNLeMul3 g) (Fin g) imagPartMatrix realPeriodRows hNhdsSpec (analyticOn_realPeriodRows _)).2 v hVMem u
  have hDerivMul2 : ∀ u, hNoPrimeFactor ℝ (fun y => imagPartMatrix y * imagPeriodRows y) v u =
      hNoPrimeFactor ℝ imagPartMatrix v u * imagPeriodRows v + imagPartMatrix v * hNoPrimeFactor ℝ imagPeriodRows v u := fun u =>
    (hDerivPair (hNLeMul3 g) (hNLeMul3 g) (Fin g) imagPartMatrix imagPeriodRows hNhdsSpec (analyticOn_imagPeriodRows _)).2 v hVMem u
  have hDerivSq : hNoPrimeFactor ℝ (fun y => imagPartMatrix y * imagPartMatrix y) v w = hNoPrimeFactor ℝ imagPartMatrix v w * imagPartMatrix v + imagPartMatrix v * hNoPrimeFactor ℝ imagPartMatrix v w :=
    (hDerivPair (hNLeMul3 g) (hNLeMul3 g) (hNLeMul3 g) imagPartMatrix imagPartMatrix hNhdsSpec hNhdsSpec).2 v hVMem w
  have hProdEqNeg : (fun y => imagPartMatrix y * realPeriodRows y) =ᶠ[𝓝 v] fun y => -imagPeriodRows y :=
    Filter.mem_of_superset hnhds fun y hy => (complexStructure_swaps_rows y (imagPartMatrix y) (hJ1 g (sym y) hy).1).1
  have hProdEq : (fun y => imagPartMatrix y * imagPeriodRows y) =ᶠ[𝓝 v] realPeriodRows :=
    Filter.mem_of_superset hnhds fun y hy => (complexStructure_swaps_rows y (imagPartMatrix y) (hJ1 g (sym y) hy).1).2
  have hSqNeg : (fun y => imagPartMatrix y * imagPartMatrix y) =ᶠ[𝓝 v] fun _ => (-1 : MatrixFamily g ℝ) :=
    Filter.mem_of_superset hnhds fun y hy => (hJ1 g (sym y) hy).2.1.1
  have eqOn_of_eventuallyEq3 : ∀ u, -fromRows ((sym u).map im) (0 : Matrix (Fin g) (Fin g) ℝ) = hNoPrimeFactor ℝ imagPartMatrix v u * realPeriodRows v +
      imagPartMatrix v * fromRows ((sym u).map re) (0 : Matrix (Fin g) (Fin g) ℝ) := by
    intro u
    have h := hDerivMul u
    rw [fderiv_congr_eventually hProdEqNeg, matrixDeriv_neg2, matrixDeriv_imagPeriodRows, matrixDeriv_realPeriodRows] at h
    exact h
  have hDerivRows : ∀ u, fromRows ((sym u).map re) (0 : Matrix (Fin g) (Fin g) ℝ) = hNoPrimeFactor ℝ imagPartMatrix v u * imagPeriodRows v +
      imagPartMatrix v * fromRows ((sym u).map im) (0 : Matrix (Fin g) (Fin g) ℝ) := by
    intro u
    have h := hDerivMul2 u
    rw [fderiv_congr_eventually hProdEq, matrixDeriv_imagPeriodRows, matrixDeriv_realPeriodRows] at h
    exact h
  have hSqEqNegOne : imagPartMatrix v * imagPartMatrix v = -1 := (hJ1 g (sym v) hVMem).2.1.1
  have h1 := eqOn_of_eventuallyEq3 w
  have h2 := hDerivRows w
  have h3 := eqOn_of_eventuallyEq3 (I • w)
  have h4 := hDerivRows (I • w)
  rw [re_sym_I_smul, im_sym_I_smul] at h3 h4
  set J := imagPartMatrix v
  set D := hNoPrimeFactor ℝ imagPartMatrix v w
  set E := hNoPrimeFactor ℝ imagPartMatrix v (I • w)
  set A := fromRows ((sym w).map re) (0 : Matrix (Fin g) (Fin g) ℝ)
  set B := fromRows ((sym w).map im) (0 : Matrix (Fin g) (Fin g) ℝ)
  have kX : (E + J * D) * realPeriodRows v = 0 := by
    calc (E + J * D) * realPeriodRows v = E * realPeriodRows v + J * (D * realPeriodRows v) := by
          rw [Matrix.add_mul, Matrix.mul_assoc]
      _ = (-A - J * -B) + J * (-B - J * A) := by
          rw [eq_sub_of_add_eq h3.symm, eq_sub_of_add_eq h1.symm]
      _ = 0 := by
          rw [Matrix.mul_sub, ← Matrix.mul_assoc J J A, hSqEqNegOne]
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.one_mul]
          abel
  have kY : (E + J * D) * imagPeriodRows v = 0 := by
    calc (E + J * D) * imagPeriodRows v = E * imagPeriodRows v + J * (D * imagPeriodRows v) := by
          rw [Matrix.add_mul, Matrix.mul_assoc]
      _ = (-B - J * A) + J * (A - J * B) := by
          rw [eq_sub_of_add_eq h4.symm, eq_sub_of_add_eq h2.symm]
      _ = 0 := by
          rw [Matrix.mul_sub, ← Matrix.mul_assoc J J B, hSqEqNegOne]
          simp only [Matrix.neg_mul, Matrix.one_mul]
          abel
  have hz : (E + J * D).map ofReal * fromRows (sym v) (1 : CoordinateFamily g) = 0 := by
    ext i j
    apply Complex.ext
    · have h := congrFun (congrFun (re_ofReal_mul2 (E + J * D) (fromRows (sym v) (1 : CoordinateFamily g))) i) j
      rw [re_fromRows_eq, kX] at h
      simpa using h
    · have h := congrFun (congrFun (im_ofReal_mul2 (E + J * D) (fromRows (sym v) (1 : CoordinateFamily g))) i) j
      rw [im_fromRows_eq, kY] at h
      simpa using h
  refine ⟨eq_neg_of_add_eq_zero_left ((hJ1 g (sym v) hVMem).2.2 _ hz), ?_⟩
  have hD : D * J + J * D = 0 := by
    rw [← hDerivSq, fderiv_congr_eventually hSqNeg, fderiv_const_matrix2]
  simpa [pp, LinearMap.mem_ker] using hD

end Siegel2.AnalyticUniformization
