/- Reading edition
Develops logarithmic differentials dx/x and their wedges, then proves by induction that
every integral log form splits into terms with dπ/π and unit-only terms for a discrete
uniformizer π.
-/

import P.Arithmetic.R.ReductionStepInterfaces

noncomputable section

namespace ArithmeticCore.imports

open ArithmeticCore.PluriformRegularity

namespace log_form_uniformizer_decomposition

open ArithmeticCore.V.SchemeSetting2

variable {L K : Type} [Field L] [Field K] [Algebra L K]

variable (L) in
def logDifferential (x : K) : Ω[K⁄L] := x⁻¹ • KaehlerDifferential.D L K x

lemma log_differential_one : logDifferential L (1 : K) = 0 := by
  simp [logDifferential]

lemma log_diff_zero : logDifferential L (0 : K) = 0 := by
  simp [logDifferential]

lemma log_differential_mul {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : logDifferential L (a * b) = logDifferential L a + logDifferential L b := by
  simp only [logDifferential, Derivation.leibniz, smul_add, smul_smul, mul_inv]
  rw [show a⁻¹ * b⁻¹ * a = b⁻¹ by rw [mul_comm a⁻¹, mul_assoc, inv_mul_cancel₀ ha, mul_one],
    show a⁻¹ * b⁻¹ * b = a⁻¹ by rw [mul_assoc, inv_mul_cancel₀ hb, mul_one], add_comm]

lemma log_differential_inv {a : K} (ha : a ≠ 0) : logDifferential L a⁻¹ = -logDifferential L a := by
  have h := log_differential_mul (L := L) ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, log_differential_one] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

lemma log_diff_pow {a : K} (ha : a ≠ 0) (n : ℕ) : logDifferential L (a ^ n) = (n : K) • logDifferential L a := by
  induction n with
  | zero => simp [log_differential_one]
  | succ n ih =>
    rw [pow_succ, log_differential_mul (pow_ne_zero n ha) ha, ih, Nat.cast_succ, add_smul, one_smul]

lemma log_differential_zpow {a : K} (ha : a ≠ 0) (j : ℤ) : logDifferential L (a ^ j) = (j : K) • logDifferential L a := by
  rcases j with n | n
  · simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast]
    exact log_diff_pow ha n
  · rw [zpow_negSucc, log_differential_inv (pow_ne_zero _ ha), log_diff_pow ha, Int.cast_negSucc, neg_smul]

lemma exists_log_diff_eq_zsmul_uniformizer_add_unit {O : ValuationSubring K} {π y : K} (h : IsDiscreteUniformizer O π) (hy : y ≠ 0) :
    ∃ (j : ℤ) (w : K), O.valuation w = 1 ∧ logDifferential L y = (j : K) • logDifferential L π + logDifferential L w := by
  obtain ⟨hu, hd⟩ := h
  have hπ : π ≠ 0 := hu.1
  obtain ⟨j, hj⟩ := hd y hy
  have hValPiNeZero : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr hπ
  have hPiZpowNeZero : π ^ j ≠ 0 := zpow_ne_zero j hπ
  refine ⟨j, y * (π ^ j)⁻¹, ?_, ?_⟩
  · rw [map_mul, map_inv₀, map_zpow₀, hj, mul_inv_cancel₀ (zpow_ne_zero j hValPiNeZero)]
  · have hw : y * (π ^ j)⁻¹ ≠ 0 := mul_ne_zero hy (inv_ne_zero hPiZpowNeZero)
    have hyw : y = π ^ j * (y * (π ^ j)⁻¹) := by
      rw [mul_left_comm, mul_inv_cancel₀ hPiZpowNeZero, mul_one]
    conv_lhs => rw [hyw]
    rw [log_differential_mul hPiZpowNeZero hw, log_differential_zpow hπ]

variable (L) in
def lam (n : ℕ) (v : Fin n → K) : ExteriorAlgebra K Ω[K⁄L] :=
  ExteriorAlgebra.ιMulti K n fun i => logDifferential L (v i)

lemma log_wedge_succ (n : ℕ) (v : Fin (n + 1) → K) :
    lam L (n + 1) v = ExteriorAlgebra.ι K (logDifferential L (v 0)) * lam L n (fun i => v i.succ) := by
  rw [lam, ExteriorAlgebra.ιMulti_succ_apply]
  rfl

lemma smul_wedge_div_prod_eq_log_wedge (n : ℕ) (c : K) (y : Fin n → K) :
    (((c / ∏ i, y i) • wedgeD2 L n y : ⋀[K]^n Ω[K⁄L]) : ExteriorAlgebra K Ω[K⁄L]) =
      c • lam L n y := by
  rw [Submodule.coe_smul, wedgeD2, exteriorPower.ιMulti_apply_coe, lam, div_eq_mul_inv,
    ← Finset.prod_inv_distrib, mul_smul]
  congr 1
  simp only [logDifferential]
  rw [AlternatingMap.map_smul_univ]

variable (L) in
def HasLogUniformizerDecomposition (O O' : ValuationSubring K) (π : K) (n : ℕ) (x : ExteriorAlgebra K Ω[K⁄L]) : Prop :=
  ∃ (t t' : ℕ) (g : Fin t → K) (u : Fin t → Fin n → K) (g' : Fin t' → K)
    (u' : Fin t' → Fin (n + 1) → K), (∀ a, g a ∈ O' ∧ ∀ i, O.valuation (u a i) = 1) ∧
    (∀ a, g' a ∈ O' ∧ ∀ i, O.valuation (u' a i) = 1) ∧
    x = ∑ a, g a • (ExteriorAlgebra.ι K (logDifferential L π) * lam L n (u a)) + ∑ a, g' a • lam L (n + 1) (u' a)

variable {O O' : ValuationSubring K} {π : K} {n : ℕ}

lemma log_uniformizer_decomposition_zero : HasLogUniformizerDecomposition L O O' π n 0 :=
  ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun a => a.elim0, fun a => a.elim0, by simp⟩

lemma log_uniformizer_decomposition_add {x y : ExteriorAlgebra K Ω[K⁄L]} (hx : HasLogUniformizerDecomposition L O O' π n x) (hy : HasLogUniformizerDecomposition L O O' π n y) :
    HasLogUniformizerDecomposition L O O' π n (x + y) := by
  obtain ⟨t, t', g, u, g', u', h1, h2, rfl⟩ := hx
  obtain ⟨s, s', f, v, f', v', hLeftPairs, hRightPairs, rfl⟩ := hy
  refine ⟨t + s, t' + s', Fin.append g f, Fin.append u v, Fin.append g' f', Fin.append u' v',
    ?_, ?_, ?_⟩
  · intro a
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · simpa using h1 a
    · simpa using hLeftPairs a
  · intro a
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · simpa using h2 a
    · simpa using hRightPairs a
  · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    abel

lemma tagged_smul {c : K} (hc : c ∈ O') {x : ExteriorAlgebra K Ω[K⁄L]} (hx : HasLogUniformizerDecomposition L O O' π n x) :
    HasLogUniformizerDecomposition L O O' π n (c • x) := by
  obtain ⟨t, t', g, u, g', u', h1, h2, rfl⟩ := hx
  refine ⟨t, t', fun a => c * g a, u, fun a => c * g' a, u',
    fun a => ⟨mul_mem hc (h1 a).1, (h1 a).2⟩, fun a => ⟨mul_mem hc (h2 a).1, (h2 a).2⟩, ?_⟩
  simp only [smul_add, Finset.smul_sum, smul_smul]

lemma tagged_sum {ι : Type} (s : Finset ι) (x : ι → ExteriorAlgebra K Ω[K⁄L])
    (hx : ∀ a ∈ s, HasLogUniformizerDecomposition L O O' π n (x a)) : HasLogUniformizerDecomposition L O O' π n (∑ a ∈ s, x a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using log_uniformizer_decomposition_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact log_uniformizer_decomposition_add (hx a (Finset.mem_insert_self a s))
      (ih fun b hb => hx b (Finset.mem_insert_of_mem hb))

lemma tagged_mul_unit_log_wedge (h : IsDiscreteUniformizer O π) (y : K) (m : ℕ) (u : Fin m → K)
    (hu : ∀ i, O.valuation (u i) = 1) :
    HasLogUniformizerDecomposition L O O' π m (ExteriorAlgebra.ι K (logDifferential L y) * lam L m u) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simpa [log_diff_zero] using (log_uniformizer_decomposition_zero : HasLogUniformizerDecomposition L O O' π m 0)
  obtain ⟨j, w, hw, hdl⟩ := exists_log_diff_eq_zsmul_uniformizer_add_unit (L := L) h hy
  refine ⟨1, 1, ![(j : K)], ![u], ![1], ![Fin.cons w u], ?_, ?_, ?_⟩
  · intro a
    fin_cases a
    exact ⟨intCast_mem O' j, hu⟩
  · intro a
    fin_cases a
    refine ⟨one_mem O', fun i => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hw
    · simpa using hu i
  · rw [Fin.sum_univ_one, Fin.sum_univ_one, log_wedge_succ]
    simp only [Matrix.cons_val_zero, Fin.cons_zero, Fin.cons_succ, one_smul, hdl, map_add,
      map_smul, add_mul, smul_mul_assoc]

lemma tagged_mul_uniformizer_log_wedge (h : IsDiscreteUniformizer O π) (y : K) (m : ℕ) (u : Fin m → K)
    (hu : ∀ i, O.valuation (u i) = 1) :
    HasLogUniformizerDecomposition L O O' π (m + 1)
      (ExteriorAlgebra.ι K (logDifferential L y) * (ExteriorAlgebra.ι K (logDifferential L π) * lam L m u)) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simpa [log_diff_zero] using (log_uniformizer_decomposition_zero : HasLogUniformizerDecomposition L O O' π (m + 1) 0)
  obtain ⟨j, w, hw, hdl⟩ := exists_log_diff_eq_zsmul_uniformizer_add_unit (L := L) h hy
  refine ⟨1, 0, ![-1], ![Fin.cons w u], Fin.elim0, Fin.elim0, ?_, fun a => a.elim0, ?_⟩
  · intro a
    fin_cases a
    refine ⟨neg_mem (one_mem O'), fun i => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hw
    · simpa using hu i
  · rw [Fin.sum_univ_one, Finset.univ_eq_empty, Finset.sum_empty, add_zero, log_wedge_succ]
    simp only [Matrix.cons_val_zero, Fin.cons_zero, Fin.cons_succ, neg_smul, one_smul, hdl,
      map_add, map_smul, add_mul, smul_mul_assoc, ← mul_assoc, ExteriorAlgebra.ι_sq_zero,
      smul_zero, zero_add]
    rw [eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := K) (logDifferential L w) (logDifferential L π)),
      neg_mul]

lemma log_uniformizer_decomposition_dlog_mul (h : IsDiscreteUniformizer O π) (y : K) {x : ExteriorAlgebra K Ω[K⁄L]}
    (hx : HasLogUniformizerDecomposition L O O' π n x) : HasLogUniformizerDecomposition L O O' π (n + 1) (ExteriorAlgebra.ι K (logDifferential L y) * x) := by
  obtain ⟨t, t', g, u, g', u', h1, h2, rfl⟩ := hx
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  refine log_uniformizer_decomposition_add (tagged_sum _ _ fun a _ => ?_) (tagged_sum _ _ fun a _ => ?_)
  · rw [mul_smul_comm]
    exact tagged_smul (h1 a).1 (tagged_mul_uniformizer_log_wedge h y n (u a) (h1 a).2)
  · rw [mul_smul_comm]
    exact tagged_smul (h2 a).1 (tagged_mul_unit_log_wedge h y (n + 1) (u' a) (h2 a).2)

lemma tagged_log_wedge_of_uniformizer (h : IsDiscreteUniformizer O π) : ∀ (p : ℕ) (y : Fin (p + 1) → K), HasLogUniformizerDecomposition L O O' π p (lam L (p + 1) y)
  | 0, y => by
    rw [log_wedge_succ]
    exact tagged_mul_unit_log_wedge h (y 0) 0 _ (fun i => i.elim0)
  | p + 1, y => by
    rw [log_wedge_succ]
    exact log_uniformizer_decomposition_dlog_mul h (y 0) (tagged_log_wedge_of_uniformizer h p _)

end log_form_uniformizer_decomposition

theorem log_form_uniformizer_decomposition : LogFormUniformizerDecomposition := by
  intro L K _ _ _ p O O' π ω h hMem
  obtain ⟨t, c, y, hc, rfl⟩ := hMem
  have hFormSpec : log_form_uniformizer_decomposition.HasLogUniformizerDecomposition L O O' π p
      ((wedgeSum L (fun a => c a / ∏ i, y a i) y : ⋀[K]^(p + 1) Ω[K⁄L]) :
        ExteriorAlgebra K Ω[K⁄L]) := by
    simp only [wedgeSum, Submodule.coe_sum, log_form_uniformizer_decomposition.smul_wedge_div_prod_eq_log_wedge]
    exact log_form_uniformizer_decomposition.tagged_sum _ _ fun a _ =>
      log_form_uniformizer_decomposition.tagged_smul (hc a) (log_form_uniformizer_decomposition.tagged_log_wedge_of_uniformizer h p (y a))
  obtain ⟨t, t', g, u, g', u', h1, h2, he⟩ := hFormSpec
  refine ⟨t, t', g, u, g', u', h1, h2, ?_⟩
  apply Subtype.ext
  rw [he]
  simp only [wedgeSum, Submodule.coe_add, Submodule.coe_sum]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [show π * ∏ i, u a i = ∏ i, (Fin.cons π (u a) : Fin (p + 1) → K) i by
      rw [Fin.prod_cons], log_form_uniformizer_decomposition.smul_wedge_div_prod_eq_log_wedge, log_form_uniformizer_decomposition.log_wedge_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [log_form_uniformizer_decomposition.smul_wedge_div_prod_eq_log_wedge]

end ArithmeticCore.imports
