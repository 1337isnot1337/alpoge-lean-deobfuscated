/- Reading edition
Bounds sums of endomorphism order quantities over residues modulo a prime in terms of Gram
pairings, distance errors and norm bounds, with a simplified version using one common
error.
-/

module
public import P.ZeroEstimates.G.GradedExtensionEndomorphismBound

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZetaTheory.IsAdmissibleZeta
open ZeroEstimates AuxiliaryTheory MetricCone LocalModels

variable {A : ArithmeticModel} (P : Nat.Primes)

theorem endomorphismOrders_sum_le {k : ℕ} (D : LocalModels.Data2 A.M k) {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi)
    (hRatioLe10 : (hi / lo : ℝ) ≤ 19 / 10) {T₀ gramArg F₁ : A.M.F} (F₂ : Fin 2 → A.M.F)
    (hT : A.restrictValue P T₀ ⊞₂ A.restrictValue P gramArg = 0)
    (hF : ∀ v, A.restrictValue P F₁ ⊞₂ A.restrictValue P (F₂ v) = A.restrictValue P T₀) {R q : ℕ} (hq : 2 * R ≤ q) {y : A.M.F}
    (x : Fin 2 → A.M.F) (hy : IsIntegerStep y R) (hx : ∀ v, IsIntegerStep (x v) R) {δ : ℝ} (hYDistLe : dist y (hi • F₁) ≤ δ)
    (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ) {α₁ α₂ b r : ℝ}
    (h₁ : α₁ ≤ D.supportFiltration.truncatedLocalPairing (chartMatrix OnePoint.infty) y R - D.supportFiltration.degree4)
    (h₂ : ∀ v : Fin 2, α₂ ≤ D.supportFiltration.truncatedLocalPairing (shear6 ((v : ℕ) : ℤ)) (x v) R) (hb : -b ≤ ∑ w, pairing2 (D.z w) gramArg)
    (hr : norm2 (D.supportFiltration.eval2 (0, 1)) ≤ r) :
    ∑ v : ZMod P, filtrationDefect P D.supportFiltration v q ≤
      20 * max ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) 0 := by
  classical
  set κ : ℝ := (hi / lo : ℝ) with hKappaDef
  have hLoCastPos : (0 : ℝ) < lo := by exact_mod_cast hlo
  have hKappaNonneg : 0 ≤ κ := div_nonneg (NNReal.coe_nonneg hi) hLoCastPos.le
  have hKappaMul : κ * lo = hi := by rw [hKappaDef]; field_simp
  have hr0 : 0 ≤ r := le_trans (MetricCone.normOf_nonneg _) hr
  set o' : ℝ := (hi : ℝ) * b - α₁ - κ * α₂ + (1 + κ) * δ * r with ho'
  have key : ∀ v' : Fin 2, ∑ w, filtrationDefect P D.supportFiltration w q ≤ κ * filtrationDefect P D.supportFiltration ((((v' : ℕ) : ℤ)) : ZMod P) q + o' := by
    intro v'
    set p : algClosureZMod P × algClosureZMod P := (zmodToAlgClosure P ((((v' : ℕ) : ℤ)) : ZMod P), 1) with hPEq9
    have hp : p ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
    set H := filtrationFiber P D.supportFiltration p with hH
    have hp' : ((0 : ℚ), (1 : ℚ)) ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
    have hNormLeR : norm2 H ≤ r := by
      have hNormBound := reducedFiltration_groupLaw_eq P D.supportFiltration hp hp'
      have h1 : norm2 H ^ 2 = norm2 (D.supportFiltration.eval2 (0, 1)) ^ 2 := by
        rw [Filtration2.norm_sq_eq_integral_sq, Filtration2.norm_sq_eq_integral_sq, hH, hNormBound]
      have ha := MetricCone.normOf_nonneg H
      have hb' := MetricCone.normOf_nonneg (D.supportFiltration.eval2 (0, 1))
      nlinarith
    have hI := truncPairing_infty_le_gram P D.supportFiltration hy q hp
    have hStepBound := truncPairing_shift_le_gram P D.supportFiltration ((v' : ℕ) : ℤ) (hx v') hq
    have hpos := sum_gram_le_reduced P D hp gramArg
    have hTriangle := MetricCone.inner_box_left_of_compatible H (A.restrictValue P T₀) (A.restrictValue P gramArg)
    rw [hT, MetricCone.inner_zero_right2] at hTriangle
    have hTriangleF := MetricCone.inner_box_left_of_compatible H (A.restrictValue P F₁) (A.restrictValue P (F₂ v'))
    rw [hF v'] at hTriangleF
    have hy1 : |pairing2 H (A.restrictValue P y) - pairing2 H (A.restrictValue P (hi • F₁))| ≤ norm2 H * dist (A.restrictValue P y) (A.restrictValue P (hi • F₁)) :=
      MetricCone.abs_inner_sub_le_norm_mul_dist _ _ _
    have hx1 : |pairing2 H (A.restrictValue P (x v')) - pairing2 H (A.restrictValue P (lo • F₂ v'))| ≤
        norm2 H * dist (A.restrictValue P (x v')) (A.restrictValue P (lo • F₂ v')) := MetricCone.abs_inner_sub_le_norm_mul_dist _ _ _
    have hdy : dist (A.restrictValue P y) (A.restrictValue P (hi • F₁)) ≤ δ := le_trans (AuxiliaryTheory.PrimeCoordinates.lipschitz_reduce P _ _) hYDistLe
    have hdx : dist (A.restrictValue P (x v')) (A.restrictValue P (lo • F₂ v')) ≤ δ :=
      le_trans (AuxiliaryTheory.PrimeCoordinates.lipschitz_reduce P _ _) (hxd v')
    rw [ArithmeticModel.reduce_smul, MetricCone.inner_smul_right2] at hy1
    rw [ArithmeticModel.reduce_smul] at hdy
    rw [ArithmeticModel.reduce_smul, MetricCone.inner_smul_right2] at hx1
    rw [ArithmeticModel.reduce_smul] at hdx
    have hny : norm2 H * dist (A.restrictValue P y) (hi • A.restrictValue P F₁) ≤ r * δ :=
      mul_le_mul hNormLeR hdy dist_nonneg hr0
    have hnx : norm2 H * dist (A.restrictValue P (x v')) (lo • A.restrictValue P (F₂ v')) ≤ r * δ :=
      mul_le_mul hNormLeR hdx dist_nonneg hr0
    have hy2 := (abs_le.1 hy1).2
    have hx2 := (abs_le.1 hx1).2
    have hc : (lo : ℝ) * pairing2 H (A.restrictValue P (F₂ v')) ≥ α₂ - filtrationDefect P D.supportFiltration ((((v' : ℕ) : ℤ)) : ZMod P) q - r * δ := by
      have := h₂ v'; linarith
    have hc' : (hi : ℝ) * pairing2 H (A.restrictValue P (F₂ v')) ≥
        κ * (α₂ - filtrationDefect P D.supportFiltration ((((v' : ℕ) : ℤ)) : ZMod P) q - r * δ) := by
      have := mul_le_mul_of_nonneg_left hc hKappaNonneg
      rw [← hKappaMul]; nlinarith [this]
    have hbt : pairing2 H (A.restrictValue P T₀) ≤ b := by linarith
    have ha : (hi : ℝ) * pairing2 H (A.restrictValue P F₁) ≤ (hi : ℝ) * (b - pairing2 H (A.restrictValue P (F₂ v'))) :=
      mul_le_mul_of_nonneg_left (by linarith) (NNReal.coe_nonneg hi)
    rw [ho']
    nlinarith [h₁, hI, hStepBound, hy2, hny, hc', ha]
  have hSumLeZero : ∑ w, filtrationDefect P D.supportFiltration w q ≤ κ * filtrationDefect P D.supportFiltration 0 q + o' := by simpa using key 0
  have hSumLeOne : ∑ w, filtrationDefect P D.supportFiltration w q ≤ κ * filtrationDefect P D.supportFiltration 1 q + o' := by simpa using key 1
  have hZeroNeOne : (0 : ZMod P) ≠ 1 := by
    haveI : Fact (1 < (P : ℕ)) := ⟨P.2.one_lt⟩
    exact zero_ne_one
  have hTwoLeSum : filtrationDefect P D.supportFiltration 0 q + filtrationDefect P D.supportFiltration 1 q ≤ ∑ w, filtrationDefect P D.supportFiltration w q := by
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({0, 1} : Finset (ZMod P)))
      (fun w _ _ => integratedDefect_nonneg P D.supportFiltration w q)
    rwa [Finset.sum_pair hZeroNeOne] at this
  have hm0 := integratedDefect_nonneg P D.supportFiltration 0 q
  have hm1 := integratedDefect_nonneg P D.supportFiltration 1 q
  have hmax : o' ≤ max o' 0 := le_max_left _ _
  rcases le_total (filtrationDefect P D.supportFiltration 0 q) (filtrationDefect P D.supportFiltration 1 q) with h | h
  · have := mul_le_mul_of_nonneg_right hRatioLe10 hm0
    linarith
  · have := mul_le_mul_of_nonneg_right hRatioLe10 hm1
    linarith

theorem endomorphismOrders_sum_le_err {k : ℕ} (hk : 1 ≤ k) (D : LocalModels.Data2 A.M k) (extendedData : LocalModels.Data2 A.M (k + 1))
    (dataFamily : Fin 2 → LocalModels.Data2 A.M (k + 1))
    (hgi : ∀ w : Fin k, extendedData.g w.castSucc = D.g w) (hzi : ∀ w : Fin k, extendedData.z w.castSucc = D.z w)
    (hRCastSucc : ∀ w : Fin k, extendedData.R w.castSucc = D.R w)
    (hFamilyGCastSucc : ∀ v (w : Fin k), (dataFamily v).g w.castSucc = D.g w) (hFamilyZCastSucc : ∀ v (w : Fin k), (dataFamily v).z w.castSucc = D.z w)
    (hFamilyRCastSucc : ∀ v (w : Fin k), (dataFamily v).R w.castSucc = D.R w)
    {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi) (hRatioLe10 : (hi / lo : ℝ) ≤ 19 / 10)
    {T₀ gramArg F₁ : A.M.F} (F₂ : Fin 2 → A.M.F) (hT : A.restrictValue P T₀ ⊞₂ A.restrictValue P gramArg = 0)
    (hF : ∀ v, A.restrictValue P F₁ ⊞₂ A.restrictValue P (F₂ v) = A.restrictValue P T₀) {R q : ℕ} (hq : 2 * R ≤ q) {y : A.M.F}
    (x : Fin 2 → A.M.F) (hy : IsIntegerStep y R) (hx : ∀ v, IsIntegerStep (x v) R)
    (hLastGInfty : extendedData.g (Fin.last k) = chartMatrix OnePoint.infty) (hLastZEqY : extendedData.z (Fin.last k) = y)
    (hLastREq : extendedData.R (Fin.last k) = R)
    (hgl : ∀ v : Fin 2, (dataFamily v).g (Fin.last k) = shear6 ((v : ℕ) : ℤ)) (hLastZEqX : ∀ v, (dataFamily v).z (Fin.last k) = x v)
    (hScaledLogLeR : ∀ v, (dataFamily v).R (Fin.last k) = R)
    {δ : ℝ} (hYDistLe : dist y (hi • F₁) ≤ δ) (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ)
    {normSqBound D₁ m₁ m₂ err : ℝ} (hLowDigitSum2 : 0 ≤ err)
    (hz : ∀ w, (k : ℝ) ^ 2 * norm2 (D.z w) ^ 2 ≤ (k : ℝ) ^ 2 * normSqBound + err)
    (hh : norm2 (D.supportFiltration.eval2 (0, 1)) ^ 2 ≤ (k : ℝ) ^ 2 * normSqBound - 2 * k * D₁ + err)
    (hinf : (k : ℝ) ^ 2 * normSqBound + 2 * k * hi * m₁ - err ≤ norm2 (extendedData.supportFiltration.eval2 (0, 1)) ^ 2)
    (hWitness : ∀ v, (k : ℝ) ^ 2 * normSqBound - 2 * k * D₁ + 2 * k * lo * m₂ - err ≤ norm2 ((dataFamily v).supportFiltration.eval2 (0, 1)) ^ 2)
    (hb : -(k * hi * (m₁ + m₂)) - err ≤ hi * ∑ w, pairing2 (D.z w) gramArg)
    (hYNormSqLe : norm2 y ^ 2 ≤ err) (hxn : ∀ v, norm2 (x v) ^ 2 ≤ err) (hδ : δ * norm2 (D.supportFiltration.eval2 (0, 1)) ≤ err) :
    ∑ v : ZMod P, filtrationDefect P D.supportFiltration v q ≤ 300 * err := by
  have hp : ((0 : ℚ), (1 : ℚ)) ≠ 0 := by simp
  have hLoCastPos : (0 : ℝ) < lo := by exact_mod_cast hlo
  have hHiPos : (0 : ℝ) < hi := lt_of_lt_of_le hLoCastPos (by exact_mod_cast hlh)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hKSqPos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  set r := norm2 (D.supportFiltration.eval2 (0, 1)) with hrDef
  have hSumNonneg : 0 ≤ normSqBound + err / (k : ℝ) ^ 2 := by
    have h0 := hz ⟨0, hk⟩
    have : 0 ≤ (k : ℝ) ^ 2 * normSqBound + err := le_trans (by positivity) h0
    have : 0 ≤ ((k : ℝ) ^ 2 * normSqBound + err) / (k : ℝ) ^ 2 := div_nonneg this hKSqPos.le
    calc (0 : ℝ) ≤ ((k : ℝ) ^ 2 * normSqBound + err) / (k : ℝ) ^ 2 := this
      _ = normSqBound + err / (k : ℝ) ^ 2 := by field_simp
  have hζ : ∀ w, norm2 (D.z w) ≤ Real.sqrt (normSqBound + err / (k : ℝ) ^ 2) := by
    intro w
    have h1 : norm2 (D.z w) ^ 2 ≤ normSqBound + err / (k : ℝ) ^ 2 := by
      have h2 := hz w
      calc norm2 (D.z w) ^ 2 = ((k : ℝ) ^ 2 * norm2 (D.z w) ^ 2) / (k : ℝ) ^ 2 := by field_simp
        _ ≤ ((k : ℝ) ^ 2 * normSqBound + err) / (k : ℝ) ^ 2 := by gcongr
        _ = normSqBound + err / (k : ℝ) ^ 2 := by field_simp
    have h3 := Real.abs_le_sqrt h1
    rwa [abs_of_nonneg (MetricCone.normOf_nonneg _)] at h3
  have hKey := support_degree_le_norm_sq_sub_fiber D hζ hp
  rw [Real.sq_sqrt hSumNonneg] at hKey
  have hVarLe : D.supportFiltration.degree4 ≤ ((k : ℝ) ^ 2 * normSqBound + err - r ^ 2) / 2 := by
    have : (k : ℝ) ^ 2 * (normSqBound + err / (k : ℝ) ^ 2) = (k : ℝ) ^ 2 * normSqBound + err := by field_simp
    rw [this] at hKey
    exact hKey
  have hci := generic_fiber_norm_sq_increment_le D extendedData hgi hzi hRCastSucc hp
  rw [hLastGInfty, hLastZEqY, hLastREq] at hci
  have h₁ : (k : ℝ) * hi * m₁ - 2 * err ≤ D.supportFiltration.truncatedLocalPairing (chartMatrix OnePoint.infty) y R - D.supportFiltration.degree4 := by
    nlinarith [hci, hinf, hYNormSqLe, hVarLe]
  have h₂ : ∀ w : Fin 2, (k : ℝ) * lo * m₂ - 2 * err ≤ D.supportFiltration.truncatedLocalPairing (shear6 ((w : ℕ) : ℤ)) (x w) R := by
    intro w
    have hMain := generic_fiber_norm_sq_increment_le D (dataFamily w) (hFamilyGCastSucc w) (hFamilyZCastSucc w) (hFamilyRCastSucc w) hp
    rw [hgl w, hLastZEqX w, hScaledLogLeR w] at hMain
    nlinarith [hMain, hWitness w, hxn w, hh]
  have hb' : -((k : ℝ) * (m₁ + m₂) + err / hi) ≤ ∑ w, pairing2 (D.z w) gramArg := by
    have : -((k : ℝ) * (m₁ + m₂) + err / hi) = (-(k * hi * (m₁ + m₂)) - err) / hi := by
      field_simp
      ring
    rw [this, div_le_iff₀ hHiPos]
    linarith [hb]
  have key := endomorphismOrders_sum_le P D hlo hlh hRatioLe10 F₂ hT hF hq x hy hx hYDistLe hxd h₁ h₂ hb' le_rfl
  have hq' : (0 : ℝ) ≤ (hi / lo : ℝ) := by positivity
  have ho : (hi : ℝ) * ((k : ℝ) * (m₁ + m₂) + err / hi) - ((k : ℝ) * hi * m₁ - 2 * err) -
      (hi / lo : ℝ) * ((k : ℝ) * lo * m₂ - 2 * err) + (1 + (hi / lo : ℝ)) * δ * r ≤ 15 * err := by
    have e1 : (hi : ℝ) * ((k : ℝ) * (m₁ + m₂) + err / hi) = k * hi * (m₁ + m₂) + err := by
      field_simp
    have e2 : (hi / lo : ℝ) * ((k : ℝ) * lo * m₂ - 2 * err) = k * hi * m₂ - (hi / lo : ℝ) * (2 * err) := by
      field_simp
    rw [e1, e2]
    have : (1 + (hi / lo : ℝ)) * δ * r ≤ (1 + (hi / lo : ℝ)) * err := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hδ (by positivity)
    nlinarith [this, hq', hLowDigitSum2, mul_le_mul_of_nonneg_right hRatioLe10 hLowDigitSum2]
  calc ∑ v : ZMod P, filtrationDefect P D.supportFiltration v q ≤ 20 * max _ 0 := key
    _ ≤ 20 * (15 * err) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact max_le ho (by positivity)
    _ = 300 * err := by ring

end ZetaTheory.IsAdmissibleZeta
