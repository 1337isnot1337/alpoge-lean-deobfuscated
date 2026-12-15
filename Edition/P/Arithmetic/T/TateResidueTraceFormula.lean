/- Reading edition
Establishes Laurent coefficient vanishing for functions with bounded pole order and
compares commutator traces with truncated realizations, assembling these into the Tate
residue formula step.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap
import P.Arithmetic.L.LaurentEmbeddingCoefficientCalculus
import P.Arithmetic.L.LaurentExpansionAtPlace
import P.Arithmetic.L.LaurentCoefficientTraceIdentities
import P.Arithmetic.L.LaurentTruncationCommutatorTrace
import P.Arithmetic.R.ResiduePairingFormula

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical





open LaurentTruncation.LaurentEmbedding LaurentTruncation.LaurentTrace LaurentTruncation.CommutatorTrace
  LaurentTruncation.ResiduePairing LaurentTruncation.LaurentExpansion4

variable {k F : Type} [Field k] [Field F] [Algebra k F] (P : Place5 k F)

private theorem coeff_mul_pow_eq_zero_of_lt (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    {n : ℕ} {h : F} (hh : z ^ n * h ∈ P.R) (j : ℕ) {l : ℤ} (hl : l < -(n : ℤ) + j) :
    (φ (h * z ^ j)).coeff l = 0 := by
  rw [mul_comm, coeff_pow_mul φ hz]
  have := (hR _).1 hh (l - j + n) (by omega)
  rwa [coeff_pow_mul φ hz, show l - j + n - n = l - j by ring] at this

private theorem commutator_trace_eq_truncated (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    (hMem167 : z ∈ P.R) (π : F →ₗ[k] F) (hPiMem11 : ∀ v, π v ∈ P.R) (hπ : ∀ v ∈ P.R, π v = v)
    (n : ℕ) {f g : F} (hf : z ^ n * f ∈ P.R) (hg : z ^ n * g ∈ P.R) :
    ∑ i ∈ Finset.range (2 * n), (φ ((π ∘ₗ LinearMap.mulLeft k f ∘ₗ π ∘ₗ LinearMap.mulLeft k g -
      π ∘ₗ LinearMap.mulLeft k g ∘ₗ π ∘ₗ LinearMap.mulLeft k f) (z ^ i))).coeff i =
    ∑ i ∈ Finset.range (2 * n), (φ ((subtractPrincipalPart φ z n ∘ₗ LinearMap.mulLeft k f ∘ₗ
      subtractPrincipalPart φ z n ∘ₗ LinearMap.mulLeft k g - subtractPrincipalPart φ z n ∘ₗ LinearMap.mulLeft k g ∘ₗ
      subtractPrincipalPart φ z n ∘ₗ LinearMap.mulLeft k f) (z ^ i))).coeff i := by
  set T := subtractPrincipalPart φ z n
  have hZPowMem : ∀ m : ℕ, z ^ m ∈ P.R := fun m => pow_mem hMem167 m
  have hB : ∀ h, z ^ n * h ∈ P.R → ∀ j : ℕ, (T ∘ₗ LinearMap.mulLeft k h) (z ^ j) ∈ P.R :=
    fun h hh j => truncate_mem_valuationRing P φ hz hR n fun i hi =>
      coeff_mul_pow_eq_zero_of_lt P φ hz hR hh j (by omega)
  have hE : ∀ h, z ^ n * h ∈ P.R → ∀ j : ℕ,
      (π ∘ₗ LinearMap.mulLeft k h - T ∘ₗ LinearMap.mulLeft k h) (z ^ j) ∈ P.R :=
    fun h hh j => sub_mem (hPiMem11 _) (hB h hh j)
  have hDiffVanishesOnMul : ∀ h, z ^ n * h ∈ P.R → ∀ r ∈ P.R,
      (π ∘ₗ LinearMap.mulLeft k h - T ∘ₗ LinearMap.mulLeft k h) (z ^ n * r) = 0 := by
    intro h hh r hr
    have hx : h * (z ^ n * r) ∈ P.R := by
      rw [← mul_assoc, mul_comm h]
      exact mul_mem hh hr
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [hπ _ hx, truncate_eq_self_of_mem P φ z hR n hx, sub_self]
  have hLowerCoeff : ∀ h, z ^ n * h ∈ P.R → ∀ r ∈ P.R, ∀ i : ℕ, i < n →
      (φ ((π ∘ₗ LinearMap.mulLeft k h - T ∘ₗ LinearMap.mulLeft k h) (z ^ (2 * n) * r))).coeff i
        = 0 := by
    intro h hh r hr i _
    rw [show z ^ (2 * n) * r = z ^ n * (z ^ n * r) by ring, hDiffVanishesOnMul h hh _ (mul_mem (hZPowMem n) hr),
      map_zero, HahnSeries.coeff_zero]
  have hLowerCoeff2 : ∀ h, z ^ n * h ∈ P.R → ∀ r ∈ P.R, ∀ i : ℕ, i < n →
      (φ ((T ∘ₗ LinearMap.mulLeft k h) (z ^ (2 * n) * r))).coeff i = 0 := by
    intro h hh r hr i hi
    have hx : h * (z ^ (2 * n) * r) = z ^ n * ((z ^ n * h) * r) := by ring
    have hy : (z ^ n * h) * r ∈ P.R := mul_mem hh hr
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [hx, truncate_eq_self_of_mem P φ z hR n (mul_mem (hZPowMem n) hy), coeff_pow_mul φ hz]
    exact (hR _).1 hy _ (by omega)
  have h1 := laurent_coeff_sum_comm P φ hz hR (T ∘ₗ LinearMap.mulLeft k f)
    (π ∘ₗ LinearMap.mulLeft k g - T ∘ₗ LinearMap.mulLeft k g) n (2 * n) (by omega)
    (hB f hf) (hE g hg) (hDiffVanishesOnMul g hg) (hLowerCoeff2 f hf)
  have h2 := laurent_coeff_sum_comm P φ hz hR (T ∘ₗ LinearMap.mulLeft k g)
    (π ∘ₗ LinearMap.mulLeft k f - T ∘ₗ LinearMap.mulLeft k f) n (2 * n) (by omega)
    (hB g hg) (hE f hf) (hDiffVanishesOnMul f hf) (hLowerCoeff2 g hg)
  have h3 := laurent_coeff_sum_comm P φ hz hR
    (π ∘ₗ LinearMap.mulLeft k f - T ∘ₗ LinearMap.mulLeft k f)
    (π ∘ₗ LinearMap.mulLeft k g - T ∘ₗ LinearMap.mulLeft k g) n (2 * n) (by omega)
    (hE f hf) (hE g hg) (hDiffVanishesOnMul g hg) (hLowerCoeff f hf)
  have hCommCoeff : ∀ i : ℕ,
      (φ ((π ∘ₗ LinearMap.mulLeft k f ∘ₗ π ∘ₗ LinearMap.mulLeft k g -
        π ∘ₗ LinearMap.mulLeft k g ∘ₗ π ∘ₗ LinearMap.mulLeft k f) (z ^ i))).coeff i =
      (φ ((T ∘ₗ LinearMap.mulLeft k f ∘ₗ T ∘ₗ LinearMap.mulLeft k g -
        T ∘ₗ LinearMap.mulLeft k g ∘ₗ T ∘ₗ LinearMap.mulLeft k f) (z ^ i))).coeff i +
      ((φ ((T ∘ₗ LinearMap.mulLeft k f) ((π ∘ₗ LinearMap.mulLeft k g -
          T ∘ₗ LinearMap.mulLeft k g) (z ^ i)))).coeff i -
        (φ ((π ∘ₗ LinearMap.mulLeft k g - T ∘ₗ LinearMap.mulLeft k g)
          ((T ∘ₗ LinearMap.mulLeft k f) (z ^ i)))).coeff i) -
      ((φ ((T ∘ₗ LinearMap.mulLeft k g) ((π ∘ₗ LinearMap.mulLeft k f -
          T ∘ₗ LinearMap.mulLeft k f) (z ^ i)))).coeff i -
        (φ ((π ∘ₗ LinearMap.mulLeft k f - T ∘ₗ LinearMap.mulLeft k f)
          ((T ∘ₗ LinearMap.mulLeft k g) (z ^ i)))).coeff i) +
      ((φ ((π ∘ₗ LinearMap.mulLeft k f - T ∘ₗ LinearMap.mulLeft k f)
          ((π ∘ₗ LinearMap.mulLeft k g - T ∘ₗ LinearMap.mulLeft k g) (z ^ i)))).coeff i -
        (φ ((π ∘ₗ LinearMap.mulLeft k g - T ∘ₗ LinearMap.mulLeft k g)
          ((π ∘ₗ LinearMap.mulLeft k f - T ∘ₗ LinearMap.mulLeft k f) (z ^ i)))).coeff i) := by
    intro i
    simp only [← HahnSeries.coeff_sub, ← HahnSeries.coeff_add, ← map_sub, ← map_add]
    congr 2
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
    abel
  rw [Finset.sum_congr rfl fun i _ => hCommCoeff i]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h1, h2, h3]
  abel

theorem tate_residue_formula_step : TateResidueFormulaStep := by
  intro hT hH hO hU hD hDerivAux hM hA hC hRingAux hV hP k F _ _ _ _ Φ P f g π hPiMem11 hπ
  have hParamOrderOne : P.order3 P.uniformizer5 = 1 := P.order_uniformizer hP
  obtain ⟨φ, hφ, hPhiAux⟩ := hH k F P P.uniformizer5 hParamOrderOne
  have hR := mem_local_ring_iff_neg_coeff_eq_zero P hO hRingAux hParamOrderOne φ hφ
  obtain ⟨δ, hDeltaSpec, hDeltaAux, hδ⟩ := exists_normalized_regular_derivation P hD hParamOrderOne φ hφ Φ
  have hMem167 : P.uniformizer5 ∈ P.R := (hRingAux k F P _).2 (Or.inr (by rw [hParamOrderOne]; norm_num))
  have hParamPowMulMem : ∀ (x : F) (m : ℕ), (-(P.order3 x)).toNat ≤ m → P.uniformizer5 ^ m * x ∈ P.R := by
    intro x m hm
    rw [hRingAux k F P]
    have h1 : P.OrderAtLeast3 (m : ℤ) (P.uniformizer5 ^ m) :=
      Or.inr (by rw [P.order_pow18 hM (P.uniformizer_ne_zero4 hP), hParamOrderOne]; simp)
    exact P.bounded_mono232 (by omega) (P.bounded_mul67 hM h1 (Or.inr le_rfl : P.OrderAtLeast3 (P.order3 x) x))
  set n := (-(P.order3 f)).toNat ⊔ (-(P.order3 g)).toNat
  have hf : P.uniformizer5 ^ n * f ∈ P.R := hParamPowMulMem f n le_sup_left
  have hg : P.uniformizer5 ^ n * g ∈ P.R := hParamPowMulMem g n le_sup_right
  have hCommOnRing : ∀ r ∈ P.R, (π ∘ₗ LinearMap.mulLeft k f ∘ₗ π ∘ₗ LinearMap.mulLeft k g -
      π ∘ₗ LinearMap.mulLeft k g ∘ₗ π ∘ₗ LinearMap.mulLeft k f) (P.uniformizer5 ^ (2 * n) * r) = 0 := by
    intro r hr
    have hgr : g * (P.uniformizer5 ^ (2 * n) * r) ∈ P.R := by
      rw [show g * (P.uniformizer5 ^ (2 * n) * r) = (P.uniformizer5 ^ n * g) * (P.uniformizer5 ^ n * r) by ring]
      exact mul_mem hg (mul_mem (pow_mem hMem167 n) hr)
    have hfr : f * (P.uniformizer5 ^ (2 * n) * r) ∈ P.R := by
      rw [show f * (P.uniformizer5 ^ (2 * n) * r) = (P.uniformizer5 ^ n * f) * (P.uniformizer5 ^ n * r) by ring]
      exact mul_mem hf (mul_mem (pow_mem hMem167 n) hr)
    have hFGMem : f * (g * (P.uniformizer5 ^ (2 * n) * r)) ∈ P.R := by
      rw [show f * (g * (P.uniformizer5 ^ (2 * n) * r)) =
        (P.uniformizer5 ^ n * f) * (P.uniformizer5 ^ n * g) * r by ring]
      exact mul_mem (mul_mem hf hg) hr
    have hGFMem : g * (f * (P.uniformizer5 ^ (2 * n) * r)) ∈ P.R := by
      rw [show g * (f * (P.uniformizer5 ^ (2 * n) * r)) = f * (g * (P.uniformizer5 ^ (2 * n) * r)) by ring]
      exact hFGMem
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [hπ _ hgr, hπ _ hFGMem, hπ _ hfr, hπ _ hGFMem, mul_left_comm, sub_self]
  obtain ⟨hfin, hTraceAux⟩ := trace_eq_sum_laurent_coeff P hT φ hPhiAux hR _ (2 * n)
    (fun v => sub_mem (hPiMem11 _) (hPiMem11 _)) hCommOnRing
  refine ⟨hfin, ?_⟩
  have hres : Φ.residue4 P (f * Φ.D g) = (φ (f * δ g)).coeff (-1) := by
    unfold Frame.residue4
    rw [laurent_coeff_eq_expansion P φ hφ, mul_div_assoc, hδ]
  unfold tateCommutatorTrace
  rw [hTraceAux, hres, residue_coeff_neg_one_formula P φ hPhiAux hR δ hDeltaSpec hDeltaAux n hf hg,
    ← trace_commutator_eq_residue_pairing P φ hPhiAux hR n hf hg]
  exact commutator_trace_eq_truncated P φ hPhiAux hR hMem167 π hPiMem11 hπ n hf hg

end ArithmeticCore.ValuedFunctionFields
