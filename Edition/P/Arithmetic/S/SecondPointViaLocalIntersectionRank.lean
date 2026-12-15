/- Reading edition
Uses power series truncation and the dimension of an intersection quotient to obtain a
second rational point on a plane curve.
-/

module
public import P.Arithmetic.R.RationalPolynomialBijectionReductions

@[expose] public section

noncomputable section

namespace ArithmeticCore.Deduction2.RationalValues2

open Polynomial

namespace SecondPointFromIntersectionRank

variable {K : Type} [Field K]

theorem aeval_const_add_x_eq_coe_comp (x : K) (q : K[X]) :
    aeval (PowerSeries.C x + PowerSeries.X) q = ((q.comp (X + C x) : K[X]) : PowerSeries K) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, add_comp]
  | monomial k a => simp [add_comm]

theorem coeff_zero_aeval_shift (x : K) (q : K[X]) :
    PowerSeries.coeff 0 (aeval (PowerSeries.C x + PowerSeries.X) q) = q.eval x := by
  rw [aeval_const_add_x_eq_coe_comp, Polynomial.coeff_coe, coeff_zero_eq_eval_zero, eval_comp]
  simp

theorem pow_dvd_of_pow_dvd_aeval_shift {x : K} {q : K[X]} {m : ℕ}
    (h : PowerSeries.X ^ m ∣ aeval (PowerSeries.C x + PowerSeries.X) q) : (X - C x) ^ m ∣ q := by
  rw [aeval_const_add_x_eq_coe_comp, PowerSeries.X_pow_dvd_iff] at h
  obtain ⟨s, hs⟩ : X ^ m ∣ q.comp (X + C x) :=
    Polynomial.X_pow_dvd_iff.mpr fun d hd => by simpa [Polynomial.coeff_coe] using h d hd
  refine ⟨s.comp (X - C x), ?_⟩
  have hq : q = (q.comp (X + C x)).comp (X - C x) := by simp [comp_assoc]
  rw [hq, hs, mul_comp, X_pow_comp]

theorem x_pow_dvd_sub_trunc (η : PowerSeries K) (m : ℕ) :
    PowerSeries.X ^ m ∣ η - (PowerSeries.trunc m η : PowerSeries K) := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro d hd
  simp [Polynomial.coeff_coe, PowerSeries.coeff_trunc, hd]

theorem exists_eval_remainder_decomposition (p : K[X][X]) (g : K[X]) : ∃ A, p = C (p.eval g) + (X - C g) * A := by
  obtain ⟨A, hA⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := g)
  exact ⟨A, by rw [← hA]; ring⟩

theorem map_mul_common_eigenvector {Q : Type*} [CommRing Q] [Algebra K Q] (π : K[X][X] →ₐ[K] Q)
    (w : Q) (x' y' : K) (hx : π (C X) * w = algebraMap K Q x' * w)
    (hy : π X * w = algebraMap K Q y' * w) (p : K[X][X]) :
    π p * w = algebraMap K Q (p.evalEval x' y') * w := by
  obtain ⟨A, hA⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := C y')
  obtain ⟨B, hB⟩ := X_sub_C_dvd_sub_C_eval (p := p.eval (C y')) (a := x')
  have hp : p = (X - C (C y')) * A + C ((X - C x') * B) + C (C (p.evalEval x' y')) := by
    rw [← hA, ← hB]
    simp only [evalEval, map_sub]
    ring
  have hcc : ∀ c : K, π (C (C c)) = algebraMap K Q c := fun c => π.commutes c
  conv_lhs => rw [hp]
  simp only [map_add, map_mul, map_sub, hcc]
  linear_combination π A * hy + π (C B) * hx

end SecondPointFromIntersectionRank

open SecondPointFromIntersectionRank in
theorem second_point_from_intersection_rank : SecondPointFromIntersectionRank := by
  intro K _ F Φ x η n hF hYMap hΦ hdim
  by_contra hNonzero
  push Not at hNonzero
  set y₀ := PowerSeries.constantCoeff η with hy₀
  set ψ : K[X][X] →ₐ[K] PowerSeries K := aevalAeval (PowerSeries.C x + PowerSeries.X) η
  set I : Ideal K[X][X] := Ideal.span {F, Φ} with hI
  set π : K[X][X] →ₐ[K] K[X][X] ⧸ I := Ideal.Quotient.mkₐ K I
  have hPsiC : ∀ q : K[X], ψ (C q) = aeval (PowerSeries.C x + PowerSeries.X) q :=
    fun q => aevalAeval_C _ _ q
  have hPsiImage2 : ψ X = η := aevalAeval_Y _ _
  have hImageUnit : ψ (C (X - C x)) = PowerSeries.X := by
    rw [hPsiC, aeval_const_add_x_eq_coe_comp]
    simp
  have hPhiSpec18 : PowerSeries.X ^ n ∣ ψ Φ := by
    have h := PowerSeries.X_pow_order_dvd (φ := ψ Φ)
    rwa [hΦ, ENat.toNat_natCast] at h
  let T : K[X][X] →ₗ[K] (Fin n → K) :=
    LinearMap.pi fun i => (PowerSeries.coeff (R := K) (i : ℕ)) ∘ₗ ψ.toLinearMap
  have hT : ∀ p, T p = 0 ↔ PowerSeries.X ^ n ∣ ψ p := fun p => by
    rw [PowerSeries.X_pow_dvd_iff, funext_iff]
    exact ⟨fun h d hd => h ⟨d, hd⟩, fun h i => h i i.2⟩
  have hIdealLe3 : I.restrictScalars K ≤ LinearMap.ker T := by
    intro p hp
    rw [Submodule.restrictScalars_mem, hI, Ideal.mem_span_pair] at hp
    obtain ⟨a, b, rfl⟩ := hp
    rw [LinearMap.mem_ker, hT, map_add, map_mul, map_mul, hF, mul_zero, zero_add]
    exact dvd_mul_of_dvd_right hPhiSpec18 _
  let IsChartData : (K[X][X] ⧸ I) →ₗ[K] (Fin n → K) :=
    ((I.restrictScalars K).liftQ T hIdealLe3).comp
      (Submodule.Quotient.restrictScalarsEquiv K I).symm.toLinearMap
  have hmem : ∀ p, π p ∈ LinearMap.ker IsChartData ↔ PowerSeries.X ^ n ∣ ψ p := fun p => by
    rw [LinearMap.mem_ker, ← hT]
    rfl
  have hsurj : Function.Surjective IsChartData := by
    intro v
    refine ⟨π (∑ i : Fin n, v i • C (X - C x) ^ (i : ℕ)), funext fun j => ?_⟩
    change PowerSeries.coeff (j : ℕ) (ψ (∑ i : Fin n, v i • C (X - C x) ^ (i : ℕ))) = v j
    simp only [map_sum, map_smul, map_pow, hImageUnit, smul_eq_mul, PowerSeries.coeff_X_pow]
    simp [Fin.val_inj]
  have hKer : Module.finrank K (LinearMap.ker IsChartData) = 1 := by
    have : FiniteDimensional K (K[X][X] ⧸ I) := Module.finite_of_finrank_pos (by omega)
    have h := LinearMap.finrank_range_add_finrank_ker IsChartData
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun, hdim] at h
    omega
  obtain ⟨⟨w, hw⟩, hw0, hSpan⟩ := finrank_eq_one_iff'.mp hKer
  have hwNeZero : w ≠ 0 := fun h => hw0 (Subtype.ext h)
  have hSAux : ∀ q ∈ LinearMap.ker IsChartData, ∃ c : K, q = algebraMap K _ c * w := fun q hq => by
    obtain ⟨c, hc⟩ := hSpan ⟨q, hq⟩
    exact ⟨c, by rw [← Algebra.smul_def]; exact (congrArg Subtype.val hc).symm⟩
  have hIdealEq : ∀ a, a * w ∈ LinearMap.ker IsChartData := fun a => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective K I a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mkₐ_surjective K I w
    rw [← map_mul, hmem, map_mul]
    exact dvd_mul_of_dvd_right ((hmem b).mp hw) _
  have hBoxEq : ∀ c : K, algebraMap K _ c * w = 0 → c = 0 := fun c h => by
    rw [← Algebra.smul_def, smul_eq_zero] at h
    exact h.resolve_right hwNeZero
  obtain ⟨x', hx'⟩ := hSAux _ (hIdealEq (π (C X)))
  obtain ⟨y', hy'⟩ := hSAux _ (hIdealEq (π X))
  have hact := map_mul_common_eigenvector π w x' y' hx' hy'
  have hPiF : π F = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hPiPhiZero : π Φ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hFixed : F.evalEval x' y' = 0 := hBoxEq _ (by rw [← hact, hPiF, zero_mul])
  obtain ⟨hxx, hYY⟩ := Prod.mk.inj (hNonzero x' y' hFixed)
  subst x' y'
  have huw : π (C (X - C x)) * w = 0 := by
    rw [hact, evalEval_C]
    simp
  obtain ⟨d, hd⟩ := hSAux _ ((hmem (C (X - C x) ^ n)).mpr (by rw [map_pow, hImageUnit]))
  have hPiPowZero : π (C (X - C x) ^ (n + 1)) = 0 := by
    rw [pow_succ, map_mul, hd, mul_assoc, mul_comm w, huw, mul_zero]
  have hVanish2 : ∀ (q : K[X]) (m : ℕ), PowerSeries.X ^ m ∣ ψ (C q) →
      ∃ s, π (C q) = π (C (X - C x) ^ m) * π (C s) := fun q m h => by
    obtain ⟨s, rfl⟩ := pow_dvd_of_pow_dvd_aeval_shift (by rwa [← hPsiC])
    exact ⟨s, by rw [C_mul, map_mul, C_pow]⟩
  set G : K[X] := (PowerSeries.trunc (n + 1) η).comp (X - C x) with hG
  have hPsiLocal : PowerSeries.X ^ (n + 1) ∣ ψ (X - C G) := by
    have hPsiG : ψ (C G) = (PowerSeries.trunc (n + 1) η : PowerSeries K) := by
      rw [hPsiC, aeval_const_add_x_eq_coe_comp, hG, comp_assoc]
      simp
    rw [map_sub, hPsiG, hPsiImage2]
    exact x_pow_dvd_sub_trunc η (n + 1)
  have hPowDvdPsiSub : PowerSeries.X ^ n ∣ ψ (X - C G) := (pow_dvd_pow _ n.le_succ).trans hPsiLocal
  have hGAtX : G.eval x = y₀ := by
    rw [hG, eval_comp, eval_sub, eval_X, eval_C, sub_self, ← coeff_zero_eq_eval_zero]
    simp [PowerSeries.coeff_trunc, hy₀]
  obtain ⟨c, hc⟩ := hSAux _ ((hmem (X - C G)).mpr hPowDvdPsiSub)
  obtain ⟨A, hA⟩ := exists_eval_remainder_decomposition F G
  have hAx : A.evalEval x y₀ ≠ 0 := by
    rw [hA] at hYMap
    simpa [derivative_mul, evalEval_C, hGAtX] using hYMap
  have hfNeZero2 : π (C (F.eval G)) = 0 := by
    have h : ψ (C (F.eval G)) = ψ F - ψ (X - C G) * ψ A := by
      conv_rhs => rw [hA]
      rw [map_add, map_mul]
      ring
    obtain ⟨s, hs⟩ := hVanish2 _ (n + 1) (by
      rw [h, hF, zero_sub]
      exact (dvd_mul_of_dvd_left hPsiLocal _).neg_right)
    rw [hs, hPiPowZero, zero_mul]
  have hc0 : c = 0 := by
    have h := congrArg π hA
    rw [hPiF, map_add, hfNeZero2, zero_add, map_mul, hc, mul_assoc, mul_comm w, hact, ← mul_assoc,
      ← map_mul] at h
    exact (mul_eq_zero.mp (hBoxEq _ h.symm)).resolve_right hAx
  rw [hc0, map_zero, zero_mul] at hc
  obtain ⟨B, hB⟩ := exists_eval_remainder_decomposition Φ G
  have hφ : ψ (C (Φ.eval G)) = ψ Φ - ψ (X - C G) * ψ B := by
    conv_rhs => rw [hB]
    rw [map_add, map_mul]
    ring
  obtain ⟨r, hr⟩ : (X - C x) ^ n ∣ Φ.eval G := pow_dvd_of_pow_dvd_aeval_shift (by
    rw [← hPsiC, hφ]
    exact dvd_sub hPhiSpec18 (dvd_mul_of_dvd_left hPowDvdPsiSub _))
  have hrx : r.eval x ≠ 0 := by
    have hNeZero : ψ Φ ≠ 0 := fun h => by
      rw [h, PowerSeries.order_zero] at hΦ
      exact ENat.top_ne_natCast n hΦ
    have h1 := PowerSeries.coeff_order hNeZero
    rw [hΦ, ENat.toNat_natCast] at h1
    have h2 : PowerSeries.coeff n (ψ (X - C G) * ψ B) = 0 :=
      PowerSeries.X_pow_dvd_iff.mp (dvd_mul_of_dvd_left hPsiLocal _) n n.lt_succ_self
    have h3 := congrArg (PowerSeries.coeff n) hφ
    rw [map_sub, h2, sub_zero, hr, C_mul, map_mul, C_pow, map_pow, hImageUnit,
      PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, hPsiC,
      coeff_zero_aeval_shift] at h3
    rw [h3]
    exact h1
  have hdNonneg : d = 0 := by
    have h := congrArg π hB
    rw [hPiPhiZero, map_add, map_mul, hc, zero_mul, add_zero, hr, C_mul, map_mul, C_pow, hd, mul_assoc,
      mul_comm w, hact, evalEval_C, ← mul_assoc, ← map_mul] at h
    exact (mul_eq_zero.mp (hBoxEq _ h.symm)).resolve_right hrx
  rw [hdNonneg, map_zero, zero_mul] at hd
  obtain ⟨p, hp⟩ := Ideal.Quotient.mkₐ_surjective K I w
  obtain ⟨A', hA'⟩ := exists_eval_remainder_decomposition p G
  have hpn : PowerSeries.X ^ n ∣ ψ p := (hmem p).mp (by rw [hp]; exact hw)
  have hq : ψ (C (p.eval G)) = ψ p - ψ (X - C G) * ψ A' := by
    conv_rhs => rw [hA']
    rw [map_add, map_mul]
    ring
  obtain ⟨s, hs⟩ := hVanish2 _ n (by rw [hq]; exact dvd_sub hpn (dvd_mul_of_dvd_left hPowDvdPsiSub _))
  apply hwNeZero
  rw [← hp, hA', map_add, map_mul, hc, zero_mul, add_zero, hs, hd, zero_mul]

end ArithmeticCore.Deduction2.RationalValues2
