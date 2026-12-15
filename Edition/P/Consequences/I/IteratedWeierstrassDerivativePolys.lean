/- Reading edition
Expresses every iterated derivative of ℘ as an integer polynomial in ℘, ℘′, and g2/2. A
derivation operator gives polynomials with degree at most k+1 and coefficient norm at most
7^k·k!.
-/

module
public import P.Consequences.E.ExceptionalPrimeBoundReductionSteps

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory

open MvPolynomial Filter Topology

namespace WeierstrassDerivativePolynomials

noncomputable def coeffNatAbsSum2 {σ : Type*} (P : MvPolynomial σ ℤ) : ℕ := ∑ m ∈ P.support, (P.coeff m).natAbs

variable {σ : Type*}

theorem coeff_nat_abs_sum_eq_of_support_subset {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)} (h : P.support ⊆ s) :
    coeffNatAbsSum2 P = ∑ m ∈ s, (P.coeff m).natAbs :=
  Finset.sum_subset h fun m _ hm => by simp [notMem_support_iff.mp hm]

theorem coeff_nat_abs_sum_add_le (P Q : MvPolynomial σ ℤ) : coeffNatAbsSum2 (P + Q) ≤ coeffNatAbsSum2 P + coeffNatAbsSum2 Q := by
  classical
  rw [coeff_nat_abs_sum_eq_of_support_subset (s := P.support ∪ Q.support) support_add,
    coeff_nat_abs_sum_eq_of_support_subset (s := P.support ∪ Q.support) Finset.subset_union_left,
    coeff_nat_abs_sum_eq_of_support_subset (s := P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

theorem coeff_nat_abs_sum_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffNatAbsSum2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffNatAbsSum2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffNatAbsSum2]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (coeff_nat_abs_sum_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem coeff_nat_abs_sum_monomial (m : σ →₀ ℕ) (c : ℤ) : coeffNatAbsSum2 (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, coeffNatAbsSum2]
  · simp [coeffNatAbsSum2, support_monomial, hc]

theorem sum_fin_three_degree (m : Fin 3 →₀ ℕ) : (m.sum fun _ e => e) = m 0 + m 1 + m 2 := by
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_three]

noncomputable def weierstrassDerivation (P : MvPolynomial (Fin 3) ℤ) : MvPolynomial (Fin 3) ℤ :=
  pderiv 0 P * X 1 + pderiv 1 P * (6 * X 0 ^ 2 - X 2)

theorem derivation_monomial (m : Fin 3 →₀ ℕ) (c : ℤ) :
    weierstrassDerivation (monomial m c) =
      monomial (m - Finsupp.single 0 1 + Finsupp.single 1 1) (c * m 0) +
      (monomial (m - Finsupp.single 1 1 + Finsupp.single 0 2) (6 * (c * m 1)) +
      monomial (m - Finsupp.single 1 1 + Finsupp.single 2 1) (-(c * m 1))) := by
  have h6 : (6 * X 0 ^ 2 - X 2 : MvPolynomial (Fin 3) ℤ) =
      monomial (Finsupp.single 0 2) 6 + monomial (Finsupp.single 2 1) (-1) := by
    rw [X_pow_eq_monomial, X, sub_eq_add_neg, ← map_neg, show (6 : MvPolynomial (Fin 3) ℤ) = C 6 from rfl,
      C_mul_monomial, mul_one]
  rw [weierstrassDerivation, pderiv_monomial, pderiv_monomial, h6, X, mul_add, monomial_mul_monomial, monomial_mul_monomial,
    monomial_mul_monomial]
  rw [mul_one, mul_neg_one, mul_comm _ (6 : ℤ)]

theorem derivation_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 3) ℤ) :
    weierstrassDerivation (∑ i ∈ s, f i) = ∑ i ∈ s, weierstrassDerivation (f i) := by
  simp only [weierstrassDerivation, map_sum, Finset.sum_mul, Finset.sum_add_distrib]

theorem totalDegree_shifted_monomial_le (m : Fin 3 →₀ ℕ) (i j : Fin 3) (e : ℕ) (a : ℤ) :
    (monomial (m - Finsupp.single i 1 + Finsupp.single j e) (a * m i)).totalDegree ≤
      m 0 + m 1 + m 2 + e - 1 := by
  by_cases hi : m i = 0
  · simp [hi]
  · refine (totalDegree_monomial_le _ _).trans ?_
    refine (le_of_eq (sum_fin_three_degree _)).trans ?_
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
    fin_cases i <;> fin_cases j <;> simp at hi ⊢ <;> omega

theorem totalDegree_derivation_le (P : MvPolynomial (Fin 3) ℤ) :
    (weierstrassDerivation P).totalDegree ≤ P.totalDegree + 1 := by
  conv_lhs => rw [P.as_sum, derivation_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  have hm' := le_totalDegree hm
  rw [sum_fin_three_degree] at hm'
  rw [derivation_monomial]
  have h6 : 6 * (P.coeff m * m 1) = (6 * P.coeff m) * m 1 := by ring
  have hn : -(P.coeff m * m 1) = (-P.coeff m) * m 1 := by ring
  rw [h6, hn]
  refine (totalDegree_add _ _).trans (max_le ?_ ((totalDegree_add _ _).trans (max_le ?_ ?_))) <;>
    refine (totalDegree_shifted_monomial_le _ _ _ _ _).trans ?_ <;> omega

theorem coeffNorm_derivation_le (P : MvPolynomial (Fin 3) ℤ) :
    coeffNatAbsSum2 (weierstrassDerivation P) ≤ 7 * P.totalDegree * coeffNatAbsSum2 P := by
  conv_lhs => rw [P.as_sum, derivation_sum]
  refine (coeff_nat_abs_sum_sum_le _ _).trans ?_
  rw [coeffNatAbsSum2, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  have hm' := le_totalDegree hm
  rw [sum_fin_three_degree] at hm'
  rw [derivation_monomial]
  refine (coeff_nat_abs_sum_add_le _ _).trans ((Nat.add_le_add_left (coeff_nat_abs_sum_add_le _ _) _).trans ?_)
  simp only [coeff_nat_abs_sum_monomial, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]
  norm_num
  nlinarith [Nat.zero_le (P.coeff m).natAbs]

noncomputable def iteratedDerivPoly2 (k : ℕ) : MvPolynomial (Fin 3) ℤ := weierstrassDerivation^[k] (X 0)

theorem iteratedDerivPoly_bounds (k : ℕ) :
    (iteratedDerivPoly2 k).totalDegree ≤ k + 1 ∧ coeffNatAbsSum2 (iteratedDerivPoly2 k) ≤ 7 ^ k * k.factorial := by
  induction k with
  | zero => simp [iteratedDerivPoly2, coeffNatAbsSum2, support_X]
  | succ k ih =>
    rw [iteratedDerivPoly2, Function.iterate_succ_apply', ← iteratedDerivPoly2]
    refine ⟨(totalDegree_derivation_le _).trans (by omega), (coeffNorm_derivation_le _).trans ?_⟩
    rw [Nat.factorial_succ, pow_succ]
    calc 7 * (iteratedDerivPoly2 k).totalDegree * coeffNatAbsSum2 (iteratedDerivPoly2 k) ≤ 7 * (k + 1) * (7 ^ k * k.factorial) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ ih.1) ih.2
      _ = 7 ^ k * 7 * ((k + 1) * k.factorial) := by ring

open PeriodPair in
theorem derivWeierstrassP_not_eventually_zero2 (Λ : PeriodPair) {z : ℂ} (hz : z ∉ Λ.lattice) :
    ¬ (Λ.derivWeierstrassP =ᶠ[𝓝 z] 0) := by
  intro h
  have hopen : IsOpen (Λ.lattice : Set ℂ)ᶜ := Λ.isClosed_lattice.isOpen_compl
  have hconn : IsPreconnected (Λ.lattice : Set ℂ)ᶜ :=
    (Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
      (Set.countable_coe_iff.mp (countable_of_Lindelof_of_discrete (X := Λ.lattice)))).isPreconnected
  have hDerivZero : Set.EqOn Λ.derivWeierstrassP 0 (Λ.lattice : Set ℂ)ᶜ :=
    Λ.analyticOnNhd_derivWeierstrassP.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hz h
  have hconst : Set.EqOn Λ.weierstrassP (fun _ => Λ.weierstrassP z) (Λ.lattice : Set ℂ)ᶜ := by
    refine hopen.eqOn_of_deriv_eq hconn Λ.analyticOnNhd_weierstrassP.differentiableOn
      (differentiableOn_const _) (fun w hw => ?_) hz rfl
    simpa [deriv_weierstrassP] using hDerivZero hw
  have hEventuallyConst : Λ.weierstrassP =ᶠ[𝓝[≠] 0] fun _ => Λ.weierstrassP z := by
    filter_upwards [nhdsWithin_le_nhds (Λ.compl_lattice_sdiff_singleton_mem_nhds 0),
      self_mem_nhdsWithin] with w hw hw0
    exact hconst fun hl => hw ⟨hl, hw0⟩
  have hOrder := Λ.order_weierstrassP 0 (zero_mem _)
  rw [meromorphicOrderAt_congr hEventuallyConst, meromorphicOrderAt_const] at hOrder
  split_ifs at hOrder
  · exact WithTop.top_ne_coe (a := (-2 : ℤ)) hOrder
  · simp at hOrder

open PeriodPair in
theorem has_deriv_at_deriv_weierstrass_p (Λ : PeriodPair) {z : ℂ} (hz : z ∉ Λ.lattice) :
    HasDerivAt Λ.derivWeierstrassP (6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2) z := by
  have hopen : IsOpen (Λ.lattice : Set ℂ)ᶜ := Λ.isClosed_lattice.isOpen_compl
  have hODE : ∀ w ∉ Λ.lattice, Λ.derivWeierstrassP w *
      (deriv Λ.derivWeierstrassP w - (6 * Λ.weierstrassP w ^ 2 - Λ.g₂ / 2)) = 0 := by
    intro w hw
    have hP : HasDerivAt Λ.weierstrassP (Λ.derivWeierstrassP w) w := by
      simpa using ((Λ.analyticOnNhd_weierstrassP w hw).differentiableAt).hasDerivAt
    have hQ := ((Λ.analyticOnNhd_derivWeierstrassP w hw).differentiableAt).hasDerivAt
    have hL := hQ.pow 2
    have hR := ((hP.pow 3).const_mul 4).sub (hP.const_mul Λ.g₂) |>.sub_const Λ.g₃
    have hE : (fun v => Λ.derivWeierstrassP v ^ 2) =ᶠ[𝓝 w]
        fun v => 4 * Λ.weierstrassP v ^ 3 - Λ.g₂ * Λ.weierstrassP v - Λ.g₃ := by
      filter_upwards [hopen.mem_nhds hw] with v hWitness using Λ.derivWeierstrassP_sq v hWitness
    have := hL.unique (hR.congr_of_eventuallyEq hE)
    push_cast at this
    linear_combination this / 2
  have h1 := Λ.analyticOnNhd_weierstrassP z hz
  have h2 := (Λ.analyticOnNhd_derivWeierstrassP z hz).deriv
  have hA : AnalyticAt ℂ (fun w => deriv Λ.derivWeierstrassP w - (6 * Λ.weierstrassP w ^ 2 - Λ.g₂ / 2)) z := by
    fun_prop
  have hDerivEq : deriv Λ.derivWeierstrassP z = 6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2 := by
    rcases (Λ.analyticOnNhd_derivWeierstrassP z hz).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact absurd h (derivWeierstrassP_not_eventually_zero2 Λ hz)
    · have hlim : Tendsto (fun w => deriv Λ.derivWeierstrassP w - (6 * Λ.weierstrassP w ^ 2 - Λ.g₂ / 2))
          (𝓝[≠] z) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [h, nhdsWithin_le_nhds (hopen.mem_nhds hz)] with w hw hw'
        exact ((mul_eq_zero.mp (hODE w hw')).resolve_left hw).symm
      exact sub_eq_zero.mp (tendsto_nhds_unique (hA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim)
  exact hDerivEq ▸ ((Λ.analyticOnNhd_derivWeierstrassP z hz).differentiableAt).hasDerivAt

noncomputable def weierstrassCoords (Λ : PeriodPair) (z : ℂ) : Fin 3 → ℂ :=
  ![Λ.weierstrassP z, Λ.derivWeierstrassP z, Λ.g₂ / 2]

theorem hasDerivAt_aeval_coords (Λ : PeriodPair) {z : ℂ} (hz : z ∉ Λ.lattice) (P : MvPolynomial (Fin 3) ℤ) :
    HasDerivAt (fun w => aeval (weierstrassCoords Λ w) P) (aeval (weierstrassCoords Λ z) (weierstrassDerivation P)) z := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa [weierstrassDerivation] using hasDerivAt_const z (algebraMap ℤ ℂ a)
  | add p q hp hq =>
    simp only [map_add]
    convert hp.add hq using 1
    simp only [weierstrassDerivation, map_add, add_mul]
    ring
  | mul_X p i hp =>
    have hP : HasDerivAt Λ.weierstrassP (Λ.derivWeierstrassP z) z := by
      simpa using ((Λ.analyticOnNhd_weierstrassP z hz).differentiableAt).hasDerivAt
    fin_cases i
    · convert hp.mul hP using 1
      · funext w; simp [weierstrassCoords]
      · simp [weierstrassDerivation, weierstrassCoords, pderiv_X]; ring
    · convert hp.mul (has_deriv_at_deriv_weierstrass_p Λ hz) using 1
      · funext w; simp [weierstrassCoords]
      · simp [weierstrassDerivation, weierstrassCoords, pderiv_X]; ring
    · convert hp.mul (hasDerivAt_const z (Λ.g₂ / 2)) using 1
      · funext w; simp [weierstrassCoords]
      · simp [weierstrassDerivation, weierstrassCoords, pderiv_X]; ring

theorem iteratedDeriv_weierstrassP_eq_aeval (Λ : PeriodPair) (k : ℕ) {z : ℂ} (hz : z ∉ Λ.lattice) :
    iteratedDeriv k Λ.weierstrassP z = aeval (weierstrassCoords Λ z) (iteratedDerivPoly2 k) := by
  induction k generalizing z with
  | zero => simp [iteratedDerivPoly2, weierstrassCoords]
  | succ k ih =>
    have hE : iteratedDeriv k Λ.weierstrassP =ᶠ[𝓝 z] fun w => aeval (weierstrassCoords Λ w) (iteratedDerivPoly2 k) := by
      filter_upwards [Λ.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw using ih hw
    rw [iteratedDeriv_succ, hE.deriv_eq, (hasDerivAt_aeval_coords Λ hz _).deriv]
    simp only [iteratedDerivPoly2, Function.iterate_succ_apply']

end WeierstrassDerivativePolynomials

theorem exists_iterated_deriv_polys : WeierstrassDerivativePolynomials := fun k =>
  ⟨WeierstrassDerivativePolynomials.iteratedDerivPoly2 k, (WeierstrassDerivativePolynomials.iteratedDerivPoly_bounds k).1,
    (WeierstrassDerivativePolynomials.iteratedDerivPoly_bounds k).2, fun Λ _ hz => WeierstrassDerivativePolynomials.iteratedDeriv_weierstrassP_eq_aeval Λ k hz⟩

end ArithmeticResults.EllipticTorsionTheory
