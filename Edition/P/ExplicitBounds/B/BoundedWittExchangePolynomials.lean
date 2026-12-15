/- Reading edition
Uses sloped Witt degree estimates to construct polynomials recovering higher coordinates
from an exchange equation, with explicit filtration bounds after scaling.
-/

import P.ExplicitBounds.R.RecursiveWittCoordinateRecovery
import P.ExplicitBounds.C.ChartCoefficientFiltration
import P.ExplicitBounds.S.SlopedWittVectorFiltration
import P.ExplicitBounds.F.FilteredPolynomialTaylorRemainder

noncomputable section

namespace ArithBounds.WeightedMonomials

open MvPolynomial WittAuxiliary

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

section Ball

variable {S : Type} [CommRing S] {Φ : Filtration2 S} {α m : ℕ}

private theorem teichmuller_add_shift_eq (w : WittVector p S) :
    WittVector.teichmuller p (w.coeff 0) + wittOfHeadTail p 0 (fun k => w.coeff (k + 1)) = w := by
  ext n
  rw [WittVector.coeff_add_of_disjoint]
  · rcases n with _ | n
    · simp [wittOfHeadTail_coeff_zero]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ n.succ_pos, wittOfHeadTail_coeff_succ, zero_add]
  · rintro (_ | n)
    · exact Or.inr (wittOfHeadTail_coeff_zero _ _)
    · exact Or.inl (WittVector.teichmuller_coeff_pos _ _ _ n.succ_pos)

private theorem coeff_sum_mem (hΦ : Monotone Φ.F) {ι : Type} (t : Finset ι)
    (c : ι → WittVector p S) {γ τ : ℤ} {j : ℕ} (hj : j ≤ m)
    (h : ∀ i ∈ t, CoeffFiltrationBound p Φ α γ m (c i)) (hc : ∀ i ∈ t, (c i).coeff j ∈ Φ.F τ)
    (hτ : (γ - α + α * j) * (p : ℤ) ^ j ≤ τ) : (∑ i ∈ t, c i).coeff j ∈ Φ.F τ := by
  simpa using add_mem (hΦ hτ (CoeffFiltrationBound.sum_coeff_sub_mem hΦ t c h hj)) (sum_mem hc)

private theorem eval_add_taylor_bound [CharP S p] (hΦ : Monotone Φ.F) {Λ σ : Type} [CommRing Λ]
    [Fintype σ] (c : Λ →+* WittVector p S) (hc : ∀ x, CoeffFiltrationBound p Φ α 0 m (c x)) {κ δ g : ℕ}
    {a h : σ → WittVector p S} (ha : ∀ i, CoeffFiltrationBound p Φ α κ m (a i))
    (hh : ∀ i, CoeffFiltrationBound p Φ α (-(δ : ℤ)) m (h i)) (P : MvPolynomial σ Λ) (hP : P.totalDegree ≤ g) :
    CoeffFiltrationBound p Φ α ((κ * g : ℕ) : ℤ) m (eval₂ c a P) ∧
      CoeffFiltrationBound p Φ α ((κ * g : ℕ) - 2 * (δ : ℤ)) m
        (eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i) := by
  simp only [← mem_sloped_witt_filtration_iff (p := p) hΦ] at *
  exact filtered_eval_and_taylor_remainder c _ κ δ g a h P (sloped_witt_filtration_mono hΦ) hc
    (fun i => ⟨ha i, hh i⟩) hP

end Ball

section AuxiliaryConstructions

variable {R : Type} [CommRing R] [Algebra K R] {s H m g : ℕ} {Φ : Construction6.PolynomialGrowthFiltration K R s
    H} {y : R}
  {ξ : Fin s → R}

private theorem coeff_succ_eval_mem_filtration [CharP (Construction6.WittChartPoly R s m) p] (E :
    Construction6.CoordinateExchange p K Φ g y ξ) {α : ℕ}
    (hα : 8 * g ≤ α) {Ψ : Filtration2 (Construction6.WittChartPoly R s m)} (hΨ : Monotone Ψ.F)
    (hConstantMemFiltration : ∀ (D : ℕ) r, r ∈ Φ.space D → C r ∈ Ψ.F D)
    (hXMemFiltration : ∀ v : Fin s × Fin m,
      X v ∈ Ψ.F ((α * ((v.2 : ℕ) + 1) - exchangeWeight g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    {j : ℕ} (hj : j < m)
    (ih : ∀ k < j, solutionCoeff p m E k ∈ Ψ.F ((α * (k + 1) - 3 * g : ℤ) * (p : ℤ) ^ (k + 1))) :
    (Construction6.evalWittLift p K (solutionWittVectors p m y ξ j (solutionCoeff p m E)) E.P).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 5 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  classical
  set z := solutionWittVectors p m y ξ j (solutionCoeff p m E)
  set a : Option (Fin s) → WittVector p (Construction6.WittChartPoly R s m) :=
    fun o => WittVector.teichmuller p ((z o).coeff 0) with hEvaluationDef
  set h : Option (Fin s) → WittVector p (Construction6.WittChartPoly R s m) :=
    fun o => wittOfHeadTail p 0 (fun k => (z o).coeff (k + 1)) with hSubstitutionDef
  have hz : z = a + h := funext fun o => (teichmuller_add_shift_eq (z o)).symm
  have hzCoeffZero : ∀ o, (z o).coeff 0 = C (o.elim y ξ) := by rintro (_ | i) <;> rfl
  have hα' : (8 * g : ℤ) ≤ α := by exact_mod_cast hα
  set τ : ℤ := (α * (j + 1) - 5 * g : ℤ) * (p : ℤ) ^ (j + 1)
  have hle : ∀ x : ℤ, x ≤ α * (j + 1) - 5 * g → x * (p : ℤ) ^ (j + 1) ≤ τ :=
    fun x hx => mul_le_mul_of_nonneg_right hx (by positivity)
  have hjm : j + 1 ≤ m := hj
  have hc : ∀ α' x, CoeffFiltrationBound p Ψ α' 0 m (constantLift p K (Construction6.WittChartPoly R s m) x) := by
    intro α' x k _
    rw [constantLift, WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    exact hΨ (by positivity) (hConstantMemFiltration 0 _ (algebra_map_mem_space_zero Φ _))
  have ha : ∀ α' o, CoeffFiltrationBound p Ψ α' ((1 : ℕ) : ℤ) m (a o) := by
    rintro α' o (_ | k) _
    · simp only [hEvaluationDef, WittVector.teichmuller_coeff_zero, hzCoeffZero]
      have : o.elim y ξ ∈ Φ.space 1 := by rcases o with _ | i; exacts [E.mem.1, E.mem.2.1 i]
      simpa using hConstantMemFiltration 1 _ this
    · rw [hEvaluationDef, WittVector.teichmuller_coeff_pos _ _ _ k.succ_pos]; exact zero_mem _
  have hh : ∀ o, CoeffFiltrationBound p Ψ α (-((3 * g : ℕ) : ℤ)) m (h o) := by
    rintro o (_ | k) hk
    · exact zero_mem _
    rw [hSubstitutionDef, wittOfHeadTail_coeff_succ]
    rcases o with _ | i
    · change truncateSeq j (solutionCoeff p m E) k ∈ _
      by_cases hkj : k < j
      · rw [truncateSeq, ite_eq_left hkj]; exact hΨ (le_of_eq (by push_cast; ring)) (ih k hkj)
      · rw [truncateSeq, ite_eq_right hkj]; exact zero_mem _
    · change truncateSeq j (chartVariable m R i) k ∈ _
      by_cases hkj : k < j
      · rw [truncateSeq, ite_eq_left hkj, chartVariable, dite_eq_left (by omega)]
        refine hΨ ?_ (hXMemFiltration (i, ⟨k, by omega⟩))
        have : (3 * g : ℤ) ≤ exchangeWeight g E.i₀ i := by
          unfold exchangeWeight; split_ifs <;> push_cast <;> omega
        push_cast
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      · rw [truncateSeq, ite_eq_right hkj]; exact zero_mem _
  have hhCoeffSuccZero : ∀ o, (h o).coeff (j + 1) = 0 := by
    rintro (_ | i) <;> simp [hSubstitutionDef, wittOfHeadTail_coeff_succ, z, solutionWittVectors, truncateSeq]
  have hPTotalDegLe : E.P.totalDegree ≤ g := E.totalDegreeLt.le
  have hPderivDegLe : ∀ o, (pderiv o E.P).totalDegree ≤ g :=
    fun o => (totalDegree_pderiv_le2 o E.P).trans hPTotalDegLe
  have hI : ∀ Q : MvPolynomial (Option (Fin s)) (WittVector p K), Q.totalDegree ≤ g →
      HasWittDegreeBound Ψ (g : ℤ) m (Construction6.evalWittLift p K a Q) := by
    intro Q hQ k hk
    have := (eval_add_taylor_bound hΨ (α := 0) (constantLift p K (Construction6.WittChartPoly R s m)) (hc 0) (κ := 1)
        (δ := 0)
      (h := 0) (ha 0) (fun _ => CoeffFiltrationBound.topPath) Q hQ).1 k hk
    simpa [Construction6.evalWittLift] using this
  have hPCoeffZero : (Construction6.evalWittLift p K a E.P).coeff 0 = 0 := by
    rw [coeff_zero_evalWitt (IsScalarTower.toAlgHom K R (Construction6.WittChartPoly R s m)) a
        (fun o => o.elim y ξ)
      (fun o => by simp [hEvaluationDef, hzCoeffZero, MvPolynomial.algebraMap_eq]) E.P, E.evalZero, map_zero]
  have hPa : CoeffFiltrationBound p Ψ α ((g : ℤ) - α) m (Construction6.evalWittLift p K a E.P) :=
    CoeffFiltrationBound.of_hasWittDegreeBound_coeff_zero hΨ (hI _ hPTotalDegLe) hPCoeffZero
  set b : Option (Fin s) → WittVector p (Construction6.WittChartPoly R s m) :=
      fun o => Construction6.evalWittLift p K a (pderiv o E.P)
  set tb : Option (Fin s) → WittVector p (Construction6.WittChartPoly R s m) :=
    fun o => WittVector.teichmuller p ((b o).coeff 0) with hTermEq
  set vb : Option (Fin s) → WittVector p (Construction6.WittChartPoly R s m) :=
    fun o => wittOfHeadTail p 0 (fun k => (b o).coeff (k + 1)) with hIndexEq
  have htbProp : ∀ o, CoeffFiltrationBound p Ψ α (g : ℤ) m (tb o) := by
    refine fun o => CoeffFiltrationBound.of_hasWittDegreeBound hΨ ?_
    rintro (_ | k) hk
    · simpa [hTermEq] using hI _ (hPderivDegLe o) 0 (Nat.zero_le _)
    · rw [hTermEq, WittVector.teichmuller_coeff_pos _ _ _ k.succ_pos]; exact zero_mem _
  have hvb : ∀ o, CoeffFiltrationBound p Ψ α ((g : ℤ) - α) m (vb o) := by
    refine fun o => CoeffFiltrationBound.of_hasWittDegreeBound_coeff_zero hΨ ?_ (wittOfHeadTail_coeff_zero _ _)
    rintro (_ | k) hk
    · rw [hIndexEq, wittOfHeadTail_coeff_zero]; exact zero_mem _
    · rw [hIndexEq, wittOfHeadTail_coeff_succ]; exact hI _ (hPderivDegLe o) (k + 1) hk
  set rem := eval₂ (constantLift p K (Construction6.WittChartPoly R s m)) (a + h) E.P - eval₂ (constantLift p K
      (Construction6.WittChartPoly R s m)) a E.P -
    ∑ o, eval₂ (constantLift p K (Construction6.WittChartPoly R s m)) a (pderiv o E.P) * h o
  have hR : CoeffFiltrationBound p Ψ α ((1 * g : ℕ) - 2 * ((3 * g : ℕ) : ℤ)) m rem :=
    (eval_add_taylor_bound hΨ (constantLift p K (Construction6.WittChartPoly R s m)) (hc α) (ha α) hh E.P hPTotalDegLe).2
  have hsplit : Construction6.evalWittLift p K z E.P = Construction6.evalWittLift p K a E.P + ∑ o, tb o * h o + ∑ o,
      vb o * h o + rem := by
    have e : ∀ o, eval₂ (constantLift p K (Construction6.WittChartPoly R s m)) a (pderiv o E.P) * h o = tb o * h
        o + vb o * h o :=
      fun o => by rw [← add_mul]; exact congrArg (· * h o) (teichmuller_add_shift_eq (b o)).symm
    simp only [rem, e, Finset.sum_add_distrib, hz, Construction6.evalWittLift]
    abel
  have h2 : CoeffFiltrationBound p Ψ α ((g : ℤ) + -((3 * g : ℕ) : ℤ)) m (∑ o, tb o * h o) :=
    CoeffFiltrationBound.sum2 hΨ fun o _ => (htbProp o).mul hΨ (hh o)
  have h3 : CoeffFiltrationBound p Ψ α ((g : ℤ) - α + -((3 * g : ℕ) : ℤ)) m (∑ o, vb o * h o) :=
    CoeffFiltrationBound.sum2 hΨ fun o _ => (hvb o).mul hΨ (hh o)
  have c2 : (∑ o, tb o * h o).coeff (j + 1) ∈ Ψ.F τ := by
    refine coeff_sum_mem hΨ _ _ hjm (fun o _ => (htbProp o).mul hΨ (hh o)) (fun o _ => ?_)
      (hle _ (by push_cast; linarith))
    rw [hTermEq, teichmuller_mul_coeff2, hhCoeffSuccZero, mul_zero]; exact zero_mem _
  have hSumCoeffMem : (∑ o, vb o * h o).coeff (j + 1) ∈ Ψ.F τ :=
    hΨ (hle _ (by push_cast; linarith)) (h3 (j + 1) hjm)
  rw [hsplit]
  have := coeff_sum_mem hΨ (Finset.univ : Finset (Fin 4))
    ![Construction6.evalWittLift p K a E.P, ∑ o, tb o * h o, ∑ o, vb o * h o, rem] (γ := (g : ℤ)) hjm
    (by
      intro i _
      fin_cases i
      · exact hPa.mono hΨ (by linarith)
      · exact h2.mono hΨ (by push_cast; linarith)
      · exact h3.mono hΨ (by push_cast; linarith)
      · exact hR.mono hΨ (by push_cast; linarith))
    (by
      intro i _
      fin_cases i
      · exact hΨ (hle _ (by push_cast; linarith)) (hPa (j + 1) hjm)
      · exact c2
      · exact hSumCoeffMem
      · exact hΨ (hle _ (by push_cast; linarith)) (hR (j + 1) hjm))
    (hle _ (by push_cast; linarith))
  simpa [Fin.sum_univ_four, add_assoc] using this

private theorem mul_solutionCoeff_mem_filtration [CharP (Construction6.WittChartPoly R s m) p] (E : Construction6.CoordinateExchange p K
    Φ g y ξ) {α : ℕ}
    (hα : 8 * g ≤ α) {Ψ : Filtration2 (Construction6.WittChartPoly R s m)} (hΨ : Monotone Ψ.F)
    (hConstantMemFiltration : ∀ (D : ℕ) r, r ∈ Φ.space D → C r ∈ Ψ.F D)
    (hXMemFiltration : ∀ v : Fin s × Fin m,
      X v ∈ Ψ.F ((α * ((v.2 : ℕ) + 1) - exchangeWeight g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    (hg : 0 < g) (j : ℕ) (hj : j < m) :
    C (E.inverseExchangeDerivative ^ p ^ (j + 1)) * solutionCoeff p m E j ∈
        Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) ∧
      solutionCoeff p m E j ∈ Ψ.F ((α * (j + 1) - 3 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  induction j using Nat.strong_induction_on with
  | _ j IH =>
  have hT := coeff_succ_eval_mem_filtration E hα hΨ hConstantMemFiltration hXMemFiltration hj fun k hk => (IH k hk (by omega)).2
  have hMemSpace : ∀ o, evalPartialDeriv p E o ∈ Φ.space (g - 1) := fun o =>
    Φ.mono (by have := totalDegree_pderiv_le2 o E.P; have := E.totalDegreeLt; omega)
      (eval_mem_space_totalDegree Φ p (by rintro (_ | i); exacts [E.mem.1, E.mem.2.1 i]) _)
  have hw : -E.u' ∈ Φ.space 1 := neg_mem E.mem.2.2.2
  have hMulUEqNeg : E.inverseExchangeDerivative * E.u = -E.u' := by
    have := E.invPartialY
    simp only [Construction6.CoordinateExchange.inverseExchangeDerivative]
    linear_combination (-E.u') * this
  set q := p ^ (j + 1) with hqDef
  set S := ∑ i, C (evalPartialDeriv p E (some i) ^ q) * chartVariable m R i j
  set T := (Construction6.evalWittLift p K (solutionWittVectors p m y ξ j (solutionCoeff p m E)) E.P).coeff (j + 1)
  have key : C (E.inverseExchangeDerivative ^ q) * solutionCoeff p m E j = -(C ((-E.u') ^ q) * S + C ((-E.u') ^
      q) * T) := by
    rw [solutionCoeff_eq_step, solutionStep, ← hMulUEqNeg, mul_pow, map_mul]; ring
  have hS : C ((-E.u') ^ q) * S ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    rw [Finset.mul_sum]
    refine sum_mem fun i _ => ?_
    rw [← mul_assoc, ← map_mul, ← mul_pow, chartVariable, dite_eq_left hj]
    by_cases hi : i = E.i₀
    · subst hi
      have h1 : -E.u' * evalPartialDeriv p E (some E.i₀) = -1 := by
        have := E.invPartialXi; simp only [evalPartialDeriv]; linear_combination -this
      rw [h1]
      refine hΨ (le_of_eq ?_) (Ψ.mul (hConstantMemFiltration _ _ (pow_mem_space Φ (neg_mem Φ.one_mem) q)) (hXMemFiltration _))
      simp [exchangeWeight]
    · have hC := hConstantMemFiltration _ _ (pow_mem_space Φ
        (Φ.mono (show 1 + (g - 1) ≤ 4 * g by omega) (Φ.mul_mem hw (hMemSpace (some i)))) q)
      refine hΨ (le_of_eq ?_) (Ψ.mul hC (hXMemFiltration _))
      simp only [exchangeWeight, ite_eq_right hi, hqDef]; push_cast; ring
  have hScaledTMem : C ((-E.u') ^ q) * T ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    refine hΨ ?_ (Ψ.mul (hConstantMemFiltration _ _ (pow_mem_space Φ hw q)) hT)
    have hg' : (1 : ℤ) ≤ g := by exact_mod_cast hg
    have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
    rw [hqDef]; push_cast; nlinarith
  have h1 : C (E.inverseExchangeDerivative ^ q) * solutionCoeff p m E j ∈
      Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    rw [key]; exact neg_mem (add_mem hS hScaledTMem)
  refine ⟨h1, ?_⟩
  have e : solutionCoeff p m E j = C (E.exchangeDerivative ^ q) * (C (E.inverseExchangeDerivative ^ q) * solutionCoeff p
      m E j) := by
    rw [← mul_assoc, ← map_mul, ← mul_pow, mul_inverse_eq_one, one_pow, map_one, one_mul]
  rw [e]
  refine hΨ (le_of_eq ?_) (Ψ.mul (hConstantMemFiltration _ _ (pow_mem_space Φ (unit_mem_space E hg) q)) h1)
  rw [hqDef]; push_cast; ring

end AuxiliaryConstructions

theorem exists_bounded_exchange_polynomials {s g H m : ℕ} {R : Type} [CommRing R] [Algebra K R] {Φ :
    Construction6.PolynomialGrowthFiltration K R s H}
    {y : R} {ξ : Fin s → R} (E : Construction6.CoordinateExchange p K Φ g y ξ) (hg : 0 < g) :
    ∃ η : Fin m → Construction6.WittChartPoly R s m,
      (∀ α ≥ 8 * g, ∀ j : Fin m, WeightedCoeffBound p K Φ g α E.i₀
        ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
        (C (E.inverseExchangeDerivative ^ p ^ ((j : ℕ) + 1)) * η j)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A)
        (x : Fin s → WittVector p A), Y.coeff 0 = f y → (∀ i, (x i).coeff 0 = f (ξ i)) →
        (∀ j ≤ m, (Construction6.evalWittLift p K (fun o : Option (Fin s) => o.elim Y x) E.P).coeff j = 0) →
        ∀ j : Fin m, Y.coeff ((j : ℕ) + 1) =
          eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (η j) := by
  refine ⟨fun j => solutionCoeff p m E j, fun α hα j => ?_, fun A _ _ f Y x hY hx hP j =>
    coeff_succ_eq_eval_solutionCoeff E f Y x hY hx hP (j + 1) j.isLt j (Nat.lt_succ_self _)⟩
  rw [← mem_chart_filtration_iff]
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton (Construction6.WittChartPoly R s m) :=
      ⟨fun a b => by ext; exact Subsingleton.elim _ _⟩
    rw [Subsingleton.elim (C _ * _) 0]
    exact zero_mem _
  have : CharP (Construction6.WittChartPoly R s m) p := charP_of_injective_algebraMap' K p
  exact (mul_solutionCoeff_mem_filtration E hα (chart_filtration_monotone Φ m g α E.i₀) (C_mem_chart_filtration Φ m g α E.i₀)
    (X_mem_chart_filtration Φ m g α E.i₀) hg j j.isLt).1

end ArithBounds.WeightedMonomials
