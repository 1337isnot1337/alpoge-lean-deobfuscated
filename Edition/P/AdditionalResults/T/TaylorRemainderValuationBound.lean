/- Reading edition
Combines predecessor field derivations, denominator and filtration bounds, and truncated
Taylor transport to bound the valuation of some normalized coordinate remainder by δ²⁸.
-/

import Mathlib
import P.AdditionalResults.T.TruncatedTaylorTransportValuations
import P.AdditionalResults.L.LegendreTransportEntryVanishing
import P.AdditionalResults.C.CovariantFrameNonsingularity
import P.AdditionalResults.D.DerivationBoundsAtDiscreteValuations
import P.AdditionalResults.P.PolynomialCoefficientNormAndDegreeBounds
import P.AdditionalResults.P.ParameterDerivativeCoefficientBounds
import P.AdditionalResults.G.GenericCoordinateDescent

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.M.TaylorTransportBounds

open MvPolynomial CyclicIsogenyBounds CyclicIsogenyBounds.M CyclicIsogenyBounds.E CyclicIsogenyBounds.G IntermediateField CyclicIsogenyBounds.M.FormalTransport

noncomputable section

section ProductCompatibility
variable {ValuedField : Type} [Field ValuedField] [CharZero ValuedField] (z : ℕ) (η : Fin 10 → ValuedField)

theorem coord_mem_predecessor_field {j : Fin 10} (hj : j.val + 1 < z) : η j ∈ predecessorField z η :=
  IntermediateField.subset_adjoin _ _ ⟨j, hj, rfl⟩

theorem deriv_zero_on_predecessor_field (d : Derivation ℚ ValuedField ValuedField)
    (hS : ∀ j : Fin 10, j.val + 1 < z → d (η j) = 0) : ∀ x ∈ predecessorField z η, d x = 0 := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨j, hj, rfl⟩ := hx; exact hS j hj
  | algebraMap c => exact d.map_algebraMap c
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | inv x _ hx => rw [Derivation.leibniz_inv, hx, smul_zero]
  | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]

theorem deriv_mem_predecessor_field (d : Derivation ℚ ValuedField ValuedField)
    (hS : ∀ j : Fin 10, j.val + 1 < z → d (η j) ∈ predecessorField z η) : ∀ x ∈ predecessorField z η, d x ∈ predecessorField z η := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨j, hj, rfl⟩ := hx; exact hS j hj
  | algebraMap c => rw [d.map_algebraMap]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x hx' hx =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx') 2)) hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

theorem exists_predecessor_field_derivation (d : Derivation ℚ ValuedField ValuedField) (hk : ∀ x ∈ predecessorField z η, d x = 0) :
    ∃ hInvol : Derivation (predecessorField z η) ValuedField ValuedField, ⇑hInvol = ⇑d := by
  let L : ValuedField →ₗ[predecessorField z η] ValuedField :=
    { toFun := d
      map_add' := d.map_add
      map_smul' := fun c x => by
        rw [Algebra.smul_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul, RingHom.id_apply,
          Algebra.smul_def]
        have : d (algebraMap (predecessorField z η) ValuedField c) = 0 := hk _ c.2
        rw [this, mul_zero, add_zero] }
  exact ⟨Derivation.mk' L fun a b => d.leibniz a b, rfl⟩

theorem preserves_polynomial_subring (w : Fin 10) (d : Derivation ℚ ValuedField ValuedField) (hk : ∀ x ∈ predecessorField z η, d x ∈ predecessorField z η)
    (hσ : d (η w) ∈ predecessorField z η) : PreservesPolynomialSubring (κ := predecessorField z η) (η w) (d.restrictScalars ℤ) := by
  intro p
  refine ⟨∑ j ∈ Finset.range (p.natDegree + 1),
    (Polynomial.C ⟨d (p.coeff j), hk _ (p.coeff j).2⟩ * Polynomial.X ^ j +
      Polynomial.C (p.coeff j * (j : predecessorField z η) * ⟨d (η w), hσ⟩) * Polynomial.X ^ (j - 1)), ?_⟩
  rw [Polynomial.aeval_eq_sum_range, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Derivation.coe_restrictScalars, Algebra.smul_def, Derivation.leibniz, Derivation.leibniz_pow,
    map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, map_natCast,
    Algebra.algebraMap_self, RingHom.id_apply, IntermediateField.algebraMap_apply]
  rw [show (algebraMap ℕ ValuedField) j = (j : ValuedField) from rfl]
  ring

theorem adjoin_last_eq_base_field (w : Fin 10) (hw : w.val + 1 = z) :
    (IntermediateField.adjoin (predecessorField z η) {η w}).restrictScalars ℚ = baseField5 z η := by
  refine (IntermediateField.adjoin_adjoin_left ℚ (η '' {i : Fin 10 | i.val + 1 < z}) {η w}).trans ?_
  rw [baseField5]
  congr 1
  ext x
  simp only [Set.mem_union, Set.mem_image, Set.mem_setOf_eq, Set.mem_singleton_iff, lowerIndexSet]
  constructor
  · rintro (⟨j, hj, rfl⟩ | rfl)
    · exact ⟨j, by omega, rfl⟩
    · exact ⟨w, by omega, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    by_cases h : j.val + 1 < z
    · exact Or.inl ⟨j, h, rfl⟩
    · right; congr 1; ext; omega

omit [CharZero ValuedField] in
theorem deriv_valuation_bound_of_loss (nu : AddValuation ValuedField (WithTop ℤ)) (e : ℕ) (d : Derivation ℤ ValuedField ValuedField)
    (h : ∀ f : ValuedField, nu f ≤ nu (d f) + ((e : ℤ) : WithTop ℤ)) :
    ∀ (k : ℤ) (f : ValuedField), DominatesIterates nu k f → DominatesIterates nu (k - e) (d f) := by
  intro k f hf
  unfold DominatesIterates at *
  have h1 := le_trans hf (h f)
  cases hDf2 : nu (d f) with
  | top => exact le_top
  | coe b =>
    rw [hDf2, ← WithTop.coe_add] at h1
    have : k ≤ b + e := by exact_mod_cast h1
    exact_mod_cast (show k - e ≤ b by omega)

end ProductCompatibility

section Gen
variable {ValuedField : Type} [Field ValuedField] [CharZero ValuedField]

theorem succ_le_of_int_cast_lt {k : ℤ} {x : WithTop ℤ} (h : ((k : ℤ) : WithTop ℤ) < x) : ((k + 1 : ℤ) : WithTop ℤ) ≤ x := by
  cases x with
  | top => exact le_top
  | coe b => have : k < b := by exact_mod_cast h
             exact_mod_cast (show k + 1 ≤ b by omega)

theorem adapted_valuation_trivial_on_rat {z : ℕ} {η : Fin 10 → ValuedField} {σ : ValuedField} (nu : AddValuation ValuedField (WithTop ℤ)) (π : ValuedField)
    (hMem2 : IsAdaptedValuation (κ := predecessorField z η) σ nu π) : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ ValuedField c) = 0 := by
  intro c hc
  have := hMem2.1 (algebraMap ℚ (predecessorField z η) c) (by simpa using hc)
  rwa [← IsScalarTower.algebraMap_apply] at this

theorem etaNonneg {F : Type} [Field F] [CharZero F] {z δ : ℕ} {ξ : Fin 10 → F}
    {m : Fin 10 → MvPolynomial (Fin 10) ℤ} {η : Fin 10 → ValuedField} (hG : universalWittCertificateTransfer z δ ξ m η) (w : Fin 10)
    (hw : w.val + 1 = z) (nu : AddValuation ValuedField (WithTop ℤ)) (π : ValuedField)
    (hMem2 : IsAdaptedValuation (κ := predecessorField z η) (η w) nu π) (p : MvPolynomial (Fin 10) ℤ) :
    DominatesIterates nu 0 (aeval η p) := by
  have hQ := adapted_valuation_trivial_on_rat nu π hMem2
  have hs : ∀ x ∈ baseSubalgebra z η, 0 ≤ nu x := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      by_cases h : j.val + 1 < z
      · exact CyclicIsogenyBounds.G.DiscreteValuationEstimates.valuation_algebra_map_nonneg nu hMem2.1 ⟨η j, coord_mem_predecessor_field z η h⟩
      · have : j = w := Fin.ext (by simp [lowerIndexSet] at hj; omega)
        subst this; exact hMem2.2.1
    | algebraMap c => exact CyclicIsogenyBounds.G.DiscreteValuationEstimates.valuation_algebra_map_nonneg nu hQ c
    | add x y _ _ hx hy => exact le_trans (le_min hx hy) (nu.map_add x y)
    | mul x y _ _ hx hy => rw [nu.map_mul]; exact add_nonneg hx hy
  have hη : ∀ i, DominatesIterates nu 0 (η i) := fun i => by
    simpa [DominatesIterates] using CyclicIsogenyBounds.G.DiscreteValuationEstimates.valuation_nonneg_of_integral nu (baseSubalgebra z η) hs (hG.2.2.1 i)
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, show algebraMap ℤ ValuedField a = algebraMap ℚ ValuedField (a : ℚ) by simp]
    exact valuation_rat_nonneg nu hQ _
  | add p q hp hq => rw [map_add]; exact bounded_add8 nu hp hq
  | mul_X p n hp => rw [map_mul, aeval_X]; simpa using bounded_mul67 nu hp (hη n)

theorem transfer {F : Type} [Field F] [CharZero F] {z δ : ℕ} {ξ : Fin 10 → F}
    {m : Fin 10 → MvPolynomial (Fin 10) ℤ} {η : Fin 10 → ValuedField} (hG : universalWittCertificateTransfer z δ ξ m η)
    (G : MvPolynomial (Fin 10) ℤ) (h : aeval η G = 0) : aeval ξ G = 0 := by
  have := hG.2.2.2.2.2.2 (map (algebraMap ℤ ℚ) G)
  rw [aeval_map_algebraMap, aeval_map_algebraMap] at this
  exact this h

theorem map_D_comm (p : FiveVarPoly ℤ) : map (algebraMap ℤ ℚ) (D ℤ p) = D ℚ (map (algebraMap ℤ ℚ) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h1 : D ℤ (C a : FiveVarPoly ℤ) = 0 := by
      rw [show (C a : FiveVarPoly ℤ) = algebraMap ℤ (FiveVarPoly ℤ) a from rfl, Derivation.map_algebraMap]
    have h2 : D ℚ (C (algebraMap ℤ ℚ a) : FiveVarPoly ℚ) = 0 := by
      rw [show (C (algebraMap ℤ ℚ a) : FiveVarPoly ℚ) = algebraMap ℚ (FiveVarPoly ℚ) (algebraMap ℤ ℚ a) from rfl,
        Derivation.map_algebraMap]
    rw [h1, map_zero, map_C, h2]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p n hp =>
    have hX : map (algebraMap ℤ ℚ) (D ℤ (X n)) = D ℚ (X n) := by
      fin_cases n <;> simp [D_X]
    rw [Derivation.leibniz, map_add, map_mul, map_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul, hX, hp, map_X]

theorem aeval_iterate_D_X_int_eq_rat (y : Fin 5 → ValuedField) (j : ℕ) (i : Fin 5) :
    aeval y ((D ℤ)^[j] (X i)) = aeval y ((D ℚ)^[j] (X i)) := by
  have : ∀ p : FiveVarPoly ℤ, map (algebraMap ℤ ℚ) ((D ℤ)^[j] p) = (D ℚ)^[j] (map (algebraMap ℤ ℚ) p) := by
    induction j with
    | zero => intro p; rfl
    | succ j ih => intro p; rw [Function.iterate_succ_apply', map_D_comm, ih, Function.iterate_succ_apply']
  rw [← aeval_map_algebraMap ℚ, this, map_X]

theorem eval_auxPoly (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → ValuedField) (μ : ℕ) (i : Fin 5) :
    aeval η (bind₁ lam (taylorPoly μ i)) / (μ.factorial : ValuedField) =
      secondBlockPoint lam η i - ev (selectedMultiplicity lam η) (firstCoordGap lam η) μ (formalTaylorSeries (X i)) := by
  have hf : (μ.factorial : ValuedField) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_eq_iff hf]
  simp only [taylorPoly, ev, formalTaylorSeries, map_sub, map_mul, map_sum, map_pow, map_natCast, secondBlockVariable, coordinateVariable,
    bind₁_X_right, PowerSeries.coeff_mk, map_smul, aeval_bind₁, aeval_X, secondBlockPoint, selectedMultiplicity, firstCoordGap]
  rw [sub_mul, Finset.sum_mul]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j.factorial ∣ μ.factorial :=
      Nat.factorial_dvd_factorial (by simpa [Nat.lt_succ_iff] using hj)
    have hVarMem : (j.factorial : ValuedField) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [Nat.cast_div hj' hVarMem, aeval_iterate_D_X_int_eq_rat, Algebra.smul_def, map_inv₀, map_natCast]
    field_simp
    rw [mul_comm]; rfl

theorem derivation_aeval_int_chain_rule (d : Derivation ℚ ValuedField ValuedField) (η : Fin 10 → ValuedField) (p : MvPolynomial (Fin 10) ℤ) :
    d (aeval η p) = ∑ j, aeval η (pderiv j p) * d (η j) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, show algebraMap ℤ ValuedField a = algebraMap ℚ ValuedField (a : ℚ) by simp, d.map_algebraMap]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul]
    simp only [Derivation.leibniz, pderiv_X, map_add, map_mul, smul_eq_mul, aeval_X, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_eq_single n]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · exact Finset.sum_congr rfl fun j _ => by ring

end Gen

section Main
open CyclicIsogenyBounds.M.DecompositionBounds

theorem remainder_bound_of_filtration_bounds (hEInput2 : CyclicIsogenyBounds.E.DerivationDenominatorBound) (hEAux12 : CyclicIsogenyBounds.E.FiltrationClosedUnderDerivations) (hEConclusion : CyclicIsogenyBounds.E.FiltrationValuationBound) (hMInput : CyclicIsogenyBounds.M.DecompositionCoeffsInFirstFiltration) :
    CyclicIsogenyBounds.M.keyEstimate := by
  intro F _ _ y q hyEq3 hQParam hCeilLtSize z δ ξ lam mu m hδ hz hSt ValuedField _ _ η d hG3 hr0 hDual w hw hdAux i hi n n'
    hn hn' hnNonneg nu π hMem2 hNuLe13
  by_contra H
  push_neg at H
  set Y := selectedMultiplicity lam η with hYBound7
  set Q := secondBlockPoint lam η with hQAux
  have hQ := adapted_valuation_trivial_on_rat nu π hMem2
  have hO := etaNonneg hG3 w hw nu π hMem2
  have hy : ∀ j, DominatesIterates nu 0 (Y j) := fun j => hO _
  have hq : ∀ j, DominatesIterates nu 0 (Q j) := fun j => hO _
  have hr : ∀ Z : Fin 5 → ValuedField, aeval Z (hrZeroCond ℤ) = 0 → 2 * Z 0 * (Z 0 - 1) * Z 1 = 1 := by
    intro Z h; simp [hrZeroCond, lambdaVar, aVar] at h; linear_combination h
  have hDistLe := hr Y hr0.1
  have hrq := hr Q hr0.2
  have hNonzero : ∀ Z : Fin 5 → ValuedField, 2 * Z 0 * (Z 0 - 1) * Z 1 = 1 → Z 0 ≠ 0 ∧ Z 0 ≠ 1 := by
    intro Z hDataZ
    exact ⟨fun h => by rw [h] at hDataZ; simp at hDataZ, fun h => by rw [h] at hDataZ; simp at hDataZ⟩
  have ht : DominatesIterates nu 1 (Q 0 - Y 0) := by
    have h0 : ((0 : ℤ) : WithTop ℤ) < nu (Q 0 - Y 0) := hNuLe13
    have := succ_le_of_int_cast_lt h0
    simpa [DominatesIterates] using this
  have hg : ∀ j ∈ ({2, 3, 4} : Finset (Fin 5)),
      DominatesIterates nu ((finalDegreeBound δ : ℕ) + 1) (ev Y (Q 0 - Y 0) (finalDegreeBound δ) (formalTaylorSeries (X j)) - Q j) := by
    intro j hj
    have h1 := H j hj
    rw [eval_auxPoly] at h1
    have h3 := bounded_neg7 nu (succ_le_of_int_cast_lt (k := ((finalDegreeBound δ : ℕ) : ℤ)) (by exact_mod_cast h1))
    rw [neg_sub] at h3
    exact h3
  have hwz : w.val < z := by omega
  have hWeightAux2 : ∀ x ∈ predecessorField z η, d w x = 0 := deriv_zero_on_predecessor_field z η (d w) fun j hj => by
    rw [hDual w hwz j (by omega), if_neg (fun h => by subst h; omega)]
  obtain ⟨hInvol, hDegreeLe⟩ := exists_predecessor_field_derivation z η (d w) hWeightAux2
  have hσ1 : d w (η w) = 1 := by rw [hDual w hwz w hwz, if_pos rfl]
  have hStepError : Transcendental (predecessorField z η) (η w) :=
    CyclicIsogenyBounds.M.LegendreTransportValuations.transcendental_of_deriv_ne_zero hInvol (by rw [hDegreeLe, hσ1]; exact one_ne_zero)
  have hEqOn := adjoin_last_eq_base_field z η w hw
  have hfin : FiniteDimensional (IntermediateField.adjoin (predecessorField z η) {η w}) ValuedField := by
    have h := hG3.2.2.2.2.1; rw [← hEqOn] at h; exact h
  have hrank : Module.finrank (IntermediateField.adjoin (predecessorField z η) {η w}) ValuedField ≤ rho2 δ := by
    have h := hG3.2.2.2.2.2.1; rw [← hEqOn] at h; exact h
  set e := Module.finrank (IntermediateField.adjoin (predecessorField z η) {η w}) ValuedField
  have hBounded3 : ∀ j : Fin 10, j.val < z → ∀ (k : ℤ) (f : ValuedField), DominatesIterates nu k f → DominatesIterates nu (k - e) (d j f) := by
    intro j hj
    have hgen : ∀ l : Fin 10, l.val + 1 < z → d j (η l) ∈ predecessorField z η := fun l hl => by
      rw [hDual j hj l (by omega)]; split_ifs
      · exact one_mem _
      · exact zero_mem _
    have hσ : d j (η w) ∈ predecessorField z η := by
      rw [hDual j hj w hwz]; split_ifs
      · exact one_mem _
      · exact zero_mem _
    exact deriv_valuation_bound_of_loss nu e ((d j).restrictScalars ℤ)
      (CyclicIsogenyBounds.G.derivation_valuation_loss_bound (predecessorField z η) ValuedField (η w) hStepError hfin nu π hMem2 _
        (preserves_polynomial_subring z η w (d j) (deriv_mem_predecessor_field z η (d j) hgen) hσ))
  have hBoundD : ∀ (Z : Fin 5 → F) (selectionMatrix : Fin 5 → Fin 10), (∀ j, aeval ξ (lam (selectionMatrix j)) = Z j) →
      aeval Z (HasSecondDerivAtZero ℤ) ≠ 0 → aeval η (bind₁ (fun j => lam (selectionMatrix j)) (HasSecondDerivAtZero ℤ)) ≠ 0 := by
    intro Z selectionMatrix hDataZ hNeZero h0
    apply hNeZero
    have := transfer hG3 _ h0
    rw [aeval_bind₁] at this
    have hf : (fun j => aeval ξ (lam (selectionMatrix j))) = Z := funext hDataZ
    rwa [hf] at this
  have hEvalLamY : ∀ j, aeval ξ (lam (Fin.castAdd 5 j)) = y j := fun j => by rw [hSt.2.2.1]; exact Fin.append_left y q j
  have hLowerBound12 : ∀ j, aeval ξ (lam (Fin.natAdd 5 j)) = q j := fun j => by
    rw [hSt.2.2.1]; exact Fin.append_right y q j
  have hBindYNeZero := hBoundD y (Fin.castAdd 5) hEvalLamY hyEq3.2
  have hBindQNeZero := hBoundD q (Fin.natAdd 5) hLowerBound12 hQParam.2
  have hEvalYNeZero : aeval Y (HasSecondDerivAtZero ℤ) ≠ 0 := by rw [aeval_bind₁] at hBindYNeZero; exact hBindYNeZero
  have hEvalQNeZero : aeval Q (HasSecondDerivAtZero ℤ) ≠ 0 := by rw [aeval_bind₁] at hBindQNeZero; exact hBindQNeZero
  have htne : Q 0 - Y 0 ≠ 0 := by
    intro h0; apply hCeilLtSize
    have := transfer hG3 (lam (Fin.natAdd 5 (0 : Fin 5)) - lam (Fin.castAdd 5 (0 : Fin 5))) (by rw [map_sub]; exact h0)
    rw [map_sub, hEvalLamY, hLowerBound12] at this; exact this
  have hΔ : aeval η (jacobianProduct z m) ≠ 0 := by
    intro h0
    have := transfer hG3 _ h0
    simp only [jacobianProduct, map_prod] at this
    obtain ⟨j, hj, hj0⟩ := Finset.prod_eq_zero_iff.1 this
    exact (hSt.2.2.2.2 j (by simpa [upperIndices] using hj)).2 hj0
  have huu2 : upperUnit z lam m η ≠ 0 := mul_ne_zero (mul_ne_zero hΔ hEvalYNeZero) hEvalQNeZero
  obtain ⟨coordGrading, hnl, -⟩ := CyclicIsogenyBounds.M.exists_unique_decomposition ValuedField (d w) Y hEvalYNeZero
  have hC := hEAux12 F ValuedField z δ ξ lam mu m η (by omega) hSt.2.1 hSt.2.2.2.1 hG3 huu2
  have exists_add_error_residue_square : ∀ k φ ψ, φ ∈ Frame2 z δ lam m η k → ψ ∈ Frame2 z δ lam m η k → φ + ψ ∈ Frame2 z δ lam m η k :=
    fun k φ ψ h1 h2 => ((hC.1 k).2 φ ψ h1 h2).1
  have hNegMem : ∀ k φ, φ ∈ Frame2 z δ lam m η k → -φ ∈ Frame2 z δ lam m η k :=
    fun k φ h => ((hC.1 k).2 φ φ h h).2
  have finite_of_comp : ∀ k φ ψ, φ ∈ Frame2 z δ lam m η k → ψ ∈ Frame2 z δ lam m η k → φ - ψ ∈ Frame2 z δ lam m η k :=
    fun k φ ψ h1 h2 => by rw [sub_eq_add_neg]; exact exists_add_error_residue_square k _ _ h1 (hNegMem k _ h2)
  have hZeroMem6 : ∀ k, (0 : ValuedField) ∈ Frame2 z δ lam m η k := fun k => (hC.1 k).1
  have span_mono2 : ∀ k k' φ, k ≤ k' → φ ∈ Frame2 z δ lam m η k → φ ∈ Frame2 z δ lam m η k' :=
    fun k k' φ h hφ => hC.2.2.1 k k' h hφ
  have mul_mem_monomialSpan_add : ∀ k k' k'' φ ψ, φ ∈ Frame2 z δ lam m η k → ψ ∈ Frame2 z δ lam m η k' → k + k' ≤ k'' →
      φ * ψ ∈ Frame2 z δ lam m η k'' := fun k k' k'' φ ψ h1 h2 h3 => span_mono2 _ _ _ h3 (hC.2.1 k k' φ ψ h1 h2)
  have hDerivMem5 : ∀ k φ, φ ∈ Frame2 z δ lam m η k → hInvol φ ∈ Frame2 z δ lam m η (k + 2) := fun k φ h => by
    rw [hDegreeLe]; exact hC.2.2.2 (d w) w hwz (hDual w hwz) k φ h
  have hRatMem : ∀ (c : ℚ) k, algebraMap ℚ ValuedField c ∈ Frame2 z δ lam m η k := fun c k =>
    span_mono2 0 k _ (Nat.zero_le _) ⟨C c, by simp, by simp⟩
  have hOneLeLam : ∀ j, (lam j).totalDegree ≤ 1 := fun j => (hSt.2.1.1 j).1.totalDegree_le
  have hDegreeThree : (HasSecondDerivAtZero ℤ).totalDegree ≤ 3 := by
    unfold HasSecondDerivAtZero qVar rVar; exact le_trans (sub_error_mem_two_mul (derivation_pow 3 (partialX _)) (derivation_pow 2 (partialX _))) (by norm_num)
  have hTotalDeg : (jacobianProduct z m).totalDegree ≤ 10 * δ := by
    refine (totalDegree_finsetProd _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun j hj =>
      ((CyclicIsogenyBounds.E.DegreeBounds5.total_degree_pderiv_le j (m j)).trans (Nat.sub_le _ _)).trans
        (hSt.2.2.2.1 j (by simpa [upperIndices] using hj)).2.1) ?_
    rw [Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (by simp))
  have hby : (bind₁ (fun j => lam (Fin.castAdd 5 j)) (HasSecondDerivAtZero ℤ)).totalDegree ≤ 3 :=
    (total_degree_bind_linear_le2 _ (fun j => hOneLeLam _) _).trans hDegreeThree
  have hbq : (bind₁ (fun j => lam (Fin.natAdd 5 j)) (HasSecondDerivAtZero ℤ)).totalDegree ≤ 3 :=
    (total_degree_bind_linear_le2 _ (fun j => hOneLeLam _) _).trans hDegreeThree
  set productPoly := jacobianProduct z m * bind₁ (fun j => lam (Fin.castAdd 5 j)) (HasSecondDerivAtZero ℤ) *
    bind₁ (fun j => lam (Fin.natAdd 5 j)) (HasSecondDerivAtZero ℤ) with evalFormula
  have hProductEval : aeval η productPoly = upperUnit z lam m η := by
    simp only [evalFormula, map_mul, aeval_bind₁, upperUnit]; rfl
  have hProductDegree : productPoly.totalDegree ≤ 10 * δ + 6 := (mul_error_mem_two_mul (mul_error_mem_two_mul hTotalDeg hby) hbq).trans (by omega)
  have fint : ∀ p : MvPolynomial (Fin 10) ℤ, p.totalDegree ≤ 19 * δ → aeval η p ∈ Frame2 z δ lam m η 1 := by
    intro p hp
    refine ⟨map (algebraMap ℤ ℚ) (p * productPoly), (deg_map_le_of_scaled_inverse _ _).trans ((mul_error_mem_two_mul hp hProductDegree).trans (by omega)), ?_⟩
    rw [aeval_map_algebraMap, map_mul, hProductEval, pow_one, mul_div_assoc, div_self huu2, mul_one]
  have hYBound : Y 1 ∈ Frame2 z δ lam m η 1 := fint _ ((hOneLeLam _).trans (by omega))
  have hQLower : Q 1 ∈ Frame2 z δ lam m η 1 := fint _ ((hOneLeLam _).trans (by omega))
  have htLower : Q 0 - Y 0 ∈ Frame2 z δ lam m η 1 := by
    have := fint (lam (Fin.natAdd 5 (0 : Fin 5)) - lam (Fin.castAdd 5 (0 : Fin 5))) ((sub_error_mem_two_mul (hOneLeLam _) (hOneLeLam _)).trans (by omega))
    rwa [map_sub] at this
  have hEvalQMem : aeval Q (HasSecondDerivAtZero ℤ) ∈ Frame2 z δ lam m η 1 := by
    have := fint _ (hbq.trans (by omega)); rwa [aeval_bind₁] at this
  choose G hG using hEInput2 F ValuedField z δ ξ m η (d w) w (by omega) hSt.2.2.2.1 hG3 hΔ hwz (hDual w hwz)
  have hLinearMem : ∀ p : MvPolynomial (Fin 10) ℤ, p.totalDegree ≤ 1 → hInvol (aeval η p) ∈ Frame2 z δ lam m η 1 := by
    intro p hp
    refine ⟨(∑ j, map (algebraMap ℤ ℚ) (pderiv j p) * G j) *
      map (algebraMap ℤ ℚ) (bind₁ (fun j => lam (Fin.castAdd 5 j)) (HasSecondDerivAtZero ℤ) *
        bind₁ (fun j => lam (Fin.natAdd 5 j)) (HasSecondDerivAtZero ℤ)), ?_, ?_⟩
    · refine (mul_error_mem_two_mul ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ =>
        mul_error_mem_two_mul ((deg_map_le_of_scaled_inverse _ _).trans ((CyclicIsogenyBounds.E.DegreeBounds5.total_degree_pderiv_le j p).trans (Nat.sub_le _ _)))
          (hG j).1)) ((deg_map_le_of_scaled_inverse _ _).trans (mul_error_mem_two_mul hby hbq))).trans ?_
      nlinarith
    · rw [pow_one, eq_div_iff huu2, ← hProductEval, hDegreeLe, derivation_aeval_int_chain_rule]
      simp only [evalFormula, map_mul, map_sum, aeval_map_algebraMap, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← (hG j).2]; ring
  have hDerivYMem : hInvol (Y 0) ∈ Frame2 z δ lam m η 1 := hLinearMem _ (hOneLeLam _)
  have hQZeroMem : hInvol (Q 0) ∈ Frame2 z δ lam m η 1 := hLinearMem _ (hOneLeLam _)
  have hBK : ∀ Z : Fin 5 → ValuedField, 2 * Z 0 * (Z 0 - 1) * Z 1 = 1 → Z 1 ∈ Frame2 z δ lam m η 1 →
      ∀ a b, legendreConnectionMatrix (Z 0) a b ∈ Frame2 z δ lam m η 1 := by
    intro Z hDataZ hEntryMem a b
    rw [← aeval_connection_eq_legendre nu hQ hDataZ]
    have hc : Z 1 * Z 0 * (Z 0 - 1) = 1 / 2 := by linear_combination hDataZ / 2
    have h2 : (2 : ValuedField) ∈ Frame2 z δ lam m η 0 := by simpa using hRatMem 2 0
    have hh : (2⁻¹ : ValuedField) ∈ Frame2 z δ lam m η 1 := by simpa using hRatMem 2⁻¹ 1
    have h1 : (1 : ValuedField) ∈ Frame2 z δ lam m η 1 := by simpa using hRatMem 1 1
    fin_cases a <;> fin_cases b <;> simp [polynomialConnectionMatrix, connectionMatrix, aVar, hFixedCone, lambdaVar, hc] <;>
      (first | exact hZeroMem6 1 | exact hEntryMem | exact hNegMem 1 _ hh | exact hNegMem 1 _ h1 |
        exact mul_mem_monomialSpan_add 0 1 1 _ _ h2 hEntryMem (by norm_num))
  have hBoundY := hBK Y hDistLe hYBound
  have hBoundQ := hBK Q hrq hQLower
  have hnab : ∀ Z : Fin 5 → ValuedField, (∀ a b, legendreConnectionMatrix (Z 0) a b ∈ Frame2 z δ lam m η 1) → hInvol (Z 0) ∈ Frame2 z δ lam m η 1 →
      ∀ k (v : Fin 3 → ValuedField), (∀ r, v r ∈ Frame2 z δ lam m η k) → ∀ r, delta5 hInvol (Z 0) v r ∈ Frame2 z δ lam m η (k + 2) := by
    intro Z hB hEntryMem2 k v hVecMem r
    simp only [delta5, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    refine finite_of_comp _ _ _ (hDerivMem5 k _ (hVecMem r)) (mul_mem_monomialSpan_add 1 (k + 1) _ _ _ hEntryMem2 (exists_add_error_residue_square _ _ _ (exists_add_error_residue_square _ _ _
      (mul_mem_monomialSpan_add 1 k _ _ _ (hB r 0) (hVecMem 0) (by omega)) (mul_mem_monomialSpan_add 1 k _ _ _ (hB r 1) (hVecMem 1) (by omega)))
      (mul_mem_monomialSpan_add 1 k _ _ _ (hB r 2) (hVecMem 2) (by omega))) (by omega))
  have hMatrixDetMem : ∀ (M : Matrix (Fin 3) (Fin 3) ValuedField) (hK6 k1_2 k2 : ℕ), (∀ a, M a 0 ∈ Frame2 z δ lam m η hK6) →
      (∀ a, M a 1 ∈ Frame2 z δ lam m η k1_2) → (∀ a, M a 2 ∈ Frame2 z δ lam m η k2) →
      M.det ∈ Frame2 z δ lam m η (hK6 + k1_2 + k2) := by
    intro M hK6 k1_2 k2 h0 h1 h2
    have hMulMem : ∀ (x y u : ValuedField) (haAux7 hFirstCoord2 hcAux7 : ℕ), x ∈ Frame2 z δ lam m η haAux7 → y ∈ Frame2 z δ lam m η hFirstCoord2 →
        u ∈ Frame2 z δ lam m η hcAux7 → haAux7 + hFirstCoord2 + hcAux7 = hK6 + k1_2 + k2 → x * y * u ∈ Frame2 z δ lam m η (hK6 + k1_2 + k2) :=
      fun x y u haAux7 hFirstCoord2 hcAux7 hx hy hu he => mul_mem_monomialSpan_add (haAux7 + hFirstCoord2) hcAux7 _ _ _ (mul_mem_monomialSpan_add haAux7 hFirstCoord2 _ _ _ hx hy le_rfl) hu (by omega)
    rw [Matrix.det_fin_three]
    refine finite_of_comp _ _ _ (exists_add_error_residue_square _ _ _ (exists_add_error_residue_square _ _ _ (finite_of_comp _ _ _ (finite_of_comp _ _ _ ?_ ?_) ?_) ?_) ?_) ?_
    · exact hMulMem _ _ _ hK6 k1_2 k2 (h0 0) (h1 1) (h2 2) rfl
    · exact hMulMem _ _ _ hK6 k2 k1_2 (h0 0) (h2 1) (h1 2) (by omega)
    · exact hMulMem _ _ _ k1_2 hK6 k2 (h1 0) (h0 1) (h2 2) (by omega)
    · exact hMulMem _ _ _ k1_2 k2 hK6 (h1 0) (h2 1) (h0 2) (by omega)
    · exact hMulMem _ _ _ k2 hK6 k1_2 (h2 0) (h0 1) (h1 2) (by omega)
    · exact hMulMem _ _ _ k2 k1_2 hK6 (h2 0) (h1 1) (h0 2) (by omega)
  have hComponentBound := hMInput F (jInvariantFromQR y q) z δ ξ lam mu m ValuedField η (d i) i hδ hSt hG3 huu2 hi (hDual i hi)
  have hnMem2 : ∀ r, n r ∈ Frame2 z δ lam m η 1 := hComponentBound.1 n hn
  have hnPrimeMem : ∀ r, n' r ∈ Frame2 z δ lam m η 1 := hComponentBound.2 n' hn'
  have c1 := hnab Y hBoundY hDerivYMem 1 n hnMem2
  have c2 := hnab Y hBoundY hDerivYMem _ _ c1
  have hNondegY := hnab Y hBoundY hDerivYMem _ _ c2
  have hNondegQ := hnab Q hBoundQ hQZeroMem 1 n' hnPrimeMem
  have hNondegIter := hnab Q hBoundQ hQZeroMem _ _ hNondegQ
  have hNondegNext := hnab Q hBoundQ hQZeroMem _ _ hNondegIter
  have hDetYMem : (covariantDerivativeMatrix hInvol (Y 0) n).det ∈ Frame2 z δ lam m η 9 :=
    hMatrixDetMem _ 1 3 5 (fun a => by simpa [covariantDerivativeMatrix] using hnMem2 a) (fun a => by simpa [covariantDerivativeMatrix] using c1 a)
      (fun a => by simpa [covariantDerivativeMatrix] using c2 a)
  have hDetSmulSub : ∀ r, ((covariantDerivativeMatrix hInvol (Y 0) n).det • delta5 hInvol (Q 0) (delta5 hInvol (Q 0) (delta5 hInvol (Q 0) n')) -
      (covariantDerivativeMatrix hInvol (Q 0) n').mulVec ((covariantDerivativeMatrix hInvol (Y 0) n).adjugate.mulVec
        (delta5 hInvol (Y 0) (delta5 hInvol (Y 0) (delta5 hInvol (Y 0) n))))) r ∈ Frame2 z δ lam m η 16 := by
    intro r
    rw [← Matrix.cramer_eq_adjugate_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.cramer_apply]
    refine finite_of_comp _ _ _ (mul_mem_monomialSpan_add 9 7 _ _ _ hDetYMem (hNondegNext r) le_rfl) (exists_add_error_residue_square _ _ _ (exists_add_error_residue_square _ _ _ ?_ ?_) ?_)
    · refine mul_mem_monomialSpan_add 1 15 _ _ _ (by simpa [covariantDerivativeMatrix] using hnPrimeMem r) (hMatrixDetMem _ 7 3 5 ?_ ?_ ?_) le_rfl <;>
        intro a <;> simp [Matrix.updateCol_apply, covariantDerivativeMatrix] <;> first | exact hNondegY a | exact c1 a | exact c2 a
    · refine mul_mem_monomialSpan_add 3 13 _ _ _ (by simpa [covariantDerivativeMatrix] using hNondegQ r) (hMatrixDetMem _ 1 7 5 ?_ ?_ ?_) le_rfl <;>
        intro a <;> simp [Matrix.updateCol_apply, covariantDerivativeMatrix] <;> first | exact hNondegY a | exact hnMem2 a | exact c2 a
    · refine mul_mem_monomialSpan_add 5 11 _ _ _ (by simpa [covariantDerivativeMatrix] using hNondegIter r) (hMatrixDetMem _ 1 3 7 ?_ ?_ ?_) le_rfl <;>
        intro a <;> simp [Matrix.updateCol_apply, covariantDerivativeMatrix] <;> first | exact hNondegY a | exact hnMem2 a | exact c1 a
  have hε := hEConclusion F ValuedField z δ ξ lam mu m η w hw hδ hSt.2.1 hSt.2.2.2.1 hG3 huu2 nu π hMem2
  have hNonzeroBound : ∀ φ (k : ℕ), φ ∈ Frame2 z δ lam m η k → k ≤ 20 → φ ≠ 0 →
      ((-(valuationBound δ : ℤ) : ℤ) : WithTop ℤ) ≤ nu φ ∧ nu φ ≤ (((valuationBound δ : ℕ) : ℤ) : WithTop ℤ) :=
    fun φ k h hk hNonzero => hε φ (span_mono2 k 20 φ hk h) hNonzero
  have hnb : ∀ r, DominatesIterates nu (-((valuationBound δ : ℕ) : ℤ)) (n r) := by
    intro r
    by_cases h0 : n r = 0
    · rw [h0]; exact bounded_zero8 nu _
    · exact (hNonzeroBound _ 1 (hnMem2 r) (by norm_num) h0).1
  have hGoodY : ProductCompatibility (η w) hInvol (Y 0) := ⟨hStepError, hfin, by rw [hDegreeLe]; exact hdAux, (hNonzero Y hDistLe).1, (hNonzero Y hDistLe).2⟩
  have hModelApply := CyclicIsogenyBounds.M.covariant_frame_det_ne_zero (predecessorField z η) ValuedField (η w) hInvol (Y 0) hGoodY n hnNonneg
  have hEvalQCast : aeval Q (HasSecondDerivAtZero ℚ) = aeval Q (HasSecondDerivAtZero ℤ) := by simp [HasSecondDerivAtZero, qVar, rVar]
  have hrk : e ≤ δ ^ 10 := hrank
  have hμ : δ ^ 28 = δ * δ ^ 27 := by ring
  have hDeltaPowLe : δ ^ 10 ≤ δ ^ 27 := Nat.pow_le_pow_right (by omega) (by norm_num)
  refine exists_exact_twisted_quadratics nu hQ hInvol π hMem2.2.2 hy hq ht hDistLe hrq (finalDegreeBound δ) ?_ hg (d i) (d w) hDegreeLe.symm e (valuationBound δ)
    (valuationBound δ) (valuationBound δ) (valuationBound δ) (valuationBound δ) (hBounded3 i hi) (hBounded3 w hwz) n n' coordGrading hn hn' hnl hnb ?_ ?_ hModelApply
    ?_ ?_ ?_ ?_
  · unfold finalDegreeBound; exact le_trans (by omega) (Nat.le_self_pow (by norm_num) δ)
  · rw [hEvalQCast]; exact_mod_cast (hNonzeroBound _ 1 hEvalQMem (by norm_num) hEvalQNeZero).2
  · exact_mod_cast (hNonzeroBound _ 1 htLower (by norm_num) htne).2
  · exact_mod_cast (hNonzeroBound _ 9 hDetYMem (by norm_num) hModelApply).2
  · intro r hrMem; exact_mod_cast (hNonzeroBound _ 16 (hDetSmulSub r) (by norm_num) hrMem).2
  · intro Ψ hΨ
    exact CyclicIsogenyBounds.M.transport_upper_right_eq_zero (predecessorField z η) ValuedField (η w) hInvol (Y 0) (Q 0) hGoodY (hNonzero Q hrq).1 (hNonzero Q hrq).2 Ψ hΨ
  · have hA : 1024 * δ ^ 27 ≤ δ ^ 28 := by rw [hμ]; exact Nat.mul_le_mul_right _ hδ
    have hp : 0 < δ ^ 27 := by positivity
    unfold finalDegreeBound valuationBound; linarith

end Main

end

end CyclicIsogenyBounds.M.TaylorTransportBounds
