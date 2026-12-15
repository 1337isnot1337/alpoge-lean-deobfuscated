import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.RingTheory.Polynomial.Radical
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MordellPlaneCurves.Basic
import MordellPlaneCurves.HouseBounds
import MordellPlaneCurves.IntegralModelHelpers1

/-!
# Integral Model Helpers (Part 2)

Reading edition of project 11:
- `P.M02640` (lines 10–264): discriminant/resultant cofactor construction
  `exists_derivDiv_and_discriminant_bound` via Sylvester adjugates
- `P.M79189` (lines 11–215): `exists_separable_radical_with_height_bound` constructing a
  separable integral radical `R` of `Δ` with Mahler-measure height bounds
- `P.M99487` (lines 9–271): `place_val_sub_eq_exp_neg_one` showing every place centered at
  `x = e` is unramified when the specialization at `e` is separable
- `P.M99614` (lines 10–174): `log_max_one_house_monicShiftedReciprocal_le` bounding the
  log-houses of all coefficients of `monicShiftedReciprocal δ e G₀`
- `P.M64744` (lines 17–245): `exists_integralModel_of_scaled_bivariate` assembling an
  `IntegralModel`, function field chart, and height transfer from a scaled integral bivariate
  polynomial `G₀`
-/

noncomputable section

namespace MordellPlaneCurvesReading

open NumberField Polynomial IntermediateField Module
open scoped WithZero

-- Project 11 · P.M02640 · lines 10–264
section DiscriminantCofactor

variable {K : Type} [Field K] [NumberField K]

private theorem polyHouseSum_zero : polyHouseSum (0 : (𝓞 K)[X][X]) = 0 := by
  simp [polyHouseSum]

private theorem polyHouseSum_one_le : polyHouseSum (1 : (𝓞 K)[X][X]) ≤ 1 := by
  simpa using polyHouseSum_pow_le (1 : (𝓞 K)[X][X]) 0

private theorem polyHouseSum_neg (P : (𝓞 K)[X][X]) : polyHouseSum (-P) = polyHouseSum P := by
  simp [polyHouseSum, house]

private theorem polyHouseSum_C_coeff_le (P : (𝓞 K)[X][X]) (i : ℕ) :
    polyHouseSum (C (P.coeff i)) ≤ polyHouseSum P := by
  rw [polyHouseSum_C]
  by_cases hi : i ∈ P.support
  · exact Finset.single_le_sum (f := fun k => ∑ j ∈ (P.coeff k).support,
        house (((P.coeff k).coeff j : 𝓞 K) : K))
      (fun k _ => Finset.sum_nonneg fun _ _ => house_nonneg _) hi
  · rw [notMem_support_iff.mp hi]
    simpa using polyHouseSum_nonneg P

private theorem polyHouseSum_C_prod_le {ι : Type*} (s : Finset ι) (f : ι → (𝓞 K)[X]) :
    polyHouseSum (C (∏ i ∈ s, f i)) ≤ ∏ i ∈ s, polyHouseSum (C (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polyHouseSum_one_le
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, map_mul]
    exact (polyHouseSum_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (polyHouseSum_nonneg _))

private theorem natDegree_and_polyHouseSum_det_le {n : ℕ} (M : Matrix (Fin n) (Fin n) (𝓞 K)[X])
    (d : ℕ) (H : ℝ) (hd : ∀ i j, (M i j).natDegree ≤ d)
    (hh : ∀ i j, polyHouseSum (C (M i j)) ≤ H) :
    M.det.natDegree ≤ n * d ∧ polyHouseSum (C M.det) ≤ (Nat.factorial n : ℝ) * H ^ n := by
  have hunit : ∀ (u : ℤˣ) (p : (𝓞 K)[X]), u • p = p ∨ u • p = -p := fun u p => by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  rw [Matrix.det_apply]
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_, ?_⟩
  · have hp : (∏ i, M (σ i) i).natDegree ≤ n * d :=
      (natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun i _ => hd (σ i) i).trans (by simp))
    rcases hunit (Equiv.Perm.sign σ) (∏ i, M (σ i) i) with h | h <;> rw [h]
    · exact hp
    · rwa [natDegree_neg]
  · rw [map_sum]
    refine (Finset.le_sum_of_subadditive polyHouseSum polyHouseSum_zero.le
      polyHouseSum_add_le _ _).trans ?_
    calc ∑ σ : Equiv.Perm (Fin n), polyHouseSum (C (Equiv.Perm.sign σ • ∏ i, M (σ i) i))
        ≤ ∑ _σ : Equiv.Perm (Fin n), H ^ n := Finset.sum_le_sum fun σ _ => by
          have hp : polyHouseSum (C (∏ i, M (σ i) i)) ≤ H ^ n :=
            (polyHouseSum_C_prod_le _ _).trans ((Finset.prod_le_prod₀
              (fun i _ => polyHouseSum_nonneg _) fun i _ => hh (σ i) i).trans (by simp))
          rcases hunit (Equiv.Perm.sign σ) (∏ i, M (σ i) i) with h | h <;> rw [h]
          · exact hp
          · rwa [map_neg, polyHouseSum_neg]
      _ = (Nat.factorial n : ℝ) * H ^ n := by simp [Fintype.card_perm]

private theorem factorial_mul_house_pow_le_exp (δ n : ℕ) (Λ : ℝ) (hδ : 1 ≤ δ) (hΛ : 0 ≤ Λ)
    (hn : n ≤ 2 * δ) :
    (Nat.factorial n : ℝ) * ((δ : ℝ) * ((δ : ℝ) ^ 2 + 1) ^ 2 * Real.exp Λ) ^ n ≤
      Real.exp ((δ + 2) ^ 3 * (Λ + 1)) := by
  have hδ1 : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  have he : 1 ≤ Real.exp Λ := Real.one_le_exp hΛ
  have hCube : 2 * (δ : ℝ) * (1 + 3 * (δ + 2)) ≤ ((δ : ℝ) + 2) ^ 3 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ δ) (sq_nonneg ((δ : ℝ) - 1)),
      sq_nonneg ((δ : ℝ) - 1)]
  have hTwoLe : 2 * (δ : ℝ) ≤ ((δ : ℝ) + 2) ^ 3 := by nlinarith
  have hQuadExp : (δ : ℝ) + 2 ≤ Real.exp (((δ : ℝ) + 2) / 2) := by
    have := Real.quadratic_le_exp_of_nonneg (x := ((δ : ℝ) + 2) / 2) (by positivity)
    nlinarith [sq_nonneg ((δ : ℝ))]
  have hPow6Exp : ((δ : ℝ) + 2) ^ 6 ≤ Real.exp (3 * ((δ : ℝ) + 2)) := by
    calc ((δ : ℝ) + 2) ^ 6 ≤ Real.exp (((δ : ℝ) + 2) / 2) ^ 6 :=
          pow_le_pow_left₀ (by positivity) hQuadExp 6
      _ = Real.exp (3 * ((δ : ℝ) + 2)) := by rw [← Real.exp_nat_mul]; ring_nf
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hq : 2 * (δ : ℝ) * ((δ : ℝ) * ((δ : ℝ) ^ 2 + 1) ^ 2) ≤ 2 * ((δ : ℝ) + 2) ^ 6 := by
    have a : (δ : ℝ) ^ 2 ≤ ((δ : ℝ) + 2) ^ 2 := by nlinarith
    have b : (δ : ℝ) ^ 2 + 1 ≤ ((δ : ℝ) + 2) ^ 2 := by nlinarith
    have c : (δ : ℝ) ^ 2 * ((δ : ℝ) ^ 2 + 1) ^ 2 ≤
        ((δ : ℝ) + 2) ^ 2 * (((δ : ℝ) + 2) ^ 2) ^ 2 := by
      gcongr
    nlinarith
  set A := (δ : ℝ) * ((δ : ℝ) ^ 2 + 1) ^ 2 * Real.exp Λ with hA
  have hA1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hδ1 (one_le_pow₀ (by nlinarith))) he
  have h2dA1 : 1 ≤ 2 * (δ : ℝ) * A := by nlinarith
  have h2dALe : 2 * (δ : ℝ) * A ≤ Real.exp (1 + 3 * ((δ : ℝ) + 2) + Λ) := by
    calc 2 * (δ : ℝ) * A = 2 * (δ : ℝ) * ((δ : ℝ) * ((δ : ℝ) ^ 2 + 1) ^ 2) * Real.exp Λ := by
          rw [hA]; ring
      _ ≤ 2 * ((δ : ℝ) + 2) ^ 6 * Real.exp Λ := by gcongr
      _ ≤ Real.exp 1 * Real.exp (3 * ((δ : ℝ) + 2)) * Real.exp Λ := by gcongr
      _ = Real.exp (1 + 3 * ((δ : ℝ) + 2) + Λ) := by rw [← Real.exp_add, ← Real.exp_add]
  have hfac : (Nat.factorial n : ℝ) ≤ (2 * (δ : ℝ)) ^ n := by
    calc (Nat.factorial n : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
      _ ≤ (2 * (δ : ℝ)) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hn) n
  calc (Nat.factorial n : ℝ) * A ^ n ≤ (2 * (δ : ℝ)) ^ n * A ^ n := by gcongr
    _ = (2 * (δ : ℝ) * A) ^ n := (mul_pow (2 * (δ : ℝ)) A n).symm
    _ ≤ (2 * (δ : ℝ) * A) ^ (2 * δ) := pow_le_pow_right₀ h2dA1 hn
    _ ≤ Real.exp (1 + 3 * ((δ : ℝ) + 2) + Λ) ^ (2 * δ) := pow_le_pow_left₀ (by linarith) h2dALe _
    _ = Real.exp (((2 * δ : ℕ) : ℝ) * (1 + 3 * ((δ : ℝ) + 2) + Λ)) := by rw [Real.exp_nat_mul]
    _ ≤ Real.exp ((δ + 2) ^ 3 * (Λ + 1)) := by
      rw [Real.exp_le_exp]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hTwoLe hΛ]

private theorem polyHeightBound_of_coeff_polyHouseSum_le {P : (𝓞 K)[X][X]} {n : ℕ} {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hdeg : P.natDegree ≤ n)
    (h : ∀ i, (P.coeff i).natDegree ≤ n ∧ polyHouseSum (C (P.coeff i)) ≤ Real.exp Λ) :
    polyHeightBound P n Λ := by
  refine ⟨hdeg, fun i => ⟨(h i).1, fun j => ?_⟩⟩
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  refine max_le (Real.one_le_exp hΛ) ?_
  have := house_coeff_le_polyHouseSum (C (P.coeff i)) 0 j
  rw [coeff_C_zero] at this
  exact this.trans (h i).2

/-- Given a monic polynomial `g` whose specialization to some field `L` is separable, construct
`B` and `Δ ≠ 0` satisfying `g ∣ B * derivative g - C Δ` with explicit `polyHeightBound`s. -/
theorem exists_derivDiv_and_discriminant_bound (g : (𝓞 K)[X][X]) (δ : ℕ) (Λ : ℝ) (hΛ : 0 ≤ Λ)
    (hgMonic : g.Monic) (hN : 1 ≤ g.natDegree) (hgDeg : g.natDegree ≤ δ)
    (hw : ∀ i, (g.coeff i).natDegree ≤ δ * (g.natDegree - i))
    (hsize : ∀ i j, Real.log (max 1 (house (((g.coeff i).coeff j : 𝓞 K) : K))) ≤ Λ)
    (hsep : ∃ (L : Type) (_ : Field L) (φ : (𝓞 K)[X] →+* L),
      Function.Injective φ ∧ (g.map φ).Separable) :
    ∃ (B : (𝓞 K)[X][X]) (Δ : (𝓞 K)[X]),
      g ∣ B * derivative g - C Δ ∧ Δ ≠ 0 ∧
      polyHeightBound B (2 * δ ^ 3) ((δ + 2) ^ 3 * (Λ + 1)) ∧
      polyHeightBound (C Δ) (2 * δ ^ 3) ((δ + 2) ^ 3 * (Λ + 1)) := by
  classical
  obtain ⟨L, _, φ, hinj, hsep⟩ := hsep
  set N := g.natDegree with hNdef
  have hδ : 1 ≤ δ := hN.trans hgDeg
  have hδ1 : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hg' : (derivative g).natDegree ≤ N - 1 := natDegree_derivative_le g
  have hn : N + (N - 1) ≤ 2 * δ := by omega
  have hδLeCube : δ ≤ δ ^ 3 := Nat.le_self_pow (by norm_num) δ
  have hnd : (N + (N - 1)) * δ ^ 2 ≤ 2 * δ ^ 3 := by
    calc (N + (N - 1)) * δ ^ 2 ≤ (2 * δ) * δ ^ 2 := Nat.mul_le_mul_right _ hn
      _ = 2 * δ ^ 3 := by ring
  have hΛOut : 0 ≤ ((δ : ℝ) + 2) ^ 3 * (Λ + 1) := by positivity
  have hcd : ∀ k, (g.coeff k).natDegree ≤ δ ^ 2 := fun k =>
    (hw k).trans (by rw [sq]; exact Nat.mul_le_mul_left δ ((Nat.sub_le N k).trans hgDeg))
  have hcd' : ∀ k, ((derivative g).coeff k).natDegree ≤ δ ^ 2 := fun k => by
    rw [coeff_derivative]
    refine (natDegree_mul_le).trans ?_
    rw [show ((k : (𝓞 K)[X]) + 1) = ((k + 1 : ℕ) : (𝓞 K)[X]) by push_cast; ring,
      natDegree_natCast, add_zero]
    exact hcd _
  set A := (δ : ℝ) * ((δ : ℝ) ^ 2 + 1) ^ 2 * Real.exp Λ with hA
  have hQ : 0 ≤ ((δ : ℝ) ^ 2 + 1) ^ 2 * Real.exp Λ := by positivity
  have hA1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hδ1 (one_le_pow₀ (by nlinarith))) (Real.one_le_exp hΛ)
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  have hgs : polyHouseSum g ≤ ((δ : ℝ) ^ 2 + 1) ^ 2 * Real.exp Λ := by
    have := polyHouseSum_le_of_polyHeightBound (P := g) (n := δ ^ 2) (Λ := Λ)
      ⟨hgDeg.trans (Nat.le_self_pow two_ne_zero δ), fun i => ⟨hcd i, fun j => hsize i j⟩⟩
    push_cast at this
    exact this
  have hgA : polyHouseSum g ≤ A := by
    rw [hA, mul_assoc]; nlinarith [mul_le_mul_of_nonneg_right hδ1 hQ]
  have hg'A : polyHouseSum (derivative g) ≤ A := by
    refine (polyHouseSum_derivative_le g).trans ?_
    rw [hA, mul_assoc]
    exact mul_le_mul (by exact_mod_cast hgDeg) hgs (polyHouseSum_nonneg g) (by positivity)
  set S := sylvester g (derivative g) N (N - 1) with hS
  have hZeroEntry : ((0 : (𝓞 K)[X])).natDegree ≤ δ ^ 2 ∧
      polyHouseSum (C (0 : (𝓞 K)[X])) ≤ A := by
    simp [polyHouseSum_zero, hA0]
  have hG : ∀ k, (g.coeff k).natDegree ≤ δ ^ 2 ∧ polyHouseSum (C (g.coeff k)) ≤ A := fun k =>
    ⟨hcd k, (polyHouseSum_C_coeff_le _ _).trans hgA⟩
  have hG' : ∀ k, ((derivative g).coeff k).natDegree ≤ δ ^ 2 ∧
      polyHouseSum (C ((derivative g).coeff k)) ≤ A :=
    fun k => ⟨hcd' k, (polyHouseSum_C_coeff_le _ _).trans hg'A⟩
  have hSBound : ∀ i j, (S i j).natDegree ≤ δ ^ 2 ∧ polyHouseSum (C (S i j)) ≤ A := by
    intro i j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [hS, sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      exacts [hG' _, hZeroEntry]
    · simp only [hS, sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      exacts [hG _, hZeroEntry]
  have hUpdateBound : ∀ (i j : Fin (N + (N - 1))) a b,
      ((S.updateRow j (Pi.single i 1)) a b).natDegree ≤ δ ^ 2 ∧
        polyHouseSum (C ((S.updateRow j (Pi.single i 1)) a b)) ≤ A := by
    intro i j a b
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · exact ⟨by simp, by rw [map_one]; exact polyHouseSum_one_le.trans hA1⟩
      · exact hZeroEntry
    · exact hSBound a b
  have hadj : ∀ i j, (S.adjugate i j).natDegree ≤ 2 * δ ^ 3 ∧
      polyHouseSum (C (S.adjugate i j)) ≤ Real.exp (((δ : ℝ) + 2) ^ 3 * (Λ + 1)) := by
    intro i j
    rw [Matrix.adjugate_apply]
    obtain ⟨h1, h2⟩ := natDegree_and_polyHouseSum_det_le (S.updateRow j (Pi.single i 1)) (δ ^ 2) A
      (fun a b => (hUpdateBound i j a b).1) (fun a b => (hUpdateBound i j a b).2)
    exact ⟨h1.trans hnd, h2.trans (factorial_mul_house_pow_le_exp δ _ Λ hδ hΛ hn)⟩
  set Δ := resultant g (derivative g) N (N - 1) with hΔ
  have hΔeq : Δ = S.det := rfl
  obtain ⟨hΔDeg, hΔHouse⟩ := natDegree_and_polyHouseSum_det_le S (δ ^ 2) A
    (fun i j => (hSBound i j).1) (fun i j => (hSBound i j).2)
  rw [← hΔeq] at hΔDeg hΔHouse
  have hpos : 0 < N + (N - 1) := by omega
  have hmem : (1 : (𝓞 K)[X][X]) ∈ degreeLT (𝓞 K)[X] (N + (N - 1)) := by
    rw [mem_degreeLT]
    exact degree_one_le.trans_lt (by exact_mod_cast hpos)
  set v : degreeLT (𝓞 K)[X] (N + (N - 1)) := ⟨1, hmem⟩ with hv
  set Y := adjSylvester (m := N) (n := N - 1) g (derivative g) v with hY
  have hSylv : ((sylvesterMap g (derivative g) le_rfl hg') Y).1 = _ :=
    congr(($(sylveserMap_comp_adjSylvester g (derivative g) le_rfl hg') v).1)
  have hBezout : g * (Y.2 : (𝓞 K)[X][X]) + derivative g * Y.1 = C Δ := by
    simpa [Algebra.smul_def, hv] using hSylv
  set B : (𝓞 K)[X][X] := (Y.1 : (𝓞 K)[X][X]) with hB
  have hBZero : ∀ k, N ≤ k → B.coeff k = 0 := fun k hk =>
    coeff_eq_zero_of_degree_lt ((mem_degreeLT.mp Y.1.2).trans_le (by exact_mod_cast hk))
  have hRepr :
      (((degreeLT.basis (𝓞 K)[X] N).prod (degreeLT.basis (𝓞 K)[X] (N - 1))).reindex
        finSumFinEquiv).repr Y =
        S.adjugate.mulVec ((degreeLT.basis (𝓞 K)[X] (N + (N - 1))).repr v) :=
    Matrix.repr_toLin _ _ S.adjugate v
  have hBCoeffAdj : ∀ k (hk : k < N), ∃ i, B.coeff k = S.adjugate i ⟨0, hpos⟩ := by
    intro k hk
    refine ⟨finSumFinEquiv (Sum.inl ⟨k, hk⟩), ?_⟩
    calc B.coeff k = (degreeLT.basis (𝓞 K)[X] N).repr Y.1 ⟨k, hk⟩ := by rw [degreeLT.basis_repr]
      _ = ((degreeLT.basis (𝓞 K)[X] N).prod (degreeLT.basis (𝓞 K)[X] (N - 1))).repr Y
          (Sum.inl ⟨k, hk⟩) :=
          (Basis.prod_repr_inl _ _ _ _).symm
      _ = ((((degreeLT.basis (𝓞 K)[X] N).prod (degreeLT.basis (𝓞 K)[X] (N - 1))).reindex
            finSumFinEquiv).repr Y) (finSumFinEquiv (Sum.inl ⟨k, hk⟩)) := by
          rw [Basis.repr_reindex_apply, Equiv.symm_apply_apply]
      _ = ∑ j, S.adjugate (finSumFinEquiv (Sum.inl ⟨k, hk⟩)) j *
            (1 : (𝓞 K)[X][X]).coeff j := by
          rw [hRepr]; simp [Matrix.mulVec, dotProduct, hv]
      _ = S.adjugate (finSumFinEquiv (Sum.inl ⟨k, hk⟩)) ⟨0, hpos⟩ := by
          rw [Fintype.sum_eq_single ⟨0, hpos⟩ fun j hj => by
            have hj0 : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
            simp only [mul_eq_zero]
            exact Or.inr (by simp [coeff_one, hj0])]
          simp
  refine ⟨B, Δ, ⟨-(Y.2 : (𝓞 K)[X][X]), by rw [← hBezout]; ring⟩, ?_, ?_, ?_⟩
  · intro h0
    have hfN : (g.map φ).natDegree = N := hgMonic.natDegree_map φ
    have hDerivMap : derivative (g.map φ) = (derivative g).map φ := derivative_map g φ
    have hd' : (derivative (g.map φ)).natDegree ≤ N - 1 := by
      rw [hDerivMap]; exact natDegree_map_le.trans hg'
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hd'
    have hres := resultant_add_right_deg (g.map φ) (derivative (g.map φ)) N
      (derivative (g.map φ)).natDegree k le_rfl
    have hc : (g.map φ).coeff N = 1 := by rw [← hfN]; exact (hgMonic.map φ).coeff_natDegree
    have hPhiRes : φ Δ = resultant (g.map φ) (derivative (g.map φ)) := by
      rw [hΔ, ← resultant_map_map, ← hDerivMap, hk, hres, hc, one_pow, one_mul, hfN]
    exact resultant_ne_zero _ _ hsep (by rw [← hPhiRes, h0, map_zero])
  · refine polyHeightBound_of_coeff_polyHouseSum_le hΛOut
      ((natDegree_le_iff_coeff_eq_zero).mpr fun k hk => hBZero k (by omega)) fun k => ?_
    by_cases hk : k < N
    · obtain ⟨i, hi⟩ := hBCoeffAdj k hk
      rw [hi]
      exact hadj _ _
    · rw [hBZero k (not_lt.mp hk)]
      exact ⟨by simp, by simpa [polyHouseSum_zero] using (Real.exp_pos _).le⟩
  · refine polyHeightBound_of_coeff_polyHouseSum_le hΛOut (by rw [natDegree_C]; exact Nat.zero_le _)
      fun k => ?_
    rw [coeff_C]
    split_ifs
    · exact ⟨hΔDeg.trans hnd, hΔHouse.trans (factorial_mul_house_pow_le_exp δ _ Λ hδ hΛ hn)⟩
    · exact ⟨by simp, by simpa [polyHouseSum_zero] using (Real.exp_pos _).le⟩

end DiscriminantCofactor

-- Project 11 · P.M79189 · lines 11–215
section SeparableRadical

variable {K : Type} [Field K] [NumberField K]

private theorem norm_leadingCoeff_mul_root_le {p : ℂ[X]} {n : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hn : p.natDegree ≤ n) (hc : ∀ i, ‖p.coeff i‖ ≤ H) {b : ℂ} (hb : p.eval b = 0) :
    ‖p.leadingCoeff * b‖ ≤ (n + 1) * H := by
  rcases le_or_gt ‖b‖ 1 with h1 | h1
  · have hlc : ‖p.leadingCoeff‖ ≤ H := hc _
    rw [norm_mul]
    nlinarith [norm_nonneg b, norm_nonneg p.leadingCoeff, mul_le_mul hlc h1 (norm_nonneg b) hH]
  set d := p.natDegree with hd
  have hsum : p.leadingCoeff * b ^ d = -∑ i ∈ Finset.range d, p.coeff i * b ^ i := by
    rw [eval_eq_sum_range, Finset.sum_range_succ] at hb
    rw [leadingCoeff]
    linear_combination hb
  have hle : ‖p.leadingCoeff‖ * ‖b‖ ^ d ≤ d * (H * ‖b‖ ^ (d - 1)) := by
    rw [← norm_pow, ← norm_mul, hsum, norm_neg]
    calc ‖∑ i ∈ Finset.range d, p.coeff i * b ^ i‖
        ≤ ∑ i ∈ Finset.range d, ‖p.coeff i * b ^ i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range d, H * ‖b‖ ^ (d - 1) := Finset.sum_le_sum fun i hi => by
          rw [norm_mul, norm_pow]
          exact mul_le_mul (hc i) (pow_le_pow_right₀ h1.le
              (by have := Finset.mem_range.mp hi; omega))
            (by positivity) hH
      _ = d * (H * ‖b‖ ^ (d - 1)) := by simp
  rcases Nat.eq_zero_or_pos d with hd0 | hdPos
  · rw [hd0] at hle
    simp only [pow_zero, mul_one, CharP.cast_eq_zero, zero_mul] at hle
    rw [norm_mul, le_antisymm hle (norm_nonneg _), zero_mul]
    positivity
  · have hpow : ‖b‖ ^ d = ‖b‖ * ‖b‖ ^ (d - 1) := by rw [← pow_succ']; congr 1; omega
    have hpowPos : 0 < ‖b‖ ^ (d - 1) := by positivity
    rw [hpow, ← mul_assoc, ← mul_assoc, mul_comm (d : ℝ) H] at hle
    have h2 := le_of_mul_lt_mul_right_or_le hle hpowPos
    have hdn : (d : ℝ) ≤ n + 1 := by exact_mod_cast hn.trans (Nat.le_succ n)
    rw [norm_mul]
    nlinarith
where
  le_of_mul_lt_mul_right_or_le {a b c : ℝ} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b :=
    le_of_mul_le_mul_right h hc

omit [NumberField K] in
private theorem isIntegral_leadingCoeff_mul_root (φ : 𝓞 K →+* ℂ) (Δ : (𝓞 K)[X]) {b : ℂ}
    (hb : (Δ.map φ).eval b = 0) : IsIntegral ℤ (φ Δ.leadingCoeff * b) := by
  let _ : Algebra (𝓞 K) ℂ := φ.toAlgebra
  have h : aeval b Δ = 0 := by rwa [aeval_def, eval₂_eq_eval_map]
  have h2 := isIntegral_leadingCoeff_smul (h := h)
  rw [Algebra.smul_def] at h2
  exact isIntegral_trans _ h2

private theorem multiset_prod_map_le_pow {s : Multiset ℂ} {f : ℂ → ℝ} {B : ℝ}
    (h0 : ∀ x ∈ s, 0 ≤ f x) (h : ∀ x ∈ s, f x ≤ B) :
    (s.map f).prod ≤ B ^ Multiset.card s := by
  calc (s.map f).prod ≤ (s.map fun _ => B).prod := Multiset.prod_map_le_prod_map₀ _ _ h0 h
    _ = B ^ Multiset.card s := by rw [Multiset.map_const', Multiset.prod_replicate]

/-- Construct a separable integral radical `R` of `Δ` over `𝓞 K` with explicit height control. -/
theorem exists_separable_radical_with_height_bound (Δ : (𝓞 K)[X]) (n : ℕ) (Λ : ℝ) (hΛ : 0 ≤ Λ)
    (hΔ : Δ ≠ 0) (hΔBound : polyHeightBound (C Δ) n Λ) :
    ∃ R : (𝓞 K)[X], (R.map (algebraMap (𝓞 K) K)).Separable ∧
      (∃ k, Δ.map (algebraMap (𝓞 K) K) ∣ R.map (algebraMap (𝓞 K) K) ^ k) ∧
      polyHeightBound (C R) n (n * (Λ + Real.log (4 * n + 4))) := by
  classical
  have hinj : Function.Injective (algebraMap (𝓞 K) K) := RingOfIntegers.coe_injective
  set P := Δ.map (algebraMap (𝓞 K) K) with hP
  have hP0 : P ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hΔ
  have hPdeg : P.natDegree = Δ.natDegree := natDegree_map_eq_of_injective hinj _
  have hΔSpec : Δ.natDegree ≤ n ∧ ∀ j, Real.log (max 1 (house ((Δ.coeff j : 𝓞 K) : K))) ≤ Λ := by
    simpa using hΔBound.2 0
  have hHouseLe : ∀ j, house ((Δ.coeff j : 𝓞 K) : K) ≤ Real.exp Λ := fun j =>
    (le_max_right _ _).trans ((Real.log_le_iff_le_exp (by positivity)).mp (hΔSpec.2 j))
  set Q := UniqueFactorizationMonoid.radical P with hQ
  have hQNe : Q ≠ 0 := UniqueFactorizationMonoid.radical_ne_zero
  have hQP : Q ∣ P := UniqueFactorizationMonoid.radical_dvd_self
  obtain ⟨k, hk⟩ := UniqueFactorizationMonoid.exists_dvd_radical_self_pow hP0
  have hQSep : Q.Separable := PerfectField.separable_iff_squarefree.mpr
    UniqueFactorizationMonoid.squarefree_radical
  set r := Q.natDegree with hrdef
  have hr : r ≤ n := natDegree_radical_le.trans (hPdeg.le.trans hΔSpec.1)
  set c : K := algebraMap (𝓞 K) K Δ.leadingCoeff with hcdef
  have hc : c ≠ 0 := (map_ne_zero_iff _ hinj).mpr (leadingCoeff_ne_zero.mpr hΔ)
  have hq : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQNe
  set u : K := c ^ r / Q.leadingCoeff with hudef
  have hu : u ≠ 0 := div_ne_zero (pow_ne_zero _ hc) hq
  obtain ⟨RK, hRK⟩ : ∃ RK : K[X], RK = C u * Q := ⟨_, rfl⟩
  have hRKDeg : RK.natDegree = r := by rw [hRK, natDegree_C_mul hu]
  have key : ∀ σ : K →+* ℂ,
      RK.map σ = ((Q.map σ).roots.map fun b => C (σ c) * X - C (σ c * b)).prod ∧
      ∀ b ∈ (Q.map σ).roots, (Δ.map (σ.comp (algebraMap (𝓞 K) K))).eval b = 0 := by
    intro σ
    refine ⟨?_, fun b hb => ?_⟩
    · have hcard : Multiset.card (Q.map σ).roots = r := by
        rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map]
      have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C
        (IsAlgClosed.card_roots_eq_natDegree (p := Q.map σ))
      have huMul : u * Q.leadingCoeff = c ^ r := div_mul_cancel₀ _ hq
      rw [hRK, Polynomial.map_mul, map_C]
      conv_lhs => rw [← hsplit, leadingCoeff_map]
      rw [← mul_assoc, ← C_mul, ← map_mul, huMul, map_pow, C_pow, ← hcard,
        ← Multiset.prod_replicate, ← Multiset.map_const', ← Multiset.prod_map_mul]
      exact congrArg _ (Multiset.map_congr rfl fun b _ => by rw [mul_sub, ← C_mul])
    · have h1 : (Q.map σ).IsRoot b := isRoot_of_mem_roots hb
      have h2 : Q.map σ ∣ Δ.map (σ.comp (algebraMap (𝓞 K) K)) := by
        rw [← Polynomial.map_map]
        exact Polynomial.map_dvd σ hQP
      exact eval_eq_zero_of_dvd_of_eval_eq_zero h2 h1
  have hint : ∀ j, IsIntegral ℤ (RK.coeff j) := by
    intro j
    obtain ⟨σ⟩ := (inferInstance : Nonempty (K →+* ℂ))
    obtain ⟨hMap, hroots⟩ := key σ
    have ha : IsIntegral ℤ (σ c) :=
      (RingOfIntegers.isIntegral_coe Δ.leadingCoeff).map σ.toIntAlgHom
    have hmem : RK.map σ ∈ lifts (algebraMap (integralClosure ℤ ℂ) ℂ) := by
      rw [hMap]
      refine Subsemiring.multiset_prod_mem _ _ fun f hf => ?_
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hf
      have hab : IsIntegral ℤ (σ c * b) :=
        isIntegral_leadingCoeff_mul_root (σ.comp (algebraMap (𝓞 K) K)) Δ (hroots b hb)
      exact (mem_lifts _).mpr ⟨C ⟨_, ha⟩ * X - C ⟨_, hab⟩, by simp⟩
    obtain ⟨x, hx⟩ := (lifts_iff_coeff_lifts _).mp hmem j
    have hσ : IsIntegral ℤ (σ (RK.coeff j)) := by
      rw [← coeff_map, ← hx]
      exact x.2
    exact (isIntegral_algHom_iff σ.toIntAlgHom σ.injective).mp hσ
  set B : ℝ := 2 * (n + 1) * Real.exp Λ with hB
  have hB1 : 1 ≤ B := by
    have := Real.one_le_exp hΛ
    have hnCast : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hHousePow : ∀ j, house (RK.coeff j) ≤ B ^ r := by
    intro j
    refine (canonicalEmbedding.norm_le_iff _ _).mpr fun σ => ?_
    obtain ⟨hMap, hroots⟩ := key σ
    set φ := σ.comp (algebraMap (𝓞 K) K) with hφ
    have hφInj : Function.Injective φ := σ.injective.comp hinj
    have hσc : σ c ≠ 0 := (map_ne_zero_iff _ σ.injective).mpr hc
    have hCoeffNorm : ∀ i, ‖(Δ.map φ).coeff i‖ ≤ Real.exp Λ := fun i => by
      rw [coeff_map]
      exact ((canonicalEmbedding.norm_le_iff _ _).mp le_rfl σ).trans (hHouseLe i)
    have hFactorMax : ∀ b ∈ (Q.map σ).roots, max ‖σ c‖ ‖-(σ c * b)‖ ≤ (n + 1) * Real.exp Λ := by
      intro b hb
      have h1 := norm_leadingCoeff_mul_root_le (Real.exp_pos Λ).le
        ((natDegree_map_eq_of_injective hφInj _).le.trans hΔSpec.1) hCoeffNorm (hroots b hb)
      rw [leadingCoeff_map_of_injective hφInj] at h1
      have h2 : ‖σ c‖ ≤ Real.exp Λ := by
        have h3 := hCoeffNorm Δ.natDegree
        rw [coeff_map] at h3
        exact h3
      have hnCast : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [norm_neg]
      refine max_le ?_ h1
      nlinarith [Real.exp_pos Λ]
    have hM : (RK.map σ).mahlerMeasure ≤ ((n + 1) * Real.exp Λ) ^ r := by
      rw [hMap, prod_mahlerMeasure_eq_mahlerMeasure_prod, Multiset.map_map]
      have hcard : Multiset.card (Q.map σ).roots = r := by
        rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map]
      rw [← hcard]
      refine multiset_prod_map_le_pow (fun b _ => mahlerMeasure_nonneg _) fun b hb => ?_
      simp only [Function.comp_apply, sub_eq_add_neg, ← C_neg]
      rw [mahlerMeasure_C_mul_X_add_C hσc]
      exact hFactorMax b hb
    have hMapDeg : (RK.map σ).natDegree = r := by rw [natDegree_map, hRKDeg]
    calc ‖σ (RK.coeff j)‖ = ‖(RK.map σ).coeff j‖ := by rw [coeff_map]
      _ ≤ (RK.map σ).natDegree.choose j * (RK.map σ).mahlerMeasure :=
          norm_coeff_le_choose_mul_mahlerMeasure j _
      _ ≤ 2 ^ r * ((n + 1) * Real.exp Λ) ^ r := by
          rw [hMapDeg]
          refine mul_le_mul ?_ hM (mahlerMeasure_nonneg _) (by positivity)
          exact_mod_cast Nat.choose_le_two_pow r j
      _ = B ^ r := by rw [hB, ← mul_pow, mul_assoc]
  have hlift : RK ∈ lifts (algebraMap (𝓞 K) K) :=
    (lifts_iff_coeff_lifts _).mpr fun j => (IsIntegralClosure.isIntegral_iff (A := 𝓞 K)).mp (hint j)
  obtain ⟨R, hR⟩ := (mem_lifts _).mp hlift
  have hRCoeff : ∀ j, ((R.coeff j : 𝓞 K) : K) = RK.coeff j := fun j => by rw [← hR, coeff_map]
  have hRDeg : R.natDegree = r := by rw [← natDegree_map_eq_of_injective hinj R, hR, hRKDeg]
  have hL : 0 ≤ (n : ℝ) * (Λ + Real.log (4 * n + 4)) := by
    have : 0 ≤ Real.log (4 * n + 4) := Real.log_nonneg
      (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
    positivity
  have hbound : ∀ j, Real.log (max 1 (house ((R.coeff j : 𝓞 K) : K))) ≤
      n * (Λ + Real.log (4 * n + 4)) := by
    intro j
    rw [hRCoeff]
    have hB0 : 0 < B := by linarith
    calc Real.log (max 1 (house (RK.coeff j))) ≤ Real.log (B ^ r) :=
          Real.log_le_log (by positivity) (max_le (one_le_pow₀ hB1) (hHousePow j))
      _ = r * (Λ + Real.log (2 * (n + 1))) := by
          rw [Real.log_pow, hB, Real.log_mul (by positivity) (Real.exp_pos Λ).ne', Real.log_exp,
            add_comm]
      _ ≤ n * (Λ + Real.log (4 * n + 4)) := by
          have hnCast : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          have h1 : Real.log (2 * (n + 1)) ≤ Real.log (4 * n + 4) :=
            Real.log_le_log (by positivity) (by linarith)
          have h2 : 0 ≤ Real.log (2 * (n + 1)) := Real.log_nonneg (by linarith)
          have hrn : (r : ℝ) ≤ n := by exact_mod_cast hr
          exact mul_le_mul hrn (by linarith) (by positivity) hnCast
  refine ⟨R, ?_, ⟨k, ?_⟩, ?_⟩
  · rw [hR]
    refine hQSep.of_dvd ⟨C u⁻¹, ?_⟩
    rw [hRK, mul_right_comm, ← C_mul, mul_inv_cancel₀ hu, C_1, one_mul]
  · rw [hR]
    exact hk.trans (pow_dvd_pow_of_dvd (Dvd.intro_left _ hRK.symm) k)
  · refine ⟨by simp, fun i => ?_⟩
    rcases eq_or_ne i 0 with rfl | hi
    · rw [coeff_C_zero]
      exact ⟨hRDeg ▸ hr, hbound⟩
    · rw [coeff_C_of_ne_zero hi]
      refine ⟨by simp, fun j => ?_⟩
      simpa [house] using hL

end SeparableRadical

-- Project 11 · P.M99487 · lines 9–271
section UnramifiedSpecialization

section Helpers

variable {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]

private lemma place_val_algebraMap_le_one (v : Place Ω) (c : AlgebraicNumbers) :
    v.1 (algebraMap AlgebraicNumbers Ω c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (v.2.2 c hc).le

private lemma place_val_aeval_le_one (v : Place Ω) {z : Ω} (hz : v.1 z ≤ 1)
    (q : AlgebraicNumbers[X]) : v.1 (aeval z q) ≤ 1 := by
  refine Polynomial.induction_on q (fun a => ?_) (fun p q hp hq => ?_) (fun n a h => ?_)
  · simpa using place_val_algebraMap_le_one v a
  · rw [map_add]; exact v.1.map_add_le hp hq
  · rw [pow_succ, ← mul_assoc, map_mul, map_mul, aeval_X]
    exact mul_le_one' h hz

private lemma aeval_sub_eval_eq_mul (q : AlgebraicNumbers[X]) (e : AlgebraicNumbers) (z : Ω) :
    ∃ q' : AlgebraicNumbers[X],
      aeval z q - algebraMap AlgebraicNumbers Ω (q.eval e) =
        (z - algebraMap AlgebraicNumbers Ω e) * aeval z q' := by
  refine ⟨(q - C (q.eval e)) /ₘ (X - C e), ?_⟩
  have h := congrArg (aeval z)
    (mul_divByMonic_eq_iff_isRoot.mpr (show IsRoot (q - C (q.eval e)) e by simp))
  simp only [map_mul, map_sub, aeval_X, aeval_C] at h
  exact h.symm

private lemma mvAeval_eq_eval₂_bivariateToNestedPoly (F : MvPolynomial (Fin 2) AlgebraicNumbers)
    (x y : Ω) :
    MvPolynomial.aeval ![x, y] F = (bivariateToNestedPoly F).eval₂ (aeval x).toRingHom y := by
  rw [bivariateToNestedPoly, ← Polynomial.coe_eval₂RingHom, MvPolynomial.eval₂_comp_left,
    MvPolynomial.aeval_def]
  congr 1
  · ext c; simp
  · funext i; fin_cases i <;> simp

private lemma aeval_eq_leadingCoeff_mul_prod_roots (p : AlgebraicNumbers[X]) (z : Ω) :
    aeval z p = algebraMap AlgebraicNumbers Ω p.leadingCoeff *
      (p.roots.map fun r => z - algebraMap AlgebraicNumbers Ω r).prod := by
  conv_lhs =>
    rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := p) IsAlgClosed.card_roots_eq_natDegree]
  simp [map_multiset_prod, Multiset.map_map]

private lemma eval₂_sub_aeval_map_eval_eq_mul (P : AlgebraicNumbers[X][X])
    (e : AlgebraicNumbers) (x y : Ω) :
    ∃ h ∈ Algebra.adjoin AlgebraicNumbers ({x, y} : Set Ω),
      P.eval₂ (aeval x).toRingHom y - aeval y (P.map (evalRingHom e)) =
        (x - algebraMap AlgebraicNumbers Ω e) * h := by
  choose q hq using fun j => aeval_sub_eval_eq_mul (P.coeff j) e x
  have hx : x ∈ Algebra.adjoin AlgebraicNumbers ({x, y} : Set Ω) :=
    Algebra.subset_adjoin (by simp)
  have hy : y ∈ Algebra.adjoin AlgebraicNumbers ({x, y} : Set Ω) :=
    Algebra.subset_adjoin (by simp)
  refine ⟨∑ j ∈ Finset.range (P.natDegree + 1), aeval x (q j) * y ^ j,
    Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ hy _), ?_⟩
  · rw [← Polynomial.aeval_subalgebra_coe (q j) _ ⟨x, hx⟩]; exact Subtype.property _
  · rw [aeval_def, eval₂_map, eval₂_eq_sum_range, eval₂_eq_sum_range' _ (Nat.lt_succ_self _),
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.coe_comp, Function.comp_apply,
      coe_evalRingHom]
    rw [← sub_mul, hq j, mul_assoc]

private lemma exists_exp_neg_of_ne_zero_le_one {t : ℤᵐ⁰} (ht : t ≠ 0) (h1 : t ≤ 1) :
    ∃ n : ℕ, t = WithZero.exp (-(n : ℤ)) := by
  have hl : WithZero.log t ≤ 0 := by
    rw [← WithZero.exp_le_exp, WithZero.exp_log ht]; simpa using h1
  exact ⟨(-WithZero.log t).toNat, by
    rw [Int.toNat_of_nonneg (by omega), neg_neg, WithZero.exp_log ht]⟩

end Helpers

/-- If the specialization at `e` has nonvanishing leading coefficient and is separable, then any
place `v` with `v (x - e) < 1` satisfies `v (x - e) = exp (-1)`. -/
theorem place_val_sub_eq_exp_neg_one {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]
    (F : MvPolynomial (Fin 2) AlgebraicNumbers) (x y : Ω) (e : AlgebraicNumbers)
    (hgen : AlgebraicNumbers⟮x, y⟯ = ⊤) (hF : MvPolynomial.aeval ![x, y] F = 0)
    (hlead : (bivariateToNestedPoly F).leadingCoeff.eval e ≠ 0)
    (hsep : ((bivariateToNestedPoly F).map (evalRingHom e)).Separable)
    (v : Place Ω) (hv : v.1 (x - algebraMap AlgebraicNumbers Ω e) < 1) :
    v.1 (x - algebraMap AlgebraicNumbers Ω e) = WithZero.exp (-1 : ℤ) := by
  classical
  set u := x - algebraMap AlgebraicNumbers Ω e with hudef
  set A := Algebra.adjoin AlgebraicNumbers ({x, y} : Set Ω) with hAdef
  have hxA : x ∈ A := Algebra.subset_adjoin (by simp)
  have hyA : y ∈ A := Algebra.subset_adjoin (by simp)
  have halgMem : ∀ c : AlgebraicNumbers, algebraMap AlgebraicNumbers Ω c ∈ A :=
    fun c => Subalgebra.algebraMap_mem A c
  have hvc : ∀ c : AlgebraicNumbers, c ≠ 0 → v.1 (algebraMap AlgebraicNumbers Ω c) = 1 := v.2.2
  have hvcLe : ∀ c : AlgebraicNumbers, v.1 (algebraMap AlgebraicNumbers Ω c) ≤ 1 :=
    place_val_algebraMap_le_one v
  have hvx : v.1 x ≤ 1 := by
    have : x = algebraMap AlgebraicNumbers Ω e + u := by rw [hudef]; ring
    rw [this]; exact v.1.map_add_le (hvcLe e) hv.le
  set P := bivariateToNestedPoly F with hP
  have hPEval : P.eval₂ (aeval x).toRingHom y = 0 := by
    rw [← mvAeval_eq_eval₂_bivariateToNestedPoly]; exact hF
  have hCoeffLe : ∀ j, v.1 (aeval x (P.coeff j)) ≤ 1 := fun j => place_val_aeval_le_one v hvx _
  have hLeadEval : (P.coeff P.natDegree).eval e ≠ 0 := hlead
  have hlc : v.1 (aeval x (P.coeff P.natDegree)) = 1 := by
    obtain ⟨q, hq⟩ := aeval_sub_eval_eq_mul (P.coeff P.natDegree) e x
    have h1 : aeval x (P.coeff P.natDegree) =
        algebraMap AlgebraicNumbers Ω ((P.coeff P.natDegree).eval e) + u * aeval x q := by
      rw [← hq]; ring
    rw [h1, Valuation.map_add_eq_of_lt_left, hvc _ hLeadEval]
    rw [hvc _ hLeadEval, v.1.map_mul]
    exact (mul_le_of_le_one_right' (place_val_aeval_le_one v hvx q)).trans_lt hv
  have hvy : v.1 y ≤ 1 := by
    by_contra hy
    push Not at hy
    have hs := hPEval
    rw [eval₂_eq_sum_range, Finset.sum_range_succ, add_eq_zero_iff_eq_neg] at hs
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hs
    have hlt : v.1 (∑ j ∈ Finset.range P.natDegree, aeval x (P.coeff j) * y ^ j) <
        v.1 y ^ P.natDegree := by
      refine v.1.map_sum_lt (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hy))) fun j hj => ?_
      rw [v.1.map_mul, v.1.map_pow]
      exact (mul_le_of_le_one_left' (hCoeffLe j)).trans_lt
        (pow_lt_pow_right₀ hy (Finset.mem_range.mp hj))
    rw [hs, Valuation.map_neg, v.1.map_mul, v.1.map_pow, hlc, one_mul] at hlt
    exact lt_irrefl _ hlt
  have hALeOne : ∀ z ∈ A, v.1 z ≤ 1 := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rcases (by simpa using hz : z = x ∨ z = y) with h | h
      · rw [h]; exact hvx
      · rw [h]; exact hvy
    | algebraMap c => exact hvcLe c
    | add a b _ _ ha hb => exact v.1.map_add_le ha hb
    | mul a b _ _ ha hb => rw [v.1.map_mul]; exact mul_le_one' ha hb
  set Pe := P.map (evalRingHom e) with hPedef
  have hPeLeadNe : Pe.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hsep.ne_zero
  obtain ⟨h, hhA, hh⟩ := eval₂_sub_aeval_map_eval_eq_mul P e x y
  rw [hPEval, zero_sub] at hh
  have hPeAeval : aeval y Pe = -(u * h) := by rw [← hh, neg_neg]
  have hPeValLt : v.1 (aeval y Pe) < 1 := by
    rw [hPeAeval, Valuation.map_neg, v.1.map_mul]
    exact (mul_le_of_le_one_right' (hALeOne h hhA)).trans_lt hv
  have hRootLe : ∀ r : AlgebraicNumbers, v.1 (y - algebraMap AlgebraicNumbers Ω r) ≤ 1 :=
    fun r => by rw [sub_eq_add_neg, ← map_neg]; exact v.1.map_add_le hvy (hvcLe _)
  obtain ⟨y₀, hy₀, hvw⟩ : ∃ y₀ ∈ Pe.roots, v.1 (y - algebraMap AlgebraicNumbers Ω y₀) < 1 := by
    by_contra hno
    push Not at hno
    have hp : (Pe.roots.map fun r => v.1 (y - algebraMap AlgebraicNumbers Ω r)).prod = 1 :=
      Multiset.prod_eq_one fun a ha => by
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp ha
        exact le_antisymm (hRootLe r) (hno r hr)
    rw [aeval_eq_leadingCoeff_mul_prod_roots, v.1.map_mul, hvc _ hPeLeadNe, one_mul,
      map_multiset_prod, Multiset.map_map] at hPeValLt
    simp only [Function.comp_def] at hPeValLt
    rw [hp] at hPeValLt
    exact lt_irrefl _ hPeValLt
  set w := y - algebraMap AlgebraicNumbers Ω y₀ with hwdef
  set rest := algebraMap AlgebraicNumbers Ω Pe.leadingCoeff *
    ((Pe.roots.erase y₀).map fun r => y - algebraMap AlgebraicNumbers Ω r).prod with hrestdef
  have hSplit : aeval y Pe = w * rest := by
    rw [aeval_eq_leadingCoeff_mul_prod_roots, ← Multiset.cons_erase hy₀, Multiset.map_cons,
      Multiset.prod_cons, hrestdef, hwdef]
    ring
  have hrestA : rest ∈ A := by
    refine A.mul_mem (halgMem _) (Subalgebra.multiset_prod_mem _ fun a ha => ?_)
    obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp ha
    exact A.sub_mem hyA (halgMem r)
  have hrestVal : v.1 rest = 1 := by
    rw [hrestdef, v.1.map_mul, hvc _ hPeLeadNe, one_mul, map_multiset_prod, Multiset.map_map]
    refine Multiset.prod_eq_one fun a ha => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp ha
    have hrNe : r ≠ y₀ := ((nodup_roots hsep).mem_erase_iff.mp hr).1
    have hyr : y - algebraMap AlgebraicNumbers Ω r =
        algebraMap AlgebraicNumbers Ω (y₀ - r) + w := by rw [hwdef, map_sub]; ring
    simp only [Function.comp_apply]
    rw [hyr, Valuation.map_add_eq_of_lt_left, hvc _ (sub_ne_zero.mpr hrNe.symm)]
    rwa [hvc _ (sub_ne_zero.mpr hrNe.symm)]
  have hrestNe : rest ≠ 0 := by intro h0; rw [h0, map_zero] at hrestVal; exact zero_ne_one hrestVal
  have hwMulRest : w * rest = -(u * h) := hSplit.symm.trans hPeAeval
  have hDecomp : ∀ z ∈ A,
      ∃ c : AlgebraicNumbers, ∃ a ∈ A, ∃ b ∈ A,
        z = algebraMap AlgebraicNumbers Ω c + u * a + w * b := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rcases (by simpa using hz : z = x ∨ z = y) with h | h
      · exact ⟨e, 1, A.one_mem, 0, A.zero_mem, by rw [h, hudef]; ring⟩
      · exact ⟨y₀, 0, A.zero_mem, 1, A.one_mem, by rw [h, hwdef]; ring⟩
    | algebraMap c => exact ⟨c, 0, A.zero_mem, 0, A.zero_mem, by ring⟩
    | add z z' _ _ ih ih' =>
      obtain ⟨c, a, ha, b, hb, rfl⟩ := ih
      obtain ⟨c', a', ha', b', hb', rfl⟩ := ih'
      exact ⟨c + c', a + a', A.add_mem ha ha', b + b', A.add_mem hb hb', by rw [map_add]; ring⟩
    | mul z z' _ hz' ih ih' =>
      obtain ⟨c, a, ha, b, hb, rfl⟩ := ih
      obtain ⟨c', a', ha', b', hb', hz'eq⟩ := ih'
      refine ⟨c * c', algebraMap AlgebraicNumbers Ω c * a' + a * z',
        A.add_mem (A.mul_mem (halgMem c) ha') (A.mul_mem ha hz'),
        algebraMap AlgebraicNumbers Ω c * b' + b * z',
        A.add_mem (A.mul_mem (halgMem c) hb') (A.mul_mem hb hz'), ?_⟩
      rw [hz'eq, map_mul]; ring
  have hFracStep : ∀ a ∈ A, ∀ s ∈ A, v.1 s = 1 →
      ∃ c : AlgebraicNumbers, ∃ a' ∈ A, ∃ s' ∈ A, v.1 s' = 1 ∧
        a / s = algebraMap AlgebraicNumbers Ω c + u * (a' / s') := by
    intro a ha s hs hvs
    obtain ⟨c, a₁, ha₁, b₁, hb₁, haeq⟩ := hDecomp a ha
    obtain ⟨d, a₂, ha₂, b₂, hb₂, hseq⟩ := hDecomp s hs
    have hα : a * rest = algebraMap AlgebraicNumbers Ω c * rest + u * (a₁ * rest - h * b₁) := by
      rw [haeq]; linear_combination b₁ * hwMulRest
    have hσ : s * rest = algebraMap AlgebraicNumbers Ω d * rest + u * (a₂ * rest - h * b₂) := by
      rw [hseq]; linear_combination b₂ * hwMulRest
    have h2Mem : a₂ * rest - h * b₂ ∈ A := A.sub_mem (A.mul_mem ha₂ hrestA) (A.mul_mem hhA hb₂)
    have h1Mem : a₁ * rest - h * b₁ ∈ A := A.sub_mem (A.mul_mem ha₁ hrestA) (A.mul_mem hhA hb₁)
    have hs0 : s ≠ 0 := by intro h0; rw [h0, map_zero] at hvs; exact zero_ne_one hvs
    have hd : d ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_mul, zero_add] at hσ
      have := congrArg v.1 hσ
      rw [Valuation.map_mul v.1 s rest, hvs, hrestVal, one_mul, Valuation.map_mul] at this
      exact absurd this (ne_of_gt ((mul_le_of_le_one_right' (hALeOne _ h2Mem)).trans_lt hv))
    have hD0 : algebraMap AlgebraicNumbers Ω d ≠ 0 := (_root_.map_ne_zero _).mpr hd
    refine ⟨c / d,
      algebraMap AlgebraicNumbers Ω d * (a₁ * rest - h * b₁) -
        algebraMap AlgebraicNumbers Ω c * (a₂ * rest - h * b₂),
      A.sub_mem (A.mul_mem (halgMem d) h1Mem) (A.mul_mem (halgMem c) h2Mem),
      algebraMap AlgebraicNumbers Ω d * rest * s,
      A.mul_mem (A.mul_mem (halgMem d) hrestA) hs, by
        rw [v.1.map_mul, v.1.map_mul, hvc d hd, hrestVal, hvs, one_mul, one_mul], ?_⟩
    rw [map_div₀]
    field_simp
    linear_combination (algebraMap AlgebraicNumbers Ω d) * hα -
      (algebraMap AlgebraicNumbers Ω c) * hσ
  have hFracPow : ∀ n : ℕ, ∀ a ∈ A, ∀ s ∈ A, v.1 s = 1 → a / s ≠ 0 →
      v.1 (a / s) = WithZero.exp (-(n : ℤ)) → ∃ k : ℕ, v.1 (a / s) = v.1 u ^ k := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a ha s hs hvs hz hval
      obtain ⟨c, a', ha', s', hs', hvs', heq⟩ := hFracStep a ha s hs hvs
      by_cases hc : c = 0
      · rw [hc, map_zero, zero_add] at heq
        have hu0 : u ≠ 0 := by rintro h0; rw [h0, zero_mul] at heq; exact hz heq
        have hz' : a' / s' ≠ 0 := by rintro h0; rw [h0, mul_zero] at heq; exact hz heq
        have hle : v.1 (a' / s') ≤ 1 := by
          rw [v.1.map_div, hvs', div_one]; exact hALeOne a' ha'
        obtain ⟨m, hm⟩ := exists_exp_neg_of_ne_zero_le_one ((Valuation.ne_zero_iff _).mpr hz') hle
        obtain ⟨mu, hmu⟩ := exists_exp_neg_of_ne_zero_le_one ((Valuation.ne_zero_iff _).mpr hu0) hv.le
        have hmuNe : mu ≠ 0 := by rintro rfl; rw [hmu] at hv; simp at hv
        have hn : (n : ℤ) = mu + m := by
          rw [heq, v.1.map_mul, hmu, hm, ← WithZero.exp_add, WithZero.exp_inj] at hval
          omega
        obtain ⟨k, hk⟩ := ih m (by omega) a' ha' s' hs' hvs' hz' hm
        exact ⟨k + 1, by rw [heq, v.1.map_mul, hk, pow_succ, mul_comm]⟩
      · refine ⟨0, ?_⟩
        rw [heq, pow_zero, Valuation.map_add_eq_of_lt_left, hvc c hc]
        rw [hvc c hc, v.1.map_mul, v.1.map_div, hvs', div_one]
        exact (mul_le_of_le_one_right' (hALeOne a' ha')).trans_lt hv
  have hMemPow : ∀ g ∈ A, g ≠ 0 → ∃ k : ℕ, v.1 g = v.1 u ^ k := by
    intro g hg hg0
    obtain ⟨n, hn⟩ := exists_exp_neg_of_ne_zero_le_one ((Valuation.ne_zero_iff _).mpr hg0) (hALeOne g hg)
    simpa using hFracPow n g hg 1 A.one_mem (by simp) (by simpa using hg0) (by simpa using hn)
  obtain ⟨π, hπ⟩ := v.2.1 (WithZero.exp (-1 : ℤ))
  have hπMem : π ∈ AlgebraicNumbers⟮x, y⟯ := hgen ▸ IntermediateField.mem_top
  obtain ⟨g, hg, t, ht, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hπMem
  have hg0 : g ≠ 0 := by
    rintro rfl; rw [zero_div, map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have ht0 : t ≠ 0 := by
    rintro rfl; rw [div_zero, map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  obtain ⟨i, hi⟩ := hMemPow g hg hg0
  obtain ⟨j, hj⟩ := hMemPow t ht ht0
  rw [v.1.map_div, hi, hj] at hπ
  by_cases hu0 : u = 0
  · rw [hu0, map_zero] at hi hj hπ
    rcases i with _ | i
    · rcases j with _ | j
      · simp only [pow_zero, div_one] at hπ
        exact absurd (WithZero.exp_eq_one.mp hπ.symm) (by norm_num)
      · simp at hj; exact absurd hj ht0
    · simp at hi; exact absurd hi hg0
  · obtain ⟨mu, hmu⟩ := exists_exp_neg_of_ne_zero_le_one ((Valuation.ne_zero_iff _).mpr hu0) hv.le
    rw [hmu, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_sub, WithZero.exp_inj] at hπ
    simp only [nsmul_eq_mul] at hπ
    have h1 : (mu : ℤ) * ((i : ℤ) - j) = 1 := by linear_combination -hπ
    rw [hmu, Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg mu) h1]

end UnramifiedSpecialization

-- Project 11 · P.M99614 · lines 36–174
section ShiftedReciprocalHouseBound

variable {K : Type} [Field K] [NumberField K]

private theorem house_natCast (n : ℕ) : house (((n : 𝓞 K) : K)) = n := by
  simpa using house_intCast (K := K) (n : ℤ)

private theorem polyHouseSum_C_monomial (n : ℕ) (a : 𝓞 K) :
    polyHouseSum (C (monomial n a)) = house (a : K) := by
  rw [polyHouseSum_C]
  rw [Finset.sum_subset (support_monomial_subset n a) fun m _ hm => by
    rw [notMem_support_iff.mp hm]
    simp [house]]
  rw [Finset.sum_singleton, coeff_monomial_same]

private theorem polyHouseSum_C_shiftedReciprocalPoly_le (δ e : ℕ) (p : (𝓞 K)[X]) {M : ℝ}
    (hM : ∀ k, house ((p.coeff k : 𝓞 K) : K) ≤ M) :
    polyHouseSum (C (shiftedReciprocalPoly δ (e : 𝓞 K) p)) ≤ (δ + 1) * M * (e + 1) ^ δ := by
  have hM0 : 0 ≤ M := (house_nonneg _).trans (hM 0)
  have he : (0 : ℝ) ≤ e := e.cast_nonneg
  have hlin : polyHouseSum (C (C (e : 𝓞 K) * X + 1)) ≤ e + 1 := by
    calc polyHouseSum (C (C (e : 𝓞 K) * X + 1))
        = polyHouseSum (C (monomial 1 (e : 𝓞 K)) + 1) := by
          rw [C_mul_X_eq_monomial, map_add, map_one]
      _ ≤ polyHouseSum (C (monomial 1 (e : 𝓞 K))) + polyHouseSum 1 := polyHouseSum_add_le _ _
      _ ≤ e + 1 := by
          rw [polyHouseSum_C_monomial, house_natCast]
          linarith [polyHouseSum_one_le (K := K)]
  have hX (m : ℕ) : polyHouseSum (C (X : (𝓞 K)[X]) ^ m) ≤ 1 := by
    refine (polyHouseSum_pow_le _ m).trans ?_
    rw [← monomial_one_one_eq_X, polyHouseSum_C_monomial]
    have h1 : house (1 : K) = 1 := by simpa using house_natCast (K := K) 1
    simp [h1]
  rw [shiftedReciprocalPoly, map_sum]
  calc polyHouseSum (∑ k ∈ Finset.range (δ + 1),
        C (C (p.coeff k) * (C (e : 𝓞 K) * X + 1) ^ k * X ^ (δ - k)))
      ≤ ∑ k ∈ Finset.range (δ + 1),
          polyHouseSum (C (C (p.coeff k) * (C (e : 𝓞 K) * X + 1) ^ k * X ^ (δ - k))) :=
        Finset.le_sum_of_subadditive polyHouseSum polyHouseSum_zero.le polyHouseSum_add_le _ _
    _ ≤ ∑ _k ∈ Finset.range (δ + 1), M * (e + 1) ^ δ := Finset.sum_le_sum fun k hk => by
        have hpow : polyHouseSum (C (C (e : 𝓞 K) * X + 1) ^ k) ≤ (e + 1) ^ δ :=
          (polyHouseSum_pow_le _ k).trans <| (pow_le_pow_left₀ (by positivity)
            (max_le (by linarith) hlin) k).trans
            (pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
        rw [map_mul, map_mul, map_pow, map_pow]
        calc _ ≤ polyHouseSum (C (C (p.coeff k))) * polyHouseSum (C (C (e : 𝓞 K) * X + 1) ^ k) *
              polyHouseSum (C X ^ (δ - k)) :=
              (polyHouseSum_mul_le _ _).trans (mul_le_mul_of_nonneg_right (polyHouseSum_mul_le _ _)
                (polyHouseSum_nonneg _))
          _ ≤ M * (e + 1) ^ δ * 1 := by
              refine mul_le_mul (mul_le_mul ?_ hpow (polyHouseSum_nonneg _) hM0) (hX _)
                (polyHouseSum_nonneg _) (by positivity)
              rw [← monomial_zero_left (a := p.coeff k), polyHouseSum_C_monomial]
              exact hM k
          _ = M * (e + 1) ^ δ := mul_one _
    _ = (δ + 1) * M * (e + 1) ^ δ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

private theorem two_sq_add_add_one_le_exp (δ : ℝ) (hδ : 0 ≤ δ) :
    2 * δ ^ 2 + δ + 1 ≤ Real.exp (δ + 1) := by
  have h := Real.sum_le_exp_of_nonneg (x := δ + 1) (by linarith) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  push_cast at h
  nlinarith [mul_nonneg (sq_nonneg (δ - 3)) hδ]

/-- Log-house bound for every coefficient of `monicShiftedReciprocal δ (e : 𝓞 K) G₀`. -/
theorem log_max_one_house_monicShiftedReciprocal_le (G₀ : MvPolynomial (Fin 2) (𝓞 K)) {δ : ℕ}
    (hδ : G₀.totalDegree ≤ δ) {L : ℝ} (hL : 0 ≤ L)
    (hG : ∀ idx, Real.log (max 1 (house ((G₀.coeff idx : 𝓞 K) : K))) ≤ L)
    {e : ℕ} (he : e ≤ 2 * δ ^ 2 + δ) (i j : ℕ) :
    Real.log (max 1
        (house ((((monicShiftedReciprocal δ (e : 𝓞 K) G₀).coeff i).coeff j : 𝓞 K) : K))) ≤
      (δ + 2) ^ 3 * (L + 1) := by
  set N := (bivariateToNestedPoly G₀).natDegree with hN
  have hNDeg : N ≤ δ := (natDegree_bivariateToNestedPoly_le G₀).trans hδ
  have hd : (0 : ℝ) ≤ δ := δ.cast_nonneg
  have he0 : (0 : ℝ) ≤ e := e.cast_nonneg
  have hCoeffHouse (m k : ℕ) :
      house ((((bivariateToNestedPoly G₀).coeff m).coeff k : 𝓞 K) : K) ≤ Real.exp L := by
    have h := hG (Finsupp.single 0 k + Finsupp.single 1 m)
    rw [← coeff_coeff_bivariateToNestedPoly, Real.log_le_iff_le_exp
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _))] at h
    exact (le_max_right _ _).trans h
  set B : ℝ := (δ + 1) * Real.exp L * (e + 1) ^ δ with hB
  have hB1 : 1 ≤ B := by
    have h1 : 1 ≤ ((e : ℝ) + 1) ^ δ := one_le_pow₀ (by linarith)
    have h2 : 1 ≤ Real.exp L := Real.one_le_exp hL
    have h3 : (1 : ℝ) ≤ δ + 1 := by linarith
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ B := mul_le_mul (mul_le_mul h3 h2 zero_le_one (by linarith)) h1 zero_le_one
          (by positivity)
  have hS (m : ℕ) :
      polyHouseSum (C (shiftedReciprocalPoly δ (e : 𝓞 K) ((bivariateToNestedPoly G₀).coeff m))) ≤
        B :=
    polyHouseSum_C_shiftedReciprocalPoly_le δ e _ (hCoeffHouse m)
  have hcoeff : (monicShiftedReciprocal δ (e : 𝓞 K) G₀).coeff i = (if i = N then 1 else 0) +
      (if i ∈ Finset.range N then
        shiftedReciprocalPoly δ (e : 𝓞 K) ((bivariateToNestedPoly G₀).coeff i) *
          shiftedReciprocalPoly δ (e : 𝓞 K) (bivariateToNestedPoly G₀).leadingCoeff ^
            (N - 1 - i)
      else 0) := by
    rw [monicShiftedReciprocal, coeff_add, coeff_X_pow, finsetSum_coeff]
    simp_rw [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
  have hq : polyHouseSum (C ((monicShiftedReciprocal δ (e : 𝓞 K) G₀).coeff i)) ≤ B ^ δ := by
    rw [hcoeff]
    rcases lt_trichotomy i N with h | h | h
    · rw [ite_eq_right h.ne, ite_eq_left (Finset.mem_range.mpr h), zero_add, map_mul, map_pow]
      calc _ ≤ polyHouseSum (C (shiftedReciprocalPoly δ (e : 𝓞 K)
                ((bivariateToNestedPoly G₀).coeff i))) *
              polyHouseSum (C (shiftedReciprocalPoly δ (e : 𝓞 K)
                (bivariateToNestedPoly G₀).leadingCoeff) ^ (N - 1 - i)) :=
            polyHouseSum_mul_le _ _
        _ ≤ B * B ^ (N - 1 - i) := mul_le_mul (hS i)
            ((polyHouseSum_pow_le _ _).trans (pow_le_pow_left₀ (by positivity)
              (max_le hB1 (hS N)) _))
            (polyHouseSum_nonneg _) (by positivity)
        _ = B ^ (N - 1 - i + 1) := (pow_succ' B _).symm
        _ ≤ B ^ δ := pow_le_pow_right₀ hB1 (by omega)
    · rw [ite_eq_left h, ite_eq_right (by simp [h]), add_zero, map_one]
      exact polyHouseSum_one_le.trans (one_le_pow₀ hB1)
    · rw [ite_eq_right h.ne', ite_eq_right (by simp; omega), add_zero, map_zero, polyHouseSum_zero]
      positivity
  have hh : house ((((monicShiftedReciprocal δ (e : 𝓞 K) G₀).coeff i).coeff j : 𝓞 K) : K) ≤
      B ^ δ := by
    have h := house_coeff_le_polyHouseSum (C ((monicShiftedReciprocal δ (e : 𝓞 K) G₀).coeff i)) 0 j
    rw [coeff_C_zero] at h
    exact h.trans hq
  have h1 : Real.log (δ + 1) ≤ δ := by
    linarith [Real.log_le_sub_one_of_pos (x := (δ : ℝ) + 1) (by positivity)]
  have h2 : Real.log (e + 1) ≤ δ + 1 := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    have : (e : ℝ) ≤ 2 * δ ^ 2 + δ := by exact_mod_cast he
    linarith [two_sq_add_add_one_le_exp (δ : ℝ) hd]
  calc Real.log (max 1
        (house ((((monicShiftedReciprocal δ (e : 𝓞 K) G₀).coeff i).coeff j : 𝓞 K) : K)))
      ≤ Real.log (B ^ δ) := Real.log_le_log (by positivity) (max_le (one_le_pow₀ hB1) hh)
    _ = δ * (Real.log (δ + 1) + L + δ * Real.log (e + 1)) := by
        rw [Real.log_pow, hB, Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow]
    _ ≤ δ * (δ + L + δ * (δ + 1)) := by gcongr
    _ ≤ (δ + 2) ^ 3 * (L + 1) := by
        nlinarith [mul_nonneg (pow_nonneg hd 3) hL, mul_nonneg (pow_nonneg hd 2) hL,
          mul_nonneg hd hL, pow_nonneg hd 2, pow_nonneg hd 3]

end ShiftedReciprocalHouseBound

-- Project 11 · P.M64744 · lines 17–245
section ScaledIntegralModelAssembly

/-- Monotonicity of `polyHeightBound` in the log-house bound `Λ`. -/
theorem polyHeightBound.mono {K : Type} [Field K] [NumberField K] {P : (𝓞 K)[X][X]} {n : ℕ}
    {Λ Λ' : ℝ} (h : polyHeightBound P n Λ) (hΛ : Λ ≤ Λ') : polyHeightBound P n Λ' :=
  ⟨h.1, fun k => ⟨(h.2 k).1, fun j => ((h.2 k).2 j).trans hΛ⟩⟩

private theorem iterated_height_bounds_le_ninth_power (δ : ℕ) (hδ : 1 ≤ δ) (L : ℝ) (hL : 0 ≤ L) :
    0 ≤ ((δ : ℝ) + 2) ^ 3 * (L + 1) ∧
    0 ≤ ((δ : ℝ) + 2) ^ 3 * (((δ : ℝ) + 2) ^ 3 * (L + 1) + 1) ∧
    ((δ : ℝ) + 2) ^ 3 * (L + 1) ≤ 5 * ((δ : ℝ) + 2) ^ 9 * (L + 1) ∧
    ((δ : ℝ) + 2) ^ 3 * (((δ : ℝ) + 2) ^ 3 * (L + 1) + 1) ≤ 5 * ((δ : ℝ) + 2) ^ 9 * (L + 1) ∧
    ((2 * δ ^ 3 : ℕ) : ℝ) * (((δ : ℝ) + 2) ^ 3 * (((δ : ℝ) + 2) ^ 3 * (L + 1) + 1) +
      Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4)) ≤ 5 * ((δ : ℝ) + 2) ^ 9 * (L + 1) := by
  have hδr : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hThreeLe : (3 : ℝ) ≤ (δ : ℝ) + 2 := by linarith
  have hp : (27 : ℝ) ≤ ((δ : ℝ) + 2) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hThreeLe 3; norm_num at this; linarith
  have hn : ((2 * δ ^ 3 : ℕ) : ℝ) ≤ 2 * ((δ : ℝ) + 2) ^ 3 := by
    push_cast; gcongr; linarith
  have hnNonneg : (0 : ℝ) ≤ ((2 * δ ^ 3 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hLogLe := Real.log_le_sub_one_of_pos
    (show (0 : ℝ) < 4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4 by positivity)
  have hLogNonneg : 0 ≤ Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4) := Real.log_nonneg (by linarith)
  have hPowNine : ((δ : ℝ) + 2) ^ 9 =
      ((δ : ℝ) + 2) ^ 3 * ((δ : ℝ) + 2) ^ 3 * ((δ : ℝ) + 2) ^ 3 := by ring
  rw [hPowNine]
  generalize ((δ : ℝ) + 2) ^ 3 = p at *
  generalize Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4) = l at *
  generalize ((2 * δ ^ 3 : ℕ) : ℝ) = n at *
  have hu : 1 ≤ L + 1 := by linarith
  generalize L + 1 = u at *
  have hpu : 1 ≤ p * u := by nlinarith
  have hpp : 27 * p ≤ p * p := by nlinarith
  have hGrowth : p * (p * u + 1) ≤ 2 * (p * p * u) := by nlinarith
  have hl : l ≤ p * p * u / 2 := by nlinarith
  refine ⟨by positivity, by positivity, by nlinarith, by nlinarith, ?_⟩
  calc n * (p * (p * u + 1) + l) ≤ (2 * p) * (2 * (p * p * u) + p * p * u / 2) :=
        mul_le_mul hn (by linarith) (by positivity) (by positivity)
    _ = 5 * (p * p * p) * u := by ring

private theorem log_succ_add_log_two_le (e δ : ℕ) (he : e ≤ 2 * δ ^ 2 + δ) :
    Real.log (e + 1) + Real.log 2 ≤ 2 * δ + 2 := by
  have heSuccLe : ((e : ℝ) + 1) ≤ 2 * ((δ : ℝ) + 1) ^ 2 := by
    have : (e : ℝ) ≤ 2 * (δ : ℝ) ^ 2 + δ := by exact_mod_cast he
    nlinarith
  have h1 : Real.log (e + 1) ≤ Real.log 2 + 2 * Real.log ((δ : ℝ) + 1) := by
    calc Real.log (e + 1) ≤ Real.log (2 * ((δ : ℝ) + 1) ^ 2) := Real.log_le_log (by positivity) heSuccLe
      _ = Real.log 2 + 2 * Real.log ((δ : ℝ) + 1) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  have h2 : Real.log ((δ : ℝ) + 1) ≤ δ := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (δ : ℝ) + 1 by positivity); linarith
  have h3 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
  linarith

private theorem pow_four_mul_add_le_pow_six (δ : ℕ) {A c : ℝ} (hA : 1 ≤ A) (hc : c ≤ 2 * δ + 2) :
    ((δ : ℝ) + 2) ^ 4 * (A + c) ≤ ((δ : ℝ) + 2) ^ 6 * A := by
  have h1 : A + c ≤ ((δ : ℝ) + 2) ^ 2 * A := by
    have h0 : (0 : ℝ) ≤ δ := by positivity
    have e : ((δ : ℝ) + 2) ^ 2 * A = A + ((δ : ℝ) ^ 2 + 4 * δ + 3) * A := by ring
    have h2 : ((δ : ℝ) ^ 2 + 4 * δ + 3) * 1 ≤ ((δ : ℝ) ^ 2 + 4 * δ + 3) * A :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    nlinarith
  calc ((δ : ℝ) + 2) ^ 4 * (A + c) ≤ ((δ : ℝ) + 2) ^ 4 * (((δ : ℝ) + 2) ^ 2 * A) := by gcongr
    _ = ((δ : ℝ) + 2) ^ 6 * A := by ring

private theorem absoluteLogHeight_nonneg' {K : Type} [Field K] [NumberField K] (x : K) :
    0 ≤ absoluteLogHeight x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem absoluteLogHeight_zero' {K : Type} [Field K] [NumberField K] :
    absoluteLogHeight (0 : K) = 0 := by
  simp [absoluteLogHeight, Height.logHeight₁_zero]

/-- Assemble an `IntegralModel`, unramified-at-infinity `CurveModel`, and coordinate height
transfer from a scaled integral bivariate polynomial `G₀`. -/
theorem exists_integralModel_of_scaled_bivariate (δ : ℕ) (K : Type) [Field K] [NumberField K]
    (i : K →+* AlgebraicNumbers) (G : MvPolynomial (Fin 2) K) (H : ℝ) (hδ : G.totalDegree ≤ δ)
    (hG : IsHighGenusCurve (MvPolynomial.map i G))
    (hH : ∀ m, absoluteLogHeight (G.coeff m) ≤ H)
    (G₀ : MvPolynomial (Fin 2) (𝓞 K)) (c : K) (hc : c ≠ 0)
    (hG₀ : G₀.map (algebraMap (𝓞 K) K) = c • G) (L : ℝ) (hL : 0 ≤ L)
    (hCoeffLogHouse : ∀ idx, Real.log (max 1 (house ((G₀.coeff idx : 𝓞 K) : K))) ≤ L) :
    ∃ (M : IntegralModel K δ (5 * (δ + 2) ^ 9 * (L + 1))) (Ω : Type) (_ : Field Ω)
      (_ : Algebra AlgebraicNumbers Ω) (C : CurveModel Ω) (y : Ω) (g : ℕ),
      M.IsModel i C y ∧ C.unramifiedAtInf ∧ 2 ≤ g ∧ Genus Ω g ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j,
        absoluteLogHeight (P j) ≤ (δ + 2) ^ 6 * (H + 1) ∨
          ∃ t₀ y₀ : K, evalModel (RingHom.id K) t₀ y₀ M.g = 0 ∧
            absoluteLogHeight (P j) ≤ (δ + 2) ^ 6 * (H + 1 + absoluteLogHeight t₀) := by
  have hG' := hG
  obtain ⟨hirr, Ω, _, _, x, y, gg, hx, hgen, hxy, hg2, hGenus⟩ := hG
  have halg : Function.Injective (algebraMap (𝓞 K) K) := FaithfulSMul.algebraMap_injective _ _
  set f : 𝓞 K →+* AlgebraicNumbers := i.comp (algebraMap (𝓞 K) K) with hfdef
  have hf : Function.Injective f := i.injective.comp halg
  have hfK : Function.Injective (mapRingHom f) := fun p q h => Polynomial.map_injective f hf h
  set F := MvPolynomial.map f G₀ with hFdef
  have hFEq : F = MvPolynomial.C (i c) * MvPolynomial.map i G := by
    rw [hFdef, hfdef, ← MvPolynomial.map_map, hG₀, MvPolynomial.smul_eq_C_mul, map_mul,
      MvPolynomial.map_C]
  have hFIrr : Irreducible F := by
    rw [hFEq]
    exact (irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr ((map_ne_zero i).mpr hc)).map
      MvPolynomial.C)).mpr hirr
  have hFAevalZero : MvPolynomial.aeval ![x, y] F = 0 := by rw [hFEq, map_mul, hxy, mul_zero]
  have hMapLarge : IsHighGenusCurve (MvPolynomial.map i (G₀.map (algebraMap (𝓞 K) K))) := by
    rw [MvPolynomial.map_map]
    exact ⟨hFIrr, Ω, inferInstance, inferInstance, x, y, gg, hx, hgen, hFAevalZero, hg2, hGenus⟩
  have hDegPos : 0 < (bivariateToNestedPoly G₀).natDegree := by
    have h := natDegree_bivariateToNestedPoly_pos hMapLarge
    rwa [bivariateToNestedPoly_map, natDegree_map_eq_of_injective
      (fun p q h => Polynomial.map_injective _ halg h)] at h
  have hDegEq : (bivariateToNestedPoly F).natDegree = (bivariateToNestedPoly G₀).natDegree := by
    rw [hFdef, bivariateToNestedPoly_map, natDegree_map_eq_of_injective hfK]
  have hTotalDegLe : G₀.totalDegree ≤ δ := by
    have h1 : (G₀.map (algebraMap (𝓞 K) K)).totalDegree = G₀.totalDegree := by
      unfold MvPolynomial.totalDegree; rw [MvPolynomial.support_map_of_injective _ halg]
    rw [← h1, hG₀]; exact (MvPolynomial.totalDegree_smul_le c G).trans hδ
  have hDegLe : (bivariateToNestedPoly G₀).natDegree ≤ δ :=
    (natDegree_bivariateToNestedPoly_le G₀).trans hTotalDegLe
  have hδ1 : 1 ≤ δ := hDegPos.trans_le hDegLe
  have hH0 : 0 ≤ H := by
    have hz : G.coeff (Finsupp.single 0 (δ + 1)) = 0 := by
      apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
      rw [Finsupp.support_single _ (by omega), Finset.sum_singleton, Finsupp.single_eq_same]
      omega
    have h := hH (Finsupp.single 0 (δ + 1))
    rwa [hz, absoluteLogHeight_zero'] at h
  obtain ⟨e, he, hlead, hsep⟩ := exists_small_separable_specialization G₀ i δ hTotalDegLe hFIrr hDegPos
  obtain ⟨C, hTEq, hCDeg⟩ := exists_curveModel_inv_sub_of_irreducible F x y (e : AlgebraicNumbers)
    hx hgen hFAevalZero hFIrr
  have hxe : x - (e : Ω) ≠ 0 := by
    intro h
    apply hx
    rw [sub_eq_zero.mp h, ← map_natCast (algebraMap AlgebraicNumbers Ω) e]
    exact isAlgebraic_algebraMap _
  have hTEq' : C.t = (x - (e : Ω))⁻¹ := by rw [hTEq, map_natCast]
  have htx : (x - (e : Ω)) * C.t = 1 := by rw [hTEq']; exact mul_inv_cancel₀ hxe
  set g := monicShiftedReciprocal δ (e : 𝓞 K) G₀ with hgdef
  have hgMonic : g.Monic := monic_monicShiftedReciprocal δ _ G₀
  have hgDeg : g.natDegree = (bivariateToNestedPoly G₀).natDegree :=
    natDegree_monicShiftedReciprocal δ _ G₀
  have hw : ∀ k, (g.coeff k).natDegree ≤ δ * (g.natDegree - k) :=
    natDegree_coeff_monicShiftedReciprocal_le _ hTotalDegLe
  have hsize := log_max_one_house_monicShiftedReciprocal_le G₀ hTotalDegLe hL hCoeffLogHouse he
  set φ : K →+* Ω := (algebraMap AlgebraicNumbers Ω).comp i with hφ
  have hLeadNe : (bivariateToNestedPoly G₀).leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hDegPos)
  have hLeadEval :
      (bivariateToNestedPoly G₀).leadingCoeff.eval₂ (φ.comp (algebraMap (𝓞 K) K)) x =
        aeval x ((bivariateToNestedPoly G₀).leadingCoeff.map f) := by
    rw [aeval_def, eval₂_map]; rfl
  have hLeadEvalNe :
      (bivariateToNestedPoly G₀).leadingCoeff.eval₂ (φ.comp (algebraMap (𝓞 K) K)) x ≠ 0 := by
    rw [hLeadEval]; intro h; exact hx ⟨_, (Polynomial.map_ne_zero_iff hf).mpr hLeadNe, h⟩
  set a : Ω :=
    (bivariateToNestedPoly G₀).leadingCoeff.eval₂ (φ.comp (algebraMap (𝓞 K) K)) x * C.t ^ δ
    with hadef
  have ha0 : a ≠ 0 := mul_ne_zero hLeadEvalNe (pow_ne_zero _ (by rw [hTEq']; exact inv_ne_zero hxe))
  have hax : a ∈ AlgebraicNumbers⟮x⟯ := by
    refine mul_mem ?_ (pow_mem ?_ _)
    · rw [hLeadEval]
      exact algebra_adjoin_le_adjoin AlgebraicNumbers {x}
        (aeval_mem_adjoin_singleton AlgebraicNumbers x)
    · rw [hTEq']; exact inv_mem (sub_mem (mem_adjoin_simple_self AlgebraicNumbers x)
        (IntermediateField.natCast_mem _ e))
  have hEvalZero : MvPolynomial.eval₂ (φ.comp (algebraMap (𝓞 K) K)) ![x, y] G₀ = 0 := by
    have h : MvPolynomial.aeval ![x, y] F =
        MvPolynomial.eval₂ (φ.comp (algebraMap (𝓞 K) K)) ![x, y] G₀ := by
      rw [MvPolynomial.aeval_def, hFdef, MvPolynomial.eval₂_map]; rfl
    rw [← h, hFAevalZero]
  have hEvalG : evalModel φ C.t (a * y) g = 0 := by
    rw [evalModel_monicShiftedReciprocal φ G₀ hTotalDegLe hDegPos e x y C.t htx,
      hEvalZero, mul_zero]
  have hadj : AlgebraicNumbers⟮C.t, a * y⟯ = ⊤ := by
    have h := adjoin_inv_sub_mul_eq_top x y a (e : AlgebraicNumbers) hgen ha0 hax
    rwa [← hTEq] at h
  have hAevalInj : Function.Injective (aeval C.t : AlgebraicNumbers[X] →ₐ[AlgebraicNumbers] Ω) :=
    transcendental_iff_injective.mp C.transcendental
  have hcomp : (aeval C.t).toRingHom.comp (mapRingHom f) =
      eval₂RingHom (φ.comp (algebraMap (𝓞 K) K)) C.t := by
    refine Polynomial.ringHom_ext (fun r => ?_) ?_ <;> simp [hfdef, hφ]
  have hp0 : (g.map (mapRingHom f)).eval₂ (aeval C.t).toRingHom (a * y) = 0 := by
    rw [eval₂_map, hcomp]; exact hEvalG
  have hpdeg : (g.map (mapRingHom f)).natDegree = C.deg := by
    rw [natDegree_map_eq_of_injective hfK, hgDeg, hCDeg, hDegEq]
  have hCurve := separable_map_of_monic_eval₂_eq_zero C (g.map (mapRingHom f))
    (hgMonic.map _) (a * y) hp0 hpdeg hadj
  rw [Polynomial.map_map] at hCurve
  obtain ⟨hLambda1, hLambda2, h1, h2, h3⟩ := iterated_height_bounds_le_ninth_power δ hδ1 L hL
  obtain ⟨B, Δ, hDerivDiv, hΔ, hBSpec, hΔSpec⟩ := exists_derivDiv_and_discriminant_bound g δ
    (((δ : ℝ) + 2) ^ 3 * (L + 1)) hLambda1 hgMonic
    (by rw [hgDeg]; exact hDegPos) (by rw [hgDeg]; exact hDegLe) hw hsize
    ⟨Ω, inferInstance, (aeval C.t).toRingHom.comp (mapRingHom f), hAevalInj.comp hfK, hCurve⟩
  obtain ⟨R, hRBound, hRZeros, hRSpec⟩ :=
    exists_separable_radical_with_height_bound Δ (2 * δ ^ 3) _ hLambda2 hΔ hΔSpec
  have hDeltaLe : δ ≤ 2 * δ ^ 3 := by nlinarith [Nat.le_self_pow (by norm_num : 3 ≠ 0) δ]
  have hδδ' : δ * δ ≤ 2 * δ ^ 3 := by nlinarith [Nat.le_self_pow (by norm_num : 3 ≠ 0) δ]
  have hApproxBound : polyHeightBound g (2 * δ ^ 3) (5 * ((δ : ℝ) + 2) ^ 9 * (L + 1)) := by
    refine ⟨by rw [hgDeg]; omega, fun k => ⟨?_, fun j => (hsize k j).trans h1⟩⟩
    calc (g.coeff k).natDegree ≤ δ * (g.natDegree - k) := hw k
      _ ≤ δ * δ := Nat.mul_le_mul_left _ (by rw [hgDeg]; omega)
      _ ≤ 2 * δ ^ 3 := hδδ'
  refine ⟨⟨g, B, Δ, R, hgMonic, by rw [hgDeg]; exact hDegLe, hw, hDerivDiv, hΔ, hRBound, hRZeros,
    ⟨hApproxBound, hBSpec.mono h2, hΔSpec.mono h2, hRSpec.mono h3⟩⟩,
    Ω, inferInstance, inferInstance, C, a * y, gg,
    ⟨hEvalG, hadj, hCDeg.trans (hDegEq.trans hgDeg.symm)⟩, ?_, hg2, hGenus, ?_⟩
  · intro v hv
    have hv' : v.1 (x - algebraMap AlgebraicNumbers Ω e) < 1 := by
      rw [hTEq, map_inv₀] at hv; exact (one_lt_inv_iff₀.mp hv).2
    have hLeadNe2 : (bivariateToNestedPoly F).leadingCoeff.eval (e : AlgebraicNumbers) ≠ 0 := by
      rw [hFdef, bivariateToNestedPoly_map, leadingCoeff_map_of_injective hfK, coe_mapRingHom,
        eval_natCast_map]
      exact (map_ne_zero_iff f hf).mpr hlead
    have hSeparable : ((bivariateToNestedPoly F).map (evalRingHom (e : AlgebraicNumbers))).Separable := by
      have h := hsep.map (f := i)
      rw [Polynomial.map_map, Polynomial.map_map] at h
      rw [hFdef, bivariateToNestedPoly_map, Polynomial.map_map]
      convert h using 2
      refine Polynomial.ringHom_ext (fun r => ?_) ?_ <;> simp [hfdef]
    have h := place_val_sub_eq_exp_neg_one F x y (e : AlgebraicNumbers) hgen hFAevalZero
      hLeadNe2 hSeparable v hv'
    rw [hTEq, map_inv₀, h, ← WithZero.exp_neg, neg_neg]
  · intro P hP j
    have hBound := absoluteLogHeight_coord_le_of_eval_ne_zero G δ H hδ hH P hP
      (bivariateToNestedPoly_map_eval_ne_zero hG' (P 0)) j
    by_cases hPe : P 0 = (e : K)
    · left
      have h0 : absoluteLogHeight (P 0) ≤ 2 * δ + 2 := by
        have h := absoluteLogHeight_natCast_add_inv_le e (0 : K)
        rw [inv_zero, add_zero, absoluteLogHeight_zero', zero_add] at h
        rw [hPe]; linarith [log_succ_add_log_two_le e δ he]
      exact hBound.trans (pow_four_mul_add_le_pow_six δ (by linarith) h0)
    · right
      have hsub : P 0 - (e : K) ≠ 0 := sub_ne_zero.mpr hPe
      refine ⟨(P 0 - e)⁻¹,
        (bivariateToNestedPoly G₀).leadingCoeff.eval₂
          ((RingHom.id K).comp (algebraMap (𝓞 K) K)) (P 0) * (P 0 - e)⁻¹ ^ δ * P 1, ?_, ?_⟩
      · have hP' : ![P 0, P 1] = P := by ext k; fin_cases k <;> rfl
        have hEvalZero2 : MvPolynomial.eval₂ ((RingHom.id K).comp (algebraMap (𝓞 K) K))
            ![P 0, P 1] G₀ = 0 := by
          rw [hP', RingHom.id_comp, ← MvPolynomial.eval_map, hG₀, MvPolynomial.smul_eval, hP,
            mul_zero]
        show evalModel (RingHom.id K) _ _ g = 0
        rw [evalModel_monicShiftedReciprocal (RingHom.id K) G₀ hTotalDegLe hDegPos e (P 0) (P 1) _
            (mul_inv_cancel₀ hsub), hEvalZero2, mul_zero]
      · have hP0 : P 0 = (e : K) + ((P 0 - e)⁻¹)⁻¹ := by rw [inv_inv]; ring
        have h0 : absoluteLogHeight (P 0) ≤ absoluteLogHeight (P 0 - e)⁻¹ + (2 * δ + 2) := by
          have h := absoluteLogHeight_natCast_add_inv_le e (P 0 - e)⁻¹
          rw [← hP0] at h; linarith [log_succ_add_log_two_le e δ he]
        have hA : 1 ≤ H + 1 + absoluteLogHeight (P 0 - e)⁻¹ := by
          linarith [absoluteLogHeight_nonneg' (P 0 - e)⁻¹]
        calc absoluteLogHeight (P j) ≤ ((δ : ℝ) + 2) ^ 4 * (H + 1 + absoluteLogHeight (P 0)) :=
              hBound
          _ ≤ ((δ : ℝ) + 2) ^ 4 * ((H + 1 + absoluteLogHeight (P 0 - e)⁻¹) + (2 * δ + 2)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ ≤ _ := pow_four_mul_add_le_pow_six δ hA le_rfl

end ScaledIntegralModelAssembly

end MordellPlaneCurvesReading
