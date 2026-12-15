/- Reading edition
For total specializations, proves inverse, rational, power and polynomial evaluation
rules, compares rational heights with heights in number fields, and evaluates
primitive-element expansions, assembling a specialization height statement.
-/

import P.Arithmetic.F.FinitenessOverFinitelyGeneratedFields
import P.Arithmetic.P.PartialSpecializationValues
import P.Arithmetic.P.PrimitiveElementPresentation
import P.Arithmetic.I.InterpolationCoefficientHeightBound
import P.Arithmetic.M.MonicFamilyRootHeights
import P.Arithmetic.D.DiscriminantBoundFromMonicGenerators

noncomputable section

open MvPolynomial ArithmeticCore.V NumberField Module Height

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.PrimitiveElementSpecialization2

open ArithmeticCore.ImportedLogarithmicSpecialAck ArithmeticCore.ImportedLogarithmicSpecialAck.PartialSpecialization

section PrimeUnder

variable {F E : Type} [Field F] [Field E]

theorem val_zero4 (z : RationalPoint2 F E) : z.val 0 = 0 := by
  rw [val_eq_map_of_mem z z.A.zero_mem]
  exact map_zero z.φ

theorem inv_mem_and_val_inv5 {π : RationalPoint2 F E} (hπ : IsFieldPlace π) {a : F} (ha : a ∈ π.A) (h0 : π.val a ≠ 0) :
    a⁻¹ ∈ π.A ∧ π.val a⁻¹ = (π.val a)⁻¹ := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact h0 (val_zero4 π)
  rcases hπ a⁻¹ with h | ⟨h1, h2⟩
  · refine ⟨h, ?_⟩
    have hm := mem_and_val_mul π ha h
    rw [mul_inv_cancel₀ ha0, val_one2] at hm
    exact (eq_inv_of_mul_eq_one_right hm.symm)
  · rw [inv_inv] at h2
    exact absurd h2 h0

theorem mem_and_val_sum {α : Type} (z : RationalPoint2 F E) (s : Finset α) (c : α → F) (hc : ∀ x ∈ s, c x ∈ z.A) :
    (∑ x ∈ s, c x) ∈ z.A ∧ z.val (∑ x ∈ s, c x) = ∑ x ∈ s, z.val (c x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [z.A.zero_mem, val_zero4]
  | insert x s hx ih =>
    have hcx : c x ∈ z.A := hc x (Finset.mem_insert_self x s)
    have ih' := ih fun y hy => hc y (Finset.mem_insert_of_mem hy)
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact ⟨z.A.add_mem hcx ih'.1, by rw [mem_and_val_add z hcx ih'.1, ih'.2]⟩

variable [CharZero E]

theorem ratCast_mem_and_val4 [CharZero F] {π : RationalPoint2 F E} (hπ : IsFieldPlace π) (q : ℚ) : (q : F) ∈ π.A ∧ π.val q = q := by
  have hint : ∀ m : ℤ, (m : F) ∈ π.A ∧ π.val m = m := fun m => by
    have hm : (m : F) ∈ π.A := intCast_mem π.A m
    refine ⟨hm, ?_⟩
    rw [val_eq_map_of_mem π hm]
    have : (⟨(m : F), hm⟩ : π.A) = (m : π.A) := Subtype.ext (by simp)
    rw [this, map_intCast]
  obtain ⟨hd, hDenNe⟩ := hint q.den
  have hValDenNe : π.val ((q.den : ℤ) : F) ≠ 0 := by
    rw [hDenNe]
    exact_mod_cast q.den_nz
  obtain ⟨hdi, hDenInv⟩ := inv_mem_and_val_inv5 hπ hd hValDenNe
  obtain ⟨hn, hNumMem⟩ := hint q.num
  have hq : (q : F) = (q.num : F) * ((q.den : ℤ) : F)⁻¹ := by
    rw [← div_eq_mul_inv, Rat.cast_def]
    push_cast
    rfl
  rw [hq]
  refine ⟨π.A.mul_mem hn hdi, ?_⟩
  rw [mem_and_val_mul π hn hdi, hNumMem, hDenInv, hDenNe, ← div_eq_mul_inv]
  push_cast
  exact_mod_cast (Rat.num_div_den q)

end PrimeUnder

section LogBounds2

theorem den_le_mulHeight {E : Type} [Field E] [NumberField E] (q : ℚ) : (q.den : ℝ) ≤ mulHeight₁ (q : E) := by
  obtain ⟨m, hm, hle, hint⟩ := NumberField.exists_nat_le_mulHeight₁ (q : E)
  have h1 : IsIntegral ℤ ((m : ℚ) * q) := by
    have : IsIntegral ℤ (algebraMap ℚ E ((m : ℚ) * q)) := by simpa using hint
    exact isIntegral_algebraMap_iff.mp this
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h1
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  have hq : q = Rat.divInt z m := by
    rw [Rat.divInt_eq_div]
    push_cast
    rw [eq_intCast] at hz
    rw [hz]
    field_simp
  have hd : (q.den : ℤ) ∣ m := hq ▸ Rat.den_dvd z m
  have : q.den ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (by exact_mod_cast hd)
  calc (q.den : ℝ) ≤ m := by exact_mod_cast this
    _ ≤ _ := hle

theorem logHeight_rat_le_algebraMap2 {E : Type} [Field E] [NumberField E] (q : ℚ) :
    logHeight₁ q ≤ logHeight₁ (algebraMap ℚ E q) := by
  have h1 := den_le_mulHeight (E := E) q
  have h2 : (q.num.natAbs : ℝ) ≤ mulHeight₁ (q : E) := by
    rcases eq_or_ne q 0 with rfl | hqPos2
    · simp
    · have := den_le_mulHeight (E := E) q⁻¹
      rwa [Rat.cast_inv, mulHeight₁_inv, Rat.den_inv_of_ne_zero hqPos2] at this
  rw [logHeight₁, logHeight₁, Rat.mulHeight₁_eq_max, eq_ratCast]
  apply Real.log_le_log
  · have : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    exact lt_of_lt_of_le this (by push_cast; exact le_max_right _ _)
  · push_cast
    exact max_le (by exact_mod_cast h2) (by exact_mod_cast h1)

end LogBounds2

section Values

variable {F E : Type} [Field F] [Field E]

theorem mem_and_val_pow (z : RationalPoint2 F E) {a : F} (ha : a ∈ z.A) (j : ℕ) : a ^ j ∈ z.A ∧ z.val (a ^ j) = z.val a ^ j := by
  induction j with
  | zero => exact ⟨by rw [pow_zero]; exact z.A.one_mem, by simp [val_one2]⟩
  | succ j ih =>
    rw [pow_succ, pow_succ]
    exact ⟨z.A.mul_mem ih.1 ha, by rw [mem_and_val_mul z ih.1 ha, ih.2]⟩

variable [CharZero F] [CharZero E]

theorem aeval_mem_and_val_eval {π : RationalPoint2 F E} (hπ : IsFieldPlace π) {r : ℕ} {t : Fin r → F} {t₀ : Fin r → ℚ}
    (ht : ∀ j, t j ∈ π.A ∧ π.val (t j) = t₀ j) (R : MvPolynomial (Fin r) ℚ) :
    MvPolynomial.aeval t R ∈ π.A ∧ π.val (MvPolynomial.aeval t R) = (MvPolynomial.eval t₀ R : E) := by
  obtain ⟨h1, h2⟩ := mem_and_val_aeval_rat2 π (ratCast_mem_and_val4 hπ) t (fun j => (ht j).1) R
  refine ⟨h1, ?_⟩
  rw [h2]
  simp only [fun j => (ht j).2]
  clear h1 h2
  induction R using MvPolynomial.induction_on with
  | C q => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem primitive_expansion_mem_and_val {π : RationalPoint2 F E} (hπ : IsFieldPlace π) {r n : ℕ} {t : Fin r → F} {t₀ : Fin r → ℚ}
    (ht : ∀ j, t j ∈ π.A ∧ π.val (t j) = t₀ j) {θ : F} (hθ : θ ∈ π.A) (a : Fin n → MvPolynomial (Fin r) ℚ)
    (b : MvPolynomial (Fin r) ℚ) (hb : MvPolynomial.eval t₀ b ≠ 0) :
    (∑ j, MvPolynomial.aeval t (a j) / MvPolynomial.aeval t b * θ ^ (j : ℕ)) ∈ π.A ∧
      π.val (∑ j, MvPolynomial.aeval t (a j) / MvPolynomial.aeval t b * θ ^ (j : ℕ)) =
        ∑ j, ((MvPolynomial.eval t₀ (a j) / MvPolynomial.eval t₀ b : ℚ) : E) * π.val θ ^ (j : ℕ) := by
  obtain ⟨hb1, hb2⟩ := aeval_mem_and_val_eval (E := E) hπ ht b
  have hEvalNe36 : π.val (MvPolynomial.aeval t b) ≠ 0 := by
    rw [hb2]
    exact_mod_cast hb
  obtain ⟨hi1, hInv⟩ := inv_mem_and_val_inv5 hπ hb1 hEvalNe36
  have hCoeffMem : ∀ j : Fin n, MvPolynomial.aeval t (a j) / MvPolynomial.aeval t b * θ ^ (j : ℕ) ∈ π.A ∧
      π.val (MvPolynomial.aeval t (a j) / MvPolynomial.aeval t b * θ ^ (j : ℕ)) =
        ((MvPolynomial.eval t₀ (a j) / MvPolynomial.eval t₀ b : ℚ) : E) * π.val θ ^ (j : ℕ) := fun j => by
    obtain ⟨hEvalMem, hEvalNe⟩ := aeval_mem_and_val_eval (E := E) hπ ht (a j)
    obtain ⟨hp1, hp2⟩ := mem_and_val_pow π hθ j
    rw [div_eq_mul_inv]
    have hq : MvPolynomial.aeval t (a j) * (MvPolynomial.aeval t b)⁻¹ ∈ π.A := π.A.mul_mem hEvalMem hi1
    refine ⟨π.A.mul_mem hq hp1, ?_⟩
    rw [mem_and_val_mul π hq hp1, mem_and_val_mul π hEvalMem hi1, hEvalNe, hInv, hb2, hp2]
    push_cast
    rw [div_eq_mul_inv]
  obtain ⟨hs1, hSumMem⟩ := mem_and_val_sum π Finset.univ _ fun j _ => (hCoeffMem j).1
  exact ⟨hs1, by rw [hSumMem]; exact Finset.sum_congr rfl fun j _ => (hCoeffMem j).2⟩

end Values

end ArithmeticCore.ImportedLogarithmicSpecialAck.PrimitiveElementSpecialization2

namespace ArithmeticCore.ImportedLogarithmicSpecialAck

open PrimitiveElementSpecialization2 PartialSpecialization Polynomial

theorem primitive_specialization_assembly : SpecializationFinitenessStep := by
  intro hPL hPG F ι _ _ _ r t C hFG hT
  classical
  obtain ⟨θ, P, u, v, ρ, hMonic, hirr, hHomog, hRelation, hadj, hρ, huv, hrep⟩ := exists_primitive_element_presentation2 hFG hT
  obtain ⟨A1, hA1Spec, hB1, hB1Bound⟩ := logHeight_interpolation_coeff_le P.natDegree
  obtain ⟨A2, hEtale, hTwoLe, hrNeTop⟩ := logHeight_root_le_of_monic_family P hMonic hHomog
  obtain ⟨D, K, hD, hDKSpec⟩ := exists_monic_int_specialization_bound P hMonic
  choose a b hb hx using hrep
  have hEvalNe3 : ∀ c : MvPolynomial (Fin r) ℚ, c ≠ 0 → MvPolynomial.aeval t c ≠ 0 := fun c hc h0 =>
    hc (hT.1 (by rw [h0, map_zero]))
  have hAlgMapNe : ∀ c : MvPolynomial (Fin r) ℚ, c ≠ 0 →
      algebraMap (MvPolynomial (Fin r) ℚ) (FractionRing (MvPolynomial (Fin r) ℚ)) c ≠ 0 := fun c hc =>
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hc
  let coord : (ι → F) → (ι × Fin P.natDegree → FractionRing (MvPolynomial (Fin r) ℚ)) := fun σ p =>
    algebraMap _ _ (a (σ p.1) p.2) / algebraMap _ _ (b (σ p.1))
  have hEvalLift : ∀ (x : F) (a' : Fin P.natDegree → MvPolynomial (Fin r) ℚ) (b' : MvPolynomial (Fin r) ℚ), b' ≠ 0 →
      (∀ j, algebraMap _ (FractionRing (MvPolynomial (Fin r) ℚ)) (a x j) / algebraMap _ _ (b x) *
        algebraMap _ _ b' = algebraMap _ _ (a' j)) →
      x = ∑ j, MvPolynomial.aeval t (a' j) / MvPolynomial.aeval t b' * θ ^ (j : ℕ) := by
    intro x a' b' hb' h
    rw [hx x]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have h1 := h j
    rw [div_mul_eq_mul_div, div_eq_iff (hAlgMapNe _ (hb x)), ← map_mul, ← map_mul] at h1
    have h2 := congrArg (MvPolynomial.aeval t) (IsFractionRing.injective _ _ h1)
    simp only [map_mul] at h2
    rw [div_eq_div_iff (hEvalNe3 _ (hb x)) (hEvalNe3 _ hb')]
    exact h2
  have hinj : Function.Injective coord := by
    intro σ σ' h
    funext i
    refine (hEvalLift (σ i) (a (σ' i)) (b (σ' i)) (hb _) fun j => ?_).trans (hx (σ' i)).symm
    have hij := congrFun h (i, j)
    simp only [coord] at hij
    rw [hij, div_mul_cancel₀ _ (hAlgMapNe _ (hb _))]
  let n := P.natDegree
  let N : ℕ := n ^ n
  let coeffAbsSum : ℝ := ∑ e ∈ Finset.range (N + 1), |C e|
  let discLogConst : ℝ := 2 * N * Real.log N + 2 * N * (n * n) * Real.log (1 + n) + 2 * N * (n * n) * |K|
  let totalConst : ℝ := N * |A1| + hA1Spec * n * (N * |A2| + hEtale * N + coeffAbsSum * (1 + discLogConst + N))
  refine ((hPG r (ι × Fin P.natDegree) ρ totalConst hρ).preimage hinj.injOn).subset ?_
  intro σ hσ
  rw [Set.mem_ofPred_eq] at hσ
  rw [Set.mem_preimage, Set.mem_ofPred_eq]
  intro a' b' t0 hab hEvalNe2 p
  obtain ⟨i0, hIndexSpec⟩ := p
  let tRat : Fin r → ℚ := fun j => (t0 j : ℚ)
  have hRhoEvalNe : MvPolynomial.eval tRat ρ ≠ 0 := fun h0 => hEvalNe2 (by rw [map_mul]; exact mul_eq_zero_of_left h0 _)
  have hEvalNe36 : MvPolynomial.eval tRat b' ≠ 0 := fun h0 => hEvalNe2 (by rw [map_mul]; exact mul_eq_zero_of_right _ h0)
  have hBNe : b' ≠ 0 := fun h0 => hEvalNe36 (by rw [h0, map_zero])
  have hSigmaExpand : ∀ i, σ i = ∑ j, MvPolynomial.aeval t (a' (i, j)) / MvPolynomial.aeval t b' * θ ^ (j : ℕ) :=
    fun i => hEvalLift (σ i) (fun j => a' (i, j)) b' hBNe fun j => hab (i, j)

  let f : Polynomial ℚ := P.map (MvPolynomial.eval tRat)
  have hFMonic : f.Monic := hMonic.map _
  have hFNatDegree : f.natDegree = n := hMonic.natDegree_map _
  have hFSeparable : f.Separable := by
    have h := congrArg (Polynomial.map (MvPolynomial.eval tRat)) huv
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      ← Polynomial.derivative_map] at h
    refine ⟨Polynomial.C (MvPolynomial.eval tRat ρ)⁻¹ * u.map (MvPolynomial.eval tRat),
      Polynomial.C (MvPolynomial.eval tRat ρ)⁻¹ * v.map (MvPolynomial.eval tRat), ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_add, h, ← Polynomial.C_mul, inv_mul_cancel₀ hRhoEvalNe, Polynomial.C_1]
  let E := f.SplittingField
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  have : NumberField E := ⟨⟩
  have hcard : Fintype.card (f.rootSet E) = n := by
    rw [Polynomial.card_rootSet_eq_natDegree hFSeparable (Polynomial.SplittingField.splits f), hFNatDegree]
  let e : Fin n ≃ f.rootSet E := (Fintype.equivFinOfCardEq hcard).symm
  let rk : Fin n → E := fun k => (e k : E)
  have rank_injective : Function.Injective rk := Subtype.val_injective.comp e.injective
  have rkRoot : ∀ k, Polynomial.aeval (rk k) f = 0 := fun k => (Polynomial.mem_rootSet.mp (e k).2).2
  have hPlaceExists : ∀ k, ∃ π : RationalPoint2 F E, IsFieldPlace π ∧ θ ∈ π.A ∧ π.val θ = rk k ∧
      ∀ i, t i ∈ π.A ∧ π.val (t i) = tRat i := fun k =>
    hPL F E r t θ P tRat (rk k) hT.1 hadj hMonic hirr hRelation (rkRoot k)
      (hFSeparable.aeval_derivative_ne_zero (rkRoot k))
  choose π hπ hThetaMem hThetaAux5 ht using hPlaceExists
  have hSigmaMem : ∀ k i, σ i ∈ (π k).A ∧ (π k).val (σ i) =
      ∑ j, ((MvPolynomial.eval tRat (a' (i, j)) / MvPolynomial.eval tRat b' : ℚ) : E) * rk k ^ (j : ℕ) := by
    intro k i
    rw [hSigmaExpand i, ← hThetaAux5 k]
    exact primitive_expansion_mem_and_val (hπ k) (ht k) (hThetaMem k) (fun j => a' (i, j)) b' hEvalNe36

  obtain ⟨g, hgProp, hgMem, hgEq, hgBound⟩ := hDKSpec t0
  let heightSum : ℝ := ∑ j, logHeight₁ ((t0 j : ℚ))
  let shiftedHeight : ℝ := 1 + heightSum
  have hSlotNonneg : 0 ≤ heightSum := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have hX1 : 1 ≤ shiftedHeight := by simp only [shiftedHeight]; linarith
  have hShiftedNonneg : 0 ≤ shiftedHeight := by linarith
  have hgen : Algebra.adjoin ℚ (Set.range fun k => (D : E) * rk k) = ⊤ := by
    rw [eq_top_iff, ← Polynomial.SplittingField.adjoin_rootSet f]
    refine Algebra.adjoin_le fun x hx => ?_
    have hD0 : (D : E) ≠ 0 := by exact_mod_cast hD.ne'
    have hx' : x = algebraMap ℚ E (D : ℚ)⁻¹ * ((D : E) * rk (e.symm ⟨x, hx⟩)) := by
      simp only [rk, Equiv.apply_symm_apply, map_inv₀, map_natCast]
      field_simp
    rw [hx']
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin ⟨_, rfl⟩)
  have hdisc := finrank_and_log_discr_le (E := E) (n := n) (m := n) (g := g) (x := fun k => (D : E) * rk k)
    (B := Real.exp (K * shiftedHeight)) hgProp hgMem (fun k => hgEq E (rk k) (rkRoot k)) hgen (Real.exp_pos _).le
    (fun i _ => hgBound i)
  let d := finrank ℚ E
  have hDPos : 1 ≤ d := Module.finrank_pos
  have hDLe : d ≤ N := hdisc.1
  have hDLeReal : (d : ℝ) ≤ N := by exact_mod_cast hDLe
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hDPos.trans hDLe
  have hTotalWeight : (totalWeight E : ℝ) = d := by exact_mod_cast NumberField.totalWeight_eq_finrank E
  let L : ℝ := Real.log |(discr E : ℝ)|
  have hLNonneg : 0 ≤ L := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero E))
  have hLogBound : Real.log (1 + n * Real.exp (K * shiftedHeight)) ≤ Real.log (1 + n) + |K| * shiftedHeight := by
    have he1 : 1 ≤ Real.exp (|K| * shiftedHeight) := Real.one_le_exp (by positivity)
    have hExpLe : Real.exp (K * shiftedHeight) ≤ Real.exp (|K| * shiftedHeight) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self K) hShiftedNonneg)
    have hNNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    calc Real.log (1 + n * Real.exp (K * shiftedHeight)) ≤ Real.log ((1 + n) * Real.exp (|K| * shiftedHeight)) := by
          apply Real.log_le_log (by positivity)
          nlinarith
      _ = Real.log (1 + n) + |K| * shiftedHeight := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  have hLBound2 : L ≤ discLogConst * shiftedHeight := by
    have h := hdisc.2
    have hLogNNonneg2 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    have hLogNonneg63 : 0 ≤ Real.log (1 + (n : ℝ)) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have hCoeffNonneg : (0 : ℝ) ≤ 2 * N * (n * n) := by positivity
    have hcast : ((n ^ n : ℕ) : ℝ) = (n : ℝ) ^ n := by push_cast; rfl
    calc L ≤ 2 * (n : ℝ) ^ n * (Real.log ((n : ℝ) ^ n) + n * n * Real.log (1 + n * Real.exp (K * shiftedHeight))) := h
      _ = 2 * N * (Real.log N + n * n * Real.log (1 + n * Real.exp (K * shiftedHeight))) := by
          simp only [N]; push_cast; ring
      _ ≤ 2 * N * (Real.log N + n * n * (Real.log (1 + n) + |K| * shiftedHeight)) := by gcongr
      _ = 2 * N * Real.log N + 2 * N * (n * n) * Real.log (1 + n) + 2 * N * (n * n) * |K| * shiftedHeight := by ring
      _ ≤ 2 * N * Real.log N * shiftedHeight + 2 * N * (n * n) * Real.log (1 + n) * shiftedHeight + 2 * N * (n * n) * |K| * shiftedHeight := by
          have h1 : 0 ≤ 2 * N * Real.log N := by positivity
          have h2 : 0 ≤ 2 * N * (n * n) * Real.log (1 + n) := by positivity
          nlinarith
      _ = discLogConst * shiftedHeight := by simp only [discLogConst]; ring
  have hHeightLe19 : ∀ j, logHeight₁ ((tRat j : ℚ) : E) ≤ d * logHeight₁ ((t0 j : ℚ)) := by
    intro j
    have h1 := log_height_one_int_cast_le2 (F := E) (t0 j)
    rw [hTotalWeight] at h1
    have h2 : Real.log (t0 j).natAbs ≤ logHeight₁ ((t0 j : ℚ)) := by
      rw [Rat.logHeight₁_eq_log_max]
      rcases Nat.eq_zero_or_pos (t0 j).natAbs with h0 | h0
      · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]
        exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity))
      · apply Real.log_le_log (by exact_mod_cast h0)
        simp
    calc logHeight₁ ((tRat j : ℚ) : E) = logHeight₁ ((t0 j : ℤ) : E) := by simp [tRat]
      _ ≤ d * Real.log (t0 j).natAbs := h1
      _ ≤ d * logHeight₁ ((t0 j : ℚ)) := by gcongr
  have hSE : ∑ j, logHeight₁ ((tRat j : ℚ) : E) ≤ N * heightSum := by
    calc ∑ j, logHeight₁ ((tRat j : ℚ) : E) ≤ ∑ j, (d : ℝ) * logHeight₁ ((t0 j : ℚ)) :=
          Finset.sum_le_sum fun j _ => hHeightLe19 j
      _ = d * heightSum := by rw [← Finset.mul_sum]
      _ ≤ N * heightSum := by gcongr

  have hr : ∀ k, logHeight₁ (rk k) ≤ N * |A2| + hEtale * (N * heightSum) := by
    intro k
    have h := hrNeTop E tRat (rk k) (rkRoot k)
    rw [hTotalWeight] at h
    have h1 : (d : ℝ) * A2 ≤ N * |A2| :=
      (mul_le_mul_of_nonneg_left (le_abs_self A2) (Nat.cast_nonneg d)).trans
        (mul_le_mul_of_nonneg_right hDLeReal (abs_nonneg A2))
    have h2 : hEtale * ∑ j, logHeight₁ ((tRat j : ℚ) : E) ≤ hEtale * (N * heightSum) := mul_le_mul_of_nonneg_left hSE hTwoLe
    linarith
  let leadCoeff := C d
  have hLeadLe : |leadCoeff| ≤ coeffAbsSum :=
    Finset.single_le_sum (f := fun e => |C e|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hDLe))
  have hSumNonneg : 0 ≤ coeffAbsSum := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hs : ∀ k, logHeight₁ ((π k).val (σ i0)) ≤ coeffAbsSum * (1 + discLogConst * shiftedHeight + N * heightSum) := by
    intro k
    have h := hσ E (π k) (hπ k) (fun j => (ht k j).1) (fun i => (hSigmaMem k i).1) i0
    simp only [fun j => (ht k j).2] at h
    have hY : 0 ≤ 1 + L + ∑ j, logHeight₁ ((tRat j : ℚ) : E) :=
      add_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _)
    calc logHeight₁ ((π k).val (σ i0)) ≤ leadCoeff * (1 + L + ∑ j, logHeight₁ ((tRat j : ℚ) : E)) := h
      _ ≤ |leadCoeff| * (1 + L + ∑ j, logHeight₁ ((tRat j : ℚ) : E)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hY
      _ ≤ coeffAbsSum * (1 + L + ∑ j, logHeight₁ ((tRat j : ℚ) : E)) := mul_le_mul_of_nonneg_right hLeadLe hY
      _ ≤ coeffAbsSum * (1 + discLogConst * shiftedHeight + N * heightSum) := by gcongr
  let γ : Fin n → ℚ := fun j => MvPolynomial.eval tRat (a' (i0, j)) / MvPolynomial.eval tRat b'
  have hEvalBound := hB1Bound E rk (fun k => (π k).val (σ i0)) (fun j => (γ j : E)) rank_injective (fun k => (hSigmaMem k i0).2) hIndexSpec
  rw [hTotalWeight] at hEvalBound
  have hsum : ∑ k, (logHeight₁ (rk k) + logHeight₁ ((π k).val (σ i0))) ≤
      n * (N * |A2| + hEtale * (N * heightSum) + coeffAbsSum * (1 + discLogConst * shiftedHeight + N * heightSum)) := by
    calc ∑ k, (logHeight₁ (rk k) + logHeight₁ ((π k).val (σ i0))) ≤
          ∑ _k : Fin n, (N * |A2| + hEtale * (N * heightSum) + coeffAbsSum * (1 + discLogConst * shiftedHeight + N * heightSum)) :=
          Finset.sum_le_sum fun k _ => add_le_add (hr k) (hs k)
      _ = n * (N * |A2| + hEtale * (N * heightSum) + coeffAbsSum * (1 + discLogConst * shiftedHeight + N * heightSum)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hA1 : (d : ℝ) * A1 ≤ N * |A1| * shiftedHeight := by
    have h1 : (d : ℝ) * A1 ≤ N * |A1| :=
      (mul_le_mul_of_nonneg_left (le_abs_self A1) (Nat.cast_nonneg d)).trans
        (mul_le_mul_of_nonneg_right hDLeReal (abs_nonneg A1))
    have h2 : (N : ℝ) * |A1| ≤ N * |A1| * shiftedHeight := le_mul_of_one_le_right (by positivity) hX1
    linarith
  have hConstNonneg : 0 ≤ discLogConst := by
    have hLogNNonneg2 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    have hLogNonneg63 : 0 ≤ Real.log (1 + (n : ℝ)) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    simp only [discLogConst]
    positivity
  have hinner : N * |A2| + hEtale * (N * heightSum) + coeffAbsSum * (1 + discLogConst * shiftedHeight + N * heightSum) ≤
      (N * |A2| + hEtale * N + coeffAbsSum * (1 + discLogConst + N)) * shiftedHeight := by
    have hSlotLeShift : heightSum ≤ shiftedHeight := by simp only [shiftedHeight]; linarith
    have e1 : (N : ℝ) * |A2| ≤ N * |A2| * shiftedHeight := le_mul_of_one_le_right (by positivity) hX1
    have e2 : hEtale * (N * heightSum) ≤ hEtale * N * shiftedHeight := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSlotLeShift (Nat.cast_nonneg N)) hTwoLe
    have hAffineLe : 1 + discLogConst * shiftedHeight + N * heightSum ≤ (1 + discLogConst + N) * shiftedHeight := by
      have : (N : ℝ) * heightSum ≤ N * shiftedHeight := mul_le_mul_of_nonneg_left hSlotLeShift (Nat.cast_nonneg N)
      have h' : (1 + discLogConst + N) * shiftedHeight = shiftedHeight + discLogConst * shiftedHeight + N * shiftedHeight := by ring
      rw [h']
      linarith
    have hScaledLe : coeffAbsSum * (1 + discLogConst * shiftedHeight + N * heightSum) ≤ coeffAbsSum * ((1 + discLogConst + N) * shiftedHeight) := mul_le_mul_of_nonneg_left hAffineLe hSumNonneg
    calc N * |A2| + hEtale * (N * heightSum) + coeffAbsSum * (1 + discLogConst * shiftedHeight + N * heightSum) ≤
          N * |A2| * shiftedHeight + hEtale * N * shiftedHeight + coeffAbsSum * ((1 + discLogConst + N) * shiftedHeight) := add_le_add (add_le_add e1 e2) hScaledLe
      _ = (N * |A2| + hEtale * N + coeffAbsSum * (1 + discLogConst + N)) * shiftedHeight := by ring
  calc logHeight₁ (MvPolynomial.eval (fun j => (t0 j : ℚ)) (a' (i0, hIndexSpec)) /
        MvPolynomial.eval (fun j => (t0 j : ℚ)) b') = logHeight₁ (γ hIndexSpec) := rfl
    _ ≤ logHeight₁ (algebraMap ℚ E (γ hIndexSpec)) := logHeight_rat_le_algebraMap2 _
    _ = logHeight₁ ((γ hIndexSpec : ℚ) : E) := by rw [eq_ratCast]
    _ ≤ d * A1 + hA1Spec * ∑ k, (logHeight₁ (rk k) + logHeight₁ ((π k).val (σ i0))) := hEvalBound
    _ ≤ N * |A1| * shiftedHeight + hA1Spec * (n * ((N * |A2| + hEtale * N + coeffAbsSum * (1 + discLogConst + N)) * shiftedHeight)) := by
        gcongr
        exact hsum.trans (mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg n))
    _ = totalConst * (1 + ∑ j, logHeight₁ ((t0 j : ℚ))) := by simp only [totalConst, shiftedHeight, heightSum]; ring

end ArithmeticCore.ImportedLogarithmicSpecialAck
