/- Reading edition
Develops values of field elements at complex points of the ring regular away from a pole,
integrality transfer, finitely many exceptional values, and an implicit derivative
identity for bivariate polynomial relations.
-/

import P.GeometricBounds.C.CurveArithmeticStatementsAndAssembly

noncomputable section

namespace ArithmeticCore.MilnorWood2.Algebra3

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open ArithmeticCore.MilnorWood2.Field ArithmeticCore.MilnorWood2.Genus2


namespace fiber_value_integral_bound
section GrowthEstimates4
variable {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩)

def toRegularOff (c : K) (hc : IsRegularAwayFromCenter j c) : regularOff2 j := ⟨j c, Algebra.subset_adjoin ⟨c, hc, rfl⟩⟩

lemma regularAway_add {a b : K} (ha : IsRegularAwayFromCenter j a) (hb : IsRegularAwayFromCenter j b) : IsRegularAwayFromCenter j (a + b) :=
  fun P h1 h2 => add_mem (ha P h1 h2) (hb P h1 h2)

lemma regularAway_mul {a b : K} (ha : IsRegularAwayFromCenter j a) (hb : IsRegularAwayFromCenter j b) : IsRegularAwayFromCenter j (a * b) :=
  fun P h1 h2 => mul_mem (ha P h1 h2) (hb P h1 h2)

lemma regularAway_algebraMap (a : k) : IsRegularAwayFromCenter j (algebraMap k K a) := fun _ h1 _ => h1 a

lemma regularAway_one : IsRegularAwayFromCenter j 1 := by simpa using regularAway_algebraMap j (1 : k)

lemma regularAway_neg {a : K} (ha : IsRegularAwayFromCenter j a) : IsRegularAwayFromCenter j (-a) := fun P h1 h2 => neg_mem (ha P h1 h2)

lemma toRegularOff_mul {a b : K} (ha : IsRegularAwayFromCenter j a) (hb : IsRegularAwayFromCenter j b) :
    toRegularOff j (a * b) (regularAway_mul j ha hb) = toRegularOff j a ha * toRegularOff j b hb := Subtype.ext (map_mul j a b)

lemma toRegularOff_add {a b : K} (ha : IsRegularAwayFromCenter j a) (hb : IsRegularAwayFromCenter j b) :
    toRegularOff j (a + b) (regularAway_add j ha hb) = toRegularOff j a ha + toRegularOff j b hb := Subtype.ext (map_add j a b)

lemma toRegularOff_algebraMap (a : k) : toRegularOff j (algebraMap k K a) (regularAway_algebraMap j a) = algebraMap k (regularOff2 j)
    a :=
  Subtype.ext (j.commutes a)

lemma toRegularOff_congr {a b : K} (h : a = b) (ha : IsRegularAwayFromCenter j a) (hb : IsRegularAwayFromCenter j b) : toRegularOff j a ha = toRegularOff j b hb
    := by
  subst h; rfl

def Val (χ : regularOff2 j →+* ℂ) (f : K) (w : ℂ) : Prop :=
  ∃ (c : K) (hc : IsRegularAwayFromCenter j c) (hcf : IsRegularAwayFromCenter j (c * f)), χ (toRegularOff j c hc) ≠ 0 ∧
    χ (toRegularOff j (c * f) hcf) = w * χ (toRegularOff j c hc)

variable {j} {χ : regularOff2 j →+* ℂ} {σ : k →+* ℂ}

lemma Val.unique2 {f : K} {w w' : ℂ} (h : Val j χ f w) (h' : Val j χ f w') : w = w' := by
  obtain ⟨c, hc, hcf, hc0, hw⟩ := h
  obtain ⟨c', hc', hcPrimeReg, hRegProd, hw'⟩ := h'
  have e1 := toRegularOff_mul j hcf hc'
  have e2 := toRegularOff_mul j hcPrimeReg hc
  have hSwapEq : toRegularOff j (c * f * c') (regularAway_mul j hcf hc') = toRegularOff j (c' * f * c) (regularAway_mul j hcPrimeReg hc) :=
    toRegularOff_congr j (by ring) _ _
  rw [e1, e2] at hSwapEq
  have hChiEq := congrArg χ hSwapEq
  rw [map_mul, map_mul, hw, hw'] at hChiEq
  have : (w - w') * (χ (toRegularOff j c hc) * χ (toRegularOff j c' hc')) = 0 := by linear_combination hChiEq
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h (mul_ne_zero hc0 hRegProd)

lemma Val.of_regular_off {f : K} (hf : IsRegularAwayFromCenter j f) : Val j χ f (χ (toRegularOff j f hf)) := by
  refine ⟨1, regularAway_one j, by simpa using hf, ?_, ?_⟩
  · rw [toRegularOff_congr j (map_one (algebraMap k K)).symm (regularAway_one j) (regularAway_algebraMap j 1), toRegularOff_algebraMap];
      simp
  · rw [toRegularOff_congr j (map_one (algebraMap k K)).symm (regularAway_one j) (regularAway_algebraMap j 1), toRegularOff_algebraMap]
    simp only [map_one, mul_one]; exact congrArg χ (toRegularOff_congr j (one_mul f) _ _)

lemma Val.add {f g : K} {w v : ℂ} (hf : Val j χ f w) (hg : Val j χ g v) : Val j χ (f + g) (w + v)
    := by
  obtain ⟨c, hc, hcf, hc0, hw⟩ := hf
  obtain ⟨c', hc', hcg, hRegProd, hWitness⟩ := hg
  have h1 : IsRegularAwayFromCenter j (c * c' * (f + g)) := by
    convert regularAway_add j (regularAway_mul j hcf hc') (regularAway_mul j hcg hc) using 1; ring
  refine ⟨c * c', regularAway_mul j hc hc', h1,
    by rw [toRegularOff_mul j hc hc', map_mul]; exact mul_ne_zero hc0 hRegProd, ?_⟩
  rw [toRegularOff_congr j (show c * c' * (f + g) = c * f * c' + c' * g * c by ring) h1
    (regularAway_add j (regularAway_mul j hcf hc') (regularAway_mul j hcg hc)), toRegularOff_add j (regularAway_mul j hcf hc')
        (regularAway_mul j hcg hc),
    toRegularOff_mul j hcf hc', toRegularOff_mul j hcg hc, toRegularOff_mul j hc hc']
  simp only [map_add, map_mul, hw, hWitness]; ring

lemma Val.mul {f g : K} {w v : ℂ} (hf : Val j χ f w) (hg : Val j χ g v) : Val j χ (f * g) (w * v)
    := by
  obtain ⟨c, hc, hcf, hc0, hw⟩ := hf
  obtain ⟨c', hc', hcg, hRegProd, hWitness⟩ := hg
  have h1 : IsRegularAwayFromCenter j (c * c' * (f * g)) := by
    convert regularAway_mul j hcf hcg using 1; ring
  refine ⟨c * c', regularAway_mul j hc hc', h1,
    by rw [toRegularOff_mul j hc hc', map_mul]; exact mul_ne_zero hc0 hRegProd, ?_⟩
  rw [toRegularOff_congr j (show c * c' * (f * g) = c * f * (c' * g) by ring) h1 (regularAway_mul j hcf hcg),
      toRegularOff_mul j hcf hcg,
    toRegularOff_mul j hc hc']
  simp only [map_mul, hw, hWitness]; ring

lemma Val.const (hχ : χ.comp (algebraMap k (regularOff2 j)) = σ) (a : k) :
    Val j χ (algebraMap k K a) (σ a) := by
  have := Val.of_regular_off (χ := χ) (regularAway_algebraMap j a)
  rwa [toRegularOff_algebraMap, ← RingHom.comp_apply, hχ] at this

end GrowthEstimates4
end fiber_value_integral_bound

namespace fiber_value_integral_bound
section HolomorphicFunctions
variable {k K : Type} [Field k] [Field K] [Algebra k K] {j : K →ₐ[k] k⸨X⸩}
  {χ : regularOff2 j →+* ℂ} {σ : k →+* ℂ}

lemma Val.one2 (hχ : χ.comp (algebraMap k (regularOff2 j)) = σ) : Val j χ 1 1 := by
  simpa using Val.const hχ 1

lemma Val.zero21 (hχ : χ.comp (algebraMap k (regularOff2 j)) = σ) : Val j χ 0 0 := by
  simpa using Val.const hχ 0

lemma Val.neg2 (hχ : χ.comp (algebraMap k (regularOff2 j)) = σ) {f : K} {w : ℂ} (h : Val j χ f w) :
    Val j χ (-f) (-w) := by
  simpa using (Val.const hχ (-1)).mul h

lemma Val.pow {f : K} {w : ℂ} (hχ : χ.comp (algebraMap k (regularOff2 j)) = σ) (h : Val j χ f w) (n
    : ℕ) :
    Val j χ (f ^ n) (w ^ n) := by
  induction n with
  | zero => simpa using Val.one2 hχ
  | succ n ih => simpa [pow_succ] using ih.mul h

lemma Val.inv2 {f : K} {w : ℂ} (hf : f ≠ 0) (h : Val j χ f w) (hw : w ≠ 0) : Val j χ f⁻¹ w⁻¹ := by
  obtain ⟨c, hc, hcf, hc0, hw'⟩ := h
  have hb : IsRegularAwayFromCenter j (c * f * f⁻¹) := by rwa [mul_assoc, mul_inv_cancel₀ hf, mul_one]
  refine ⟨c * f, hcf, hb, by rw [hw']; exact mul_ne_zero hw hc0, ?_⟩
  rw [toRegularOff_congr j (show c * f * f⁻¹ = c by rw [mul_assoc, mul_inv_cancel₀ hf, mul_one]) hb hc, hw']
  field_simp

lemma Val.val_ne_zero_of_inv_val (hχ : χ.comp (algebraMap k (regularOff2 j)) = σ) {f : K} {w v : ℂ} (hf : f
    ≠ 0)
    (h : Val j χ f w) (h' : Val j χ f⁻¹ v) : w ≠ 0 := by
  have := h.mul h'
  rw [mul_inv_cancel₀ hf] at this
  have e := this.unique2 (Val.one2 hχ)
  intro hw; rw [hw, zero_mul] at e; exact zero_ne_one e

lemma Val.aeval3 (hχ : χ.comp (algebraMap k (regularOff2 j)) = σ) {x : K} {z : ℂ} (hx : Val j χ x z)
    (P : k[X]) : Val j χ (aeval x P) ((P.map σ).eval z) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa using hp.add hq
  | monomial n a =>
    simpa [← C_mul_X_pow_eq_monomial] using (Val.const hχ a).mul (hx.pow hχ n)

lemma Val.val_eval_bivariate (hχ : χ.comp (algebraMap k (regularOff2 j)) = σ) {x φ : K} {z T : ℂ} (hx : Val j χ
    x z)
    (hφ : Val j χ φ T) (Q : k[X][X]) :
    Val j χ (Q.eval₂ (aeval x).toRingHom φ) ((Q.map (mapRingHom σ)).evalEval z T) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simpa [evalEval_add] using hp.add hq
  | monomial n a =>
    have := (Val.aeval3 hχ hx a).mul (hφ.pow hχ n)
    simpa [← C_mul_X_pow_eq_monomial, evalEval] using this

end HolomorphicFunctions
end fiber_value_integral_bound

namespace fiber_value_integral_bound
section Int
variable {k K : Type} [Field k] [Field K] [Algebra k K] {j : K →ₐ[k] k⸨X⸩} {φ : K}

lemma mem_valuation_subring_of_integral_adjoin (P : ValuationSubring K) (h1 : ∀ a, algebraMap k K a ∈ P) (hφ : φ ∈ P) {f : K}
    (hf : IsIntegral (Algebra.adjoin k {φ}) f) : f ∈ P := by
  let S : Subalgebra k K := { P.toSubring with algebraMap_mem' := h1 }
  have hle : Algebra.adjoin k {φ} ≤ S := Algebra.adjoin_le (Set.singleton_subset_iff.2 hφ)
  obtain ⟨p, hm, hp⟩ := hf
  let ι : Algebra.adjoin k {φ} →+* P :=
    { toFun := fun r => ⟨r.1, hle r.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' :=
        rfl,
      map_add' := fun _ _ => rfl }
  have : IsIntegral P f := ⟨p.map ι, hm.map ι, by rw [eval₂_map]; exact hp⟩
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := P) (K := K)).1 this
  rw [← hy]; exact y.2

lemma regularAway_of_isIntegral (hφ : IsRegularAwayFromCenter j φ) {f : K} (hf : IsIntegral (Algebra.adjoin k {φ}) f) :
    IsRegularAwayFromCenter j f :=
  fun P h1 h2 => mem_valuation_subring_of_integral_adjoin P h1 (hφ P h1 h2) hf

lemma isIntegral_of_regularAway (hOrderNeg5 : (j φ).order < 0) {f : K} (hf : IsRegularAwayFromCenter j f) :
    IsIntegral (Algebra.adjoin k {φ}) f := by
  by_contra h
  have hR : f ∉ (integralClosure (Algebra.adjoin k {φ}) K).toSubring := h
  obtain ⟨V, hRLeV, hVSpec⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hR
  refine hVSpec (hf V (fun a => hRLeV ?_) ⟨φ, hRLeV ?_, hOrderNeg5⟩)
  · rw [IsScalarTower.algebraMap_apply k (Algebra.adjoin k {φ}) K a]
    exact Subalgebra.algebraMap_mem _ _
  · exact (isIntegral_algebraMap (x := (⟨φ, Algebra.subset_adjoin rfl⟩ : Algebra.adjoin k {φ})))

lemma exists_poly_multiple (hφ : IsRegularAwayFromCenter j φ)
    (hDenominators2 : ∀ f : K, ∃ c ∈ Algebra.adjoin k {φ}, c ≠ 0 ∧ IsIntegral (Algebra.adjoin k {φ}) (c * f))
    {c : K} (hc0 : c ≠ 0) : ∃ P : k[X], P ≠ 0 ∧ ∃ c', IsRegularAwayFromCenter j c' ∧ c * c' = aeval φ P := by
  obtain ⟨d, hd, hdProp, hint⟩ := hDenominators2 c⁻¹
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hd
  obtain ⟨P, rfl⟩ := hd
  refine ⟨P, fun h => hdProp (by simp [h]), _, regularAway_of_isIntegral hφ hint, ?_⟩
  field_simp
  rfl

lemma exists_finite_exceptional_values {σ : k →+* ℂ} (hφ : IsRegularAwayFromCenter j φ)
    (hRegularMultiple : ∀ f : K, ∃ c, c ≠ 0 ∧ IsRegularAwayFromCenter j c ∧ IsRegularAwayFromCenter j (c * f))
    (hPolyMultiple : ∀ c : K, c ≠ 0 → ∃ P : k[X], P ≠ 0 ∧ ∃ c', IsRegularAwayFromCenter j c' ∧ c * c' = aeval φ P) (f : K) :
    ∃ E : Finset ℂ, ∀ χ : regularOff2 j →+* ℂ, χ.comp (algebraMap k (regularOff2 j)) = σ →
      χ (toRegularOff j φ hφ) ∉ E → ∃ w, Val j χ f w := by
  obtain ⟨c, hc0, hc, hcf⟩ := hRegularMultiple f
  obtain ⟨P, hP, c', hc', hcc⟩ := hPolyMultiple c hc0
  classical
  refine ⟨(P.map σ).roots.toFinset, fun χ hχ hT => ?_⟩
  have hRegular : IsRegularAwayFromCenter j (aeval φ P) := hcc ▸ regularAway_mul j hc hc'
  have e1 := (Val.of_regular_off (χ := χ) hRegular).unique2 (Val.aeval3 hχ (Val.of_regular_off hφ) P)
  have e2 : χ (toRegularOff j c hc) * χ (toRegularOff j c' hc') = χ (toRegularOff j (aeval φ P) hRegular) := by
    rw [← map_mul, ← toRegularOff_mul]; exact congrArg χ (toRegularOff_congr j hcc _ _)
  have hChiNe : χ (toRegularOff j (aeval φ P) hRegular) ≠ 0 := by
    rw [e1]; intro h0
    apply hT
    rw [Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero_iff σ.injective |>.2 hP)]
    exact h0
  refine ⟨χ (toRegularOff j (c * f) hcf) / χ (toRegularOff j c hc), c, hc, hcf, ?_, ?_⟩
  · intro h0; rw [h0, zero_mul] at e2; exact hChiNe e2.symm
  · have : χ (toRegularOff j c hc) ≠ 0 := by intro h0; rw [h0, zero_mul] at e2; exact hChiNe e2.symm
    field_simp

end Int
end fiber_value_integral_bound


namespace fiber_value_integral_bound
section Chain
variable {k : Type} [Field k]

def coeffDerivative7 (Q : k[X][X]) : k[X][X] := ∑ i ∈ Q.support, monomial i (derivative (Q.coeff i))

lemma coeff_coeffDerivative3 (Q : k[X][X]) (i : ℕ) : (coeffDerivative7 Q).coeff i = derivative (Q.coeff i) := by
  classical
  simp only [coeffDerivative7, finsetSum_coeff, coeff_monomial]
  by_cases h : i ∈ Q.support
  · rw [Finset.sum_eq_single i (fun b _ hb => if_neg hb) (fun h' => absurd h h'), if_pos rfl]
  · rw [Finset.sum_eq_zero (fun b hb => if_neg (fun (e : b = i) => h (e ▸ hb))),
      notMem_support_iff.1 h,
      derivative_zero]

lemma coeffDerivative_add (p q : k[X][X]) : coeffDerivative7 (p + q) = coeffDerivative7 p + coeffDerivative7 q := by ext1 i; simp [coeff_coeffDerivative3]

lemma coeffDerivative_monomial2 (n : ℕ) (a : k[X]) : coeffDerivative7 (monomial n a) = monomial n (derivative a) := by
  ext1 i; simp only [coeff_coeffDerivative3, coeff_monomial]; split_ifs <;> simp

lemma derivation_eval_bivariate3 (D : Derivation k k⸨X⸩ k⸨X⸩) (u v : k⸨X⸩) (Q : k[X][X]) :
    D (Q.eval₂ (aeval u).toRingHom v) = (coeffDerivative7 Q).eval₂ (aeval u).toRingHom v * D u +
      (derivative Q).eval₂ (aeval u).toRingHom v * D v := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval₂_add, map_add, hp, hq, coeffDerivative_add, derivative_add, eval₂_add, eval₂_add]; ring
  | monomial n a =>
    rw [eval₂_monomial, coeffDerivative_monomial2, eval₂_monomial, derivative_monomial, eval₂_monomial,
      Derivation.leibniz, Derivation.leibniz_pow]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Derivation.map_aeval, smul_eq_mul, map_mul,
      map_natCast, nsmul_eq_mul]
    ring

lemma map_eval₂ {L : Type} [CommRing L] [Algebra k L] {K : Type} [Field K] [Algebra k K] (j : K
    →ₐ[k] L) (x φ : K) (Q : k[X][X]) :
    j (Q.eval₂ (aeval x).toRingHom φ) = Q.eval₂ (aeval (j x)).toRingHom (j φ) := by
  have h : (j : K →+* L).comp (aeval x).toRingHom = (aeval (j x)).toRingHom :=
    RingHom.ext fun p : k[X] => by
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact (aeval_algHom_apply j x p).symm
  calc j (Q.eval₂ (aeval x).toRingHom φ) = (j : K →+* L) (Q.eval₂ (aeval x).toRingHom φ) := rfl
    _ = Q.eval₂ ((j : K →+* L).comp (aeval x).toRingHom) (j φ) := hom_eval₂ _ _ _ _
    _ = _ := by rw [h]

end Chain

section Rel
variable {k K : Type} [Field k] [Field K] [Algebra k K]

abbrev evalBivariate7 (x ψ : K) (Q : k[X][X]) : K := Q.eval₂ (aeval x).toRingHom ψ

lemma exists_bivariate_relation_degree_le_finrank (x ψ : K) [FiniteDimensional k⟮x⟯ K] :
    ∃ Q : k[X][X], Q ≠ 0 ∧ Q.natDegree ≤ finrank k⟮x⟯ K ∧ evalBivariate7 x ψ Q = 0 := by
  set d := finrank k⟮x⟯ K
  have hli : ¬ LinearIndependent k⟮x⟯ (fun i : Fin (d + 1) => ψ ^ (i : ℕ)) := by
    intro h; have := h.fintype_card_le_finrank; simp [d] at this
  obtain ⟨g, hg, i0, hLeadNeZero4⟩ := Fintype.not_linearIndependent_iff.1 hli
  have hrep : ∀ i, ∃ r s : k[X], aeval x s ≠ 0 ∧ (g i : K) = aeval x r / aeval x s := by
    intro i
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k (g i : K)).1 (g i).2
    by_cases hs : aeval x s = 0
    · refine ⟨0, 1, by simp, ?_⟩; rw [hrs, hs, div_zero]; simp
    · exact ⟨r, s, hs, hrs⟩
  choose r s hs hrs using hrep
  classical
  let c : Fin (d + 1) → k[X] := fun i => r i * ∏ l ∈ Finset.univ.erase i, s l
  let Q : k[X][X] := ∑ i : Fin (d + 1), monomial (i : ℕ) (c i)
  have hS : ∏ l, aeval x (s l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hs l
  have hc : ∀ i, aeval x (c i) = (g i : K) * ∏ l, aeval x (s l) := by
    intro i
    simp only [c, map_mul, map_prod, hrs i, ← Finset.mul_prod_erase Finset.univ (fun l => aeval x
        (s l))
      (Finset.mem_univ i)]
    field_simp [hs i]
  have hcoeff : Q.coeff i0 = c i0 := by
    simp only [Q, finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_eq_single i0 (fun b _ hb => if_neg (fun e => hb (Fin.ext e))) (by simp), if_pos
        rfl]
  refine ⟨Q, fun h0 => ?_, ?_, ?_⟩
  · have : aeval x (c i0) = 0 := by rw [← hcoeff, h0, coeff_zero, map_zero]
    rw [hc] at this
    rcases mul_eq_zero.1 this with h | h
    · exact hLeadNeZero4 (by exact_mod_cast h)
    · exact hS h
  · exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 i.2)
  · simp only [evalBivariate7, Q, eval₂_finsetSum, eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      hc]
    have h2 : ∑ i, (g i : K) * ψ ^ (i : ℕ) = 0 := by
      simp only [Algebra.smul_def, IntermediateField.algebraMap_apply] at hg; exact hg
    calc ∑ i, ((g i : K) * ∏ l, aeval x (s l)) * ψ ^ (i : ℕ)
        = (∑ i, (g i : K) * ψ ^ (i : ℕ)) * ∏ l, aeval x (s l) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [h2, zero_mul]

lemma exists_separable_relation [CharZero k] (x ψ : K) (hx : Transcendental k x) [FiniteDimensional k⟮x⟯ K] :
    ∃ Q : k[X][X], Q ≠ 0 ∧ Q.natDegree ≤ finrank k⟮x⟯ K ∧ evalBivariate7 x ψ Q = 0 ∧
      evalBivariate7 x ψ (derivative Q) ≠ 0 := by
  classical
  have hex : ∃ m, ∃ Q : k[X][X], Q ≠ 0 ∧ Q.natDegree = m ∧ evalBivariate7 x ψ Q = 0 := by
    obtain ⟨Q, hQ, -, he⟩ := exists_bivariate_relation_degree_le_finrank (k := k) x ψ
    exact ⟨_, Q, hQ, rfl, he⟩
  obtain ⟨Q, hQ, hQRoot, he⟩ := Nat.find_spec hex
  obtain ⟨Q', hQ', hQAltRoot, hQAltSpec⟩ := exists_bivariate_relation_degree_le_finrank (k := k) x ψ
  refine ⟨Q, hQ, ?_, he, fun hd => ?_⟩
  · rw [hQRoot]; exact (Nat.find_min' hex ⟨Q', hQ', rfl, hQAltSpec⟩).trans hQAltRoot
  · have hn : Q.natDegree ≠ 0 := by
      intro h0
      rw [eq_C_of_natDegree_eq_zero h0] at he hQ
      simp only [evalBivariate7, eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at he
      have := (transcendental_iff_injective.1 hx) (he.trans (map_zero (aeval x)).symm)
      exact hQ (by rw [this, C_0])
    have hD : derivative Q ≠ 0 := fun h => hn (derivative_eq_zero.1 h)
    have := natDegree_derivative_lt hn
    rw [hQRoot] at this
    exact absurd (Nat.find_min hex this) (not_not.2 ⟨_, hD, rfl, hd⟩)

end Rel
end fiber_value_integral_bound

namespace fiber_value_integral_bound
section Deriv
variable {k : Type} [Field k]

lemma derivative_uniformizer : LaurentSeries.derivative k (HahnSeries.single (1 : ℤ) (1 : k)) = 1 := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single]
  simp

lemma derivative_ne_zero_of_order_neg [CharZero k] (f : k⸨X⸩) (h : f.order < 0) : LaurentSeries.derivative k f
    ≠ 0 := by
  intro h0
  have hf : f ≠ 0 := by intro e; rw [e, HahnSeries.order_zero] at h; exact lt_irrefl _ h
  have hc : f.coeff f.order ≠ 0 := fun e => hf (HahnSeries.coeff_order_eq_zero.1 e)
  have := congrArg (fun g : k⸨X⸩ => g.coeff (f.order - 1)) h0
  simp only [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, HahnSeries.coeff_zero,
    Nat.cast_one, sub_add_cancel, Ring.choose_one_right, zsmul_eq_mul] at this
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd (Int.cast_eq_zero.1 h1) (ne_of_lt h)
  · exact hc h1

variable {K : Type} [Field K] [Algebra k K]

lemma implicit_derivative_identity [CharZero k] (D : Derivation k k⸨X⸩ k⸨X⸩) (hD : ∀ f, D f = LaurentSeries.derivative
    k f)
    (j : K →ₐ[k] k⸨X⸩) (x φ : K) (a : k) (hjx2 : j x = algebraMap k _ a + HahnSeries.single 1 1)
    (hφ : (j φ).order < 0) (Φ : k[X][X]) (h0 : evalBivariate7 x φ Φ = 0) (hT : evalBivariate7 x φ (derivative Φ) ≠ 0) :
    evalBivariate7 x φ (coeffDerivative7 Φ) ≠ 0 ∧ j (-(evalBivariate7 x φ (derivative Φ)) / evalBivariate7 x φ (coeffDerivative7 Φ)) * D (j φ) = 1 := by
  have hc := derivation_eval_bivariate3 D (j x) (j φ) Φ
  rw [← map_eval₂, ← map_eval₂, ← map_eval₂] at hc
  simp only [evalBivariate7] at h0 hT
  rw [h0, map_zero, map_zero, hjx2, map_add, D.map_algebraMap, zero_add, hD, derivative_uniformizer,
      mul_one] at hc
  have hDjNe : D (j φ) ≠ 0 := by rw [hD]; exact derivative_ne_zero_of_order_neg _ hφ
  have hjDerivNe : j (evalBivariate7 x φ (derivative Φ)) ≠ 0 := by
    intro e; exact hT ((map_eq_zero_iff j (RingHom.injective (j : K →+* k⸨X⸩))).1 e)
  have hdx : evalBivariate7 x φ (coeffDerivative7 Φ) ≠ 0 := by
    intro e
    simp only [evalBivariate7] at e
    rw [e, map_zero, zero_add] at hc
    exact mul_ne_zero hjDerivNe hDjNe hc.symm
  refine ⟨hdx, ?_⟩
  have hEvalNeZero21 : j (evalBivariate7 x φ (coeffDerivative7 Φ)) ≠ 0 := by
    intro e; exact hdx ((map_eq_zero_iff j (RingHom.injective (j : K →+* k⸨X⸩))).1 e)
  rw [map_div₀, map_neg]
  simp only [evalBivariate7] at hEvalNeZero21 hjDerivNe ⊢
  field_simp
  linear_combination hc

end Deriv
end fiber_value_integral_bound

namespace fiber_value_integral_bound
section Count
open scoped ENNReal

lemma tsum_le_degree_mul_tsum_of_fiber_roots {ι S : Type} (F : ι → ℝ≥0∞) (h : S → ℝ≥0∞) (pr : ι → S) (ρ : ι → ℂ) (q : S → ℂ[X]) (d
    : ℕ)
    (hq : ∀ s, q s ≠ 0 ∧ (q s).natDegree ≤ d) (hIsRoot3 : ∀ i, (q (pr i)).IsRoot (ρ i))
    (hinj : ∀ i i', pr i = pr i' → ρ i = ρ i' → i = i') (hF : ∀ i, F i ≤ h (pr i)) :
    ∑' i, F i ≤ d * ∑' s, h s := by
  classical
  let e : ι → Σ s : S, (q s).roots.toFinset := fun i =>
    ⟨pr i, ρ i, by rw [Multiset.mem_toFinset, mem_roots (hq _).1]; exact hIsRoot3 i⟩
  have he : Function.Injective e := by
    intro i i' hii'
    exact hinj i i' (congrArg Sigma.fst hii')
      (congrArg (fun p : Σ s : S, (q s).roots.toFinset => (p.2 : ℂ)) hii')
  calc ∑' i, F i ≤ ∑' i, h (pr i) := ENNReal.tsum_le_tsum hF
    _ = ∑' i, (fun p : Σ s : S, (q s).roots.toFinset => h p.1) (e i) := rfl
    _ ≤ ∑' p : Σ s : S, (q s).roots.toFinset, h p.1 :=
      ENNReal.tsum_comp_le_tsum_of_injective he (fun p => h p.1)
    _ = ∑' s, ∑' _ : (q s).roots.toFinset, h s := ENNReal.tsum_sigma' _
    _ ≤ ∑' s, (d : ℝ≥0∞) * h s := by
      refine ENNReal.tsum_le_tsum fun s => ?_
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      gcongr
      rw [Fintype.card_coe]
      exact_mod_cast (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (hq s).2)
    _ = d * ∑' s, h s := ENNReal.tsum_mul_left

lemma enorm_div_mul_sq_of_sq_eq (P w G A B : ℂ) (hw : w ^ 2 = G) (hw0 : w ≠ 0) :
    ‖P / w * (-A / B)‖ₑ ^ (2 : ℝ) = ‖P‖ₑ ^ 2 / ‖G‖ₑ * ‖A / B‖ₑ ^ 2 := by
  rw [ENNReal.rpow_two, ← hw, enorm_pow, neg_div, mul_neg, enorm_neg, enorm_mul, div_eq_mul_inv P,
    enorm_mul, enorm_inv hw0, mul_pow, mul_pow, ← ENNReal.inv_pow, div_eq_mul_inv (‖P‖ₑ ^ 2)]

end Count
end fiber_value_integral_bound

namespace fiber_value_integral_bound
section Rep
variable {k K : Type} [Field k] [Field K] [Algebra k K]

lemma rep (x α : K) [FiniteDimensional k⟮x⟯ K] (hα : k⟮x⟯⟮α⟯ = ⊤) (g : K) :
    ∃ (Q : k[X][X]) (B : k[X]), aeval x B ≠ 0 ∧ g * aeval x B = evalBivariate7 x α Q := by
  have hint : IsIntegral k⟮x⟯ α := .of_finite _ _
  have hg : g ∈ Algebra.adjoin k⟮x⟯ {α} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, hα]; trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hg
  obtain ⟨P, rfl⟩ := hg
  have hrep : ∀ i, ∃ r s : k[X], aeval x s ≠ 0 ∧ (P.coeff i : K) = aeval x r / aeval x s := by
    intro i
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k (P.coeff i : K)).1 (P.coeff
        i).2
    by_cases hs : aeval x s = 0
    · refine ⟨0, 1, by simp, ?_⟩; rw [hrs, hs, div_zero]; simp
    · exact ⟨r, s, hs, hrs⟩
  choose r s hs hrs using hrep
  classical
  set N := P.natDegree + 1
  refine ⟨∑ i ∈ Finset.range N, monomial i (r i * ∏ l ∈ (Finset.range N).erase i, s l),
    ∏ l ∈ Finset.range N, s l, by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun l _ => hs l,
        ?_⟩
  have h1 : (aeval α P : K) = ∑ i ∈ Finset.range N, (P.coeff i : K) * α ^ i := by
    rw [aeval_eq_sum_range]
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, N]
  simp only [AlgHom.toRingHom_eq_coe, evalBivariate7, eval₂_finsetSum, eval₂_monomial, RingHom.coe_coe,
    map_mul, map_prod, h1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hrs i, ← Finset.mul_prod_erase (Finset.range N) (fun l => aeval x (s l)) hi]
  field_simp [hs i]

end Rep
end fiber_value_integral_bound

namespace fiber_value_integral_bound
section IntegralityLemmas2
variable {k K : Type} [Field k] [Field K] [Algebra k K] {j : K →ₐ[k] k⸨X⸩}
  {σ : k →+* ℂ} {φ : K}

lemma Val.sum2 {χ : regularOff2 j →+* ℂ} (hχ : χ.comp (algebraMap k (regularOff2 j)) = σ) {ι : Type}
    (s : Finset ι) (f : ι → K) (w : ι → ℂ) (h : ∀ i ∈ s, Val j χ (f i) (w i)) :
    Val j χ (∑ i ∈ s, f i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Val.zero21 hχ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma exists_finite_generators_regular_off (hφ : IsRegularAwayFromCenter j φ) (hOrderNeg5 : (j φ).order < 0)
    (hfin : Module.Finite (Algebra.adjoin k {φ}) (integralClosure (Algebra.adjoin k {φ}) K)) :
    ∃ (n : ℕ) (gen : Fin n → K), (∀ l, IsRegularAwayFromCenter j (gen l)) ∧
      ∀ f, IsRegularAwayFromCenter j f → ∃ P : Fin n → k[X], f = ∑ l, aeval φ (P l) * gen l := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := Algebra.adjoin k {φ})
    (M := integralClosure (Algebra.adjoin k {φ}) K)
  refine ⟨n, fun l => (s l : K), fun l => regularAway_of_isIntegral hφ (s l).2, fun f hf => ?_⟩
  have hm : (⟨f, isIntegral_of_regularAway hOrderNeg5 hf⟩ : integralClosure (Algebra.adjoin k {φ}) K) ∈
      Submodule.span (Algebra.adjoin k {φ}) (Set.range s) := by rw [hs]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hm
  have hc' : ∀ l, ∃ P : k[X], ((c l : Algebra.adjoin k {φ}) : K) = aeval φ P := by
    intro l
    have : ((c l : Algebra.adjoin k {φ}) : K) ∈ (aeval (R := k) φ).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact (c l).2
    obtain ⟨P, hP⟩ := this
    exact ⟨P, hP.symm⟩
  choose P hP using hc'
  refine ⟨P, ?_⟩
  have := congrArg Subtype.val hc
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at this
  rw [← this]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← hP l, Algebra.smul_def]
  rfl

lemma hom_ext_of_generator_values (hφ : IsRegularAwayFromCenter j φ) {n : ℕ} (gen : Fin n → K)
    (hgen : ∀ f, IsRegularAwayFromCenter j f → ∃ P : Fin n → k[X], f = ∑ l, aeval φ (P l) * gen l)
    (hPL : ∀ y, y ∈ regularOff2 j ↔ ∃ f, IsRegularAwayFromCenter j f ∧ j f = y)
    {χ₁ χ₂ : regularOff2 j →+* ℂ} (h₁ : χ₁.comp (algebraMap k (regularOff2 j)) = σ)
    (h₂ : χ₂.comp (algebraMap k (regularOff2 j)) = σ) (hT : χ₁ (toRegularOff j φ hφ) = χ₂ (toRegularOff j φ hφ))
    (v : Fin n → ℂ) (hv₁ : ∀ l, Val j χ₁ (gen l) (v l)) (hv₂ : ∀ l, Val j χ₂ (gen l) (v l)) : χ₁ =
        χ₂ := by
  ext ⟨y, hy⟩
  obtain ⟨f, hf, rfl⟩ := (hPL y).1 hy
  obtain ⟨P, hPf⟩ := hgen f hf
  have key : ∀ χ : regularOff2 j →+* ℂ, χ.comp (algebraMap k (regularOff2 j)) = σ →
      (∀ l, Val j χ (gen l) (v l)) →
      χ (toRegularOff j f hf) = ∑ l, ((P l).map σ).eval (χ (toRegularOff j φ hφ)) * v l := by
    intro χ hχ hWitness
    have h := Val.sum2 hχ Finset.univ (fun l => aeval φ (P l) * gen l) _
      (fun l _ => (Val.aeval3 hχ (Val.of_regular_off hφ) (P l)).mul (hWitness l))
    rw [← hPf] at h
    exact (Val.of_regular_off hf).unique2 h
  show χ₁ (toRegularOff j f hf) = χ₂ (toRegularOff j f hf)
  rw [key χ₁ h₁ hv₁, key χ₂ h₂ hv₂, hT]

end IntegralityLemmas2
end fiber_value_integral_bound

namespace fiber_value_integral_bound
section Point
open scoped ENNReal
variable {k K : Type} [Field k] [Field K] [Algebra k K] {j : K →ₐ[k] k⸨X⸩} {σ : k →+* ℂ}

lemma eval_eval_eq_eval_map5 (z r : ℂ) (P : ℂ[X][X]) : P.evalEval z r = (P.map (evalRingHom z)).eval
    r := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [evalEval_add, hp, hq]
  | monomial n a => simp [evalEval]

variable (j σ) in
def Good (φ : K) (hφ : IsRegularAwayFromCenter j φ) (T : ℂ) (g : K) : Prop :=
  ∀ χ : regularOff2 j →+* ℂ, χ.comp (algebraMap k (regularOff2 j)) = σ → χ (toRegularOff j φ hφ) = T → ∃ w,
      Val j χ g w

lemma fiber_mass_bound_by_implicit_derivative (x y φ c f α : K) (hφ : IsRegularAwayFromCenter j φ) (hc : IsRegularAwayFromCenter j c) (hcf : IsRegularAwayFromCenter j (c * f))
    (G p : k[X]) (Φ relationPoly4 : k[X][X]) (i0 relDegBound : ℕ) {n : ℕ} (gen : Fin n → K) (seriesRat : Fin n → k[X][X])
    (genDenoms : Fin n → k[X]) (hCurveEq2 : y ^ 2 = aeval x G) (hy0 : y ≠ 0) (hDerivNeZero7 : evalBivariate7 x φ (derivative Φ) ≠ 0)
    (hMulNonneg2 : evalBivariate7 x φ (coeffDerivative7 Φ) ≠ 0) (hc0 : c ≠ 0)
    (hf : f = aeval x p / y * (-(evalBivariate7 x φ (derivative Φ)) / evalBivariate7 x φ (coeffDerivative7 Φ)))
    (hΦ : evalBivariate7 x φ Φ = 0) (hQLe11 : evalBivariate7 x α relationPoly4 = 0) (hRelDegLe : relationPoly4.natDegree ≤ relDegBound)
    (hLeadNeZero4 : aeval x (relationPoly4.coeff i0) ≠ 0) (hB0 : ∀ l, aeval x (genDenoms l) ≠ 0)
    (hrep : ∀ l, gen l * aeval x (genDenoms l) = evalBivariate7 x α (seriesRat l))
    (hgen : ∀ f, IsRegularAwayFromCenter j f → ∃ P : Fin n → k[X], f = ∑ l, aeval φ (P l) * gen l) (hGenRegular : ∀ l, IsRegularAwayFromCenter
        j (gen l))
    (hPL : ∀ y, y ∈ regularOff2 j ↔ ∃ f, IsRegularAwayFromCenter j f ∧ j f = y) (T : ℂ)
    (hxGrowth : Good j σ φ hφ T x) (gy : Good j σ φ hφ T y) (hExistsValue : Good j σ φ hφ T y⁻¹)
    (hDerivInvGrowth : Good j σ φ hφ T (evalBivariate7 x φ (derivative Φ))⁻¹) (hAuxInvGrowth : Good j σ φ hφ T (evalBivariate7 x φ (coeffDerivative7 Φ))⁻¹)
    (gc : Good j σ φ hφ T c⁻¹) (witness7 : Good j σ φ hφ T α) (hCoeffGrowth : Good j σ φ hφ T (aeval x (relationPoly4.coeff
        i0))⁻¹)
    (hDenomInvGrowth : ∀ l, Good j σ φ hφ T (aeval x (genDenoms l))⁻¹) :
    ∑' χ : {χ : regularOff2 j →+* ℂ // χ.comp (algebraMap k (regularOff2 j)) = σ ∧ χ (toRegularOff j φ hφ) =
        T},
      ‖χ.1 (toRegularOff j (c * f) hcf) / χ.1 (toRegularOff j c hc)‖ₑ ^ (2 : ℝ) ≤
    relDegBound * ∑' z : {z | (Φ.map (mapRingHom σ)).evalEval z T = 0 ∧
        (derivative (Φ.map (mapRingHom σ))).evalEval z T ≠ 0 ∧ ((coeffDerivative7 Φ).map (mapRingHom
            σ)).evalEval z T ≠ 0},
      ‖(p.map σ).eval z.1‖ₑ ^ 2 / ‖(G.map σ).eval z.1‖ₑ *
        ‖(derivative (Φ.map (mapRingHom σ))).evalEval z.1 T /
          ((coeffDerivative7 Φ).map (mapRingHom σ)).evalEval z.1 T‖ₑ ^ 2 := by
  classical
  let ι := {χ : regularOff2 j →+* ℂ // χ.comp (algebraMap k (regularOff2 j)) = σ ∧ χ (toRegularOff j φ hφ) = T}
  choose xCoord5 hz using fun χ : ι => hxGrowth χ.1 χ.2.1 χ.2.2
  choose yVal hwy using fun χ : ι => gy χ.1 χ.2.1 χ.2.2
  choose valueWitness hValueWitness using fun χ : ι => hExistsValue χ.1 χ.2.1 χ.2.2
  choose derivInvVal hTEstimate using fun χ : ι => hDerivInvGrowth χ.1 χ.2.1 χ.2.2
  choose inverseWitness hInverseWitness using fun χ : ι => hAuxInvGrowth χ.1 χ.2.1 χ.2.2
  choose cVal hwc using fun χ : ι => gc χ.1 χ.2.1 χ.2.2
  choose rα hRootVal using fun χ : ι => witness7 χ.1 χ.2.1 χ.2.2
  choose coeffVal2 hwq using fun χ : ι => hCoeffGrowth χ.1 χ.2.1 χ.2.2
  choose hComm5 hwB using fun (χ : ι) l => hDenomInvGrowth l χ.1 χ.2.1 χ.2.2
  have hVal : ∀ χ : ι, Val j χ.1 φ T := fun χ => by
    have := Val.of_regular_off (χ := χ.1) hφ; rwa [χ.2.2] at this
  have hEvalZero : ∀ χ : ι, (Φ.map (mapRingHom σ)).evalEval (xCoord5 χ) T = 0 := fun χ => by
    have h := Val.val_eval_bivariate χ.2.1 (hz χ) (hVal χ) Φ
    rw [show Φ.eval₂ (aeval x).toRingHom φ = 0 from hΦ] at h
    exact h.unique2 (Val.zero21 χ.2.1)
  have hDerivNe : ∀ χ : ι, (derivative (Φ.map (mapRingHom σ))).evalEval (xCoord5 χ) T ≠ 0 := fun χ => by
    rw [derivative_map]
    exact Val.val_ne_zero_of_inv_val χ.2.1 hDerivNeZero7 (Val.val_eval_bivariate χ.2.1 (hz χ) (hVal χ) _) (hTEstimate χ)
  have hEvalNe : ∀ χ : ι, ((coeffDerivative7 Φ).map (mapRingHom σ)).evalEval (xCoord5 χ) T ≠ 0 := fun χ =>
    Val.val_ne_zero_of_inv_val χ.2.1 hMulNonneg2 (Val.val_eval_bivariate χ.2.1 (hz χ) (hVal χ) _) (hInverseWitness χ)
  have hw0 : ∀ χ : ι, yVal χ ≠ 0 := fun χ => Val.val_ne_zero_of_inv_val χ.2.1 hy0 (hwy χ) (hValueWitness χ)
  have hwG : ∀ χ : ι, yVal χ ^ 2 = (G.map σ).eval (xCoord5 χ) := fun χ => by
    have h := (hwy χ).pow χ.2.1 2
    rw [hCurveEq2] at h
    exact h.unique2 (Val.aeval3 χ.2.1 (hz χ) G)
  have hvf : ∀ χ : ι, Val j χ.1 f ((p.map σ).eval (xCoord5 χ) / yVal χ *
      (-((derivative (Φ.map (mapRingHom σ))).evalEval (xCoord5 χ) T) /
        ((coeffDerivative7 Φ).map (mapRingHom σ)).evalEval (xCoord5 χ) T)) := fun χ => by
    have h1 := Val.val_eval_bivariate χ.2.1 (hz χ) (hVal χ) (derivative Φ)
    have h2 := Val.val_eval_bivariate χ.2.1 (hz χ) (hVal χ) (coeffDerivative7 Φ)
    have h3 := (Val.aeval3 χ.2.1 (hz χ) p).mul ((hwy χ).inv2 hy0 (hw0 χ))
    have h4 := (h1.neg2 χ.2.1).mul (h2.inv2 hMulNonneg2 (hEvalNe χ))
    rw [hf, derivative_map, div_eq_mul_inv, div_eq_mul_inv _ (evalBivariate7 x φ (coeffDerivative7 Φ)), div_eq_mul_inv,
      div_eq_mul_inv (-_)]
    exact h3.mul h4
  have hRatioEq : ∀ χ : ι, χ.1 (toRegularOff j (c * f) hcf) / χ.1 (toRegularOff j c hc) = (p.map σ).eval (xCoord5 χ) / yVal χ *
      (-((derivative (Φ.map (mapRingHom σ))).evalEval (xCoord5 χ) T) /
        ((coeffDerivative7 Φ).map (mapRingHom σ)).evalEval (xCoord5 χ) T) := fun χ => by
    have hc1 := Val.val_ne_zero_of_inv_val χ.2.1 hc0 (Val.of_regular_off hc) (hwc χ)
    have e := (Val.of_regular_off (χ := χ.1) hcf).unique2 ((Val.of_regular_off hc).mul (hvf χ))
    rw [e]; field_simp
  let S := {z | (Φ.map (mapRingHom σ)).evalEval z T = 0 ∧
    (derivative (Φ.map (mapRingHom σ))).evalEval z T ≠ 0 ∧ ((coeffDerivative7 Φ).map (mapRingHom σ)).evalEval z
        T ≠ 0}
  let specPoly : ℂ → ℂ[X] := fun z => (relationPoly4.map (mapRingHom σ)).map (evalRingHom z)
  have hPz : ∀ χ : ι, specPoly (xCoord5 χ) ≠ 0 := fun χ => by
    intro h0
    have h := congrArg (fun P : ℂ[X] => P.coeff i0) h0
    simp only [specPoly, coeff_map, coeff_zero, coe_evalRingHom, coe_mapRingHom] at h
    exact Val.val_ne_zero_of_inv_val χ.2.1 hLeadNeZero4 (Val.aeval3 χ.2.1 (hz χ) _) (hwq χ) h
  refine tsum_le_degree_mul_tsum_of_fiber_roots (ι := ι) (S := S) _ _ (fun χ => ⟨xCoord5 χ, hEvalZero χ, hDerivNe χ, hEvalNe χ⟩) rα
    (fun z => if specPoly z.1 ≠ 0 then specPoly z.1 else 1) relDegBound (fun z => ?_) (fun χ => ?_) (fun χ χ' h1 h2 =>
        ?_)
    (fun χ => ?_)
  · split_ifs with h
    · exact ⟨h, (natDegree_map_le).trans ((natDegree_map_le).trans hRelDegLe)⟩
    · exact ⟨one_ne_zero, by simp⟩
  · simp only [if_pos (hPz χ)]
    have h := Val.val_eval_bivariate χ.2.1 (hz χ) (hRootVal χ) relationPoly4
    rw [show relationPoly4.eval₂ (aeval x).toRingHom α = 0 from hQLe11] at h
    have := h.unique2 (Val.zero21 χ.2.1)
    show ((relationPoly4.map (mapRingHom σ)).map (evalRingHom (xCoord5 χ))).eval (rα χ) = 0
    rw [← eval_eval_eq_eval_map5]
    exact this
  · have hz' : xCoord5 χ = xCoord5 χ' := congrArg Subtype.val h1
    have hWitness : ∀ (ξ : ι), xCoord5 ξ = xCoord5 χ → rα ξ = rα χ → ∀ l, Val j ξ.1 (gen l)
        (((seriesRat l).map (mapRingHom σ)).evalEval (xCoord5 χ) (rα χ) / ((genDenoms l).map σ).eval (xCoord5 χ)) := by
      intro ξ e1 e2 l
      have hb := Val.val_ne_zero_of_inv_val ξ.2.1 (hB0 l) (Val.aeval3 ξ.2.1 (hz ξ) (genDenoms l)) (hwB ξ l)
      have h := (Val.of_regular_off (χ := ξ.1) (hGenRegular l)).mul (Val.aeval3 ξ.2.1 (hz ξ) (genDenoms l))
      rw [hrep l] at h
      have e := h.unique2 (Val.val_eval_bivariate ξ.2.1 (hz ξ) (hRootVal ξ) (seriesRat l))
      rw [← e1, ← e2, ← e]
      field_simp
      exact Val.of_regular_off (hGenRegular l)
    exact Subtype.ext (hom_ext_of_generator_values hφ gen hgen hPL χ.2.1 χ'.2.1 (χ.2.2.trans χ'.2.2.symm) _
      (hWitness χ rfl rfl) (hWitness χ' hz'.symm h2.symm))
  · rw [hRatioEq χ, enorm_div_mul_sq_of_sq_eq _ _ _ _ _ (hwG χ) (hw0 χ)]

end Point
end fiber_value_integral_bound

theorem fiber_value_integral_bound : UnitMassReduction := by
  intro hReduction hPremise k K _ _ _ g G p x y a b j σ hgen hat hy hFinal
  have : CharZero k := RingHom.charZero σ
  have hjx2 := hat.1
  have hjInj : Function.Injective j := (j : K →+* k⸨X⸩).injective
  have hxNotConst : x ∉ (algebraMap k K).range := by
    rintro ⟨e, rfl⟩
    have h1 := congrArg (fun s : k⸨X⸩ => s.coeff 1) hjx2
    simp [LaurentSeries.algebraMap_apply, HahnSeries.C_apply] at h1
  obtain ⟨hxGen, hxProp, -⟩ := hgen.2 x hxNotConst
  have := hxProp
  have ht : ∃ t, (j t).order = 1 := ⟨x - algebraMap k K a, by
    rw [map_sub, hjx2, AlgHom.commutes, add_sub_cancel_left, HahnSeries.order_single one_ne_zero]⟩
  by_cases hη : aeval x p / y = 0
  · refine ⟨0, 0, 1, one_ne_zero, by simp [hη], ?_⟩
    simp
  have hy0 : y ≠ 0 := fun h => hη (by simp [h])
  obtain ⟨φ, hφ, hOrderNeg5⟩ := hReduction.closureBound k K g j hgen ht
  obtain ⟨D, hD⟩ := hReduction.leibniz k
  obtain ⟨Φ, -, hPhiProp, hΦ, hPhiSpec⟩ := fiber_value_integral_bound.exists_separable_relation x φ hxGen
  obtain ⟨valWitness, hValWitness⟩ := fiber_value_integral_bound.implicit_derivative_identity D hD j x φ a hjx2 hOrderNeg5 Φ hΦ hPhiSpec
  obtain ⟨-, -, hRegularMultiple⟩ := hReduction.order_nonpos_and_gap_encard_eq k K g j hgen ht
  have hDenom : ∀ f : K, ∃ c, c ≠ 0 ∧ IsRegularAwayFromCenter j c ∧ IsRegularAwayFromCenter j (c * f) := fun f => by
    obtain ⟨c, h1, h2, h3⟩ := hRegularMultiple f; exact ⟨c, h1, h2, h3⟩
  set f := aeval x p / y * (-(fiber_value_integral_bound.evalBivariate7 x φ (derivative Φ)) /
    fiber_value_integral_bound.evalBivariate7 x φ (fiber_value_integral_bound.coeffDerivative7 Φ)) with hf
  obtain ⟨c, hc0, hc, hcf⟩ := hDenom f
  have hPhiNotConst : φ ∉ (algebraMap k K).range := by
    rintro ⟨e, rfl⟩
    rw [AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.order_C] at hOrderNeg5
    exact lt_irrefl 0 hOrderNeg5
  obtain ⟨hPhiTrans, hPhiProp2, -⟩ := hgen.2 φ hPhiNotConst
  obtain ⟨hClosureData2, -, hDenominators2, -, -⟩ := hReduction.closure k K φ hPhiTrans hPhiProp2
  have hPolyMultiple : ∀ c' : K, c' ≠ 0 → ∃ P : k[X], P ≠ 0 ∧ ∃ c'', IsRegularAwayFromCenter j c'' ∧ c' * c'' = aeval φ P :=
    fun c' h => fiber_value_integral_bound.exists_poly_multiple hφ hDenominators2 h
  obtain ⟨n, gen, hGenRegular, hGenSpec⟩ := fiber_value_integral_bound.exists_finite_generators_regular_off hφ hOrderNeg5 hClosureData2
  obtain ⟨α, hα⟩ := Field.exists_primitive_element k⟮x⟯ K
  choose seriesRat genDenoms hB0 hrep using fun l => fiber_value_integral_bound.rep x α hα (gen l)
  obtain ⟨relationPoly4, hPolyNeZero7, hPolyRelation, hQLe11⟩ := fiber_value_integral_bound.exists_bivariate_relation_degree_le_finrank (k := k) x α
  obtain ⟨i0, hLeadNeZero4⟩ : ∃ i, relationPoly4.coeff i ≠ 0 := by
    by_contra h; push Not at h; exact hPolyNeZero7 (Polynomial.ext fun i => by simp [h i])
  have hCoeffNe : aeval x (relationPoly4.coeff i0) ≠ 0 := fun h =>
    hLeadNeZero4 ((transcendental_iff_injective.1 hxGen) (h.trans (map_zero (aeval x)).symm))
  have hPL := (hReduction.place_properties k K g j hgen ht).1
  choose E hE using fun g' : K => fiber_value_integral_bound.exists_finite_exceptional_values (σ := σ) hφ hDenom hPolyMultiple g'
  have good : ∀ g' T, T ∉ E g' → fiber_value_integral_bound.Good j σ φ hφ T g' :=
    fun g' T hT χ hχ hgEq => hE g' χ hχ (hgEq ▸ hT)
  classical
  let exceptionalSet : Finset ℂ := E x ∪ E y ∪ E y⁻¹ ∪ E (fiber_value_integral_bound.evalBivariate7 x φ (derivative Φ))⁻¹ ∪
    E (fiber_value_integral_bound.evalBivariate7 x φ (fiber_value_integral_bound.coeffDerivative7 Φ))⁻¹ ∪ E c⁻¹ ∪ E α ∪ E (aeval x (relationPoly4.coeff i0))⁻¹ ∪
    Finset.univ.biUnion (fun l => E (aeval x (genDenoms l))⁻¹)
  refine ⟨fiber_value_integral_bound.toRegularOff j φ hφ, fiber_value_integral_bound.toRegularOff j (c * f) hcf, fiber_value_integral_bound.toRegularOff j c hc, ?_,
      ?_, ?_⟩
  · intro h; apply hc0; apply hjInj; rw [map_zero]; exact congrArg Subtype.val h
  · show j c * j (aeval x p / y) = j (c * f) * LaurentSeries.derivative k (j φ) ^ 1
    rw [pow_one, ← hD, map_mul, hf, map_mul, mul_assoc, mul_assoc, hValWitness, mul_one]
  · simp only [Nat.cast_one, div_one]
    set d := finrank k⟮x⟯ K
    have hΨ : ∀ i, ((fiber_value_integral_bound.coeffDerivative7 Φ).map (mapRingHom σ)).coeff i =
        derivative ((Φ.map (mapRingHom σ)).coeff i) := fun i => by
      simp [coeff_map, fiber_value_integral_bound.coeff_coeffDerivative3, derivative_map]
    have hmeas : Measurable fun z : ℂ => ‖(p.map σ).eval z‖ₑ ^ 2 / ‖(G.map σ).eval z‖ₑ := by
        fun_prop
    have hCA := hPremise (Φ.map (mapRingHom σ)) ((fiber_value_integral_bound.coeffDerivative7 Φ).map (mapRingHom σ)) _ hΨ hmeas
    have hVolZero : MeasureTheory.volume (exceptionalSet : Set ℂ) = 0 := exceptionalSet.finite_toSet.measure_zero _
    calc _ ≤ ∫⁻ T, (d : ℝ≥0∞) * ∑' z : {z | (Φ.map (mapRingHom σ)).evalEval z T = 0 ∧
            (derivative (Φ.map (mapRingHom σ))).evalEval z T ≠ 0 ∧
            ((fiber_value_integral_bound.coeffDerivative7 Φ).map (mapRingHom σ)).evalEval z T ≠ 0},
          ‖(p.map σ).eval z.1‖ₑ ^ 2 / ‖(G.map σ).eval z.1‖ₑ *
            ‖(derivative (Φ.map (mapRingHom σ))).evalEval z.1 T /
              ((fiber_value_integral_bound.coeffDerivative7 Φ).map (mapRingHom σ)).evalEval z.1 T‖ₑ ^ 2 := by
          refine MeasureTheory.lintegral_mono_ae ?_
          filter_upwards [MeasureTheory.measure_eq_zero_iff_ae_notMem.1 hVolZero] with T hT
          simp only [exceptionalSet, Finset.coe_union, Finset.coe_biUnion, Set.mem_union, Set.mem_iUnion,
            Finset.coe_univ, Set.mem_univ, Finset.mem_coe, not_or, not_exists] at hT
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hTSixth⟩, h7⟩, hTEighth⟩, hTNinth⟩ := hT
          exact fiber_value_integral_bound.fiber_mass_bound_by_implicit_derivative x y φ c f α hφ hc hcf G p Φ relationPoly4 i0 d gen seriesRat genDenoms hy hy0 hPhiSpec
              valWitness hc0
            hf hΦ hQLe11 hPolyRelation hCoeffNe hB0 hrep hGenSpec hGenRegular hPL T (good _ _ h1) (good _ _ h2) (good _ _ h3)
            (good _ _ h4) (good _ _ h5) (good _ _ hTSixth) (good _ _ h7) (good _ _ hTEighth)
            (fun l => good _ _ (hTNinth l trivial))
      _ = d * ∫⁻ T, ∑' z : {z | (Φ.map (mapRingHom σ)).evalEval z T = 0 ∧
            (derivative (Φ.map (mapRingHom σ))).evalEval z T ≠ 0 ∧
            ((fiber_value_integral_bound.coeffDerivative7 Φ).map (mapRingHom σ)).evalEval z T ≠ 0},
          ‖(p.map σ).eval z.1‖ₑ ^ 2 / ‖(G.map σ).eval z.1‖ₑ *
            ‖(derivative (Φ.map (mapRingHom σ))).evalEval z.1 T /
              ((fiber_value_integral_bound.coeffDerivative7 Φ).map (mapRingHom σ)).evalEval z.1 T‖ₑ ^ 2 :=
          MeasureTheory.lintegral_const_mul' _ _ (by simp)
      _ ≤ d * ((Φ.map (mapRingHom σ)).natDegree * mass2 (p.map σ) (G.map σ)) := by
          gcongr; exact hCA
      _ ≤ d * (d * mass2 (p.map σ) (G.map σ)) := by
          gcongr; exact_mod_cast (natDegree_map_le).trans hPhiProp
      _ = (d : ℝ≥0∞) ^ 2 * mass2 (p.map σ) (G.map σ) := by ring
      _ ≤ 1 := hFinal

end ArithmeticCore.MilnorWood2.Algebra3
