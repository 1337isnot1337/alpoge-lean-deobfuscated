/- Reading edition
Builds homogeneous polynomials with prescribed leading coefficient by multiplying linear
forms attached to each variable, using induction over exponent vectors to realize every
product coefficient inside the valuation lattices.
-/

import P.SurfaceInequalities.V.VolumeAndDivisorBasicLemmas
import P.SurfaceInequalities.H.HeightVolumeStatementsAndReductions

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace leading_coeff_realization_holds

variable {K F σ : Type} [Field K] [Field F] [Algebra F K] [Fintype σ]

def linearPolynomial (h : σ →₀ F) : MvPolynomial σ F := ∑ j, monomial (Finsupp.single j 1) (h j)

theorem linearPolynomial_isHomogeneous (h : σ →₀ F) : (linearPolynomial h).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_monomial _ (by simp)

theorem coeff_single_linearPolynomial (h : σ →₀ F) (i : σ) : (linearPolynomial h).coeff (Finsupp.single i 1) = h i := by
  classical
  simp [linearPolynomial, coeff_monomial, Finsupp.single_left_inj]

theorem linearForm_degree_le_single (o : MonomialOrd σ) {i : σ} {h : σ →₀ F} (hh : ∀ j, varPrecedes o i j → h j = 0) :
    o.degree (linearPolynomial h) ≼[o] Finsupp.single i 1 := by
  classical
  rw [MonomialOrder.degree_le_iff]
  intro c hc
  obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp (support_sum hc)
  have hj' := support_monomial_subset hj
  rw [Finset.mem_singleton] at hj'
  subst hj'
  by_contra hl
  have h0 : h j = 0 := hh j (lt_of_not_ge hl)
  simp [h0] at hj

theorem map_linearPolynomial_eq_toMvPolynomial {W : Type} [AddCommGroup W] [Module K W] (e : Basis σ K W) (h : σ →₀ F) :
    map (algebraMap F K) (linearPolynomial h) = toMvPolynomial3 e (h.sum fun j a => algebraMap F K a • e j) := by
  rw [Finsupp.sum_fintype _ _ (by simp)]
  rw [map_sum, linearPolynomial, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, toMvPolynomial3, Basis.constr_basis, map_monomial, smul_eq_C_mul, X, C_mul_monomial, mul_one]

def Q (o : MonomialOrd σ) (A : Set (MvPolynomial σ K)) (P : ValuationSubring K → Prop)
    (γ : ∀ V : ValuationSubring K, V.ValueGroup) (T : σ → Finset F) (α : σ →₀ ℕ) : Prop :=
  ∀ s ∈ ∏ i, T i ^ α i, ∃ φ : MvPolynomial σ F, φ.IsHomogeneous α.degree ∧ o.degree φ ≼[o] α ∧
    φ.coeff α = s ∧ ∀ V, P V → map (algebraMap F K) φ ∈ boundedSpan V (γ V ^ α.degree) (A ^ α.degree)

variable {o : MonomialOrd σ} {A : Set (MvPolynomial σ K)} {P : ValuationSubring K → Prop}
  {γ : ∀ V : ValuationSubring K, V.ValueGroup} {T : σ → Finset F}

theorem Q_zero : Q o A P γ T 0 := by
  intro s hs
  simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one,
    Finset.mem_one] at hs
  subst hs
  refine ⟨1, by simpa using isHomogeneous_one σ F, by simp, by simp, fun V _ => ?_⟩
  simpa using mem_closure_one_of_mem (V := V) (G := (1 : Set (MvPolynomial σ K))) (Set.mem_one.mpr rfl)

theorem q_add {α β : σ →₀ ℕ} (hα : Q o A P γ T α) (hβ : Q o A P γ T β) : Q o A P γ T (α + β) := by
  intro s hs
  simp only [Finsupp.coe_add, Pi.add_apply, pow_add, Finset.prod_mul_distrib] at hs
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hs
  obtain ⟨φ, h1, d1, c1, m1⟩ := hα a ha
  obtain ⟨ψ, h2, d2, c2, hPsiLocal⟩ := hβ b hb
  refine ⟨φ * ψ, by rw [map_add]; exact h1.mul h2, ?_, ?_, fun V hV => ?_⟩
  · refine le_trans o.degree_mul_le ?_
    rw [map_add, map_add]
    exact add_le_add d1 d2
  · rw [o.coeff_mul_of_add_of_degree_le d1 d2, c1, c2]
  · rw [map_mul, map_add, pow_add, pow_add]
    exact mul_mem_boundedSpan_mul (m1 V hV) (hPsiLocal V hV)

theorem realizable_single
    (hT : ∀ i, ∀ b ∈ T i, ∃ φ : MvPolynomial σ F, φ.IsHomogeneous 1 ∧
      o.degree φ ≼[o] Finsupp.single i 1 ∧ φ.coeff (Finsupp.single i 1) = b ∧
      ∀ V, P V → map (algebraMap F K) φ ∈ boundedSpan V (γ V) A) (i : σ) :
    Q o A P γ T (Finsupp.single i 1) := by
  classical
  intro s hs
  rw [Fintype.prod_eq_single i (fun j hj => by simp [Ne.symm hj])] at hs
  simp only [Finsupp.single_eq_same, pow_one] at hs
  obtain ⟨φ, h1, d1, c1, m1⟩ := hT i s hs
  refine ⟨φ, by simpa using h1, d1, c1, fun V hV => ?_⟩
  simpa using m1 V hV

theorem realizable_of_generators
    (hT : ∀ i, ∀ b ∈ T i, ∃ φ : MvPolynomial σ F, φ.IsHomogeneous 1 ∧
      o.degree φ ≼[o] Finsupp.single i 1 ∧ φ.coeff (Finsupp.single i 1) = b ∧
      ∀ V, P V → map (algebraMap F K) φ ∈ boundedSpan V (γ V) A) (α : σ →₀ ℕ) : Q o A P γ T α := by
  induction α using Finsupp.induction_linear with
  | zero => exact Q_zero
  | add f g hf hg => exact q_add hf hg
  | single i n =>
    induction n with
    | zero => simpa using (Q_zero : Q o A P γ T 0)
    | succ n ih => rw [Finsupp.single_add]; exact q_add ih (realizable_single hT i)

end leading_coeff_realization_holds

theorem leading_coeff_realization_holds : LeadingCoeffRealization := by
  intro L Ω K _ _ _ _ _ t x _ hx F _ _ _ _ _ W σ _ _ _ o G e M _ E H hH S₀ hSZero m I hI α hα s hs
  have := hx.closed
  obtain ⟨s0, hs0, p, hp, rfl⟩ := Finset.mem_mul.mp hs
  have hT : ∀ i, ∀ b ∈ (H i).image (· i), ∃ φ : MvPolynomial σ F, φ.IsHomogeneous 1 ∧
      o.degree φ ≼[o] Finsupp.single i 1 ∧ φ.coeff (Finsupp.single i 1) = b ∧
      ∀ V, Over L Ω V → map (algebraMap F K) φ ∈ boundedSpan V (divisorValue E V) (toMvPolynomial3 e '' (G : Set W)) := by
    intro i b hb
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨h0, h1⟩ := (hH i).1 h hh
    refine ⟨leading_coeff_realization_holds.linearPolynomial h, leading_coeff_realization_holds.linearPolynomial_isHomogeneous h, leading_coeff_realization_holds.linearForm_degree_le_single o h0,
      leading_coeff_realization_holds.coeff_single_linearPolynomial h i, fun V hV => ?_⟩
    rw [leading_coeff_realization_holds.map_linearPolynomial_eq_toMvPolynomial e]
    exact map_mem_of_mem _ (h1 V hV)
  obtain ⟨φ, h1, d1, c1, m1⟩ := leading_coeff_realization_holds.realizable_of_generators (A := toMvPolynomial3 e '' (G : Set W)) hT α p hp
  have hm : α.degree = m := by rw [Finsupp.degree_eq_sum]; exact (hI α hα).1
  have hd : o.degree (C s0 * φ) ≼[o] α := by
    refine le_trans o.degree_mul_le ?_
    rw [o.degree_C, zero_add]
    exact d1
  refine ⟨C s0 * φ, fun V hV => ⟨fun β hβ => ?_, ?_⟩, fun β hβ => ?_, by rw [coeff_C_mul, c1]⟩
  · have hβ' : β ≼[o] α := le_trans (o.le_degree hβ) hd
    have hs : ∑ i, β i = m := by
      rw [← hm, ← Finsupp.degree_eq_sum]
      have := (isHomogeneous_C σ s0).mul h1 (mem_support_iff.mp hβ)
      simpa [Finsupp.weight_eq_sum, Finsupp.degree_eq_sum] using this
    rcases hβ'.lt_or_eq with hl | he
    · exact (hI α hα).2 β hs hl
    · rw [o.toSyn.injective he]; exact hα
  · change MvPolynomial.map (algebraMap F K) (C s0 * φ) ∈ boundedSpan V _ _
    rw [map_mul, map_C, C_mul', ← hm]
    refine smul_mem_boundedSpan _ ?_ (m1 V hV)
    rw [divisorValue_add, budget_nsmul]
    exact mul_le_mul' (valuation_le_budget_valClosure hSZero V hs0) le_rfl
  · by_contra hc
    exact not_le.mpr hβ (le_trans (o.le_degree (mem_support_iff.mpr hc)) hd)

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
