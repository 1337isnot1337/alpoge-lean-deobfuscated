/- Reading edition
Uses cyclotomic integrality and a twelfth-power identity to bound Fricke valuations and
prove unit differences when 6p, j and j − 1728 are units.
-/

module
public import P.Consequences.S.SerreUniformityReductionStatements
public import P.Consequences.M.ModularCorollaryAssemblyChain
import all P.Consequences.C.CyclotomicIntegralityOfWpRatios
import P.Consequences.C.ConstantOrbitProductsOfWpRatios
import P.Consequences.C.CyclotomicQExpansionsOfWpRatios
import P.Consequences.A.AnalyticityAndUniquenessOfQSeries
import P.Consequences.L.LatticeInvariantsAsEisenstein
import P.Consequences.L.LatticeAndModularJEquality
import P.Consequences.M.ModularJSurjectivityAndOrbits

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open UpperHalfPlane Matrix
open scoped NNReal MatrixGroups Manifold

private lemma valuation_le_one_of_is_integral_map {K : Subfield ℂ} {v' : Valuation K ℝ≥0} (x : K)
    (hx : IsIntegral (v'.integer.map K.subtype) (x : ℂ)) : v' x ≤ 1 := by
  obtain ⟨q, hqm, hq⟩ := hx
  let e := Subring.equivMapOfInjective v'.integer K.subtype K.subtype_injective
  have he : ∀ s, (((e.symm s : v'.integer) : K) : ℂ) = s := fun s => by
    conv_rhs => rw [← e.apply_symm_apply s]
    rfl
  refine (Valuation.integer.integers v').mem_of_integral ⟨q.map e.symm.toRingHom, hqm.map _, ?_⟩
  apply K.subtype_injective
  rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map, ← hq]
  congr 1
  ext s
  exact he s

private lemma eq_one_of_mul_eq_one_of_le_one {a b : ℝ≥0} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) :
    a = 1 :=
  le_antisymm ha (by
    calc 1 = a * b := h.symm
      _ ≤ a * 1 := mul_le_mul_of_nonneg_left hb zero_le
      _ = a := mul_one a)

private lemma valuation_nat_cast_le_one {K : Subfield ℂ} (v' : Valuation K ℝ≥0) (n : ℕ) :
    v' (n : K) ≤ 1 :=
  (Valuation.mem_integer_iff _ _).1 (natCast_mem _ n)

private lemma valuation_two_and_p_of_six_p {K : Subfield ℂ} {v' : Valuation K ℝ≥0} {p : ℕ}
    (hUnitSixP : v' ((6 * p : ℕ) : K) = 1) : v' (2 : K) = 1 ∧ v' (p : K) = 1 := by
  have h2 : v' (2 : K) ≤ 1 := by simpa using valuation_nat_cast_le_one v' 2
  have hThreePVal : v' ((3 * p : ℕ) : K) ≤ 1 := valuation_nat_cast_le_one v' _
  have hSixVal : v' (6 : K) ≤ 1 := by simpa using valuation_nat_cast_le_one v' 6
  refine ⟨eq_one_of_mul_eq_one_of_le_one h2 hThreePVal ?_,
    eq_one_of_mul_eq_one_of_le_one (valuation_nat_cast_le_one v' p) hSixVal ?_⟩ <;>
  · rw [← map_mul, ← hUnitSixP]
    congr 1
    push_cast
    ring

private lemma mem_integer_map_of_valuation_le_one {K : Subfield ℂ} {v' : Valuation K ℝ≥0} (x : K) (hx : v' x ≤ 1) :
    (x : ℂ) ∈ v'.integer.map K.subtype :=
  ⟨x, hx, rfl⟩

private lemma cyclotomic_integers_le_map_valuation_ring {p : ℕ} [Fact p.Prime] {K : Subfield ℂ}
    {v' : Valuation K ℝ≥0} (hcyc : ∀ x ∈ cyclotomicIntegers p, x ∈ K) :
    cyclotomicIntegers p ≤ v'.integer.map K.subtype := by
  refine Subring.closure_le.2 (Set.singleton_subset_iff.2 ?_)
  have hz : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ K := hcyc _ (Subring.subset_closure rfl)
  refine mem_integer_map_of_valuation_le_one ⟨_, hz⟩ ?_
  have hPow16 : (⟨_, hz⟩ : K) ^ p = 1 := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow, OneMemClass.coe_one]
    change (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1
    rw [← AddChar.map_nsmul_eq_pow]
    simp
  have h := congrArg v' hPow16
  rw [map_pow, v'.map_one] at h
  exact ((pow_eq_one_iff_of_nonneg (by positivity) (Fact.out : p.Prime).ne_zero).1 h).le

private lemma fricke_function_zero (k : Fin 3) (p : ℕ) (τ : ℍ) : frickeFunction k p 0 τ = 0 := by
  fin_cases k <;> simp [frickeFunction, torsionWeierstrassP, torsionPoint, PeriodPair.weierstrassP_zero]

private lemma integral_of_invariant_expansion {p : ℕ} [Fact p.Prime] (S : Subring ℂ)
    (hRS : cyclotomicIntegers p ≤ S) {ι : Type} [Fintype ι] [MulAction SL(2, ℤ) ι] (f : ι → ℍ → ℂ)
    (M : ℕ) (hf : ∀ a, ∃ β : ℕ → ℂ, (∀ k, β k ∈ cyclotomicIntegers p) ∧ HasShiftedQExpansion2 p M (f a) β)
    (hinv : ∀ (g : SL(2, ℤ)) a τ, f (g • a) (g • τ) = f a τ) (τ : ℍ) (hj : modularJ τ ∈ S) (a : ι) :
    IsIntegral S (f a τ) := by
  classical
  obtain ⟨H, hH⟩ := modular_function_polynomial_in_j (cyclotomicIntegers p) ι p M f (Fact.out : p.Prime).pos hf hinv
  let φ : MvPolynomial (Option ι) ℂ →ₐ[ℂ] Polynomial ℂ :=
    MvPolynomial.aeval fun o => Option.elim o Polynomial.X fun b => if b = a then 1 else 0
  let Q := MvPolynomial.map (Polynomial.eval₂RingHom (cyclotomicIntegers p).subtype (modularJ τ)) H
  have hQ : φ Q = ∏ e ∈ Finset.univ.filter
      (fun e : Equiv.Perm ι => ∃ g : SL(2, ℤ), ∀ a, g • a = e a),
      (Polynomial.X - Polynomial.C (f (e a) τ)) := by
    rw [show Q = _ from (hH τ).symm, map_prod]
    refine Finset.prod_congr rfl fun e _ => ?_
    simp [φ, map_sub, map_sum, map_mul, MvPolynomial.aeval_X, Polynomial.algebraMap_eq]
  have hcoeff : ∀ m, Q.coeff m ∈ S := by
    intro m
    rw [MvPolynomial.coeff_map, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
    exact S.sum_mem fun i _ => S.mul_mem (hRS ((H.coeff m).coeff i).2) (S.pow_mem hj _)
  have hmem : φ Q ∈ Polynomial.lifts S.subtype := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    refine Subsemiring.sum_mem _ fun d _ => Subsemiring.mul_mem _ ?_ ?_
    · exact ⟨Polynomial.C ⟨_, hcoeff d⟩, by simp⟩
    · refine Subsemiring.prod_mem _ fun o _ => Subsemiring.pow_mem _ ?_ _
      cases o with
      | none => exact Polynomial.X_mem_lifts _
      | some b =>
        by_cases hb : b = a
        · simp only [Option.elim, hb, ite_true]; exact Subsemiring.one_mem _
        · simp only [Option.elim, hb, ite_false]; exact Subsemiring.zero_mem _
  have hPhiMonic : (φ Q).Monic := by
    rw [hQ]
    exact Polynomial.monic_prod_of_monic _ _ fun e _ => Polynomial.monic_X_sub_C _
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hmem hPhiMonic
  refine ⟨q, hqm, ?_⟩
  rw [Polynomial.eval₂_eq_eval_map]
  change (q.map S.subtype).eval (f a τ) = 0
  rw [hq, hQ, Polynomial.eval_prod]
  refine Finset.prod_eq_zero (i := 1) ?_ (by simp)
  simpa using ⟨1, fun b => one_smul _ b⟩

theorem fricke_valuation_le_one {p : ℕ} [Fact p.Prime] (K : Subfield ℂ) (v' : Valuation K ℝ≥0)
    (hcyc : ∀ x ∈ cyclotomicIntegers p, x ∈ K) (hUnitSixP : v' ((6 * p : ℕ) : K) = 1) (τ : ℍ)
    (hj : modularJ τ ∈ K) (hValLe37 : v' ⟨_, hj⟩ ≤ 1) (k : Fin 3) (a : Fin 2 → ZMod p)
    (ha : frickeFunction k p a τ ∈ K) : v' ⟨_, ha⟩ ≤ 1 := by
  classical
  let _ := modularVectorPairAction p
  let f : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → ℍ → ℂ :=
    fun x σ => (frickeScale k p : ℂ) * frickeFunction k p x.1 σ
  have hExpSubLe : ∀ x, ∃ β : ℕ → ℂ, (∀ n, β n ∈ cyclotomicIntegers p) ∧
      HasShiftedQExpansion2 p p (f x) β := by
    intro x
    by_cases hx : x.1 = 0
    · have e : f x = fun _ => 0 := funext fun σ => by simp [f, hx, fricke_function_zero]
      rw [e]
      exact ⟨0, fun _ => zero_mem _, mdifferentiable_const, fun σ => by simp [hasSum_zero]⟩
    · exact modular_polynomial_facts.2.2.1 k p x.1 hx
  have hinv : ∀ (g : SL(2, ℤ)) x σ, f (g • x) (g • σ) = f x σ := by
    intro g x σ
    change (frickeScale k p : ℂ) *
      frickeFunction k p ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ x.1) (g • σ) = _
    rw [modular_polynomial_facts.2.1]
  have hI := integral_of_invariant_expansion _ (cyclotomic_integers_le_map_valuation_ring (v' := v') hcyc) f p hExpSubLe hinv
    τ (mem_integer_map_of_valuation_le_one ⟨_, hj⟩ hValLe37) (a, a)
  have hm : v' ((frickeScale k p : ℕ) : K) = 1 := by
    have e : ((frickeScale k p : ℕ) : K) = (2 * ((6 * p : ℕ) : K)) ^ (k.val + 1) := by
      simp only [frickeScale]
      push_cast
      ring
    rw [e, map_pow, map_mul, (valuation_two_and_p_of_six_p hUnitSixP).1, hUnitSixP, one_mul, one_pow]
  have hle : v' (((frickeScale k p : ℕ) : K) * ⟨_, ha⟩) ≤ 1 :=
    valuation_le_one_of_is_integral_map _ (by simpa [f] using hI)
  rwa [map_mul, hm, one_mul] at hle

private lemma fricke_diff_pow_twelve (p : ℕ) (a b : Fin 2 → ZMod p) (τ : ℍ) :
    (frickeFunction 0 p a τ - frickeFunction 0 p b τ) ^ 12 =
      modularJ τ ^ 4 * (modularJ τ - 1728) ^ 6 * wpDifferenceRatio p a b τ := by
  have hΔ := latticeDisc_ne_zero τ
  have hj : modularJ τ = latticeC4 τ ^ 3 / latticeDiscriminant τ := (lattice_j_eq_modular_j τ).symm
  have hDeltaDef2 : latticeDiscriminant τ = (latticeC4 τ ^ 3 - latticeC6 τ ^ 2) / 1728 := rfl
  have hj' : modularJ τ - 1728 = latticeC6 τ ^ 2 / latticeDiscriminant τ := by
    rw [hj, eq_div_iff hΔ, sub_mul, div_mul_cancel₀ _ hΔ]
    rw [hDeltaDef2]
    ring
  rw [hj', hj]
  simp only [frickeFunction, wpDifferenceRatio]
  field_simp

private lemma integral_p_pow_mul_wp_diff_ratio {p : ℕ} [Fact p.Prime] (S : Subring ℂ)
    (hRS : cyclotomicIntegers p ≤ S) {τ : ℍ} (hj : modularJ τ ∈ S) {a b : Fin 2 → ZMod p} (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) :
    IsIntegral S ((p : ℂ) ^ 24 * wpDifferenceRatio p a b τ) := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let _ := modularVectorPairAction p
  let good : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → Prop :=
    fun x => x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ x.1 ≠ x.2 ∧ x.1 ≠ -x.2
  let f : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → ℍ → ℂ :=
    fun x σ => if good x then (p : ℂ) ^ 24 * wpDifferenceRatio p x.1 x.2 σ else 0
  have hExpSubLe : ∀ x, ∃ β : ℕ → ℂ, (∀ n, β n ∈ cyclotomicIntegers p) ∧
      HasShiftedQExpansion2 p (2 * p) (f x) β := by
    intro x
    by_cases hx : good x
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hx
      obtain ⟨β, -, -, -, hβ, hExpand, -⟩ := exists_cyclotomic_q_expansion_wp_ratio p x.1 x.2 h₁ h₂ h₃ h₄
      have e : f x = fun σ => (p : ℂ) ^ 24 * wpDifferenceRatio p x.1 x.2 σ :=
        funext fun σ => ite_eq_left (⟨h₁, h₂, h₃, h₄⟩)
      rw [e]
      exact ⟨fun n => PowerSeries.coeff n β, hβ, hExpand.mdifferentiable2 hp, hExpand⟩
    · have e : f x = fun _ => 0 := funext fun σ => ite_eq_right hx
      rw [e]
      exact ⟨0, fun _ => zero_mem _, mdifferentiable_const, fun σ => by simp [hasSum_zero]⟩
  have hGoodInv : ∀ (g : SL(2, ℤ)) x, good (g • x) ↔ good x := by
    intro g x
    set G := g.1.map ((↑) : ℤ → ZMod p) with hG
    have hi : Function.Injective (G *ᵥ ·) := modular_mul_vec_injective p g
    have h0 : ∀ u, G *ᵥ u = 0 ↔ u = 0 := fun u =>
      ⟨fun h => hi (h.trans (mulVec_zero _).symm), fun h => by rw [h, mulVec_zero]⟩
    have h1 : ∀ u u', G *ᵥ u = G *ᵥ u' ↔ u = u' := fun u u' => hi.eq_iff
    have h2 : ∀ u u', G *ᵥ u = -(G *ᵥ u') ↔ u = -u' := fun u u' => by
      rw [← mulVec_neg]
      exact hi.eq_iff
    change good (G *ᵥ x.1, G *ᵥ x.2) ↔ _
    simp only [good, ne_eq, h0, h1, h2]
  have hinv : ∀ (g : SL(2, ℤ)) x σ, f (g • x) (g • σ) = f x σ := by
    intro g x σ
    by_cases hx : good x
    · simp only [f]
      rw [ite_eq_left ((hGoodInv g x).2 hx), ite_eq_left hx]
      change (p : ℂ) ^ 24 * wpDifferenceRatio p ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ x.1)
        ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ x.2) (g • σ) = _
      rw [wp_difference_ratio_sl_invariant]
    · simp only [f]
      rw [ite_eq_right (mt (hGoodInv g x).1 hx), ite_eq_right hx]
  have h := integral_of_invariant_expansion S hRS f (2 * p) hExpSubLe hinv τ hj (a, b)
  have hfx : f (a, b) τ = (p : ℂ) ^ 24 * wpDifferenceRatio p a b τ :=
    ite_eq_left (⟨ha, hb, hab, hab'⟩)
  rwa [hfx] at h

private lemma exists_integral_p_pow_div_wp_ratio {p : ℕ} [Fact p.Prime] (S : Subring ℂ)
    (hRS : cyclotomicIntegers p ≤ S) {τ : ℍ} (hj : modularJ τ ∈ S) {a b : Fin 2 → ZMod p} (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) :
    ∃ m : ℕ, IsIntegral S ((p : ℂ) ^ m / wpDifferenceRatio p a b τ) := by
  classical
  obtain ⟨s, k, m, c, y, hTransfer, hk, hs, hc0, hy, hCoeff, hHeightProd⟩ :=
    wp_ratio_orbit_product_constant modular_function_polynomial_in_j j_surjective_and_orbits p a b ha hb hab hab'
  set t : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → ℂ :=
    fun x => (p : ℂ) ^ 24 * wpDifferenceRatio p x.1 x.2 τ with ht
  have hpτ : (∏ x ∈ s, t x) ^ k = c := hHeightProd τ
  have hint : ∀ x ∈ s, IsIntegral S (t x) := fun x hx => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hs x hx
    exact integral_p_pow_mul_wp_diff_ratio S hRS hj h₁ h₂ h₃ h₄
  have hsplit : ∏ x ∈ s, t x = t (a, b) * ∏ x ∈ s.erase (a, b), t x :=
    (Finset.mul_prod_erase s t hTransfer).symm
  have htNeZero : t (a, b) ≠ 0 := by
    intro h0
    apply hc0
    rw [← hpτ, hsplit, h0, zero_mul, zero_pow hk.ne']
  have hPowDiv : (p : ℂ) ^ m / t (a, b) ^ k = y * (∏ x ∈ s.erase (a, b), t x) ^ k := by
    rw [div_eq_iff (pow_ne_zero _ htNeZero), ← hCoeff, ← hpτ, hsplit, mul_pow]
    ring
  have hyI : IsIntegral S y := isIntegral_algebraMap (x := (⟨y, hRS hy⟩ : S))
  have hpI : ∀ n : ℕ, IsIntegral S ((p : ℂ) ^ n) := fun n => by
    exact_mod_cast isIntegral_natCast (R := S) (B := ℂ) (p ^ n)
  have hI1 : IsIntegral S ((p : ℂ) ^ m / t (a, b) ^ k) := by
    rw [hPowDiv]
    exact hyI.mul ((IsIntegral.prod _ fun x hx => hint x (Finset.mem_of_mem_erase hx)).pow k)
  have hPow16 : ((p : ℂ) ^ m / t (a, b)) ^ k =
      ((p : ℂ) ^ m) ^ (k - 1) * ((p : ℂ) ^ m / t (a, b) ^ k) := by
    rw [div_pow, mul_div_assoc', ← pow_succ, Nat.sub_add_cancel hk]
  have hz : IsIntegral S ((p : ℂ) ^ m / t (a, b)) := by
    refine IsIntegral.of_pow hk ?_
    rw [hPow16, ← pow_mul]
    exact (hpI _).mul hI1
  have hU : wpDifferenceRatio p a b τ ≠ 0 := fun h => htNeZero (by simp [ht, h])
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine ⟨m, ?_⟩
  have e : (p : ℂ) ^ m / wpDifferenceRatio p a b τ = (p : ℂ) ^ 24 * ((p : ℂ) ^ m / t (a, b)) := by
    simp only [ht]
    field_simp
  rw [e]
  exact (hpI 24).mul hz

theorem fricke_diff_valuation_eq_one {p : ℕ} [Fact p.Prime] (K : Subfield ℂ)
    (v' : Valuation K ℝ≥0) (hcyc : ∀ x ∈ cyclotomicIntegers p, x ∈ K) (hUnitSixP : v' ((6 * p : ℕ) : K) = 1)
    (τ : ℍ) (hj : modularJ τ ∈ K) (hValJ3 : v' ⟨_, hj⟩ = 1) (hUnitSpec5 : v' (⟨_, hj⟩ - 1728) = 1)
    (a b : Fin 2 → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b)
    (hxa : frickeFunction 0 p a τ ∈ K) (hxb : frickeFunction 0 p b τ ∈ K) :
    v' (⟨_, hxa⟩ - ⟨_, hxb⟩) = 1 := by
  have hRS := cyclotomic_integers_le_map_valuation_ring (v' := v') hcyc
  have hJInteger : modularJ τ ∈ v'.integer.map K.subtype := mem_integer_map_of_valuation_le_one ⟨_, hj⟩ hValJ3.le
  have hp1 := (valuation_two_and_p_of_six_p hUnitSixP).2
  have hjNeZero : (⟨_, hj⟩ : K) ≠ 0 := fun h => by simp [h] at hValJ3
  have hJ1 : (⟨_, hj⟩ : K) - 1728 ≠ 0 := fun h => by simp [h] at hUnitSpec5
  have hJNeZero : modularJ τ ≠ 0 := fun h => hjNeZero (Subtype.ext h)
  have hjSub1728NeZero2 : modularJ τ - 1728 ≠ 0 := fun h => hJ1 (Subtype.ext (by push_cast; exact h))
  set u : K := (⟨_, hxa⟩ - ⟨_, hxb⟩) ^ 12 / ((⟨_, hj⟩ : K) ^ 4 * ((⟨_, hj⟩ : K) - 1728) ^ 6)
    with hu
  have huEq : (u : ℂ) = wpDifferenceRatio p a b τ := by
    rw [hu]
    push_cast
    rw [fricke_diff_pow_twelve, show ((1728 : K) : ℂ) = 1728 from map_ofNat K.subtype 1728]
    field_simp
  have hRatioNeZero : wpDifferenceRatio p a b τ ≠ 0 := by
    have hx := (modular_polynomial_facts.2.2.2.2.2.1 p a b ha hb hab hab').1 τ
    simp only [wpDifferenceRatio]
    exact div_ne_zero (pow_ne_zero _ (sub_ne_zero.2 hx)) (pow_ne_zero _ (latticeDisc_ne_zero τ))
  have hu0 : u ≠ 0 := fun h => hRatioNeZero (by rw [← huEq, h]; rfl)
  have hPowMulLe : v' ((p : K) ^ 24 * u) ≤ 1 := by
    refine valuation_le_one_of_is_integral_map _ ?_
    push_cast
    rw [huEq]
    exact integral_p_pow_mul_wp_diff_ratio _ hRS hJInteger ha hb hab hab'
  obtain ⟨m, hI⟩ := exists_integral_p_pow_div_wp_ratio _ hRS hJInteger ha hb hab hab'
  have hPowDivLe : v' ((p : K) ^ m / u) ≤ 1 := by
    refine valuation_le_one_of_is_integral_map _ ?_
    push_cast
    rw [huEq]
    exact hI
  rw [map_mul, map_pow, hp1, one_pow, one_mul] at hPowMulLe
  have hOneLeU : 1 ≤ v' u := by
    have e : u * ((p : K) ^ m / u) = (p : K) ^ m := by field_simp
    have h := congrArg v' e
    rw [map_mul, map_pow, hp1, one_pow] at h
    calc 1 = v' u * v' ((p : K) ^ m / u) := h.symm
      _ ≤ v' u * 1 := mul_le_mul_of_nonneg_left hPowDivLe zero_le
      _ = v' u := mul_one _
  have hD : (⟨_, hxa⟩ - ⟨_, hxb⟩ : K) ^ 12 =
      u * ((⟨_, hj⟩ : K) ^ 4 * ((⟨_, hj⟩ : K) - 1728) ^ 6) := by
    rw [hu]
    field_simp
  have h := congrArg v' hD
  rw [map_pow, map_mul, map_mul, map_pow, map_pow, le_antisymm hPowMulLe hOneLeU, hValJ3, hUnitSpec5] at h
  simp only [one_pow, mul_one] at h
  exact (pow_eq_one_iff_of_nonneg (by positivity) (by norm_num)).1 h

end ArithmeticResults.DegreeTheory
