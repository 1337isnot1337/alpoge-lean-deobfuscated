/- Reading edition
Proves ultrametric estimates for powers, products, and polynomial evaluations, a Hensel
type root approximation, and deduces that automorphisms close to identity fix selected
roots.
-/

module
public import P.AbelianHeights.C.CountingPrerequisiteStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
open _root_.ArithmeticCore.AbelianHeights2.Dual Polynomial
open scoped NNReal

namespace NonarchRootApprox

variable (w : Valuation ℂ ℝ≥0)

theorem value_pow_sub_pow_le {a b : ℂ} {ε : ℝ≥0} (ha : w a ≤ 1) (hb : w b ≤ 1) (h : w (a - b) ≤ ε) (k : ℕ) :
    w (a ^ k - b ^ k) ≤ ε := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + (a - b) * b ^ k := by ring
    rw [e]
    refine w.map_add_le ?_ ?_
    · rw [map_mul]; exact (mul_le_mul' ha ih).trans_eq (one_mul ε)
    · rw [map_mul, map_pow]; exact (mul_le_mul' h (pow_le_one' hb k)).trans_eq (mul_one ε)

theorem value_prod_sub_prod_le {ι : Type*} (s : Finset ι) {f g : ι → ℂ} {ε : ℝ≥0} (hf : ∀ i ∈ s, w (f i) ≤ 1)
    (hg : ∀ i ∈ s, w (g i) ≤ 1) (h : ∀ i ∈ s, w (f i - g i) ≤ ε) :
    w (∏ i ∈ s, f i - ∏ i ∈ s, g i) ≤ ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have e : f j * ∏ i ∈ s, f i - g j * ∏ i ∈ s, g i =
        f j * (∏ i ∈ s, f i - ∏ i ∈ s, g i) + (f j - g j) * ∏ i ∈ s, g i := by ring
    rw [e]
    refine w.map_add_le ?_ ?_
    · rw [map_mul]
      refine (mul_le_mul' (hf j (Finset.mem_insert_self j s)) (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hg i (Finset.mem_insert_of_mem hi)) fun i hi => h i (Finset.mem_insert_of_mem hi))).trans_eq ?_
      exact one_mul ε
    · rw [map_mul, map_prod]
      refine (mul_le_mul' (h j (Finset.mem_insert_self j s))
        (Finset.prod_le_one fun i hi => hg i (Finset.mem_insert_of_mem hi))).trans_eq (mul_one ε)

theorem value_eval_le_one {P : ℂ[X]} {x : ℂ} (hP : ∀ i, w (P.coeff i) ≤ 1) (hx : w x ≤ 1) : w (P.eval x) ≤ 1 := by
  rw [eval_eq_sum_range]
  exact w.map_sum_le fun i _ => by rw [map_mul, map_pow]; exact mul_le_one' (hP i) (pow_le_one' hx i)

theorem valuation_le_one_of_monic_root {P : ℂ[X]} (hm : P.Monic) (hP : ∀ i, w (P.coeff i) ≤ 1) {x : ℂ} (hx : P.IsRoot x) :
    w x ≤ 1 := by
  have hc : (P.coeffs : Set ℂ) ⊆ w.integer := fun c hc => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc
    exact hP i
  refine (Valuation.integer.integers w).mem_of_integral ⟨P.toSubring w.integer hc, (monic_toSubring _ _ _).2 hm, ?_⟩
  rw [eval₂_eq_eval_map, show algebraMap w.integer ℂ = w.integer.subtype from rfl, map_toSubring]
  exact hx

theorem bezout_derivative_eval_eq {R : Type*} [CommRing R] {Φ a b : R[X]} {r : R} (h : a * Φ + b * derivative Φ = C r)
    (e : R →+* ℂ) {x : ℂ} (hx : (Φ.map e).IsRoot x) :
    (b.map e).eval x * (Φ.map e).derivative.eval x = e r := by
  have h' := congrArg (fun p => (p.map e).eval x) h
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, eval_add, eval_mul, eval_C,
    ← derivative_map] at h'
  rwa [hx.eq_zero, mul_zero, zero_add] at h'

theorem value_derivative_le_root_gap {P : ℂ[X]} (hm : P.Monic) (hP : ∀ i, w (P.coeff i) ≤ 1) {y y' : ℂ}
    (hy : P.IsRoot y) (hy' : P.IsRoot y') (hNonzero : y' ≠ y) : w (P.derivative.eval y) ≤ w (y - y') := by
  classical
  have hmem : y' ∈ P.roots.erase y := (Multiset.mem_erase_of_ne hNonzero).2 ((mem_roots hm.ne_zero).2 hy')
  rw [(IsAlgClosed.splits P).eval_root_derivative hm ((mem_roots hm.ne_zero).2 hy),
    ← Multiset.cons_erase hmem, Multiset.map_cons, Multiset.prod_cons, map_mul]
  refine mul_le_of_le_one_right' ?_
  rw [map_multiset_prod, Multiset.map_map]
  refine (Multiset.prod_map_le_prod_map _ (fun _ => (1 : ℝ≥0)) fun γ hγ => ?_).trans_eq (by simp)
  have hγ : P.IsRoot γ :=
    (mem_roots hm.ne_zero).1 (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hγ))
  exact w.map_sub_le (valuation_le_one_of_monic_root w hm hP hy) (valuation_le_one_of_monic_root w hm hP hγ)

theorem exists_root_near_of_small_eval {P : ℂ[X]} (hm : P.Monic) {y : ℂ} {c : ℝ≥0} (hc : 0 < c) (hNonzero : P.roots ≠ 0)
    (hDerivVal4 : ∀ β, P.IsRoot β → c ≤ w (P.derivative.eval β)) (hy : w (P.eval y) ≤ c ^ 2) :
    ∃ β, P.IsRoot β ∧ w (y - β) ≤ c := by
  classical
  obtain ⟨β, hβ, hBetaMin⟩ := P.roots.toFinset.exists_min_image (fun γ => w (y - γ))
    (Multiset.toFinset_nonempty.2 hNonzero)
  rw [Multiset.mem_toFinset] at hβ
  have hBetaRoot : P.IsRoot β := (mem_roots hm.ne_zero).1 hβ
  refine ⟨β, hBetaRoot, ?_⟩
  have hsplit := IsAlgClosed.splits P
  have hQ : c ≤ w (((P.roots.erase β).map (y - ·)).prod) := by
    refine (hDerivVal4 β hBetaRoot).trans ?_
    rw [hsplit.eval_root_derivative hm hβ, map_multiset_prod, map_multiset_prod, Multiset.map_map,
      Multiset.map_map]
    refine Multiset.prod_map_le_prod_map _ _ fun γ hγ => ?_
    have hγ' : w (y - β) ≤ w (y - γ) := hBetaMin γ (Multiset.mem_toFinset.2 (Multiset.mem_of_mem_erase hγ))
    have e : β - γ = (β - y) + (y - γ) := by ring
    simp only [Function.comp_apply]
    rw [e]
    exact w.map_add_le ((w.map_sub_swap β y).trans_le hγ') le_rfl
  have hP : w (P.eval y) = w (y - β) * w (((P.roots.erase β).map (y - ·)).prod) := by
    rw [hsplit.eval_eq_prod_roots_of_monic hm, ← Multiset.cons_erase hβ, Multiset.map_cons, Multiset.prod_cons,
      map_mul, Multiset.cons_erase hβ]
  by_contra hlt
  rw [not_le] at hlt
  have : c * c < w (P.eval y) := by
    rw [hP]
    exact (mul_lt_mul_of_pos_right hlt hc).trans_le (mul_le_mul' le_rfl hQ)
  exact absurd (hy.trans_lt' (by rwa [sq])) (lt_irrefl _)

variable [Algebra AlgebraicNumbers3 ℂ]

theorem value_aeval_le_one {σ : Type*} {P : MvPolynomial σ AlgebraicNumbers3} {x : σ → ℂ}
    (hP : ∀ d, w (algebraMap AlgebraicNumbers3 ℂ (P.coeff d)) ≤ 1) (hx : ∀ i, w (x i) ≤ 1) :
    w (MvPolynomial.aeval x P) ≤ 1 := by
  rw [P.as_sum, map_sum]
  refine w.map_sum_le fun d _ => ?_
  rw [MvPolynomial.aeval_monomial, map_mul, Finsupp.prod, map_prod]
  exact mul_le_one' (hP d) (Finset.prod_le_one fun i _ => by rw [map_pow]; exact pow_le_one' (hx i) _)

theorem value_aeval_sub_le {σ : Type*} {P : MvPolynomial σ AlgebraicNumbers3} {x x' : σ → ℂ} {ε : ℝ≥0}
    (hP : ∀ d, w (algebraMap AlgebraicNumbers3 ℂ (P.coeff d)) ≤ 1) (hx : ∀ i, w (x i) ≤ 1) (hx' : ∀ i, w (x' i) ≤ 1)
    (h : ∀ i, w (x i - x' i) ≤ ε) : w (MvPolynomial.aeval x P - MvPolynomial.aeval x' P) ≤ ε := by
  rw [P.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine w.map_sum_le fun d _ => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, ← mul_sub, map_mul, Finsupp.prod, Finsupp.prod]
  refine (mul_le_mul' (hP d) (value_prod_sub_prod_le w _ (fun i _ => by rw [map_pow]; exact pow_le_one' (hx i) _)
    (fun i _ => by rw [map_pow]; exact pow_le_one' (hx' i) _) fun i _ => value_pow_sub_pow_le w (hx i) (hx' i) (h i) _)).trans_eq ?_
  exact one_mul ε

theorem aeval_fixed_of_coeff_fixed {L' : Ground2} {τ : ℂ ≃+* ℂ} (hτ : IsGaloisFixed τ L') {G : ℕ} {u : Fin G → ℂ} (hu : ∀ i, τ (u i) = u i)
    {P : MvPolynomial (Fin G) AlgebraicNumbers3} (hP : ∀ d, P.coeff d ∈ L') : τ (MvPolynomial.aeval u P) = MvPolynomial.aeval u P := by
  rw [P.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.aeval_monomial, map_mul, Finsupp.prod, map_prod]
  congr 1
  · exact hτ ⟨_, hP d⟩
  · exact Finset.prod_congr rfl fun i _ => by rw [map_pow, hu]

end NonarchRootApprox

open NonarchRootApprox in
public theorem automorphism_fixes_root : GaussValuationTheory → RootReductionProperties := by
  intro hg _ L L' G δ n u₀ l Φ J _ θ s w T u y hE hn hParam hroots hθ hT hu hy
  obtain ⟨-, hValEq, hint, -⟩ := (hg s (Fin G × J)).2 w T hT
  have hC : ∀ c : AlgebraicNumbers3, IsIntegral ℤ c → w (algebraMap AlgebraicNumbers3 ℂ c) ≤ 1 := fun c hc => (hValEq c).trans_le (hint c hc)
  have hValNatEq : w (n : ℂ) = s.v (n : AlgebraicNumbers3) := by rw [← map_natCast (algebraMap AlgebraicNumbers3 ℂ) n, hValEq]
  set c := s.v (n : AlgebraicNumbers3)
  have hIntIsIntegral : ∀ z : ℤ, IsIntegral ℤ (z : AlgebraicNumbers3) := fun z => by
    simpa using (isIntegral_algebraMap (R := ℤ) (A := AlgebraicNumbers3) (x := z))
  have hc1 : c ≤ 1 := hint _ (by simpa using hIntIsIntegral n)
  have hc0 : 0 < c := pos_iff_ne_zero.2 fun h => hn (by exact_mod_cast (s.v.zero_iff.1 h))
  have hcLeVal : ∀ x : AlgebraicNumbers3, isIntegralDivisorOf x n → c ≤ s.v x := by
    rintro x ⟨c', hc', hxc⟩
    calc c = s.v x * s.v c' := by rw [← map_mul, hxc]
      _ ≤ s.v x := mul_le_of_le_one_right' (hint c' hc')
  have hWTLeOne : ∀ k, w (T k) ≤ 1 := fun k => by
    have h := hT (MvPolynomial.X k)
    simp [MvPolynomial.support_X] at h
    exact h.le
  have hWuZeroLeOne : ∀ i, w (u₀ i : ℂ) ≤ 1 := fun i => by
    rw [← map_intCast (algebraMap AlgebraicNumbers3 ℂ)]; exact hC _ (hIntIsIntegral _)
  have hdiff : ∀ i, w (u i - u₀ i) ≤ c ^ 2 := fun i => by
    rw [hu i, add_sub_cancel_left, map_mul, map_pow, hValNatEq]
    refine mul_le_of_le_one_right' (w.map_sum_le fun j _ => ?_)
    rw [Algebra.smul_def, map_mul]
    exact mul_le_one' (hC _ (hθ j)) (hWTLeOne _)
  have hWuLeOne : ∀ i, w (u i) ≤ 1 := fun i => by
    rw [← add_sub_cancel (u₀ i : ℂ) (u i)]
    exact w.map_add_le (hWuZeroLeOne i) ((hdiff i).trans (pow_le_one' hc1 2))
  have lower : ∀ P : MvPolynomial (Fin G) AlgebraicNumbers3, isIntegralDivisorOf (specializeAt u₀ P) n → c ≤ w (MvPolynomial.aeval u P) := by
    intro P hP
    let f : Fin G → MvPolynomial (Fin G × J) AlgebraicNumbers3 := fun i => MvPolynomial.C (u₀ i : AlgebraicNumbers3) +
      MvPolynomial.C ((n : AlgebraicNumbers3) ^ 2) * ∑ j, MvPolynomial.C (θ j) * MvPolynomial.X (i, j)
    have hf : (fun i => MvPolynomial.aeval T (f i)) = u := by
      funext i
      simp [f, hu i, Algebra.smul_def]
    have h0 : (MvPolynomial.bind₁ f P).coeff 0 = specializeAt u₀ P := by
      have h := MvPolynomial.eval₂Hom_bind₁ (RingHom.id AlgebraicNumbers3) 0 f P
      have hEvalZeroEq : (fun i => MvPolynomial.eval₂Hom (RingHom.id AlgebraicNumbers3) 0 (f i)) = fun i => (u₀ i : AlgebraicNumbers3) := by
        funext i; simp [f]
      rw [hEvalZeroEq] at h
      refine Eq.trans ?_ h
      change _ = MvPolynomial.eval 0 _
      rw [MvPolynomial.eval_zero]; rfl
    have hNonzero : (MvPolynomial.bind₁ f P).coeff 0 ≠ 0 := by
      rw [h0]; rintro h
      obtain ⟨c', -, hPc⟩ := hP
      rw [h, zero_mul] at hPc
      exact hn (by exact_mod_cast hPc.symm)
    calc c ≤ s.v (specializeAt u₀ P) := hcLeVal _ hP
      _ = s.v ((MvPolynomial.bind₁ f P).coeff 0) := by rw [h0]
      _ ≤ (MvPolynomial.bind₁ f P).support.sup fun d => s.v ((MvPolynomial.bind₁ f P).coeff d) :=
        Finset.le_sup (f := fun d => s.v ((MvPolynomial.bind₁ f P).coeff d)) (MvPolynomial.mem_support_iff.2 hNonzero)
      _ = w (MvPolynomial.aeval u P) := by rw [← hT, MvPolynomial.aeval_bind₁, hf]
  obtain ⟨a, b, r, hab, heq, hr⟩ := hE.simple
  set ev : MvPolynomial (Fin G) AlgebraicNumbers3 →+* ℂ := (MvPolynomial.aeval u).toRingHom with homogeneousEvaluation
  have hUnitBallProp : ∀ (x : Fin G → ℂ), (∀ i, w (x i) ≤ 1) → ∀ k,
      w (MvPolynomial.aeval x (Φ.coeff k)) ≤ 1 := fun x hx k =>
    value_aeval_le_one w (fun d => hC _ (hE.theta_mem_integral.2 k d).2) hx
  have hPhiMapMonic : (Φ.map ev).Monic := hE.monic.map _
  have hPhiCoeffLeOne : ∀ k, w ((Φ.map ev).coeff k) ≤ 1 := fun k => by
    rw [coeff_map]; exact hUnitBallProp u hWuLeOne k
  have hyr : (Φ.map ev).IsRoot y := by rwa [IsRoot, eval_map]
  have hy1 : w y ≤ 1 := valuation_le_one_of_monic_root w hPhiMapMonic hPhiCoeffLeOne hyr
  refine ⟨lower l hE.leading, hy1, fun N τ hyMemN hN hτ hTauSpec hNClosed => ?_⟩
  by_contra hNonzero
  set φ₀ := Φ.map (specializeAt u₀) with hφ₀
  set phiMap := φ₀.map (algebraMap AlgebraicNumbers3 ℂ) with hPsiDef6
  have he₀ : ∀ P, algebraMap AlgebraicNumbers3 ℂ (specializeAt u₀ P) = MvPolynomial.aeval (fun i => (u₀ i : ℂ)) P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp [specializeAt]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X]; simp [specializeAt]
  have hPsiPrimeMonic : phiMap.Monic := (hE.monic.map _).map _
  have hCoeffLeOne2 : ∀ k, w (phiMap.coeff k) ≤ 1 := fun k => by
    rw [coeff_map, coeff_map, he₀]; exact hUnitBallProp _ hWuZeroLeOne k
  have hEvalLeSq : w (phiMap.eval y) ≤ c ^ 2 := by
    have hlt : ∀ p : ℂ[X], p.natDegree ≤ Φ.natDegree → p.natDegree < Φ.natDegree + 1 := fun p hp =>
      Nat.lt_succ_of_le hp
    rw [← sub_zero (phiMap.eval y), ← hyr.eq_zero,
      eval_eq_sum_range' (hlt _ (natDegree_map_le.trans natDegree_map_le)),
      eval_eq_sum_range' (hlt _ natDegree_map_le), ← Finset.sum_sub_distrib]
    refine w.map_sum_le fun k _ => ?_
    rw [← sub_mul, map_mul, map_pow, coeff_map, coeff_map, coeff_map, he₀]
    refine (mul_le_mul' (value_aeval_sub_le w (fun d => hC _ (hE.theta_mem_integral.2 k d).2) hWuZeroLeOne hWuLeOne fun i => by
      rw [w.map_sub_swap]; exact hdiff i) (pow_le_one' hy1 k)).trans_eq (mul_one _)
  have hbc : ∀ (e : MvPolynomial (Fin G) AlgebraicNumbers3 →+* ℂ) (x : Fin G → ℂ), (∀ i, w (x i) ≤ 1) →
      (∀ P, e P = MvPolynomial.aeval x P) → ∀ k, w ((b.map e).coeff k) ≤ 1 := fun e x hx hex k => by
    rw [coeff_map, hex]; exact value_aeval_le_one w (fun d => hC _ ((hab k).2 d).2) hx
  have hPsiMap2 : phiMap = Φ.map ((algebraMap AlgebraicNumbers3 ℂ).comp (specializeAt u₀)) := by rw [hPsiDef6, hφ₀, Polynomial.map_map]
  have hDerivativeLower : ∀ β, phiMap.IsRoot β → c ≤ w (phiMap.derivative.eval β) := by
    intro β hβ
    have hBetaBound := valuation_le_one_of_monic_root w hPsiPrimeMonic hCoeffLeOne2 hβ
    rw [hPsiMap2] at hβ ⊢
    refine (hcLeVal _ hr).trans ?_
    rw [← hValEq, show algebraMap AlgebraicNumbers3 ℂ (specializeAt u₀ r) = ((algebraMap AlgebraicNumbers3 ℂ).comp (specializeAt u₀)) r from rfl,
      ← bezout_derivative_eval_eq heq _ hβ, map_mul]
    exact mul_le_of_le_one_left' (value_eval_le_one w (hbc _ _ hWuZeroLeOne (fun P => he₀ P)) hBetaBound)
  have hRootsNeZero : phiMap.roots ≠ 0 := by
    intro h0
    have h1 : phiMap = 1 := by rw [(IsAlgClosed.splits phiMap).eq_prod_roots_of_monic hPsiPrimeMonic, h0]; simp
    have hd : Φ.natDegree = 0 := by
      rw [← hE.monic.natDegree_map ((algebraMap AlgebraicNumbers3 ℂ).comp (specializeAt u₀)), ← hPsiMap2, h1, natDegree_one]
    have h2 : Φ.map ev = 1 := hPhiMapMonic.natDegree_eq_zero.1 (by rw [hE.monic.natDegree_map, hd])
    rw [IsRoot, h2, eval_one] at hyr
    exact one_ne_zero hyr
  obtain ⟨β, hβ, hBetaSpec⟩ := exists_root_near_of_small_eval w hPsiPrimeMonic hc0 hRootsNeZero hDerivativeLower hEvalLeSq
  obtain ⟨α, rfl⟩ : β ∈ (algebraMap AlgebraicNumbers3 ℂ).range :=
    (IsAlgClosed.splits φ₀).mem_range_of_isRoot (hE.monic.map _).ne_zero hβ
  have hα : α ∈ L' := hroots α ((isRoot_map_iff (algebraMap AlgebraicNumbers3 ℂ).injective).1 hβ)
  have hTauFixAlpha : τ (algebraMap AlgebraicNumbers3 ℂ α) = algebraMap AlgebraicNumbers3 ℂ α := hτ ⟨α, hα⟩
  have hAlphaMemN : algebraMap AlgebraicNumbers3 ℂ α ∈ N := hN ⟨α, hα⟩
  have hz : w ((y - algebraMap AlgebraicNumbers3 ℂ α) / n) ≤ 1 := by
    rw [map_div₀, hValNatEq]; exact div_le_one_of_le₀ hBetaSpec hc0.le
  have hDivClosed := hNClosed _ (N.div_mem (N.sub_mem hyMemN hAlphaMemN) (natCast_mem N n)) hz
  have e : τ ((y - algebraMap AlgebraicNumbers3 ℂ α) / n) - (y - algebraMap AlgebraicNumbers3 ℂ α) / n = (τ y - y) / n := by
    rw [map_div₀, map_sub, hTauFixAlpha, map_natCast]; ring
  rw [e, map_div₀, hValNatEq, div_lt_one hc0] at hDivClosed
  have hTauYRoot : (Φ.map ev).IsRoot (τ y) := by
    have h : (Φ.map ev).eval (τ y) = τ ((Φ.map ev).eval y) := by
      rw [eval_eq_sum_range, eval_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_pow, coeff_map, homogeneousEvaluation, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        aeval_fixed_of_coeff_fixed hτ hTauSpec fun d => hParam (hE.theta_mem_integral.2 k d).1]
    rw [IsRoot, h, hyr.eq_zero, map_zero]
  have hBoundLt := (value_derivative_le_root_gap w hPhiMapMonic hPhiCoeffLeOne hyr hTauYRoot hNonzero).trans_lt
    ((w.map_sub_swap y (τ y)).trans_lt hDivClosed)
  have hcLeDerivEval : c ≤ w ((Φ.map ev).derivative.eval y) := by
    refine (lower r hr).trans ?_
    rw [show MvPolynomial.aeval u r = ev r from rfl, ← bezout_derivative_eval_eq heq ev hyr, map_mul]
    exact mul_le_of_le_one_left' (value_eval_le_one w (hbc _ _ hWuLeOne fun P => rfl) hy1)
  exact lt_irrefl _ (hcLeDerivEval.trans_lt hBoundLt)

end ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
