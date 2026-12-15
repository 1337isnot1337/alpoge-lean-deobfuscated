/- Reading edition
Shows the archimedean bound for weighted cone points is given by the explicit function
N³(N+1)ᴺ+N+1, proved primitive recursive and hence computable.
-/

module
public import P.AbelianHeights.N.NumberFieldComputableBoundInputs
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Computability.Partrec

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

private theorem aeval_weighted_scaling2 {σ S : Type*} [CommRing S] {w : σ → ℕ}
    {m : ℕ} {P : MvPolynomial σ ℤ} (hP : P.IsWeightedHomogeneous w m) (c : S) (x : σ → S) :
    aeval (fun i => c ^ w i * x i) P = c ^ m * aeval x P := by
  classical
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = m := hP (mem_support_iff.mp hd)
  have hc : (d.prod fun i k => (c ^ w i) ^ k) = c ^ m := by
    rw [← hw, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => by rw [smul_eq_mul, ← pow_mul, mul_comm]
  rw [aeval_monomial, aeval_monomial, ← hc]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib]
  ring

private theorem cone_ideal_scaling_invariant (𝒞 : Cone) {S : Type*} [CommRing S]
    {x : 𝒞.θ ⊕ 𝒞.η → S} (hx : ∀ G ∈ 𝒞.I, aeval x G = 0) (c : S) :
    ∀ G ∈ 𝒞.I, aeval (fun i => c ^ 𝒞.lossWeight i * x i) G = 0 := by
  classical
  intro G hG
  rw [← finsum_weightedHomogeneousComponent 𝒞.lossWeight G,
    finsum_eq_sum _ (weightedHomogeneousComponent_finsupp G), map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [aeval_weighted_scaling2
    (weightedHomogeneousComponent_isWeightedHomogeneous m G)]
  exact mul_eq_zero_of_right _ (hx _ (𝒞.blockOfSubmodules G hG m))

private theorem eval_relation_poly_at_point (𝒞 : Cone) {S : Type*} [CommRing S]
    {x : 𝒞.θ ⊕ 𝒞.η → S} (hx : ∀ G ∈ 𝒞.I, aeval x G = 0) (j : 𝒞.η)
    (q : Polynomial (MvPolynomial 𝒞.θ ℤ))
    (hq : q.eval₂ (rename Sum.inl).toRingHom (X (.inr j)) ∈ 𝒞.I) :
    q.eval₂ (aeval (x ∘ Sum.inl)).toRingHom (x (.inr j)) = 0 := by
  have h := hx _ hq
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂] at h
  convert h using 2
  · ext p <;> simp
  · simp

private theorem is_integral_of_monic_aeval_root {σ B : Type*} [CommRing B] {u : σ → B}
    (hu : ∀ a, IsIntegral ℤ (u a)) {q : Polynomial (MvPolynomial σ ℤ)} (hq : q.Monic) {z : B}
    (hz : q.eval₂ (aeval u).toRingHom z = 0) : IsIntegral ℤ z := by
  let v : σ → integralClosure ℤ B := fun a => ⟨u a, hu a⟩
  have hWitness : (algebraMap (integralClosure ℤ B) B).comp (aeval v).toRingHom = (aeval u).toRingHom :=
    MvPolynomial.ringHom_ext (fun n : ℤ => by simp [eq_intCast]) (fun a => by simp [v])
  refine isIntegral_trans (R := ℤ) (A := integralClosure ℤ B) z
    ⟨q.map (aeval v).toRingHom, hq.map _, ?_⟩
  rw [Polynomial.eval₂_map, hWitness, hz]

private theorem norm_aeval_le_coeff_sum_of_norm_le_one {σ : Type*} (P : MvPolynomial σ ℤ) {u : σ → ℂ}
    (hu : ∀ a, ‖u a‖ ≤ 1) : ‖aeval u P‖ ≤ ∑ d ∈ P.support, |(P.coeff d : ℝ)| := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [aeval_monomial, norm_mul, algebraMap_int_eq, eq_intCast, Complex.norm_intCast]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  rw [Finsupp.prod, norm_prod]
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _)
    fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hu i)

private def rootBoundConstant {σ : Type*} (q : Polynomial (MvPolynomial σ ℤ)) : ℝ :=
  1 + ∑ k ∈ Finset.range q.natDegree, ∑ d ∈ (q.coeff k).support, |((q.coeff k).coeff d : ℝ)|

private theorem one_le_rootBoundConstant {σ : Type*} (q : Polynomial (MvPolynomial σ ℤ)) :
    1 ≤ rootBoundConstant q :=
  le_add_of_nonneg_right <| Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem root_norm_le_rootBoundConstant {σ : Type*} {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : q.Monic) {u : σ → ℂ} (hu : ∀ a, ‖u a‖ ≤ 1) {z : ℂ}
    (hz : q.eval₂ (aeval u).toRingHom z = 0) : ‖z‖ ≤ rootBoundConstant q := by
  set q' := q.map (aeval u).toRingHom
  have hq' : q'.Monic := hq.map _
  have hIsRoot : q'.IsRoot z := by rw [Polynomial.IsRoot.def, Polynomial.eval_map]; exact hz
  have h := Polynomial.IsRoot.norm_lt_cauchyBound hq'.ne_zero hIsRoot
  rw [Polynomial.cauchyBound, hq'.leadingCoeff, nnnorm_one, div_one, hq.natDegree_map] at h
  have hsup : (Finset.range q.natDegree).sup (fun k => ‖q'.coeff k‖₊) ≤
      ∑ k ∈ Finset.range q.natDegree, ‖q'.coeff k‖₊ :=
    Finset.sup_le fun k hk => Finset.single_le_sum (f := fun k => ‖q'.coeff k‖₊)
      (fun _ _ => bot_le) hk
  have h2 : ‖z‖ < ∑ k ∈ Finset.range q.natDegree, ‖q'.coeff k‖ + 1 := by
    have := h.trans_le (add_le_add_left hsup 1)
    rw [← NNReal.coe_lt_coe] at this
    simpa using this
  refine h2.le.trans ?_
  rw [rootBoundConstant, add_comm]
  gcongr with k
  rw [Polynomial.coeff_map]
  exact norm_aeval_le_coeff_sum_of_norm_le_one _ hu

private theorem norm_le_of_scaled_bound {ι : Type*} [Finite ι] (v : ι → ℂ) (z : ℂ) (w : ℕ)
    {K : ℝ} (hK : 1 ≤ K) (h : ∀ c : ℂ, (∀ a, ‖c * v a‖ ≤ 1) → ‖c ^ w * z‖ ≤ K) :
    ‖z‖ ≤ K * (⨆ a, ‖v a‖) ^ w := by
  set M := ⨆ a, ‖v a‖
  have hMNonneg : 0 ≤ M := Real.iSup_nonneg fun a => norm_nonneg _
  have hWitness : ∀ a, ‖v a‖ ≤ M := fun a => le_ciSup (f := fun a => ‖v a‖) (Finite.bddAbove_range _) a
  rcases hMNonneg.eq_or_lt with hM | hM
  · have hvZero : ∀ a, v a = 0 := fun a => norm_le_zero_iff.mp (hM ▸ hWitness a)
    have h' : ∀ c : ℂ, ‖c ^ w * z‖ ≤ K := fun c => h c fun a => by simp [hvZero a]
    rcases Nat.eq_zero_or_pos w with hw | hw
    · simpa [hw] using h' 1
    · rw [← hM, zero_pow hw.ne', mul_zero]
      by_contra hz
      replace hz := lt_of_not_ge hz
      set c : ℝ := (K + 1) / ‖z‖ + 1
      have hc1 : 1 ≤ c := le_add_of_nonneg_left (div_nonneg (by linarith) hz.le)
      have h1 := h' c
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h1
      have h2 : c ≤ c ^ w := le_self_pow₀ hc1 hw.ne'
      have h3 : K + 1 ≤ c * ‖z‖ := by
        rw [add_mul, div_mul_cancel₀ _ hz.ne']
        linarith [norm_nonneg z]
      nlinarith [norm_nonneg z]
  · have h1 := h ((M⁻¹ : ℝ) : ℂ) fun a => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hM.le)]
      exact inv_mul_le_one_of_le₀ (hWitness a) hM.le
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hM.le),
      inv_pow] at h1
    rwa [inv_mul_le_iff₀ (pow_pos hM w), mul_comm] at h1

private theorem card_support_le_pow_of_total_degree_le2 {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℤ)
    {N : ℕ} (hP : P.totalDegree ≤ N) : P.support.card ≤ (N + 1) ^ Fintype.card σ := by
  classical
  have hle : ∀ d ∈ P.support, ∀ a, d a ≤ N := fun d hd a =>
    (monomial_le_degreeOf a hd).trans ((degreeOf_le_totalDegree P a).trans hP)
  have hinj : Set.InjOn (fun (d : σ →₀ ℕ) (a : σ) =>
      (⟨min (d a) N, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (N + 1))) P.support := by
    intro d hd d' hd' h
    ext a
    have h1 := congrArg (fun f => ((f a : Fin (N + 1)) : ℕ)) h
    simp only at h1
    rwa [min_eq_left (hle d hd a), min_eq_left (hle d' hd' a)] at h1
  have := Finset.card_le_card_of_injOn _ (fun d _ => Finset.mem_univ _) hinj
  simpa [Fintype.card_fun, Fintype.card_fin] using this

private theorem rootBoundConstant_le_of_size {σ : Type*} [Fintype σ] {N : ℕ}
    (q : Polynomial (MvPolynomial σ ℤ)) (hσ : Fintype.card σ ≤ N) (hq : q.natDegree ≤ N)
    (hc : ∀ k, (q.coeff k).totalDegree ≤ N ∧ ∀ a, |(q.coeff k).coeff a| ≤ N) :
    rootBoundConstant q ≤ 1 + (N : ℝ) ^ 2 * (N + 1) ^ N := by
  rw [rootBoundConstant]
  gcongr
  have hk : ∀ k, ∑ d ∈ (q.coeff k).support, |((q.coeff k).coeff d : ℝ)| ≤
      (N : ℝ) * (N + 1) ^ N := by
    intro k
    calc ∑ d ∈ (q.coeff k).support, |((q.coeff k).coeff d : ℝ)|
        ≤ ∑ _d ∈ (q.coeff k).support, (N : ℝ) := Finset.sum_le_sum fun d _ => by
          rw [← Int.cast_abs]; exact_mod_cast (hc k).2 d
      _ = (q.coeff k).support.card * (N : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N + 1 : ℕ) ^ N : ℕ) * (N : ℝ) := by
          gcongr
          exact_mod_cast (card_support_le_pow_of_total_degree_le2 _ (hc k).1).trans
            (Nat.pow_le_pow_right N.succ_pos hσ)
      _ = (N : ℝ) * (N + 1) ^ N := by push_cast; ring
  calc ∑ k ∈ Finset.range q.natDegree, ∑ d ∈ (q.coeff k).support, |((q.coeff k).coeff d : ℝ)|
      ≤ ∑ _k ∈ Finset.range q.natDegree, (N : ℝ) * (N + 1) ^ N := Finset.sum_le_sum fun k _ => hk k
    _ = q.natDegree * ((N : ℝ) * (N + 1) ^ N) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ N * ((N : ℝ) * (N + 1) ^ N) := by gcongr
    _ = (N : ℝ) ^ 2 * (N + 1) ^ N := by ring

private def explicitBoundFn (N : ℕ) : ℕ := N ^ 3 * (N + 1) ^ N + N + 1

private theorem explicitBoundFn_computable : Computable explicitBoundFn := by
  have hPowPrimrec : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hsucc : Primrec fun N : ℕ => N + 1 := Primrec.succ
  have hPrimrecCube : Primrec fun N : ℕ => N ^ 3 := hPowPrimrec.comp Primrec.id (Primrec.const 3)
  have hPrimrecBound : Primrec fun N : ℕ => N ^ 3 * (N + 1) ^ N :=
    Primrec.nat_mul.comp hPrimrecCube (hPowPrimrec.comp hsucc Primrec.id)
  have h : Primrec explicitBoundFn :=
    Primrec.succ.comp (Primrec.nat_add.comp hPrimrecBound Primrec.id)
  exact h.to_comp

public theorem computable_cone_bound_exists : ComputableConeIntegrality := by
  refine ⟨explicitBoundFn, explicitBoundFn_computable, ?_⟩
  intro 𝒞 N hN L L' _ _ _ _ _ t y hrel
  obtain ⟨-, q, -, -, -, hq, hθ, hη, -⟩ := hN
  set K : ℝ := 1 + ∑ j, rootBoundConstant (q j)
  have hK1 : 1 ≤ K := le_add_of_nonneg_right
    (Finset.sum_nonneg fun j _ => zero_le_one.trans (one_le_rootBoundConstant _))
  have hKleExp : K ≤ Real.exp (explicitBoundFn N) := by
    refine le_trans ?_ ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    calc K ≤ 1 + ∑ _j : 𝒞.η, (1 + (N : ℝ) ^ 2 * (N + 1) ^ N) := by
          simp only [K]
          gcongr with j
          exact rootBoundConstant_le_of_size (q j) hθ (hq j).2.2.1 (hq j).2.2.2
      _ = 1 + Fintype.card 𝒞.η * (1 + (N : ℝ) ^ 2 * (N + 1) ^ N) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ 1 + N * (1 + (N : ℝ) ^ 2 * (N + 1) ^ N) := by gcongr
      _ = (explicitBoundFn N : ℝ) := by rw [explicitBoundFn]; push_cast; ring
  refine ⟨fun s hs j => ?_, fun φ j => ?_⟩
  · have h := eval_relation_poly_at_point 𝒞
      (cone_ideal_scaling_invariant 𝒞 hrel (algebraMap L L' s)) j (q j) (hq j).2.1
    refine is_integral_of_monic_aeval_root (fun a => ?_) (hq j).1 h
    have := (hs a).map (algebraMap L L').toIntAlgHom
    simpa [Cone.lossWeight, Cone.combineConeCoordinates] using this
  · have hφ : ∀ G ∈ 𝒞.I, aeval (fun i => φ (𝒞.combineConeCoordinates t y i)) G = 0 := fun G hG => by
      have h := congrArg (fun p => φ.toIntAlgHom p) (hrel G hG)
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval] at h
      simpa using h
    refine (norm_le_of_scaled_bound _ _ _ hK1 fun c hc => ?_).trans
      (mul_le_mul_of_nonneg_right hKleExp (pow_nonneg (Real.iSup_nonneg fun a => norm_nonneg _) _))
    have h := eval_relation_poly_at_point 𝒞 (cone_ideal_scaling_invariant 𝒞 hφ c) j (q j) (hq j).2.1
    refine (root_norm_le_rootBoundConstant (hq j).1 (u := fun a => c * φ (algebraMap L L' (t a)))
      hc ?_).trans ?_
    · simpa [Cone.lossWeight, Cone.combineConeCoordinates, Function.comp_def] using h
    · refine le_add_of_nonneg_of_le zero_le_one ?_
      exact Finset.single_le_sum (f := fun j => rootBoundConstant (q j))
        (fun j _ => zero_le_one.trans (one_le_rootBoundConstant _)) (Finset.mem_univ j)

end ArithmeticCore.AbelianHeights2
