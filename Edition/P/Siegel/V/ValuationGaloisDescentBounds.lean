/- Reading edition
Bounds weighted sums of log p over primes where an algebraic number has high valuation by
its logarithmic height, using valuation estimates for roots of monic integral relations
and Galois conjugate products.
-/

import P.Siegel.T.ThetaRootsOfUnityAlgebraicity

set_option autoImplicit false

noncomputable section
namespace Siegel2.ValuationGaloisDescent
open Siegel2.uniformHeightOrSubspace NumberField IsDedekindDomain WithZero
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel diagonalEqualizer HasPermutationExpansion)

lemma valuation_intCast_le_one7 {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) (n : ℤ) : v (n : F) ≤ 1 := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n <;> simpa using valuation_natCast_le_one18 v k
lemma prime_dvd_of_valuation_lt_one3 {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) {p n : ℕ} (hp : p.Prime)
    (h1 : v (p : F) < 1) (h2 : v (n : F) < 1) : p ∣ n := by
  by_contra hm
  obtain ⟨a, b, hab⟩ : IsCoprime (p : ℤ) n := Nat.isCoprime_iff_coprime.2 (hp.coprime_iff_not_dvd.2 hm)
  have e : (a : F) * p + b * n = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → F) hab
  have : v ((a : F) * p + b * n) < 1 := v.map_add_lt
    (by rw [map_mul]; exact (mul_le_of_le_one_left' (valuation_intCast_le_one7 v a)).trans_lt h1)
    (by rw [map_mul]; exact (mul_le_of_le_one_left' (valuation_intCast_le_one7 v b)).trans_lt h2)
  simp [e] at this
lemma pow_le_exp_neg_of_lt_one {a : ℤᵐ⁰} (h : a < 1) (n : ℕ) : a ^ n ≤ exp (-(n : ℤ)) := by
  have : a ≤ exp (-1) := by
    by_cases z : a = 0
    · simp [z]
    · rw [← exp_log z, ← exp_zero, exp_lt_exp] at h
      rw [← exp_log z, exp_le_exp]; omega
  refine (pow_le_pow_left₀ zero_le' this n).trans (le_of_eq ?_)
  rw [← exp_nsmul]; simp

section
variable {k : Type} [Field k] [NumberField k]
lemma finitePlace_le_of_valuation_le (u : HeightOneSpectrum (𝓞 k)) {x : k} {γ : ℤᵐ⁰} (h : u.valuation k x ≤ γ) :
    FinitePlace.mk u x ≤ WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero u) γ := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']
  exact_mod_cast (WithZeroMulInt.toNNReal_strictMono
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal u)).monotone h

lemma hAdmissibleFamily {ι : Type} [Fintype ι] (Y : ι → k) (i₀ : ι) (h1 : Y i₀ = 1) (x : k) (x0 : x ≠ 0) (D M : ℕ) (B : ℝ)
    (hB : 1 ≤ B) (𝒬 : Finset ℕ) (hf : ∀ u : HeightOneSpectrum (𝓞 k), ∃ i, u.valuation k x ≤ u.valuation k (Y i ^ D))
    (hi : ∀ v : InfinitePlace k, v x ≤ B * (⨆ i, v (Y i)) ^ D)
    (hq : ∀ p ∈ 𝒬, p.Prime ∧ ∃ u : HeightOneSpectrum (𝓞 k), u.valuation k p < 1 ∧ u.valuation k x ≤ exp (-(M : ℤ))) :
    M * ∑ p ∈ 𝒬, Real.log p ≤ Module.finrank ℚ k * Real.log B + D * Height.logHeight Y := by
  classical
  have hYNeZero : Y ≠ 0 := fun e => by simp [e] at h1
  choose pp u hu1 hu2 using hq
  let W : 𝒬 → FinitePlace k := fun p => FinitePlace.mk (u p.1 p.2)
  have key : ∀ w : FinitePlace k, w x * ∏ p ∈ Finset.univ.filter (W · = w), ((p : ℕ) : ℝ) ^ M ≤ (⨆ i, w (Y i)) ^ D := by
    intro w
    have le : ∀ i, w (Y i) ≤ ⨆ i, w (Y i) := fun i => le_ciSup (f := fun i => w (Y i)) (Finite.bddAbove_range _) i
    rcases (Finset.univ.filter (W · = w)).eq_empty_or_nonempty with e | ⟨p, hp⟩
    · rw [e, Finset.prod_empty, mul_one]
      obtain ⟨i, hi⟩ := hf w.maximalIdeal
      have := finitePlace_le_of_valuation_le _ hi
      rw [← FinitePlace.norm_embedding', ← FinitePlace.mk_apply, FinitePlace.mk_maximalIdeal, map_pow] at this
      exact this.trans (pow_le_pow_left₀ (apply_nonneg _ _) (le i) D)
    · have hw := (Finset.mem_filter.1 hp).2
      have e : Finset.univ.filter (W · = w) = {p} := Finset.eq_singleton_iff_unique_mem.2 ⟨hp, fun q hq => by
        have : u q.1 q.2 = u p.1 p.2 := FinitePlace.mk_eq_iff.1 ((Finset.mem_filter.1 hq).2.trans hw.symm)
        exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq (pp _ q.2) (pp _ p.2)).1
          (prime_dvd_of_valuation_lt_one3 _ (pp _ q.2) (hu1 _ q.2) (this ▸ hu1 _ p.2)))⟩
      rw [e, Finset.prod_singleton]
      refine le_trans ?_ (one_le_pow₀ (by simpa [h1] using le i₀))
      have a1 := finitePlace_le_of_valuation_le _ (hu2 _ p.2)
      have a2 : ((WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero (u p.1 p.2))
          (exp (-(M : ℤ))) : NNReal) : ℝ) = (((Ideal.absNorm (u p.1 p.2).asIdeal : ℕ) : ℝ) ^ M)⁻¹ := by
        rw [WithZeroMulInt.toNNReal_neg_apply _ exp_ne_zero, ← zpow_natCast, ← zpow_neg]
        push_cast; rfl
      have a0 := NumberField.HeightOneSpectrum.one_lt_absNorm (u p.1 p.2)
      have a3 : (p : ℕ) ≤ Ideal.absNorm (u p.1 p.2).asIdeal := Nat.le_of_dvd (by omega)
        (prime_dvd_of_valuation_lt_one3 _ (pp _ p.2) (hu1 _ p.2) (by
          simpa using ((u p.1 p.2).valuation_lt_one_iff_mem (K := k) _).2 (Ideal.absNorm_mem _)))
      rw [a2] at a1
      rw [← hw]
      refine (mul_le_mul a1 (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 a3) M) (by positivity)
        (by positivity)).trans (le_of_eq (inv_mul_cancel₀ ?_))
      have : 0 < Ideal.absNorm (u p.1 p.2).asIdeal := by omega
      positivity
  have f1 : (Function.mulSupport fun w : FinitePlace k => w x).Finite := FinitePlace.hasFiniteMulSupport x0
  have f2 : (Function.mulSupport fun w : FinitePlace k => ⨆ i, w (Y i)).Finite := by
    refine (Set.finite_iUnion fun i : {i // Y i ≠ 0} => (FinitePlace.hasFiniteMulSupport i.2 :
      (Function.mulSupport fun w : FinitePlace k => w (Y i)).Finite)).subset fun w hw => ?_
    by_contra c
    simp only [Set.mem_iUnion, not_exists, Function.mem_mulSupport, not_not] at c
    have : Nonempty ι := ⟨i₀⟩
    refine hw (le_antisymm (ciSup_le fun i => ?_)
      (by simpa [h1] using le_ciSup (f := fun i => w (Y i)) (Finite.bddAbove_range _) i₀))
    by_cases z : Y i = 0
    · simp [z]
    · exact (c ⟨i, z⟩).le
  let S := f1.toFinset ∪ f2.toFinset ∪ Finset.univ.image W
  have pf := prod_abs_eq_one x0
  have hh := NumberField.mulHeight_eq hYNeZero
  rw [finprod_eq_prod_of_mulSupport_subset (s := S) _ (fun w hw => by simp [S, Function.mem_mulSupport.1 hw])] at pf hh
  have fib := Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := S) (g := W) (fun p _ => by simp [S])
    fun p : 𝒬 => ((p : ℕ) : ℝ) ^ M
  have main : ∏ p : 𝒬, ((p : ℕ) : ℝ) ^ M ≤ B ^ Module.finrank ℚ k * Height.mulHeight Y ^ D := by
    rw [← one_mul (∏ p : 𝒬, _), ← pf, ← fib, mul_assoc, ← Finset.prod_mul_distrib, hh, mul_pow, ← mul_assoc,
      ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow, ← Finset.prod_pow,
      ← Finset.prod_mul_distrib]
    refine mul_le_mul (Finset.prod_le_prod₀ (fun v _ => by positivity) fun v _ => ?_)
      (Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => key w) (Finset.prod_nonneg fun w _ => by positivity)
      (Finset.prod_nonneg fun v _ => mul_nonneg (by positivity)
        (pow_nonneg (pow_nonneg (Real.iSup_nonneg fun i => apply_nonneg _ _) _) _))
    rw [← pow_mul, mul_comm v.mult D, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (apply_nonneg _ _) (hi v) _
  have pos : ∀ p : 𝒬, (0 : ℝ) < (p : ℕ) := fun p => by exact_mod_cast (pp _ p.2).pos
  have := Real.log_le_log (Finset.prod_pos fun p _ => pow_pos (pos p) M) main
  rw [Real.log_mul (by positivity) (pow_pos (Height.mulHeight_pos Y) D).ne', Real.log_pow, Real.log_pow,
    Finset.prod_pow, Real.log_pow, Real.log_prod (fun p _ => (pos p).ne'),
    Finset.sum_coe_sort 𝒬 fun p => Real.log p] at this
  exact this
end

theorem hundred_le_lam : boundedCommonFieldExtension := by
  intro k _ _ x A 𝒬 x0 h
  have := hAdmissibleFamily ![x, 1] 1 rfl x x0 1 A 1 le_rfl 𝒬 (fun u => ⟨0, by simp⟩) (fun v => by
    rw [one_mul, pow_one]
    exact le_ciSup (f := fun i => v (![x, 1] i)) (Finite.bddAbove_range _) 0) fun p hp => by
      obtain ⟨pp, w, π, h1, h2, h3⟩ := h p hp
      obtain ⟨u, E⟩ := exists_heightOneSpectrum_valuation_isEquiv w pp.ne_zero h1
      refine ⟨pp, u, E.lt_one_iff_lt_one.1 h1, le_trans ?_ (pow_le_exp_neg_of_lt_one (E.lt_one_iff_lt_one.1 h2) A)⟩
      rw [← map_pow] at h3 ⊢
      exact (E _ _).1 h3
  simpa [Height.logHeight₁_eq_logHeight] using this

open IntermediateField in
lemma norm2 (A : isAutomorphismMatrix) (k : IntermediateField ℚ ℂ) [NumberField k] {x : ℂ} (hx : IsAlgebraic ℚ x) :
    ∃ (n : ℕ) (ρ : Fin n → ℂ ≃+* ℂ) (x' : k), 0 < n ∧ (∀ i (b : k), ρ i b = b) ∧ (x' : ℂ) = ∏ i, ρ i x := by
  have := adjoin.finiteDimensional (hx.tower_top k).isIntegral
  choose ρ hρ using fun ι : k⟮x⟯ →ₐ[k] ℂ => exists_complex_automorphism_extending k A k⟮x⟯ ι
  let e := Fintype.equivFin (k⟮x⟯ →ₐ[k] ℂ)
  refine ⟨_, fun i => ρ (e.symm i), Algebra.norm k (AdjoinSimple.gen k x), Fintype.card_pos_iff.2 ⟨val _⟩,
    fun i b => (hρ _ (algebraMap k k⟮x⟯ b)).trans ((e.symm i).commutes b), ?_⟩
  rw [e.symm.prod_comp fun ι => ρ ι x]
  exact (Algebra.norm_eq_prod_embeddings k ℂ _).trans
    (Finset.prod_congr rfl fun ι _ => (hρ ι (AdjoinSimple.gen k x)).symm)

theorem galois_norm_prime_log_bound (A : F.domainAutomorphismProperties) : PrimeSumHeightBound := by
  intro k _ κ _ y z x D M B 𝒬 x0 hx hB hf hi hq
  obtain ⟨n, ρ, x', n0, fix, e⟩ := norm2 (isAut_of A) k hx
  let Y : Option κ → k := fun o => o.elim 1 y
  have key : ∀ (w : ValuationSubring k) (b : k), (∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w →
      O.valuation x ≤ O.valuation (b : ℂ)) → w.valuation x' ≤ w.valuation (b ^ n) := fun w b h => by
    obtain ⟨O, rfl⟩ := exists_valuationSubring_comap2 (algebraMap k ℂ) w
    rw [comap_valuation_le_iff14, map_pow, map_pow]
    change O.valuation (x' : ℂ) ≤ O.valuation (b : ℂ) ^ n
    rw [e, map_prod]
    refine (Finset.prod_le_pow_card _ _ (O.valuation (b : ℂ)) fun i _ => ?_).trans (by simp)
    have := h (O.comap (ρ i).toRingHom) (by
      rw [ValuationSubring.comap_comap]; congr 1; ext b; exact fix i b)
    rw [comap_valuation_le_iff14] at this
    exact this.trans (le_of_eq (congrArg _ (fix i b)))
  have := hAdmissibleFamily Y none rfl x' (fun h => by
      rw [h] at e
      exact Finset.prod_ne_zero_iff.2 (fun i _ => by simpa using x0) e.symm)
    (D * n) (M * n) (B ^ n) (one_le_pow₀ hB) 𝒬 (fun u => by
      obtain ⟨i, hi⟩ := Finite.exists_max fun i => u.valuation k (Y i)
      have E := (u.valuation k).isEquiv_valuation_valuationSubring
      refine ⟨i, (E _ _).2 ?_⟩
      rw [pow_mul]
      refine key _ _ fun O hO => ?_
      have t : ∀ j, O.valuation (Y j : ℂ) ≤ O.valuation (Y i : ℂ) := fun j =>
        (comap_valuation_le_iff14 O (algebraMap k ℂ) _ _).1 (by rw [hO]; exact (E _ _).1 (hi j))
      simpa using hf O _ (by simpa [Y] using t none) fun j => t (some j)) (fun v => by
      obtain ⟨s, hs⟩ := isAut_of A k.toSubfield (countable_of_algebraic2 _ fun a h => isAlgebraic_of_mem_base k h) v.embedding
      have hs' : ∀ b : k, ‖s b‖ = v b := fun b => by rw [← InfinitePlace.norm_embedding_eq]; exact congrArg _ (hs b)
      have le : ∀ i, v (Y i) ≤ ⨆ i, v (Y i) := fun i => le_ciSup (f := fun i => v (Y i)) (Finite.bddAbove_range _) i
      rw [← hs', e, map_prod, norm_prod, pow_mul, ← mul_pow]
      refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
        hi ((ρ i).trans s) (⨆ i, v (Y i)) (le_trans (le_of_eq (map_one v).symm) (le none)) fun j => ?_).trans (by simp)
      rw [RingEquiv.trans_apply, fix, hs']; exact le (some j)) fun p hp => by
      obtain ⟨pp, w, h1, h2, h3⟩ := hq p hp
      obtain ⟨u, E⟩ := exists_heightOneSpectrum_valuation_isEquiv w pp.ne_zero h1
      refine ⟨pp, u, E.lt_one_iff_lt_one.1 h1, le_trans ?_ (pow_le_exp_neg_of_lt_one (E.lt_one_iff_lt_one.1 h2) (M * n))⟩
      rw [← map_pow, pow_mul]
      exact (E _ _).1 (key w _ fun O hO => by simpa using h3 O hO)
  rw [Real.log_pow] at this
  push_cast at this
  have n1 : (0 : ℝ) < n := by exact_mod_cast n0
  refine le_of_mul_le_mul_left ?_ n1
  linarith

section
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
lemma valuation_aeval_le_pow2 {σ : Type} (t : σ → F) {γ : Γ} (h1 : 1 ≤ γ) (ht : ∀ i, v (t i) ≤ γ) (f : MvPolynomial σ ℤ) {D : ℕ}
    (hD : f.totalDegree ≤ D) : v (MvPolynomial.aeval t f) ≤ γ ^ D := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine v.map_sum_le fun μ hμ => ?_
  rw [map_mul, map_prod]
  refine (mul_le_of_le_one_left' (by simpa using valuation_intCast_le_one7 v (f.coeff μ))).trans ?_
  refine (Finset.prod_le_prod (g := fun i => γ ^ μ i) fun i _ => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le' (ht i) _).trans ?_
  rw [Finset.prod_pow_eq_pow_sum]
  exact pow_le_pow_right₀ h1 ((MvPolynomial.le_totalDegree hμ).trans hD)
lemma valuation_root_le_of_coeff_bounds {n : ℕ} (c : ℕ → F) {x : F} {δ : Γ} (hc : ∀ k < n, v (c k) ≤ δ ^ (n - k))
    (e : ∑ k ∈ Finset.range n, c k * x ^ k + x ^ n = 0) : v x ≤ δ := by
  by_contra! h
  have x0 : 0 < v x := zero_le'.trans_lt h
  have : v (∑ k ∈ Finset.range n, c k * x ^ k) < v x ^ n := v.map_sum_lt (pow_pos x0 n).ne' fun k hk => by
    have hk := Finset.mem_range.1 hk
    rw [map_mul, map_pow, show v x ^ n = v x ^ (n - k) * v x ^ k by rw [← pow_add]; congr 1; omega]
    exact mul_lt_mul_of_pos_right ((hc k hk).trans_lt (pow_lt_pow_left₀ h zero_le' (by omega))) (pow_pos x0 k)
  rw [eq_neg_of_add_eq_zero_left e, Valuation.map_neg, map_pow] at this
  exact lt_irrefl _ this
end

section
variable {m : ℕ} {σ L : Type} [Field L] [CharZero L] {S : Fin m → ℂ} {X Z N : ℕ} {T : σ → L} {ξ : Fin m → L}
  {ev : integralClosureSubring T →+* ℂ}
lemma mem_closure_of_nat_mul_mem2 {n : ℕ} (n0 : n ≠ 0) {a : L} (h : n * a ∈ integralHull T) : a ∈ integralClosureSubring T := by
  have := mul_mem (FrobeniusProjectiveFiltration.rat_mem_rational_hull T (n : ℚ)⁻¹) (FrobeniusProjectiveFiltration.rational_hull_of_integral h)
  have n1 : (n : L) ≠ 0 := by exact_mod_cast n0
  simpa [n1] using this
lemma coord_mem_integral_closure (h : ImportedModel S X Z T ξ ev N) (i : Fin m) : ξ i ∈ integralClosureSubring T := mem_closure_of_nat_mul_mem2 h.pos.ne' (h.hs i).1
lemma val_aeval_eq (h : ImportedModel S X Z T ξ ev N) (G : MvPolynomial (Fin m) ℤ) :
    val ev (MvPolynomial.aeval ξ G) = MvPolynomial.aeval S G := by
  rw [FrobeniusProjectiveFiltration.val_aeval6 ev (coord_mem_integral_closure h)]; simp only [h.ev_eq_matrix_expression]
lemma eval_monic_relation_map (ev : integralClosureSubring T →+* ℂ) {a : L} (ha : a ∈ integralClosureSubring T) {p : Polynomial (MvPolynomial σ ℤ)} (hp : p.Monic)
    (e : p.eval₂ (intPolyEval T) a = 0) : ∑ k ∈ Finset.range p.natDegree,
      MvPolynomial.aeval (fun i => val ev (T i)) (p.coeff k) * val ev a ^ k + val ev a ^ p.natDegree = 0 := by
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul] at e
  have c : ∀ k, intPolyEval T (p.coeff k) ∈ integralClosureSubring T := fun k => FrobeniusProjectiveFiltration.aeval_mem _ (FrobeniusProjectiveFiltration.var_mem_rational_hull T) _
  have := congrArg (val ev) e
  rw [FrobeniusProjectiveFiltration.val_zero2, FrobeniusProjectiveFiltration.val_add20 _ (sum_mem fun k _ => mul_mem (c k) (pow_mem ha k)) (pow_mem ha _),
    FrobeniusProjectiveFiltration.val_sum12 _ _ (fun k _ => mul_mem (c k) (pow_mem ha k)), FrobeniusProjectiveFiltration.valuation_pow2 _ ha] at this
  rw [← this]; congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [FrobeniusProjectiveFiltration.val_mul52 _ (c k) (pow_mem ha k), FrobeniusProjectiveFiltration.valuation_pow2 _ ha, FrobeniusProjectiveFiltration.eval_hom_apply, FrobeniusProjectiveFiltration.val_aeval6 _ (FrobeniusProjectiveFiltration.var_mem_rational_hull T)]
lemma valuation_val_le_one (h : ImportedModel S X Z T ξ ev N) (w : ValuationSubring ℂ) (hw : ∀ i, S i ∈ w) {a : L} (ha : a ∈ integralHull T) :
    w.valuation (val ev a) ≤ 1 := by
  obtain ⟨p, hp, e⟩ := FrobeniusProjectiveFiltration.mem_integral_hull_iff_integral.1 ha
  refine valuation_root_le_of_coeff_bounds _ _ (fun k _ => ?_) (eval_monic_relation_map ev (FrobeniusProjectiveFiltration.rational_hull_of_integral ha) hp e)
  rw [one_pow, w.valuation_le_one_iff]
  refine FrobeniusProjectiveFiltration.aeval_mem w (fun j => ?_) _
  obtain ⟨G, -, hG⟩ := h.poly j
  rw [← hG, val_aeval_eq h]; exact FrobeniusProjectiveFiltration.aeval_mem w hw G
end

theorem val_of_cleared_denominator (MinpolyLiftBound : FrobeniusProjectiveFiltration.MinpolyLiftBound) (hMulBound6 : FrobeniusProjectiveFiltration.hMulBound6) : DiscreteValueAndLogHeightBounds := by
  intro m σ _ L _ _ _ S X Z T ξ ev N ψ D B h hB hψ
  refine ⟨fun hS => ?_, fun O γ h1 hS => ?_, fun s ρ h1 hS => ?_⟩
  · have : IsIntegral (algebraicClosure ℚ ℂ) (val ev ψ) := (FrobeniusProjectiveFiltration.mem_all_valuation_iff_integral (algebraMap (algebraicClosure ℚ ℂ) ℂ)).2
      fun O hO => (O.valuation_le_one_iff _).1
        (valuation_val_le_one h O (fun i => hO ⟨S i, mem_algebraicClosure_iff.2 (hS i)⟩) hψ.1)
    exact this.isAlgebraic.restrictScalars ℚ
  · obtain ⟨p, hp, hd, hm, hc⟩ := MinpolyLiftBound σ L T h.basis ψ hψ.1
    have e : p.eval₂ (intPolyEval T) ψ = 0 := by
      rw [← Polynomial.eval_map, hm, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
    refine valuation_root_le_of_coeff_bounds _ _ (fun k _ => ?_) (eval_monic_relation_map ev hψ.mem_adjoin hp e)
    refine (valuation_aeval_le_pow2 _ _ (one_le_pow₀ h1 (n := X)) (fun j => ?_) _ (hMulBound6 _ _ _ _ (hc D B hB hψ k)).1).trans (le_of_eq ?_)
    · obtain ⟨G, hG', hG⟩ := h.poly j
      rw [← hG, val_aeval_eq h]; exact valuation_aeval_le_pow2 _ _ h1 hS G (hMulBound6 _ _ _ _ hG').1
    · rw [← pow_mul, ← pow_mul, hd]; congr 1; ring
  · have e : ∀ a, val (s.toRingHom.comp ev) a = s (val ev a) := fun a => by
      unfold val; split_ifs <;> simp
    have := hψ.2 (s.toRingHom.comp ev) (2 ^ X * ρ ^ X) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_pow₀ h1)) fun j => by
        obtain ⟨G, hG', hG⟩ := h.poly j
        rw [e, ← hG, val_aeval_eq h]
        have := MvPolynomial.comp_aeval_apply (f := S) s.toRingHom.toIntAlgHom G
        exact (congrArg norm this).le.trans (hG' _ ρ h1 hS)
    rw [e, mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc] at this
    exact this

end Siegel2.ValuationGaloisDescent
