/- Reading edition
Compares logarithmic norms of prime ideals across number field extensions with heights,
identifies valuation subrings of ℂ with finite primes, and derives the weighted tensor and
valuation domination count statements.
-/

import P.Siegel.V.ValuationGaloisDescentBounds
import P.MixedShimura.M.MonodromyAndPlaceCountingInputs

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.K
open NumberField IsDedekindDomain WithZero Siegel2.ValuationGaloisDescent

section
variable {k : Type} [Field k] [NumberField k]

theorem one_lt_abs_norm2 (u : HeightOneSpectrum (𝓞 k)) : (1 : ℝ) < Ideal.absNorm u.asIdeal := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm u

theorem log_norm_sum_le_height {ι : Type} [Fintype ι] (Y : ι → k) (i₀ : ι) (h1 : Y i₀ = 1) (x : k) (x0 : x ≠ 0) (D M : ℕ) (B : ℝ)
    (hB : 1 ≤ B) (𝒬 : Finset (HeightOneSpectrum (𝓞 k)))
    (hf : ∀ u : HeightOneSpectrum (𝓞 k), ∃ i, u.valuation k x ≤ u.valuation k (Y i ^ D))
    (hi : ∀ v : InfinitePlace k, v x ≤ B * (⨆ i, v (Y i)) ^ D) (hq : ∀ u ∈ 𝒬, u.valuation k x ≤ exp (-(M : ℤ))) :
    M * ∑ u ∈ 𝒬, Real.log (Ideal.absNorm u.asIdeal) ≤ Module.finrank ℚ k * Real.log B + D * Height.logHeight Y := by
  classical
  have hYNeZero : Y ≠ 0 := fun e => by simp [e] at h1
  have pos : ∀ u : HeightOneSpectrum (𝓞 k), (0 : ℝ) < Ideal.absNorm u.asIdeal := fun u => one_pos.trans (one_lt_abs_norm2 u)
  have key : ∀ w : FinitePlace k, w x * ∏ u ∈ 𝒬.filter (FinitePlace.mk · = w), (Ideal.absNorm u.asIdeal : ℝ) ^ M ≤
      (⨆ i, w (Y i)) ^ D := by
    intro w
    have le : ∀ i, w (Y i) ≤ ⨆ i, w (Y i) := fun i => le_ciSup (f := fun i => w (Y i)) (Finite.bddAbove_range _) i
    rcases (𝒬.filter (FinitePlace.mk · = w)).eq_empty_or_nonempty with e | ⟨u, hp⟩
    · rw [e, Finset.prod_empty, mul_one]
      obtain ⟨i, hi⟩ := hf w.maximalIdeal
      have := finitePlace_le_of_valuation_le _ hi
      rw [← FinitePlace.norm_embedding', ← FinitePlace.mk_apply, FinitePlace.mk_maximalIdeal, map_pow] at this
      exact this.trans (pow_le_pow_left₀ (apply_nonneg _ _) (le i) D)
    · obtain ⟨hu, hw⟩ := Finset.mem_filter.1 hp
      have e : 𝒬.filter (FinitePlace.mk · = w) = {u} := Finset.eq_singleton_iff_unique_mem.2 ⟨hp, fun q hq =>
        FinitePlace.mk_eq_iff.1 ((Finset.mem_filter.1 hq).2.trans hw.symm)⟩
      rw [e, Finset.prod_singleton]
      refine le_trans ?_ (one_le_pow₀ (by simpa [h1] using le i₀))
      have a1 := finitePlace_le_of_valuation_le _ (hq u hu)
      have a2 : ((WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero u)
          (exp (-(M : ℤ))) : NNReal) : ℝ) = (((Ideal.absNorm u.asIdeal : ℕ) : ℝ) ^ M)⁻¹ := by
        rw [WithZeroMulInt.toNNReal_neg_apply _ exp_ne_zero, ← zpow_natCast, ← zpow_neg]
        push_cast; rfl
      rw [a2] at a1
      rw [← hw]
      exact (mul_le_mul_of_nonneg_right a1 (by positivity)).trans (le_of_eq (inv_mul_cancel₀ (pow_pos (pos u) M).ne'))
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
  let S := f1.toFinset ∪ f2.toFinset ∪ 𝒬.image FinitePlace.mk
  have pf := prod_abs_eq_one x0
  have hh := NumberField.mulHeight_eq hYNeZero
  rw [finprod_eq_prod_of_mulSupport_subset (s := S) _ (fun w hw => by simp [S, Function.mem_mulSupport.1 hw])] at pf hh
  have fib := Finset.prod_fiberwise_of_maps_to (s := 𝒬) (t := S) (g := FinitePlace.mk)
    (fun p hp => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)) fun u => (Ideal.absNorm u.asIdeal : ℝ) ^ M
  have main : ∏ u ∈ 𝒬, (Ideal.absNorm u.asIdeal : ℝ) ^ M ≤ B ^ Module.finrank ℚ k * Height.mulHeight Y ^ D := by
    rw [← one_mul (∏ u ∈ 𝒬, _), ← pf, ← fib, mul_assoc, ← Finset.prod_mul_distrib, hh, mul_pow, ← mul_assoc,
      ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow, ← Finset.prod_pow,
      ← Finset.prod_mul_distrib]
    refine mul_le_mul (Finset.prod_le_prod₀ (fun v _ => by positivity) fun v _ => ?_)
      (Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => key w) (Finset.prod_nonneg fun w _ => by positivity)
      (Finset.prod_nonneg fun v _ => mul_nonneg (by positivity)
        (pow_nonneg (pow_nonneg (Real.iSup_nonneg fun i => apply_nonneg _ _) _) _))
    rw [← pow_mul, mul_comm v.mult D, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (apply_nonneg _ _) (hi v) _
  have := Real.log_le_log (Finset.prod_pos fun p _ => pow_pos (pos p) M) main
  rw [Real.log_mul (by positivity) (pow_pos (Height.mulHeight_pos Y) D).ne', Real.log_pow, Real.log_pow,
    Finset.prod_pow, Real.log_pow, Real.log_prod (fun p _ => (pos p).ne')] at this
  exact this

variable {k' : Type} [Field k'] [NumberField k'] [Algebra k k']

theorem sum_log_norm_eq_log_prod2 (S : Finset (HeightOneSpectrum (𝓞 k))) : ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) =
    Real.log (Ideal.absNorm (∏ v ∈ S, v.asIdeal)) ∧ 0 < Ideal.absNorm (∏ v ∈ S, v.asIdeal) := by
  rw [map_prod, Nat.cast_prod]
  exact ⟨(Real.log_prod fun v _ => (one_pos.trans (one_lt_abs_norm2 v)).ne').symm,
    Finset.prod_pos fun v _ => one_pos.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)⟩

theorem prod_ideals_dvd_map (S : Finset (HeightOneSpectrum (𝓞 k))) (S' : Finset (HeightOneSpectrum (𝓞 k')))
    (h : ∀ v ∈ S', v.under (𝓞 k) ∈ S) : ∏ v ∈ S', v.asIdeal ∣ (∏ v ∈ S, v.asIdeal).map (algebraMap (𝓞 k) (𝓞 k')) := by
  refine Finset.prod_dvd_of_coprime (fun v _ w _ ne => v.isCoprime_of_ne w ne) fun v hWitness => ?_
  have : (v.under (𝓞 k)).asIdeal ∣ ∏ v ∈ S, v.asIdeal := Finset.dvd_prod_of_mem _ (h v hWitness)
  rw [Ideal.dvd_iff_le] at this ⊢
  rw [Ideal.map_le_iff_le_comap]
  exact this

theorem sum_log_norm_le_finrank_mul (S : Finset (HeightOneSpectrum (𝓞 k))) (S' : Finset (HeightOneSpectrum (𝓞 k')))
    (h : ∀ v ∈ S', v.under (𝓞 k) ∈ S) : ∑ v ∈ S', Real.log (Ideal.absNorm v.asIdeal) ≤
      Module.finrank k k' * ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) := by
  have d' := map_dvd Ideal.absNorm (prod_ideals_dvd_map S S' h)
  rw [Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 k) k (𝓞 k') k'] at d'
  have l := Nat.le_of_dvd (pow_pos (sum_log_norm_eq_log_prod2 S).2 _) d'
  rw [(sum_log_norm_eq_log_prod2 S).1, (sum_log_norm_eq_log_prod2 S').1, ← Real.log_pow, ← Nat.cast_pow]
  exact Real.log_le_log (Nat.cast_pos.2 (sum_log_norm_eq_log_prod2 S').2) (Nat.cast_le.2 l)

theorem abs_norm_under_le (v : HeightOneSpectrum (𝓞 k')) : Ideal.absNorm (v.under (𝓞 k)).asIdeal ≤ Ideal.absNorm v.asIdeal := by
  have : Finite (𝓞 k' ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact Nat.card_le_card_of_injective _ (Ideal.quotientMap_injective (I := v.asIdeal) (f := algebraMap (𝓞 k) (𝓞 k')))
end

section
variable {k : ComplexSubfield} [NumberField k] {O : ValuationSubring ℂ} {u : HeightOneSpectrum (𝓞 k)}

theorem valuation_abs_norm_lt_one (h : ∀ a : 𝓞 k, O.valuation ((a : k) : ℂ) < 1 ↔ a ∈ u.asIdeal) :
    O.valuation (Ideal.absNorm u.asIdeal : ℂ) < 1 := by simpa using (h _).2 (Ideal.absNorm_mem _)

theorem exists_prime_of_valuation_lt_one2 (k : ComplexSubfield) [NumberField k] {n : ℕ} (n0 : n ≠ 0) (h : O.valuation (n : ℂ) < 1) :
    ∃ u : HeightOneSpectrum (𝓞 k), (O.comap (algebraMap k ℂ)).valuation.IsEquiv (u.valuation k) ∧
      ∀ a : 𝓞 k, O.valuation ((a : k) : ℂ) < 1 ↔ a ∈ u.asIdeal := by
  obtain ⟨u, E⟩ := exists_heightOneSpectrum_valuation_isEquiv (O.comap (algebraMap k ℂ)) n0 ((valuation_comap_lt_one_iff _ _ _).2 (by simpa using h))
  exact ⟨u, E, fun a => ((valuation_comap_lt_one_iff O (algebraMap k ℂ) (a : k)).symm.trans E.lt_one_iff_lt_one).trans
    (u.valuation_lt_one_iff_mem (K := k) a)⟩

theorem comap_valuation_equiv_of_ideal (h : ∀ a : 𝓞 k, O.valuation ((a : k) : ℂ) < 1 ↔ a ∈ u.asIdeal) :
    (O.comap (algebraMap k ℂ)).valuation.IsEquiv (u.valuation k) := by
  obtain ⟨u', E, h'⟩ := exists_prime_of_valuation_lt_one2 k (by have := NumberField.HeightOneSpectrum.one_lt_absNorm u; omega) (valuation_abs_norm_lt_one h)
  obtain rfl : u' = u := HeightOneSpectrum.ext (Ideal.ext fun a => (h' a).symm.trans (h a))
  exact E

theorem exists_rational_prime_val_lt_one {n : ℕ} (n0 : n ≠ 0) (h : O.valuation (n : ℂ) < 1) : ∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1 := by
  induction n using Nat.recOnMul with
  | zero => exact absurd rfl n0
  | one => simp at h
  | prime p hp => exact ⟨p, hp, h⟩
  | mul a b ha hb =>
    rw [Nat.cast_mul, map_mul] at h
    rcases (Siegel2.ValuationGaloisDescent.valuation_natCast_le_one18 O.valuation a).eq_or_lt with e | l
    · exact hb (right_ne_zero_of_mul n0) (by rwa [e, one_mul] at h)
    · exact ha (left_ne_zero_of_mul n0) l

theorem valuation_le_exp_neg_of_le_pow (h : ∀ a : 𝓞 k, O.valuation ((a : k) : ℂ) < 1 ↔ a ∈ u.asIdeal) {x π : k} {A : ℕ}
    (h1 : O.valuation (π : ℂ) < 1)
    (h2 : (O.comap (algebraMap k ℂ)).valuation x ≤ (O.comap (algebraMap k ℂ)).valuation (π ^ A)) :
    u.valuation k x ≤ exp (-(A : ℤ)) := by
  refine le_trans ?_ (pow_le_exp_neg_of_lt_one ((comap_valuation_equiv_of_ideal h).lt_one_iff_lt_one.1 ((valuation_comap_lt_one_iff O (algebraMap k ℂ) π).2 h1)) A)
  rw [← map_pow]
  exact (comap_valuation_equiv_of_ideal h _ _).1 h2
end

theorem weighted_tensor_holds : WeightedTensor := by
  intro k _
  classical
  have d0 : (0 : ℝ) < Module.finrank ℚ k := by exact_mod_cast Module.finrank_pos
  refine ⟨fun ι s P t Q h1 h2 S hS => ?_, fun N hThetaBounds S hS => ?_, fun x A x0 hXSpec S hS => ?_,
    fun k' _ P t e hk => ?_⟩
  · rcases S.eq_empty_or_nonempty with rfl | ⟨v₀, h₀⟩
    · rw [Finset.sum_mul, Finset.sum_empty]
      exact Finset.sum_nonneg fun i hi => by simpa using h1 i hi ∅ (by simp)
    have : ∀ v ∈ S, ∃ i ∈ s, ∃ O, P i O ∧ ∀ a : 𝓞 k, O.valuation ((a : k) : ℂ) < 1 ↔ a ∈ v.asIdeal := fun v hWitness => by
      obtain ⟨O, q, h⟩ := hS v hWitness
      obtain ⟨i, hi, p⟩ := h2 O (exists_rational_prime_val_lt_one (by have := NumberField.HeightOneSpectrum.one_lt_absNorm v; omega) (valuation_abs_norm_lt_one h)) q
      exact ⟨i, hi, O, p, h⟩
    have ne : Nonempty ι := ⟨(this v₀ h₀).choose⟩
    choose! f f1 f2 using this
    rw [← Finset.sum_fiberwise_of_maps_to f1, Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => h1 i hi _ fun v hWitness => by
      obtain ⟨a, rfl⟩ := Finset.mem_filter.1 hWitness
      exact f2 v a
  · have := log_norm_sum_le_height (fun _ : Unit => (1 : k)) () rfl N (Nat.cast_ne_zero.2 hThetaBounds.ne') 0 1 N (by exact_mod_cast hThetaBounds) S
      (fun u => ⟨(), by simpa using Siegel2.ValuationGaloisDescent.valuation_natCast_le_one18 (u.valuation k) N⟩) (fun v => by
        rw [← InfinitePlace.norm_embedding_eq]; simp) fun u hu => by
      obtain ⟨O, q, h⟩ := hS u hu
      exact valuation_le_exp_neg_of_le_pow h (π := N) (by simpa using q) (by rw [pow_one])
    simpa [mul_comm] using this
  · have := log_norm_sum_le_height ![x, 1] 1 rfl x x0 1 A 1 le_rfl S (fun u => ⟨0, by simp⟩) (fun v => by
      rw [one_mul, pow_one]
      exact le_ciSup (f := fun i => v (![x, 1] i)) (Finite.bddAbove_range _) 0) fun u hu => by
        obtain ⟨O, ⟨π, hDefinable, hIsFormula⟩, h⟩ := hS u hu
        exact valuation_le_exp_neg_of_le_pow h hDefinable (by rw [comap_valuation_le_iff14, map_pow, map_pow]; exact hIsFormula)
    have A1 : (0 : ℝ) < A := by exact_mod_cast hXSpec
    rw [div_right_comm, div_mul_cancel₀ _ d0.ne', le_div_iff₀' A1]
    simpa [Height.logHeight₁_eq_logHeight] using this
  · letI : Algebra k k' := (IntermediateField.inclusion hk).toRingHom.toAlgebra
    have un : ∀ (O : ValuationSubring ℂ) (v : HeightOneSpectrum (𝓞 k')),
        (∀ a : 𝓞 k', O.valuation ((a : k') : ℂ) < 1 ↔ a ∈ v.asIdeal) →
        ∀ a : 𝓞 k, O.valuation ((a : k) : ℂ) < 1 ↔ a ∈ (v.under (𝓞 k)).asIdeal := fun O v h a =>
      h (algebraMap (𝓞 k) (𝓞 k') a)
    refine ⟨fun h S hS => ?_, fun he h S hS => ?_⟩
    · refine (sum_log_norm_le_finrank_mul (S.image (·.under (𝓞 k))) S fun v hWitness => Finset.mem_image_of_mem _ hWitness).trans ?_
      have : IsScalarTower ℚ k k' := IsScalarTower.of_algebraMap_eq fun _ => rfl
      rw [← Module.finrank_mul_finrank ℚ k k', Nat.cast_mul, ← mul_assoc, mul_comm]
      refine mul_le_mul_of_nonneg_right (h _ fun v hWitness => ?_) (Nat.cast_nonneg _)
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hWitness
      obtain ⟨O, q, a⟩ := hS w hw
      exact ⟨O, q, un O w a⟩
    · have : ∀ v : S, ∃ w : HeightOneSpectrum (𝓞 k'), w.under (𝓞 k) = v ∧ ∃ O, P O ∧
          ∀ a : 𝓞 k', O.valuation ((a : k') : ℂ) < 1 ↔ a ∈ w.asIdeal := fun v => by
        obtain ⟨O, q, a⟩ := hS v v.2
        obtain ⟨w, -, b⟩ := exists_prime_of_valuation_lt_one2 k' (by have := NumberField.HeightOneSpectrum.one_lt_absNorm v.1; omega) (valuation_abs_norm_lt_one a)
        exact ⟨w, HeightOneSpectrum.ext (Ideal.ext fun x => (un O w b x).symm.trans (a x)), O, q, b⟩
      choose f f1 f2 using this
      have l := h (Finset.univ.image f) fun w hw => by
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hw
        exact f2 v
      rw [Finset.sum_image fun v _ w _ e => Subtype.ext (by rw [← f1, ← f1, e])] at l
      have d1 : (0 : ℝ) < Module.finrank ℚ k' := by exact_mod_cast Module.finrank_pos
      have t0 : 0 ≤ t := nonneg_of_mul_nonneg_left (by simpa only [Finset.sum_empty] using h ∅ (by simp)) d1
      rw [← Finset.sum_coe_sort S, mul_comm (e : ℝ), mul_assoc]
      refine (Finset.sum_le_sum fun v _ => ?_).trans (l.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast he) t0))
      exact Real.log_le_log (one_pos.trans (one_lt_abs_norm2 _)) (by exact_mod_cast f1 v ▸ abs_norm_under_le (k := k) (f v))

theorem valuation_domination_count_holds (A : Siegel2.F.domainAutomorphismProperties) (hH : Siegel2.uniformHeightOrSubspace.boundedFieldExtensionStatement) : ValuationDominationCountStatement := by
  intro k _ κ _ y z x D M B x0 hx hB M0 hf hi 𝒬 hq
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
  have := log_norm_sum_le_height Y none rfl x' (fun h => by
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
      rw [RingEquiv.trans_apply, fix, hs']; exact le (some j)) fun u hu => by
      obtain ⟨O, ⟨h2, h3⟩, h⟩ := hq u hu
      exact valuation_le_exp_neg_of_le_pow h h2 (by rw [pow_mul]; exact key _ _ fun O' hO => by simpa using h3 O' hO)
  rw [Real.log_pow] at this
  push_cast at this
  have n1 : (0 : ℝ) < n := by exact_mod_cast n0
  have hMPos : (0 : ℝ) < M := by exact_mod_cast M0
  have d0 : (0 : ℝ) < Module.finrank ℚ k := by exact_mod_cast Module.finrank_pos
  have h3 := mul_le_mul_of_nonneg_left (hH k k κ y).2.2 (show (0 : ℝ) ≤ D * n by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀' hMPos, add_mul, ht, mul_assoc, div_mul_cancel₀ _ d0.ne']
  refine le_of_mul_le_mul_left ?_ n1
  linarith

end MixedShimura2.Special2.K
