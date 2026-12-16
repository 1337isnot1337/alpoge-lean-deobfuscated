/- Reading edition
Uses divisors of (i!)^i to build vanishing weights with squared sum 1, eventually
giving q disjoint (1/√q)-scaled copies outside ≤ δ squared weight for q, δ > 0.
-/

module

public import P.Auxiliary.W.WeightedPlanarCentralLimitTheorem

@[expose] public section

open Filter Finset
noncomputable section
namespace AuxiliaryTheory.PartitionCopies

def mulBoundary (F : Finset ℕ) (q : ℕ) : Finset ℕ := F.filter fun d => d * q ∉ F

theorem card_mul_boundary_mul_le (F : Finset ℕ) {q : ℕ} (hq : q ≠ 0) (q' : ℕ) :
    #(mulBoundary F (q * q')) ≤ #(mulBoundary F q) + #(mulBoundary F q') := by
  have inj : #(mulBoundary F (q * q') \ mulBoundary F q) ≤ #(mulBoundary F q') := by
    refine card_le_card_of_injOn (· * q) (fun d hd => ?_) fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right hq.bot_lt e
    simp only [mulBoundary, coe_sdiff, coe_filter, Set.mem_sdiff, Set.mem_ofPred_eq, not_and, not_not] at hd ⊢
    exact ⟨hd.2 hd.1.1, by rw [mul_assoc]; exact hd.1.2⟩
  have := le_card_sdiff (mulBoundary F q) (mulBoundary F (q * q'))
  omega

theorem card_mul_boundary_prime_pow_le {N p n : ℕ} (hp : p.Prime) (h : p ^ n ∣ N) :
    #(mulBoundary N.divisors p) * (n + 1) ≤ #N.divisors := by
  have mem : ∀ {d}, d ∈ mulBoundary N.divisors p → d ∣ N ∧ N ≠ 0 ∧ ¬d * p ∣ N := fun hd => by
    simp only [mulBoundary, mem_filter, Nat.mem_divisors, not_and, not_not] at hd
    exact ⟨hd.1.1, hd.1.2, fun e => hd.1.2 (hd.2 e)⟩
  have dvd : ∀ {d k}, d ∈ mulBoundary N.divisors p → k < n + 1 → p ^ k ∣ d := fun {d k} hd hk => by
    obtain ⟨⟨e, rfl⟩, -, out⟩ := mem hd
    have hCoprimePE : Nat.Coprime p e := hp.coprime_iff_not_dvd.2 fun h => out (mul_dvd_mul_left d h)
    exact (pow_dvd_pow p (Nat.lt_succ_iff.1 hk)).trans ((hCoprimePE.pow_left n).dvd_of_dvd_mul_right h)
  have le : ∀ {c k k'}, p ^ k * c ∈ mulBoundary N.divisors p → p ^ k' * c ∈ mulBoundary N.divisors p → k' ≤ k :=
    fun {c k k'} hk hk' => not_lt.1 fun lt => (mem hk).2.2 (Dvd.dvd.trans (by
      rw [mul_right_comm, ← pow_succ]
      exact mul_dvd_mul_right (pow_dvd_pow p lt) c) (mem hk').1)
  rw [← card_range (n + 1), ← card_product]
  refine card_le_card_of_injOn (fun z => z.1 / p ^ z.2) ?_ ?_
  · rintro ⟨d, k⟩ hz
    obtain ⟨hd, hk⟩ := mem_product.1 hz
    exact Nat.mem_divisors.2 ⟨(Nat.div_dvd_of_dvd (dvd hd (mem_range.1 hk))).trans (mem hd).1, (mem hd).2.1⟩
  · rintro ⟨d, k⟩ hz ⟨d', k'⟩ hz' e
    obtain ⟨hd, hk⟩ := mem_product.1 hz
    obtain ⟨hd', hk'⟩ := mem_product.1 hz'
    obtain ⟨c, rfl⟩ : p ^ k ∣ d := dvd hd (mem_range.1 hk)
    obtain ⟨c', rfl⟩ : p ^ k' ∣ d' := dvd hd' (mem_range.1 hk')
    simp only [Nat.mul_div_cancel_left _ (pow_pos hp.pos _)] at e
    subst e
    rw [le_antisymm (le hd hd') (le hd' hd)]

def factorialDivisors (i : ℕ) : Finset ℕ := (i.factorial ^ i).divisors

theorem one_mem_factorial_divisors (i : ℕ) : 1 ∈ factorialDivisors i := Nat.one_mem_divisors.2 (by positivity)

theorem pos_of_mem_factorial_divisors {i d : ℕ} (h : d ∈ factorialDivisors i) : 0 < d := Nat.pos_of_mem_divisors h

private theorem prime_boundary_factorial_divisors_le {p i : ℕ} (hp : p.Prime) (hi : p ≤ i) :
    #(mulBoundary (factorialDivisors i) p) * (i + 1) ≤ #(factorialDivisors i) :=
  card_mul_boundary_prime_pow_le hp (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hi) i)

theorem eventually_mul_boundary_small {q : ℕ} (hq : q ≠ 0) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, (#(mulBoundary (factorialDivisors i) q) : ℝ) ≤ δ * #(factorialDivisors i) := by
  induction q using Nat.recOnMul with
  | zero => exact absurd rfl hq
  | one =>
    refine fun δ hδ => .of_forall fun i => ?_
    rw [mulBoundary, filter_false_of_mem (by simp), card_empty, Nat.cast_zero]
    positivity
  | prime p hp =>
    intro δ hδ
    filter_upwards [eventually_ge_atTop p, tendsto_natCast_atTop_atTop.eventually_ge_atTop δ⁻¹] with i hi hi'
    have bound : (#(mulBoundary (factorialDivisors i) p) : ℝ) * (i + 1) ≤ #(factorialDivisors i) := by exact_mod_cast prime_boundary_factorial_divisors_le hp hi
    have hOneLeDeltaSucc : 1 ≤ δ * (i + 1) := by
      rw [← inv_le_iff_one_le_mul₀' hδ]
      linarith
    calc (#(mulBoundary (factorialDivisors i) p) : ℝ) ≤ δ * (i + 1) * #(mulBoundary (factorialDivisors i) p) :=
          le_mul_of_one_le_left (Nat.cast_nonneg _) hOneLeDeltaSucc
      _ ≤ δ * #(factorialDivisors i) := by
          rw [mul_assoc, mul_comm (i + 1 : ℝ)]
          exact mul_le_mul_of_nonneg_left bound hδ.le
  | mul q q' ih ih' =>
    intro δ hδ
    filter_upwards [ih (left_ne_zero_of_mul hq) _ (half_pos hδ), ih' (right_ne_zero_of_mul hq) _ (half_pos hδ)]
      with i h h'
    have sub : (#(mulBoundary (factorialDivisors i) (q * q')) : ℝ) ≤ #(mulBoundary (factorialDivisors i) q) + #(mulBoundary (factorialDivisors i) q') := by
      exact_mod_cast card_mul_boundary_mul_le _ (left_ne_zero_of_mul hq) q'
    linarith

theorem eventually_one_le_mul_card {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ i in atTop, 1 ≤ δ * #(factorialDivisors i) := by
  filter_upwards [eventually_mul_boundary_small two_ne_zero δ hδ] with i hi
  refine le_trans ?_ hi
  have ne : (factorialDivisors i).Nonempty := ⟨1, one_mem_factorial_divisors i⟩
  have top : (factorialDivisors i).max' ne ∈ mulBoundary (factorialDivisors i) 2 := mem_filter.2 ⟨max'_mem _ _, fun h => by
    have := le_max' _ _ h
    have := pos_of_mem_factorial_divisors (max'_mem _ ne)
    omega⟩
  exact_mod_cast card_pos.2 ⟨_, top⟩

def liftIndices (F : Finset ℕ) : Finset ℕ := (F.sigma range).image fun z => Nat.pair z.1 z.2

theorem mem_liftIndices_iff {F : Finset ℕ} {c : ℕ} : c ∈ liftIndices F ↔ c.unpair.1 ∈ F ∧ c.unpair.2 < c.unpair.1 := by
  simp only [liftIndices, mem_image, mem_sigma, mem_range]
  refine ⟨?_, fun h => ⟨⟨_, _⟩, h, Nat.pair_unpair c⟩⟩
  rintro ⟨z, h, rfl⟩
  simpa only [Nat.unpair_pair] using h

def divisorWeight (i c : ℕ) : ℝ := 1 / √(#(factorialDivisors i) * c.unpair.1)

theorem sum_sq_weights_eq_card_ratio (i : ℕ) {F : Finset ℕ} (hF : F ⊆ factorialDivisors i) :
    ∑ c ∈ liftIndices F, divisorWeight i c ^ 2 = #F / #(factorialDivisors i) := by
  rw [liftIndices, sum_image fun z _ z' _ e => by
    obtain ⟨e₁, e₂⟩ := Nat.pair_eq_pair.1 e
    exact Sigma.ext e₁ (heq_of_eq e₂), sum_sigma, card_eq_sum_ones F, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun d hd => ?_
  have pos : (0 : ℝ) < d := Nat.cast_pos.2 (pos_of_mem_factorial_divisors (hF hd))
  simp only [divisorWeight, Nat.unpair_pair, sum_const, card_range, nsmul_eq_mul]
  rw [div_pow, Real.sq_sqrt (by positivity)]
  field_simp
  simp

private theorem factorial_divisors_card_pos (i : ℕ) : (0 : ℝ) < #(factorialDivisors i) := Nat.cast_pos.2 (card_pos.2 ⟨1, one_mem_factorial_divisors i⟩)

theorem weight_pos {i c : ℕ} (hc : c ∈ liftIndices (factorialDivisors i)) : 0 < divisorWeight i c := by
  have := factorial_divisors_card_pos i
  have : (0 : ℝ) < c.unpair.1 := Nat.cast_pos.2 (pos_of_mem_factorial_divisors (mem_liftIndices_iff.1 hc).1)
  rw [divisorWeight]
  positivity

def divisorTransform (i : ℕ) : SystemTransform where
  s := liftIndices (factorialDivisors i)
  w := divisorWeight i
  pos _ := weight_pos
  sq := by rw [sum_sq_weights_eq_card_ratio i Subset.rfl, div_self (factorial_divisors_card_pos i).ne']

theorem divisor_weights_vanish : SystemTransform.VanishingWeights divisorTransform := by
  intro ε hε
  filter_upwards [eventually_one_le_mul_card (pow_pos hε 2)] with i hi c hc
  have one : (1 : ℝ) ≤ c.unpair.1 := Nat.one_le_cast.2 (pos_of_mem_factorial_divisors (mem_liftIndices_iff.1 hc).1)
  have pos := factorial_divisors_card_pos i
  refine le_of_sq_le_sq ?_ hε.le
  change divisorWeight i c ^ 2 ≤ _
  rw [divisorWeight, div_pow, Real.sq_sqrt (by positivity), one_pow, div_le_iff₀ (by positivity), ← mul_assoc]
  exact hi.trans (le_mul_of_one_le_right (by positivity) one)

structure ApproximateCopyEmbedding (W : SystemTransform) (q : ℕ) (δ : ℝ) (T : Finset ℕ) (e : Fin q × ℕ → ℕ) : Prop where
  sub : T ⊆ W.s
  mem : ∀ k, ∀ c ∈ T, e (k, c) ∈ W.s
  inj : Function.Injective e
  weight : ∀ k, ∀ c ∈ T, W.w (e (k, c)) = W.w c * (1 / √q)
  tail_weight_le : ∑ c ∈ W.s \ T, W.w c ^ 2 ≤ δ

theorem eventually_exists_copy_embedding {q : ℕ} (hq : 0 < q) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∃ T e, ApproximateCopyEmbedding (divisorTransform i) q δ T e := by
  filter_upwards [eventually_mul_boundary_small hq.ne' δ hδ] with i hi
  refine ⟨(divisorTransform i).s \ liftIndices (mulBoundary (factorialDivisors i) q),
    fun z => Nat.pair (z.2.unpair.1 * q) (z.2.unpair.2 * q + z.1), sdiff_subset, fun k c hc => ?_, ?_,
    fun k c _ => ?_, ?_⟩
  · simp only [divisorTransform, Finset.mem_sdiff, mem_liftIndices_iff, mulBoundary, mem_filter, Nat.unpair_pair] at hc ⊢
    refine ⟨by tauto, ?_⟩
    calc c.unpair.2 * q + k < (c.unpair.2 + 1) * q := by rw [add_one_mul]; exact Nat.add_lt_add_left k.2 _
      _ ≤ c.unpair.1 * q := Nat.mul_le_mul_right q hc.1.2
  · rintro ⟨k, c⟩ ⟨k', c'⟩ e
    obtain ⟨e₁, e₂⟩ := Nat.pair_eq_pair.1 e
    have hk : k = k' := Fin.ext (by
      simpa only [Nat.mul_add_mod_of_lt k.2, Nat.mul_add_mod_of_lt k'.2] using congrArg (· % q) e₂)
    subst hk
    have hc : c.unpair = c'.unpair := Prod.ext (Nat.eq_of_mul_eq_mul_right hq e₁)
      (Nat.eq_of_mul_eq_mul_right hq (Nat.add_right_cancel e₂))
    rw [← Nat.pair_unpair c, hc, Nat.pair_unpair]
  · simp only [divisorTransform, divisorWeight, Nat.unpair_pair, Nat.cast_mul]
    rw [← mul_assoc, Real.sqrt_mul' _ (Nat.cast_nonneg q), one_div_mul_one_div]
  · have sub : liftIndices (mulBoundary (factorialDivisors i) q) ⊆ (divisorTransform i).s := fun c hc =>
      mem_liftIndices_iff.2 ⟨filter_subset _ _ (mem_liftIndices_iff.1 hc).1, (mem_liftIndices_iff.1 hc).2⟩
    rw [Finset.sdiff_sdiff_eq_self sub]
    exact (sum_sq_weights_eq_card_ratio i (filter_subset _ _)).trans_le ((div_le_iff₀ (factorial_divisors_card_pos i)).2 hi)

end AuxiliaryTheory.PartitionCopies
