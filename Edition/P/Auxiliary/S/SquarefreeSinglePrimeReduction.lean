/- Reading edition
For squarefree moduli, rewrites scaled local projection distances as log-weighted averages
over prime factors and shows the limiting distance is dominated by a suitably chosen
single prime factor sequence.
-/

module
public import P.Auxiliary.D.DepthRescalingAndBusemannContinuity

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm
namespace FinitePlace2

theorem mem_primeSupport_iff {m : ℕ} {ℓ : Nat.Primes} : ℓ ∈ supportFunction m ↔ (ℓ : ℕ) ∈ m.primeFactors :=
  Finset.mem_subtype

theorem primeSupport_prime (ℓ : Nat.Primes) : supportFunction ℓ = {ℓ} := by
  ext q
  rw [mem_primeSupport_iff, ℓ.2.primeFactors, Finset.mem_singleton, Finset.mem_singleton]
  exact ⟨fun e => Subtype.ext e, fun e => e ▸ rfl⟩

theorem sum_log_primeSupport {m : ℕ} (h : Squarefree m) : ∑ ℓ ∈ supportFunction m, Real.log ℓ = Real.log m := by
  have hm : m ≠ 0 := by rintro rfl; exact not_squarefree_zero h
  refine (Finset.sum_subtype_eq_sum_filter (s := m.primeFactors) (fun p : ℕ => Real.log p)).trans ?_
  rw [Finset.filter_true_of_mem fun p hp => Nat.prime_of_mem_primeFactors hp,
    ← Real.log_prod fun p hp => Nat.cast_ne_zero.2 (Nat.pos_of_mem_primeFactors hp).ne',
    ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree h]

theorem squarefree_prod_primes {s : Finset ℕ} (h : ∀ P ∈ s, P.Prime) : Squarefree (∏ P ∈ s, P) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ P ∈ s, P.Prime := fun P hP => h P (Finset.mem_insert_of_mem hP)
    have hcop : a.Coprime (∏ P ∈ s, P) := Nat.Coprime.prod_right fun P hP =>
      (Nat.coprime_primes (h a (Finset.mem_insert_self a s)) (hs P hP)).2 fun e => ha (e ▸ hP)
    rw [Finset.prod_insert ha, Nat.squarefree_mul hcop]
    exact ⟨(h a (Finset.mem_insert_self a s)).prime.squarefree, ih hs⟩

variable {R : GrowthScale} (S : FinitePlace2 R)

abbrev scaledLocalProj (u : ℕ → ℕ) (y : ℕ → S.A.M.F) : S.LocalSequence :=
  fun i ℓ => (S.A.pl ℓ).nu2 (((u i).factorization ℓ : ℝ≥0) • y i)

theorem tendsto_weightedDist {u : ℕ → ℕ} (h : (Place2.fin u).withinBounds R) {x z : S.X} {y y'} (hy : S.DegreeCompatible y x.1)
    (hy' : S.DegreeCompatible y' z.1) : Tendsto (S.weightedDistSq u (S.scaledLocalProj u y) (S.scaledLocalProj u y')) (R.U : Filter ℕ)
      (𝓝 (dist ((S.stageFactor (.fin u)).ν x) ((S.stageFactor (.fin u)).ν z) ^ 2)) := by
  have L := S.finite_stage_factor_spec h
  obtain ⟨hb, hx⟩ := L.hBounded18 x y hy
  obtain ⟨hb', hz⟩ := L.hBounded18 z y' hy'
  rw [hx, hz]
  exact L.hDistTendsto _ _ hb hb'

theorem weightedDist_squarefree {u : ℕ → ℕ} {i : ℕ} (h : Squarefree (u i)) (y y' : ℕ → S.A.M.F) :
    S.weightedDistSq u (S.scaledLocalProj u y) (S.scaledLocalProj u y') i =
      (∑ ℓ ∈ supportFunction (u i), Real.log ℓ * dist ((S.A.pl ℓ).nu2 (y i)) ((S.A.pl ℓ).nu2 (y' i)) ^ 2) /
        (Real.log (u i) * (S.lam i : ℝ) ^ 2) := by
  unfold weightedDistSq scaledLocalProj
  congr 1
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  have hf : (u i).factorization ℓ = 1 :=
    Nat.factorization_eq_one_of_squarefree h ℓ.2 (Nat.dvd_of_mem_primeFactors (mem_primeSupport_iff.1 hℓ))
  simp [hf]

theorem weightedDist_le_maxPrime {u P : ℕ → ℕ} {i : ℕ} (h : Squarefree (u i)) (h2 : 2 ≤ u i) {y y' : ℕ → S.A.M.F}
    {maxPrime : Nat.Primes} (hP : P i = maxPrime) (hMaxDist2 : ∀ ℓ ∈ supportFunction (u i),
      dist ((S.A.pl ℓ).nu2 (y i)) ((S.A.pl ℓ).nu2 (y' i)) ≤ dist ((S.A.pl maxPrime).nu2 (y i)) ((S.A.pl maxPrime).nu2 (y' i))) :
    S.weightedDistSq u (S.scaledLocalProj u y) (S.scaledLocalProj u y') i ≤ S.weightedDistSq P (S.scaledLocalProj P y) (S.scaledLocalProj P y') i := by
  have hPi : Squarefree (P i) := hP ▸ maxPrime.2.prime.squarefree
  rw [S.weightedDist_squarefree h y y', S.weightedDist_squarefree hPi y y', hP, primeSupport_prime, Finset.sum_singleton]
  have hl : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast h2)
  have hl₀ : 0 < Real.log (maxPrime : ℕ) := Real.log_pos (by exact_mod_cast maxPrime.2.one_lt)
  have hsum : ∑ ℓ ∈ supportFunction (u i), Real.log ℓ * dist ((S.A.pl ℓ).nu2 (y i)) ((S.A.pl ℓ).nu2 (y' i)) ^ 2 ≤
      Real.log (u i) * dist ((S.A.pl maxPrime).nu2 (y i)) ((S.A.pl maxPrime).nu2 (y' i)) ^ 2 := by
    rw [← sum_log_primeSupport h, Finset.sum_mul]
    exact Finset.sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ dist_nonneg (hMaxDist2 ℓ hℓ) 2) (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
  calc _ ≤ Real.log (u i) * dist ((S.A.pl maxPrime).nu2 (y i)) ((S.A.pl maxPrime).nu2 (y' i)) ^ 2 /
        (Real.log (u i) * (S.lam i : ℝ) ^ 2) := div_le_div_of_nonneg_right hsum (mul_nonneg hl.le (sq_nonneg _))
    _ = _ := by rw [mul_div_mul_left _ _ hl.ne', mul_div_mul_left _ _ hl₀.ne']

theorem withinBounds_prime_selection {u : ℕ → ℕ} (h : (Place2.fin u).withinBounds R) {ℓ : ℕ → Nat.Primes}
    (hℓ : ∀ᶠ i in (R.U : Filter ℕ), ℓ i ∈ supportFunction (u i)) : (Place2.fin fun i => (ℓ i : ℕ)).withinBounds R := by
  obtain ⟨h2, ⟨C, hC⟩, -⟩ := h
  refine ⟨Filter.Eventually.of_forall fun i => (ℓ i).2.two_le, ⟨C, ?_⟩, fun v hCtorEq => Place2.noConfusion hCtorEq⟩
  filter_upwards [hC, hℓ, h2] with i hi hl h2i
  have hu : (u i : ℕ) ≠ 0 := by change 2 ≤ u i at h2i; omega
  have hle : (ℓ i : ℕ) ≤ u i :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hu) (Nat.dvd_of_mem_primeFactors (mem_primeSupport_iff.1 hl))
  change |(((u i : ℕ) : ℤ) : ℝ)| ≤ _ at hi
  change |((((ℓ i : ℕ)) : ℤ) : ℝ)| ≤ _
  rw [Int.cast_natCast, Nat.abs_cast] at hi ⊢
  exact le_trans (by exact_mod_cast hle) hi

theorem exists_prime_dist_ge {u : ℕ → ℕ} (h : (Place2.fin u).withinBounds R) (sq : ∀ i, Squarefree (u i)) (x z : S.X) :
    ∃ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ (u i).primeFactors) ∧
      dist ((S.stageFactor (.fin u)).ν x) ((S.stageFactor (.fin u)).ν z) ≤
        dist ((S.stageFactor (.fin P)).ν x) ((S.stageFactor (.fin P)).ν z) := by
  have key : ∀ i, ∃ maxPrime : Nat.Primes, (supportFunction (u i)).Nonempty → maxPrime ∈ supportFunction (u i) ∧ ∀ ℓ ∈ supportFunction (u i),
      dist ((S.A.pl ℓ).nu2 (S.rep x i)) ((S.A.pl ℓ).nu2 (S.rep z i)) ≤
        dist ((S.A.pl maxPrime).nu2 (S.rep x i)) ((S.A.pl maxPrime).nu2 (S.rep z i)) := by
    intro i
    by_cases hs : (supportFunction (u i)).Nonempty
    · obtain ⟨maxPrime, hm, hmax⟩ := Finset.exists_max_image _
        (fun ℓ : Nat.Primes => dist ((S.A.pl ℓ).nu2 (S.rep x i)) ((S.A.pl ℓ).nu2 (S.rep z i))) hs
      exact ⟨maxPrime, fun _ => ⟨hm, hmax⟩⟩
    · exact ⟨⟨2, Nat.prime_two⟩, fun h' => absurd h' hs⟩
  choose ℓ hℓ using key
  have h2 : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i := h.1
  have hEventuallyNonempty : ∀ᶠ i in (R.U : Filter ℕ), (supportFunction (u i)).Nonempty := h2.mono fun i hi =>
    ⟨⟨(u i).minFac, Nat.minFac_prime (by omega)⟩,
      mem_primeSupport_iff.2 (Nat.mem_primeFactors.2 ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩)⟩
  have hmem : ∀ᶠ i in (R.U : Filter ℕ), ℓ i ∈ supportFunction (u i) := hEventuallyNonempty.mono fun i hi => (hℓ i hi).1
  refine ⟨fun i => ℓ i, hmem.mono fun i hi => mem_primeSupport_iff.1 hi, ?_⟩
  have hle := le_of_tendsto_of_tendsto (S.tendsto_weightedDist h (S.rep_spec2 x) (S.rep_spec2 z))
    (S.tendsto_weightedDist (withinBounds_prime_selection h hmem) (S.rep_spec2 x) (S.rep_spec2 z)) (by
      filter_upwards [h2, hEventuallyNonempty] with i hi hn
      exact S.weightedDist_le_maxPrime (sq i) hi rfl (hℓ i hn).2)
  exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 hle

end FinitePlace2
end AuxiliaryTheory.EffectiveMixedShimuraModelForm
