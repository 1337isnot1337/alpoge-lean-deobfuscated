/- Reading edition
For primes containing a base ideal pulled back under an endomorphism, studies membership
through iterates, dimension rigidity, degree growth on periodic ideals, and
incompatibility of linear growth with zero density.
-/

import P.AdditionalResults.G.GaloisStableOrbitDescentData

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace BoundContext.PrimeIdealDynamics
open Filter
variable {R : Type} [CommRing R] [IsNoetherianRing R] (c : PrimeIdealDynamics R)

abbrev Φ : Ideal R → Ideal R := Ideal.comap c.φ
def IsPrimeOver (D : Ideal R) : Prop := D.IsPrime ∧ c.I ≤ D

omit [IsNoetherianRing R] in
theorem IsPrimeOver.ultrafilterProd {c : PrimeIdealDynamics R} {D : Ideal R} (h : c.IsPrimeOver D) (j : ℕ) : c.IsPrimeOver (c.Φ^[j] D) ∧ c.dim (c.Φ^[j] D) = c.dim D := by
  induction j with
  | zero => exact ⟨h, rfl⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have := ih.1.1
    exact ⟨⟨Ideal.comap_isPrime _ _, c.maps.trans (Ideal.comap_mono ih.1.2)⟩, (c.dimComap _ ih.1.1 ih.1.2).trans ih.2⟩

omit [IsNoetherianRing R] in
theorem mem_comap_iterate_iff (j : ℕ) (g : R) (D : Ideal R) : g ∈ c.Φ^[j] D ↔ c.φ^[j] g ∈ D := by
  induction j generalizing g D with
  | zero => exact Iff.rfl
  | succ l ih => rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply']; rfl
omit [IsNoetherianRing R] in
theorem iterate_mono11 (j : ℕ) {D D' : Ideal R} (h : D ≤ D') : c.Φ^[j] D ≤ c.Φ^[j] D' := fun g hg =>
  (c.mem_comap_iterate_iff j g _).2 (h ((c.mem_comap_iterate_iff j g _).1 hg))
omit [IsNoetherianRing R] in
theorem eq_of_le_of_dim_le3 {D D' : Ideal R} (h : c.IsPrimeOver D) (h' : c.IsPrimeOver D') (hle : D ≤ D') (hd : c.dim D ≤ c.dim D') : D = D' := by
  by_contra hNonzero
  exact absurd (c.dim_lt_of_lt2 D D' h.1 h'.1 h.2 (lt_of_le_of_ne hle hNonzero)) (not_lt.2 hd)
omit [IsNoetherianRing R] in
theorem one_le_degreeBound {D : Ideal R} (h : c.IsPrimeOver D) : 1 ≤ c.B := by
  have := (c.pos 1 D h.1 h.2).trans_le (c.le 1 D h.1 h.2)
  rwa [pow_one] at this
omit [IsNoetherianRing R] in
theorem epsilon_eq_pow_of_fixed {z : Ideal R} (hz : c.IsPrimeOver z) (hz' : c.Φ z = z) (l : ℕ) : c.ε l z = c.ε 1 z ^ l := by
  induction l with
  | zero => exact c.zero z hz.1 hz.2
  | succ l ih => rw [c.add l 1 z hz.1 hz.2, ih, Function.iterate_fixed hz', pow_succ]
omit [IsNoetherianRing R] in
theorem iterate_le_and_degree_le_of_fixed {z Y : Ideal R} (hz : c.IsPrimeOver z) (hz' : c.Φ z = z) (hY : c.IsPrimeOver Y) (hle : Y ≤ z) (j l : ℕ) :
    c.Φ^[j] Y ≤ z ∧ c.ε l (c.Φ^[j] Y) ≤ c.ε 1 z ^ l := by
  have h := c.iterate_mono11 j hle
  rw [Function.iterate_fixed hz'] at h
  exact ⟨h, c.epsilon_eq_pow_of_fixed hz hz' l ▸ c.mono l _ _ (hY.ultrafilterProd j).1.1 hz.1 (hY.ultrafilterProd j).1.2 h⟩
omit [IsNoetherianRing R] in
theorem degree_iterate_of_periodic {Y : Ideal R} (hY : c.IsPrimeOver Y) {b : ℕ} (hY' : c.Φ^[b] Y = Y) (s : ℕ) : c.ε b (c.Φ^[s] Y) = c.ε b Y := by
  have h1 := c.add s b Y hY.1 hY.2
  rw [add_comm, c.add b s Y hY.1 hY.2, hY', mul_comm] at h1
  exact (Nat.eq_of_mul_eq_mul_left (c.pos s Y hY.1 hY.2) h1).symm

theorem false_of_linear_bound_zeroDensity {s : Set ℕ} (hs : IsNegligible s) {l K K' : ℝ} (hl : 0 < l)
    (h : ∀ᶠ n : ℕ in atTop, l * n ≤ K + K' * (s ∩ Set.Iio n).ncard) : False := by
  have hle : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite
  have t := ((tendsto_const_div_atTop_nhds_zero_nat K).mono_left hle).add (hs.const_mul K')
  rw [mul_zero, add_zero] at t
  refine absurd (ge_of_tendsto t ?_) (not_le.2 hl)
  filter_upwards [hle h, hle (eventually_gt_atTop 0)] with n h1 h2
  rw [← mul_div_assoc, ← add_div, le_div_iff₀ (by exact_mod_cast h2)]
  exact h1

theorem exists_basic_open_epsilon_le (a : ℕ) {D : Ideal R} (h : c.IsPrimeOver D) : ∃ ρ ∉ D, ∀ D', c.IsPrimeOver D' → ρ ∉ D' → c.ε a D' ≤ c.ε a D := by
  have H : ∀ J : Ideal R, c.I ≤ J → ∃ ρ ∉ D, ∀ D', c.IsPrimeOver D' → J ≤ D' → ρ ∉ D' → c.ε a D' ≤ c.ε a D := fun J => by
    induction J using (wellFounded_gt (α := Ideal R)).induction with
    | _ J ih =>
    intro hNotMem
    have up : ∀ g ∉ J, ∃ ρ ∉ D, ∀ D', c.IsPrimeOver D' → J ≤ D' → g ∈ D' → ρ ∉ D' → c.ε a D' ≤ c.ε a D := fun g hg => by
      obtain ⟨ρ, h1, h2⟩ := ih (J ⊔ Ideal.span {g}) (lt_of_le_of_ne le_sup_left fun e => hg (by
        rw [e]; exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self g))) (hNotMem.trans le_sup_left)
      exact ⟨ρ, h1, fun D' a1 a2 a3 => h2 D' a1 (sup_le a2 ((Ideal.span_singleton_le_iff_mem _).2 a3))⟩
    by_cases hD : J ≤ D
    swap
    · obtain ⟨ρ, h1, h2⟩ := SetLike.not_le_iff_exists.1 hD
      exact ⟨ρ, h2, fun D' _ a2 a3 => absurd (a2 h1) a3⟩
    by_cases hp : J.IsPrime
    · obtain ⟨σ, h1, h2⟩ := c.locallyConstantOnPrimes a J hp hNotMem
      obtain ⟨ρ, h3, h4⟩ := up σ h1
      refine ⟨ρ, h3, fun D' a1 a2 a3 => ?_⟩
      by_cases hσ : σ ∈ D'
      · exact h4 D' a1 a2 hσ a3
      · exact (h2 D' a1.1 a2 hσ).le.trans (c.mono a J D hp h.1 hNotMem hD)
    · rcases Ideal.not_isPrime_iff.1 hp with e | ⟨x, hx, y, hy, hxy⟩
      · exact absurd (top_le_iff.1 (e ▸ hD)) h.1.ne_top
      obtain ⟨ρ, h1, h2⟩ := up x hx
      obtain ⟨σ, h3, h4⟩ := up y hy
      exact ⟨ρ * σ, fun e => (h.1.mem_or_mem e).elim h1 h3, fun D' a1 a2 a3 => (a1.1.mem_or_mem (a2 hxy)).elim
        (fun e => h2 D' a1 a2 e fun e' => a3 (D'.mul_mem_right _ e'))
        fun e => h4 D' a1 a2 e fun e' => a3 (D'.mul_mem_left _ e')⟩
  obtain ⟨ρ, h1, h2⟩ := H c.I le_rfl
  exact ⟨ρ, h1, fun D' a1 => h2 D' a1 a1.2⟩
theorem eq_of_comp_equiv_symm_eq (e : ℕ) (p : ℕ → Ideal R) (hp : ∀ u, c.IsPrimeOver (p u)) (hφ : ∀ u, c.Φ (p (u + 1)) = p u)
    (he : ∀ u, e ^ u ≤ c.ε u (p u)) :
    ∃ (Y : Ideal R) (b : ℕ), 0 < b ∧ c.IsPrimeOver Y ∧ c.Φ^[b] Y = Y ∧ e ^ b ≤ c.ε b Y ∧ Y ≤ p 1 := by
  classical
  obtain ⟨Y, b, h1, hb, h2, h3, h4⟩ := prime_chain_endomorphism_periodic c.φ p (fun u => (hp u).1) hφ
  have hY : c.IsPrimeOver Y := ⟨h1, fun g hg => by
    by_contra hn
    exact h3 ((h4 g hn).mono fun u hu => ⟨hu, (hp u).2 hg⟩)⟩
  have hper : c.Φ^[b] Y = Y :=
    (c.eq_of_le_of_dim_le3 hY (hY.ultrafilterProd b).1 (fun g hg => (c.mem_comap_iterate_iff b g Y).2 (h2 g hg)) (hY.ultrafilterProd b).2.ge).symm
  have hd : ∀ i u, c.Φ^[i] (p (u + i)) = p u := fun i u => by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply, ← add_assoc, hφ, ih]
  have hs : ∀ u, Y ≤ p (u + b) → Y ≤ p u := fun u h => by
    have := c.iterate_mono11 b h
    rwa [hper, hd] at this
  have hinf : ∀ n, ∃ u, Y ≤ p u ∧ n < u := fun n => Set.Infinite.exists_gt (fun h => h3 (IsNegligible.of_finite2 h)) n
  obtain ⟨u, hu, hu'⟩ := hinf 0
  obtain ⟨t, rfl⟩ : ∃ t, u = 1 + t := ⟨u - 1, by omega⟩
  refine ⟨c.Φ^[t] Y, b, hb, (hY.ultrafilterProd t).1, by rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hper],
    ?_, hd t 1 ▸ c.iterate_mono11 t hu⟩
  rw [c.degree_iterate_of_periodic hY hper]
  by_contra hlt
  obtain ⟨ρ, r1, r2⟩ := c.locallyConstantOnPrimes b Y h1 hY.2
  have hE := c.pos b Y h1 hY.2
  have hB := c.one_le_degreeBound hY
  have hW : 1 ≤ c.B ^ b := Nat.one_le_pow _ _ hB
  have he1 : 0 < e := Nat.pos_of_ne_zero fun h => hlt (by rw [h, zero_pow hb.ne']; exact Nat.zero_le _)
  set s := {u | Y ≤ p u ∧ ρ ∈ p u} with hs2
  have fin : ∀ n, (s ∩ Set.Iio n).Finite := fun n => (Set.finite_Iio n).inter_of_right _
  have mono : ∀ n n', n ≤ n' → s ∩ Set.Iio n ⊆ s ∩ Set.Iio n' := fun n n' h x hx => ⟨hx.1, lt_of_lt_of_le hx.2 h⟩
  have H : ∀ r k, Y ≤ p (r + k * b) → c.ε (r + k * b) (p (r + k * b)) ≤
      c.B ^ r * c.ε b Y ^ k * (c.B ^ b) ^ (s ∩ Set.Iio (r + k * b + 1)).ncard := fun r k => by
    induction k with
    | zero =>
      intro _
      simp only [zero_mul, add_zero, pow_zero, mul_one]
      exact (c.le r _ (hp r).1 (hp r).2).trans (Nat.le_mul_of_pos_right _ (pow_pos hW _))
    | succ k ih =>
      rw [add_mul, one_mul, ← add_assoc]
      intro hu
      have a1 := ih (hs _ hu)
      generalize r + k * b = v at *
      have a2 := c.add b v _ (hp (v + b)).1 (hp (v + b)).2
      rw [hd, add_comm b v] at a2
      rw [a2]
      by_cases hρ : ρ ∈ p (v + b)
      · have a3 : (s ∩ Set.Iio (v + 1)).ncard + 1 ≤ (s ∩ Set.Iio (v + b + 1)).ncard :=
          Set.ncard_lt_ncard ⟨mono _ _ (by omega), fun h => by
            have := (h (a := v + b) ⟨⟨hu, hρ⟩, Nat.lt_succ_self _⟩).2
            simp only [Set.mem_Iio] at this; omega⟩ (fin _)
        calc _ ≤ c.B ^ b * _ := Nat.mul_le_mul (c.le b _ (hp _).1 (hp _).2) a1
          _ = c.B ^ r * c.ε b Y ^ k * (c.B ^ b) ^ ((s ∩ Set.Iio (v + 1)).ncard + 1) := by ring
          _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hE (Nat.le_succ k)))
            (Nat.pow_le_pow_right hW a3)
      · calc _ ≤ c.ε b Y * _ := Nat.mul_le_mul (r2 _ (hp _).1 hu hρ).le a1
          _ = c.B ^ r * c.ε b Y ^ (k + 1) * (c.B ^ b) ^ (s ∩ Set.Iio (v + 1)).ncard := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW (Set.ncard_le_ncard (mono _ _ (by omega)) (fin _)))
  have hEpsPos : (0 : ℝ) < c.ε b Y := by exact_mod_cast hE
  have hW' : (0 : ℝ) < (c.B ^ b : ℕ) := by exact_mod_cast hW
  have hl : 0 < Real.log ((c.ε b Y + 1 : ℕ) : ℝ) - Real.log (c.ε b Y) :=
    sub_pos.2 (Real.log_lt_log hEpsPos (by push_cast; linarith))
  refine false_of_linear_bound_zeroDensity (h4 ρ r1) hl (K := (Real.log ((c.ε b Y + 1 : ℕ) : ℝ) - Real.log (c.ε b Y)) * (2 * b) +
    b * Real.log (c.B ^ b : ℕ)) (K' := b * Real.log (c.B ^ b : ℕ)) ?_
  filter_upwards [eventually_ge_atTop b] with n hn
  have ex : ∃ u, Y ≤ p u ∧ n ≤ u + b := by obtain ⟨u, a1, a2⟩ := hinf n; exact ⟨u, a1, by omega⟩
  have a1 := Nat.find_spec ex
  have a2 : Nat.find ex < n := by
    by_contra h
    obtain ⟨v, hFindEq⟩ : ∃ v, Nat.find ex = v + b := ⟨Nat.find ex - b, by omega⟩
    exact Nat.find_min ex (m := v) (by omega) ⟨hs v (hFindEq ▸ a1.1), by omega⟩
  generalize Nat.find ex = u at a1 a2
  have a3 := Nat.mod_add_div' u b
  have hModLt4 := Nat.mod_lt u hb
  generalize u % b = r at a3 hModLt4
  generalize u / b = k at a3
  subst a3
  have hPowLe62 : (c.ε b Y + 1) ^ k ≤ c.B ^ b * c.ε b Y ^ k * (c.B ^ b) ^ (s ∩ Set.Iio n).ncard :=
    calc _ ≤ (e ^ b) ^ k := Nat.pow_le_pow_left (not_le.1 hlt) k
      _ ≤ e ^ (r + k * b) := by rw [← pow_mul, mul_comm]; exact Nat.pow_le_pow_right he1 (Nat.le_add_left _ _)
      _ ≤ _ := (he _).trans (H r k a1.1)
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hB hModLt4.le))
        (Nat.pow_le_pow_right hW (Set.ncard_le_ncard (mono _ _ a2) (fin _)))
  generalize c.B ^ b = W at *
  have hDimEq18 : ((c.ε b Y + 1 : ℕ) : ℝ) ^ k ≤ W * (c.ε b Y : ℝ) ^ k * (W : ℝ) ^ (s ∩ Set.Iio n).ncard := by exact_mod_cast hPowLe62
  have a7 := Real.log_le_log (by positivity) hDimEq18
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_pow, Real.log_pow] at a7
  have hNLe : (n : ℝ) ≤ k * b + 2 * b := by exact_mod_cast (show n ≤ k * b + 2 * b by omega)
  have hMulLe := mul_le_mul_of_nonneg_left a7 (Nat.cast_nonneg (α := ℝ) b)
  have hMulLeL := mul_le_mul_of_nonneg_left hNLe hl.le
  linarith
theorem exists_ultralimit_prime_eventually_eq (U : Ultrafilter ℕ) (q : ℕ → Ideal R) (hq : ∀ N, c.IsPrimeOver (q N)) : ∃ p, c.IsPrimeOver p ∧
    (∀ g, g ∈ p ↔ ∀ᶠ N in U, g ∈ q N) ∧ (∀ᶠ N in U, p ≤ q N) ∧ ∀ a, ∀ᶠ N in U, c.ε a (q N) = c.ε a p := by
  let p : Ideal R :=
    { carrier := {g | ∀ᶠ N in U, g ∈ q N}
      add_mem' := fun h h' => (Eventually.and h h').mono fun N h => (q N).add_mem h.1 h.2
      zero_mem' := Eventually.of_forall fun N => (q N).zero_mem
      smul_mem' := fun r g h => Eventually.mono h fun N h => (q N).mul_mem_left r h }
  have hp : c.IsPrimeOver p := ⟨⟨fun h => ?_, fun {x y} h => Ultrafilter.eventually_or.1 (Eventually.mono h fun N h =>
    (hq N).1.mem_or_mem h)⟩, fun g hg => Eventually.of_forall fun N => (hq N).2 hg⟩
  · obtain ⟨s, hs⟩ := IsNoetherian.noetherian p
    have hle : ∀ᶠ N in U, p ≤ q N :=
      ((eventually_all_finset s).2 fun g hg => show g ∈ p from hs ▸ Submodule.subset_span hg).mono fun N h =>
        hs ▸ Submodule.span_le.2 h
    refine ⟨p, hp, fun _ => Iff.rfl, hle, fun a => ?_⟩
    obtain ⟨ρ, h1, h2⟩ := c.locallyConstantOnPrimes a p hp.1 hp.2
    filter_upwards [hle, Ultrafilter.eventually_not.2 h1] with N a1 a2 using h2 _ (hq N).1 a1 a2
  · obtain ⟨N, hN⟩ := Eventually.exists ((Ideal.eq_top_iff_one p).1 h)
    exact (hq N).1.ne_top ((Ideal.eq_top_iff_one _).2 hN)
theorem cut2 (e : ℕ) (he : 0 < e) (A : Set (Ideal R)) (hA : ∀ D ∈ A, ∀ l, c.ε l D = e ^ l)
    (h : ∀ C : ℕ, ∃ w j, c.IsPrimeOver w ∧ c.Φ^[j] w ∈ A ∧ C * e ^ j < c.ε j w) (N : ℕ) :
    ∃ w i j, c.IsPrimeOver w ∧ N ≤ i ∧ i ≤ j ∧ c.Φ^[j] w ∈ A ∧ (∀ t < j, c.Φ^[t] w ∉ A) ∧
      ∀ u ≤ i, e ^ u ≤ c.ε u (c.Φ^[i - u] w) := by
  classical
  obtain ⟨w, j, hw, h1, h2⟩ := h (c.B ^ N)
  have ex : ∃ j, c.Φ^[j] w ∈ A := ⟨j, h1⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.find_min' ex h1)
  have b1 := Nat.find_spec ex
  have b2 : ∀ t < Nat.find ex, _ := fun t => Nat.find_min ex
  generalize Nat.find ex = j at *
  rw [c.add _ _ w hw.1 hw.2, hA _ b1, pow_add, ← mul_assoc] at h2
  have h3 := lt_of_mul_lt_mul_right h2 (Nat.zero_le _)
  obtain ⟨i, hi, hm⟩ := (Finset.range (j + 1)).exists_max_image (fun i => c.ε i w * e ^ (j - i)) ⟨0, by simp⟩
  simp only [Finset.mem_range, Nat.lt_succ_iff] at hi hm
  refine ⟨w, i, j, hw, ?_, hi, b1, b2, fun u hu => ?_⟩
  · have a1 := hm j le_rfl
    rw [Nat.sub_self, pow_zero, mul_one] at a1
    have a2 := (h3.trans_le a1).trans_le (Nat.mul_le_mul (c.le i w hw.1 hw.2) (Nat.pow_le_pow_right he (Nat.sub_le j i)))
    by_contra hn
    exact absurd (lt_of_mul_lt_mul_right a2 (Nat.zero_le _))
      (not_lt.2 (Nat.pow_le_pow_right (c.one_le_degreeBound hw) (by omega)))
  · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' hu
    have a1 := hm v (by omega)
    rw [c.add _ _ w hw.1 hw.2, show j - v = u + (j - (v + u)) by omega, pow_add, ← mul_assoc] at a1
    rw [Nat.add_sub_cancel]
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_right a1 (pow_pos he _)) (c.pos v w hw.1 hw.2)
theorem le_and_epsilon_eq_pow_of_periodic {z Y : Ideal R} (hz : c.IsPrimeOver z) (hz' : c.Φ z = z) (hY : c.IsPrimeOver Y) {b t : ℕ} (hb : 0 < b) (hY' : c.Φ^[b] Y = Y)
    (ht : c.Φ^[t] Y ≤ z) (he : c.ε 1 z ^ b ≤ c.ε b Y) : Y ≤ z ∧ ∀ l, c.ε l Y = c.ε 1 z ^ l := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hb
  have hle : Y ≤ z := by
    have := (c.iterate_le_and_degree_le_of_fixed hz hz' (hY.ultrafilterProd t).1 ht (b * t) 0).1
    rwa [← Function.iterate_add_apply, show b * t + t = (Nat.succ 0 + b) * t by simp [add_mul, add_comm],
      Function.iterate_mul, Function.iterate_fixed hY'] at this
  refine ⟨hle, fun l => ?_⟩
  induction l with
  | zero => exact c.zero Y hY.1 hY.2
  | succ l ih =>
    rw [c.add l 1 Y hY.1 hY.2, ih, pow_succ]
    congr 1
    refine le_antisymm (by simpa using (c.iterate_le_and_degree_le_of_fixed hz hz' hY hle l 1).2) ?_
    have a := (hY.ultrafilterProd l).1
    rw [← c.degree_iterate_of_periodic hY hY' l, c.add _ _ _ a.1 a.2, ← Function.iterate_add_apply, pow_add, pow_one] at he
    exact Nat.le_of_mul_le_mul_right (he.trans (Nat.mul_le_mul_left _ (c.iterate_le_and_degree_le_of_fixed hz hz' hY hle _ b).2))
      (pow_pos (c.pos 1 z hz.1 hz.2) _)
theorem max {z : Ideal R} (hz : c.IsPrimeOver z) (hz' : c.Φ z = z) : ∃ (Z : Ideal R) (C : ℕ), c.IsPrimeOver Z ∧ Z ≤ z ∧
    (∀ l, c.ε l Z = c.ε 1 z ^ l) ∧ ∀ w j j', c.IsPrimeOver w → c.Φ^[j] w = c.Φ^[j'] Z → c.ε j w ≤ C * c.ε 1 z ^ j := by
  have he := c.pos 1 z hz.1 hz.2
  let T := {D | c.IsPrimeOver D ∧ D ≤ z ∧ ∀ l, c.ε l D = c.ε 1 z ^ l}
  obtain ⟨_, ⟨Z, hZMem, rfl⟩, hm⟩ := Set.exists_max_image (c.dim '' T) id ((Set.finite_Iic c.N).subset (by
    rintro _ ⟨D, h, rfl⟩; exact c.dim_le D h.1.1 h.1.2)) ⟨_, z, ⟨hz, le_rfl, c.epsilon_eq_pow_of_fixed hz hz'⟩, rfl⟩
  have hA : ∀ j, c.Φ^[j] Z ∈ T ∧ c.dim (c.Φ^[j] Z) = c.dim Z := fun j =>
    ⟨⟨(hZMem.1.ultrafilterProd j).1, (c.iterate_le_and_degree_le_of_fixed hz hz' hZMem.1 hZMem.2.1 j 0).1, fun l => by
      have := c.add j l Z hZMem.1.1 hZMem.1.2
      rw [hZMem.2.2, hZMem.2.2, pow_add] at this
      exact (Nat.eq_of_mul_eq_mul_left (pow_pos he _) this).symm⟩, (hZMem.1.ultrafilterProd j).2⟩
  by_contra hn
  choose w i j h1 h2 h3 h4 h5 hBLe14 using c.cut2 _ he {D | D ∈ T ∧ c.dim D = c.dim Z} (fun D h => h.1.2.2) fun C => by
    by_contra h
    refine hn ⟨Z, C, hZMem.1, hZMem.2.1, hZMem.2.2, fun w j j' a1 a2 => not_lt.1 fun a3 => h ⟨w, j, a1, ?_, a3⟩⟩
    rw [a2]; exact hA j'
  choose p p1 p2 dyadic_theta_dependence_of_components hLinRel using fun u => c.exists_ultralimit_prime_eventually_eq (hyperfilter ℕ) (fun N => c.Φ^[i N - u] (w N)) fun N => ((h1 N).ultrafilterProd _).1
  have hle : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite
  have hEventuallyLe : ∀ u, ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), u ≤ i N := fun u =>
    Eventually.mono (hle (eventually_ge_atTop u)) fun N h => le_trans h (h2 N)
  obtain ⟨Y, b, b1, b2, hIndexCard, hCostLe, hTagSpec⟩ := c.eq_of_comp_equiv_symm_eq (c.ε 1 z) p p1 (fun u => Ideal.ext fun g => by
      rw [Ideal.mem_comap, p2, p2]
      refine eventually_congr ((hEventuallyLe (u + 1)).mono fun N h => ?_)
      rw [show i N - u = i N - (u + 1) + 1 by omega, Function.iterate_succ_apply']
      rfl) fun u => by
    obtain ⟨N, a1, a2⟩ := ((hEventuallyLe u).and (hLinRel u u)).exists
    exact a2 ▸ hBLe14 N u a1
  obtain ⟨N, a1, a2⟩ := ((hEventuallyLe 1).and (dyadic_theta_dependence_of_components 1)).exists
  have a3 := hTagSpec.trans a2
  have a0 := h3 N
  have hModLt4 := c.iterate_mono11 (j N - i N + 1) a3
  rw [← Function.iterate_add_apply, show j N - i N + 1 + (i N - 1) = j N by omega] at hModLt4
  have hPowLe62 : Y ∈ T := ⟨b2, c.le_and_epsilon_eq_pow_of_periodic hz hz' b2 b1 hIndexCard (hModLt4.trans (h4 N).1.2.1) hCostLe⟩
  have hDimEq18 : c.dim (c.Φ^[i N - 1] (w N)) = c.dim Z := ((h1 N).ultrafilterProd _).2.trans (((h1 N).ultrafilterProd _).2.symm.trans (h4 N).2)
  have a7 := c.eq_of_le_of_dim_le3 b2 ((h1 N).ultrafilterProd _).1 a3 (hDimEq18 ▸ hm _ ⟨Y, hPowLe62, rfl⟩)
  exact h5 N (i N - 1) (by omega) ⟨a7 ▸ hPowLe62, hDimEq18⟩
theorem exists_mul_epsilon_lt_pow {z Y : Ideal R} (hz : c.IsPrimeOver z) (hz' : c.Φ z = z) (hY : c.IsPrimeOver Y) (hle : Y ≤ z)
    (h : ∀ j, ∃ i, c.ε i (c.Φ^[j] Y) < c.ε i z) (C : ℕ) : ∃ N, C * c.ε N Y < c.ε 1 z ^ N := by
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le' (c.pos 1 z hz.1 hz.2)
  have h1 : ∀ i j, c.ε i (c.Φ^[j] Y) < c.ε 1 z ^ i → c.ε i (c.Φ^[j] Y) * (e + 1) ≤ c.ε 1 z ^ i * e := fun i j => by
    have a := (hY.ultrafilterProd j).1
    induction i with
    | zero => rw [c.zero _ a.1 a.2]; simp
    | succ i ih =>
      have a1 := (c.iterate_le_and_degree_le_of_fixed hz hz' hY hle (i + j) 1).2
      have a2 := (c.iterate_le_and_degree_le_of_fixed hz hz' hY hle j i).2
      rw [c.add i 1 _ a.1 a.2, ← Function.iterate_add_apply, pow_succ]
      rw [pow_one] at a1
      intro a3
      rcases a2.lt_or_eq with hModLt4 | hModLt4
      · calc _ = c.ε i (c.Φ^[j] Y) * (e + 1) * c.ε 1 (c.Φ^[i + j] Y) := by ring
          _ ≤ _ := Nat.mul_le_mul (ih hModLt4) a1
          _ = _ := by ring
      · rw [hModLt4] at a3 ⊢
        have hPowLe62 := lt_of_mul_lt_mul_left a3 (Nat.zero_le _)
        rw [mul_right_comm]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ he.ge) (by omega)
  have h2 : ∀ r, ∃ N, c.ε N Y * (e + 1) ^ r ≤ c.ε 1 z ^ N * e ^ r := fun r => by
    induction r with
    | zero => exact ⟨0, by simpa using (c.zero Y hY.1 hY.2).le⟩
    | succ r ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨i, hi⟩ := h N
      rw [c.epsilon_eq_pow_of_fixed hz hz'] at hi
      refine ⟨N + i, ?_⟩
      rw [c.add N i Y hY.1 hY.2]
      calc _ = c.ε N Y * (e + 1) ^ r * (c.ε i (c.Φ^[N] Y) * (e + 1)) := by ring
        _ ≤ _ := Nat.mul_le_mul hN (h1 i N hi)
        _ = _ := by ring
  have h3 : ∀ r, (r + 1) * e ^ r < (e + 1) ^ (r + 1) + 1 ∧ True := fun r => ⟨by
    induction r with
    | zero => simp
    | succ r ih =>
      have := Nat.pow_le_pow_left (Nat.le_succ e) (r + 1)
      have := Nat.mul_le_mul_right e (Nat.lt_succ_iff.1 ih)
      rw [pow_succ (e + 1) (r + 1), pow_succ e r] at *
      nlinarith, trivial⟩
  obtain ⟨N, hN⟩ := h2 (C * (e + 1) + 1)
  refine ⟨N, not_le.1 fun hn => ?_⟩
  have a1 := Nat.le_of_mul_le_mul_left ((hN.trans (Nat.mul_le_mul_right _ hn)).trans_eq (by
    rw [mul_comm C, mul_assoc])) (c.pos N Y hY.1 hY.2)
  have a2 := Nat.lt_succ_iff.1 (h3 (C * (e + 1))).1
  have a3 : 0 < (e + 1) ^ (C * (e + 1) + 1) := by positivity
  rw [pow_succ e] at a1
  generalize e ^ (C * (e + 1)) = x at *
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp at a1
  · nlinarith

end BoundContext.PrimeIdealDynamics
