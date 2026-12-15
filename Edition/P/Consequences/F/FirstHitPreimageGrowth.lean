/- Reading edition
Proves that a surjection with at most two points having unique preimages and a distinct
second preimage of the target admits arbitrarily large finite first-hit levels outside its
forward orbit.
-/

module
public import P.Consequences.P.ProjectiveDynamicsAndPrimitiveDivisors

@[expose] public section

namespace ArithmeticResults.FirstHitGrowth

variable {P : Type} (Φ : P → P) (β : P)

def HasAtMostOnePreimage (y : P) : Prop := ∀ x x', Φ x = y → Φ x' = y → x = x'

def FirstHitOutsideOrbit (i : ℕ) (p : P) : Prop :=
  Φ^[i] p = β ∧ (∀ s < i, Φ^[s] p ≠ β) ∧ ∀ k, Φ^[k] β ≠ p

variable {Φ β}

private theorem succ_of_apply {i : ℕ} {x : P} (h : FirstHitOutsideOrbit Φ β i (Φ x)) :
    FirstHitOutsideOrbit Φ β (i + 1) x := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rwa [Function.iterate_succ_apply], fun s hs => ?_, fun k hk => h3 (k + 1) ?_⟩
  · cases s with
    | zero =>
      intro hx
      exact h3 1 (by simp [← hx])
    | succ s =>
      rw [Function.iterate_succ_apply]
      exact h2 s (by omega)
  · rw [Function.iterate_succ_apply', hk]

private theorem FirstHitOutsideOrbit.index_unique2 {i j : ℕ} {p : P} (hi : FirstHitOutsideOrbit Φ β i p)
    (hj : FirstHitOutsideOrbit Φ β j p) : i = j := by
  by_contra h
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact hj.2.1 i h hi.1
  · exact hi.2.1 j h hj.1

private theorem exists_first_hit_outside_orbit (hsurj : Function.Surjective Φ)
    (hIter6 : ∀ y₁ y₂ y₃, HasAtMostOnePreimage Φ y₁ → HasAtMostOnePreimage Φ y₂ → HasAtMostOnePreimage Φ y₃ → y₁ ≠ y₂ →
      y₁ ≠ y₃ → y₂ ≠ y₃ → False)
    (hDistinctSecondPreimage : ∃ γ, Φ^[2] γ = β ∧ γ ≠ β) : ∃ i p, FirstHitOutsideOrbit Φ β i p := by
  classical
  by_contra H
  push Not at H
  have hIterReturn : ∀ n z, Φ^[n] z = β → ∃ k, Φ^[k] β = z := by
    intro n z hz
    by_contra hk
    push Not at hk
    have hex : ∃ n, Φ^[n] z = β := ⟨n, hz⟩
    exact H (Nat.find hex) z ⟨Nat.find_spec hex, fun s hs => Nat.find_min hex hs, hk⟩
  obtain ⟨w, hw⟩ := hsurj β
  obtain ⟨k, hk⟩ := hIterReturn 1 w (by simpa using hw)
  have hper : Function.IsPeriodicPt Φ (k + 1) β := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ_apply', hk, hw]
  have hinj : ∀ a b, Φ^[a + 1] β = Φ^[b + 1] β → Φ^[a] β = Φ^[b] β := by
    intro a b h
    have e : ∀ c, Φ^[k] (Φ^[c + 1] β) = Φ^[c] β := by
      intro c
      rw [← Function.iterate_add_apply, show k + (c + 1) = c + (k + 1) by omega,
        Function.iterate_add_apply, hper.eq]
    rw [← e a, ← e b, h]
  have hIterProp : ∀ a, HasAtMostOnePreimage Φ (Φ^[a] β) := by
    intro a
    have forwardClosure : ∀ y, Φ y = Φ^[a] β → ∃ c, Φ^[c] β = y := by
      intro y hy
      refine hIterReturn ((k + 1) * (a + 1) - a + 1) y ?_
      rw [Function.iterate_succ_apply, hy, ← Function.iterate_add_apply,
        Nat.sub_add_cancel (show a ≤ (k + 1) * (a + 1) by nlinarith)]
      exact (hper.mul_const (a + 1)).eq
    intro x x' hx hx'
    obtain ⟨c, rfl⟩ := forwardClosure x hx
    obtain ⟨c', rfl⟩ := forwardClosure x' hx'
    apply hinj
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hx, hx']
  have h2 : Φ^[2] β = β := by
    by_contra h2
    have hNotFixed : Φ^[0] β ≠ Φ^[1] β := fun h => h2 (by
      rw [show 2 = 1 + 1 from rfl, Function.iterate_succ_apply', ← h]; simpa using h.symm)
    refine hIter6 _ _ _ (hIterProp 0) (hIterProp 1) (hIterProp 2) hNotFixed (fun h => h2 h.symm) fun h => hNotFixed ?_
    exact hinj 0 1 h
  obtain ⟨γ, hγ, hNonzero⟩ := hDistinctSecondPreimage
  have h1 : Φ γ = Φ β := hIterProp 0 _ _ (by simpa using hγ) (by simpa using h2)
  exact hNonzero (hIterProp 1 _ _ h1 rfl)

private theorem eventually_multiple_preimages
    (hIter6 : ∀ y₁ y₂ y₃, HasAtMostOnePreimage Φ y₁ → HasAtMostOnePreimage Φ y₂ → HasAtMostOnePreimage Φ y₃ → y₁ ≠ y₂ →
      y₁ ≠ y₃ → y₂ ≠ y₃ → False) :
    ∃ N, ∀ i ≥ N, ∀ p, FirstHitOutsideOrbit Φ β i p → ¬ HasAtMostOnePreimage Φ p := by
  by_contra H
  push Not at H
  obtain ⟨i₁, -, p₁, hp₁, hu₁⟩ := H 0
  obtain ⟨i₂, hi₂, p₂, hp₂, hu₂⟩ := H (i₁ + 1)
  obtain ⟨i₃, hi₃, p₃, hp₃, hu₃⟩ := H (i₂ + 1)
  refine hIter6 p₁ p₂ p₃ hu₁ hu₂ hu₃ ?_ ?_ ?_ <;> rintro rfl
  · have := hp₁.index_unique2 hp₂; omega
  · have := hp₁.index_unique2 hp₃; omega
  · have := hp₂.index_unique2 hp₃; omega

private theorem exists_double_card_next_level {i : ℕ} (hi : ∀ p, FirstHitOutsideOrbit Φ β i p → ¬ HasAtMostOnePreimage Φ p)
    (S : Finset P) (hS : ∀ p ∈ S, FirstHitOutsideOrbit Φ β i p) :
    ∃ S' : Finset P, (∀ p ∈ S', FirstHitOutsideOrbit Φ β (i + 1) p) ∧ 2 * S.card ≤ S'.card := by
  classical
  have : ∀ y ∈ S, ∃ a b, Φ a = y ∧ Φ b = y ∧ a ≠ b := by
    intro y hy
    have := hi y (hS y hy)
    simp only [HasAtMostOnePreimage, not_forall] at this
    obtain ⟨a, b, ha, hb, hab⟩ := this
    exact ⟨a, b, ha, hb, hab⟩
  choose! a b hab using this
  have hPreimages : ∀ y ∈ S, ∀ x ∈ ({a y, b y} : Finset P), Φ x = y := by
    intro y hy x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    exacts [(hab y hy).1, (hab y hy).2.1]
  refine ⟨S.biUnion fun y => {a y, b y}, ?_, ?_⟩
  · intro p hp
    obtain ⟨y, hy, hp⟩ := Finset.mem_biUnion.1 hp
    exact succ_of_apply (by rw [hPreimages y hy p hp]; exact hS y hy)
  · rw [Finset.card_biUnion, Finset.sum_congr rfl fun y hy => Finset.card_pair (hab y hy).2.2,
      Finset.sum_const, smul_eq_mul, mul_comm]
    intro y hy y' hy' hNonzero
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    exact hNonzero ((hPreimages y hy x hx).symm.trans (hPreimages y' hy' x hx'))

theorem exists_large_first_hit_level (hsurj : Function.Surjective Φ)
    (hIter6 : ∀ y₁ y₂ y₃, HasAtMostOnePreimage Φ y₁ → HasAtMostOnePreimage Φ y₂ → HasAtMostOnePreimage Φ y₃ → y₁ ≠ y₂ →
      y₁ ≠ y₃ → y₂ ≠ y₃ → False)
    (hDistinctSecondPreimage : ∃ γ, Φ^[2] γ = β ∧ γ ≠ β) (D : ℕ) :
    ∃ i, ∃ S : Finset P, (∀ p ∈ S, FirstHitOutsideOrbit Φ β i p) ∧ D ≤ S.card := by
  obtain ⟨i₀, z, hz⟩ := exists_first_hit_outside_orbit hsurj hIter6 hDistinctSecondPreimage
  obtain ⟨N, hN⟩ := eventually_multiple_preimages (β := β) hIter6
  have hNonzero : ∀ j, ∃ p, FirstHitOutsideOrbit Φ β (i₀ + j) p := by
    intro j
    induction j with
    | zero => exact ⟨z, hz⟩
    | succ j ih =>
      obtain ⟨p, hp⟩ := ih
      obtain ⟨x, rfl⟩ := hsurj p
      exact ⟨x, succ_of_apply hp⟩
  obtain ⟨p, hp⟩ := hNonzero N
  have hExistsSets : ∀ k, ∃ S : Finset P, (∀ q ∈ S, FirstHitOutsideOrbit Φ β (i₀ + N + k) q) ∧
      2 ^ k ≤ S.card := by
    intro k
    induction k with
    | zero => exact ⟨{p}, by simpa using hp, by simp⟩
    | succ k ih =>
      obtain ⟨S, hS, hc⟩ := ih
      obtain ⟨S', hS', hc'⟩ := exists_double_card_next_level (hN _ (by omega)) S hS
      exact ⟨S', hS', by rw [pow_succ]; omega⟩
  obtain ⟨S, hS, hc⟩ := hExistsSets D
  exact ⟨_, S, hS, Nat.lt_two_pow_self.le.trans hc⟩

end ArithmeticResults.FirstHitGrowth
