/- Reading edition
Studies points first reaching β after exactly i steps of a surjective self-map outside β's
orbit, showing such sets roughly double each level and produce arbitrarily many points.
-/

module
public import P.Consequences.P.ProjectiveOrbitPrimitivePrimeReductions

@[expose] public section

namespace ArithmeticResults.HomogeneousMap

open FirstHitGrowth

variable {P : Type} {Φ : P → P} {β : P}

private theorem firstHit_succ_of_image {i : ℕ} {x : P} (h : FirstHitOutsideOrbit Φ β i (Φ x)) :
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

private theorem index_unique {i j : ℕ} {p : P} (hi : FirstHitOutsideOrbit Φ β i p)
    (hj : FirstHitOutsideOrbit Φ β j p) : i = j := by
  by_contra h
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact hj.2.1 i h hi.1
  · exact hi.2.1 j h hj.1

private theorem exists_firstHit_of_reaches {x : P} {n : ℕ} (hn : Φ^[n] x = β)
    (hx : ∀ k, Φ^[k] β ≠ x) : ∃ i ≤ n, FirstHitOutsideOrbit Φ β i x := by
  classical
  have hex : ∃ n, Φ^[n] x = β := ⟨n, hn⟩
  exact ⟨Nat.find hex, Nat.find_min' hex hn, Nat.find_spec hex, fun s hs => Nat.find_min hex hs,
    hx⟩

private theorem exists_offOrbit_preimage {k a : ℕ} (hper : Φ^[k + 1] β = β)
    (h : ¬ HasAtMostOnePreimage Φ (Φ^[a] β)) : ∃ x, Φ x = Φ^[a] β ∧ ∀ c, Φ^[c] β ≠ x := by
  have back : ∀ c, Φ^[k] (Φ^[c + 1] β) = Φ^[c] β := by
    intro c
    rw [← Function.iterate_add_apply, show k + (c + 1) = c + (k + 1) by omega,
      Function.iterate_add_apply, hper]
  simp only [HasAtMostOnePreimage, not_forall] at h
  obtain ⟨x, x', hx, hx', hNonzero⟩ := h
  by_contra H
  push Not at H
  obtain ⟨b, rfl⟩ := H x hx
  obtain ⟨c, rfl⟩ := H x' hx'
  rw [← Function.iterate_succ_apply' Φ b] at hx
  rw [← Function.iterate_succ_apply' Φ c] at hx'
  exact hNonzero (by rw [← back b, ← back c, hx, hx'])

private theorem exists_firstHit_of_not_unique {k a j : ℕ} (hper : Φ^[k + 1] β = β)
    (hj : Φ^[j] (Φ^[a] β) = β) (h : ¬ HasAtMostOnePreimage Φ (Φ^[a] β)) :
    ∃ i ≤ j + 1, ∃ p, FirstHitOutsideOrbit Φ β i p := by
  obtain ⟨x, hx, hoff⟩ := exists_offOrbit_preimage hper h
  obtain ⟨i, hi, hp⟩ := exists_firstHit_of_reaches
    (by rw [Function.iterate_succ_apply, hx, hj] : Φ^[j + 1] x = β) hoff
  exact ⟨i, hi, x, hp⟩

private theorem exists_firstHit_le_three (hsurj : Function.Surjective Φ)
    (hIter6 : ∀ y₁ y₂ y₃, HasAtMostOnePreimage Φ y₁ → HasAtMostOnePreimage Φ y₂ → HasAtMostOnePreimage Φ y₃ → y₁ ≠ y₂ →
      y₁ ≠ y₃ → y₂ ≠ y₃ → False)
    (hDistinctSecondPreimage : ∃ γ, Φ^[2] γ = β ∧ γ ≠ β) : ∃ i ≤ 3, ∃ p, FirstHitOutsideOrbit Φ β i p := by
  by_cases hp : ∃ k, Φ^[k + 1] β = β
  swap
  · push Not at hp
    obtain ⟨x, hx⟩ := hsurj β
    obtain ⟨i, hi, hxi⟩ := exists_firstHit_of_reaches (n := 1) hx
      fun c hc => hp c (by rw [Function.iterate_succ_apply', hc, hx])
    exact ⟨i, by omega, x, hxi⟩
  obtain ⟨k, hper⟩ := hp
  by_contra H
  have one : ∀ a j, j ≤ 2 → Φ^[j] (Φ^[a] β) = β → HasAtMostOnePreimage Φ (Φ^[a] β) := by
    intro a j hj hβ
    by_contra h
    obtain ⟨i, hi, p, hp⟩ := exists_firstHit_of_not_unique hper hβ h
    exact H ⟨i, by omega, p, hp⟩
  by_cases h2 : Φ^[2] β = β
  · obtain ⟨γ, hγ, hNonzero⟩ := hDistinctSecondPreimage
    have hγ' : Φ γ = Φ β := one 0 0 (by norm_num) rfl (Φ γ) (Φ β) hγ h2
    exact hNonzero (one 1 1 (by norm_num) h2 γ β hγ' rfl)
  have hNextIterateEqBeta : Φ^[1] (Φ^[k] β) = β := by
    rwa [← Function.iterate_add_apply, add_comm]
  have hz2 : Φ^[2] (Φ^[k + k] β) = β := by
    rw [← Function.iterate_add_apply, show 2 + (k + k) = (k + 1) + (k + 1) by omega,
      Function.iterate_add_apply, hper, hper]
  have hZeroIterateNeK : Φ^[0] β ≠ Φ^[k] β := fun h =>
    h2 (Function.iterate_fixed (by rw [← h] at hNextIterateEqBeta; exact hNextIterateEqBeta) 2)
  have hZeroIterateNeDoubleK : Φ^[0] β ≠ Φ^[k + k] β := fun h => h2 (by rw [← h] at hz2; exact hz2)
  have h12 : Φ^[k] β ≠ Φ^[k + k] β := by
    intro h
    have e : Φ^[1] (Φ^[k + k] β) = Φ^[k] β := by
      rw [← Function.iterate_add_apply, show 1 + (k + k) = k + (k + 1) by omega,
        Function.iterate_add_apply, hper]
    rw [← h, hNextIterateEqBeta] at e
    exact hZeroIterateNeK e
  exact hIter6 _ _ _ (one 0 0 (by norm_num) rfl) (one k 1 (by norm_num) hNextIterateEqBeta)
    (one (k + k) 2 le_rfl hz2) hZeroIterateNeK hZeroIterateNeDoubleK h12

private theorem firstHit_set_grows (hsurj : Function.Surjective Φ) {i : ℕ} (S : Finset P)
    (hS : ∀ p ∈ S, FirstHitOutsideOrbit Φ β i p) :
    ∃ S' : Finset P, (∀ p ∈ S', FirstHitOutsideOrbit Φ β (i + 1) p) ∧ S.card ≤ S'.card ∧
      ((∀ p ∈ S, ¬ HasAtMostOnePreimage Φ p) → 2 * S.card ≤ S'.card) := by
  classical
  have : ∀ y, ∃ a b, Φ a = y ∧ Φ b = y ∧ (¬ HasAtMostOnePreimage Φ y → a ≠ b) := by
    intro y
    by_cases h : HasAtMostOnePreimage Φ y
    · obtain ⟨a, ha⟩ := hsurj y
      exact ⟨a, a, ha, ha, fun h' => (h' h).elim⟩
    · simp only [HasAtMostOnePreimage, not_forall] at h
      obtain ⟨a, b, ha, hb, hab⟩ := h
      exact ⟨a, b, ha, hb, fun _ => hab⟩
  choose a b hab using this
  have hPairMapsToY : ∀ y, ∀ x ∈ ({a y, b y} : Finset P), Φ x = y := by
    intro y x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    exacts [(hab y).1, (hab y).2.1]
  refine ⟨S.biUnion fun y => {a y, b y}, ?_, ?_, fun h => ?_⟩
  · intro p hp
    obtain ⟨y, hy, hp⟩ := Finset.mem_biUnion.1 hp
    exact firstHit_succ_of_image (by rw [hPairMapsToY y p hp]; exact hS y hy)
  · have hsub : S ⊆ (S.biUnion fun y => {a y, b y}).image Φ := fun y hy =>
      Finset.mem_image.2 ⟨a y, Finset.mem_biUnion.2 ⟨y, hy, by simp⟩, (hab y).1⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  · rw [Finset.card_biUnion,
      Finset.sum_congr rfl fun y hy => Finset.card_pair ((hab y).2.2 (h y hy)),
      Finset.sum_const, smul_eq_mul, mul_comm]
    intro y _ y' _ hNonzero
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    exact hNonzero ((hPairMapsToY y x hx).symm.trans (hPairMapsToY y' x hx'))

theorem many_firstHit_points : LargePreimageLevelExists := by
  intro P Φ β hsurj hIter6 hDistinctSecondPreimage D
  classical
  obtain ⟨i₀, hi₀, p, hp⟩ := exists_firstHit_le_three hsurj hIter6 hDistinctSecondPreimage
  let hasSpecialFirstHit : ℕ → Prop := fun j => ∃ q, FirstHitOutsideOrbit Φ β (i₀ + j) q ∧ HasAtMostOnePreimage Φ q
  have hExistsFirstHitSet : ∀ k, ∃ S : Finset P, (∀ q ∈ S, FirstHitOutsideOrbit Φ β (i₀ + k) q) ∧ 1 ≤ S.card ∧
      k + 1 ≤ S.card + ((Finset.range k).filter hasSpecialFirstHit).card := by
    intro k
    induction k with
    | zero => exact ⟨{p}, by simpa using hp, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨S, hS, h1, hc⟩ := ih
      obtain ⟨S', hS', hle, h2⟩ := firstHit_set_grows hsurj S hS
      refine ⟨S', hS', h1.trans hle, ?_⟩
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hb : hasSpecialFirstHit k
      · simp only [hb, ↓reduceIte]
        rw [Finset.card_insert_of_notMem (by simp)]
        omega
      · simp only [hb, ↓reduceIte]
        have := h2 fun q hq h => hb ⟨q, hS q hq, h⟩
        omega
  have hFilterCardLeTwo : ((Finset.range (D + 1)).filter hasSpecialFirstHit).card ≤ 2 := by
    by_contra H
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1
      (by omega : 2 < ((Finset.range (D + 1)).filter hasSpecialFirstHit).card)
    obtain ⟨pointA, hqa, hPointAProperty⟩ := (Finset.mem_filter.1 ha).2
    obtain ⟨pointB, hqb, ub⟩ := (Finset.mem_filter.1 hb).2
    obtain ⟨qc, hqc, hPointCProperty⟩ := (Finset.mem_filter.1 hc).2
    refine hIter6 pointA pointB qc hPointAProperty ub hPointCProperty ?_ ?_ ?_ <;> rintro rfl
    · have := index_unique hqa hqb
      omega
    · have := index_unique hqa hqc
      omega
    · have := index_unique hqb hqc
      omega
  obtain ⟨S, hS, -, hc⟩ := hExistsFirstHitSet (D + 1)
  exact ⟨i₀ + (D + 1), by omega, S, hS, by omega⟩

end ArithmeticResults.HomogeneousMap
