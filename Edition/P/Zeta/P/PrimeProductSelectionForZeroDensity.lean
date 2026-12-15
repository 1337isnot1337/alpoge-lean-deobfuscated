/- Reading edition
Defines partial products of a prime sequence and filtered sets of indices, proves their
monotonicity and log growth, then builds a growing prime selection that eventually
excludes every index from a finite set.
-/

module
public import P.Zeta.P.ProfileFramesAndLiftedInputs

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

namespace PrimeSelection

variable {m : ℕ}

def pp (Q : Fin m → Nat.Primes) (j : ℕ) : ℕ :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < j), (Q i : ℕ)

theorem prod_filter_lt_eq_pp (Q : Fin m → Nat.Primes) (j : Fin m) :
    ∏ i ∈ Finset.univ.filter (· < j), (Q i : ℕ) = pp Q j := by
  unfold pp
  congr 1

theorem pp_pos (Q : Fin m → Nat.Primes) (j : ℕ) : 0 < pp Q j :=
  Finset.prod_pos fun i _ => (Q i).2.pos

theorem pp_mono (Q : Fin m → Nat.Primes) {i j : ℕ} (h : i ≤ j) : pp Q i ≤ pp Q j := by
  unfold pp
  apply Finset.prod_le_prod_of_subset_of_one_le
  · intro k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro k _ _
    exact (Q k).2.one_lt.le

theorem pp_succ (Q : Fin m → Nat.Primes) {j : ℕ} (hj : j < m) :
    pp Q (j + 1) = pp Q j * (Q ⟨j, hj⟩ : ℕ) := by
  unfold pp
  have h := Finset.prod_insert (f := fun i : Fin m => (Q i : ℕ))
    (s := Finset.univ.filter (fun i : Fin m => (i : ℕ) < j)) (a := ⟨j, hj⟩) (by simp)
  rw [mul_comm, ← h]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

theorem pp_eq_prod_univ (Q : Fin m → Nat.Primes) : pp Q m = ∏ i, (Q i : ℕ) := by
  unfold pp
  congr 1
  ext i
  simp

theorem pp_snoc_of_le (Q : Fin m → Nat.Primes) (P : Nat.Primes) {j : ℕ} (hj : j ≤ m) :
    pp (Fin.snoc (α := fun _ => Nat.Primes) Q P) j = pp Q j := by
  have hj' : ¬ m < j := not_lt.2 hj
  simp only [pp, Finset.prod_filter, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.val_castSucc,
    Fin.val_last, hj', ↓reduceIte, mul_one]

theorem nat_le_log_pp (Q : Fin m → Nat.Primes) (hQ : ∀ i, 1 ≤ Real.log ((Q i : ℕ) : ℝ)) :
    ∀ j ≤ m, (j : ℝ) ≤ Real.log (pp Q j) := by
  intro j
  induction j with
  | zero => intro _; simp [pp]
  | succ j ih =>
    intro hj
    have hlt : j < m := hj
    rw [pp_succ Q hlt, Nat.cast_mul, Real.log_mul (by exact_mod_cast (pp_pos Q j).ne')
      (by exact_mod_cast (Q ⟨j, hlt⟩).2.pos.ne'), Nat.cast_succ]
    linarith [ih hlt.le, hQ ⟨j, hlt⟩]

theorem mem_primesBetween_bounds {x y : ℝ} (hy : 0 ≤ y) {P : Nat.Primes} (h : P ∈ primesBetween x y) :
    x ≤ (P : ℝ) ∧ (P : ℝ) ≤ y := by
  rw [primesBetween, Finset.mem_filter] at h
  refine ⟨h.2, ?_⟩
  have h1 := h.1
  have h2 : (P : ℕ) ∈ Finset.range (⌊y⌋₊ + 1) := Finset.mem_subtype.1 h1
  exact (Nat.le_floor_iff hy).1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 h2))

theorem mul_le_mul_factors_of_one_le {a T q' u : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) (hq' : 1 ≤ q') (hu : 1 ≤ u) :
    a * T ≤ a * T * q' * u := by
  have h0 : 0 ≤ a * T := mul_nonneg ha hT
  have h1 : a * T ≤ a * T * q' := le_mul_of_one_le_right h0 hq'
  exact h1.trans (le_mul_of_one_le_right (h0.trans h1) hu)

def badSet3 {σ : Type} (ch : Finset σ) (T u : ℝ) (q q' : σ → ℕ) (Q : Fin m → Nat.Primes) (j : ℕ) :
    Finset σ :=
  ch.filter fun α => (pp Q j : ℝ) * T * q' α * u ≤ q α

theorem survivingSet_snoc_of_le {σ : Type} (ch : Finset σ) (T u : ℝ) (q q' : σ → ℕ) (Q : Fin m → Nat.Primes)
    (P : Nat.Primes) {j : ℕ} (hj : j ≤ m) :
    badSet3 ch T u q q' (Fin.snoc (α := fun _ => Nat.Primes) Q P) j = badSet3 ch T u q q' Q j := by
  unfold badSet3
  rw [pp_snoc_of_le Q P hj]

structure Good {σ : Type} (ch : Finset σ) (T u : ℝ) (q q' : σ → ℕ) (G : Nat.Primes → Finset σ → Prop)
    (Q : Fin m → Nat.Primes) : Prop where
  inj : Function.Injective Q
  mem : ∀ j, Q j ∈ primesBetween (T / 4) T
  auxiliary_structure_of_components : ∀ j : Fin m, G (Q j) (badSet3 ch T u q q' Q j)
  ne : ∀ j : Fin m, (badSet3 ch T u q q' Q j).Nonempty

theorem index_add_log_le_of_mem_remaining {σ : Type} {ch : Finset σ} {T u z : ℝ} {q q' : σ → ℕ} (hTPos4 : 0 < T)
    (hOneLeLog2 : 1 ≤ Real.log (T / 4)) (hu : 1 ≤ u) (hq' : ∀ α, 1 ≤ q' α)
    (hLogQLe15 : ∀ α, Real.log (q α) ≤ z) {Q : Fin m → Nat.Primes} (hQ : ∀ j, Q j ∈ primesBetween (T / 4) T)
    {j : ℕ} (hj : j ≤ m) {α : σ} (hα : α ∈ badSet3 ch T u q q' Q j) :
    (j : ℝ) + Real.log T ≤ z := by
  have hα' := (Finset.mem_filter.1 hα).2
  have hp0 : (0 : ℝ) < pp Q j := by exact_mod_cast pp_pos Q j
  have hle : (pp Q j : ℝ) * T ≤ q α :=
    (mul_le_mul_factors_of_one_le hp0.le hTPos4.le (by exact_mod_cast hq' α) hu).trans hα'
  have hLogMulLe := Real.log_le_log (mul_pos hp0 hTPos4) hle
  rw [Real.log_mul hp0.ne' hTPos4.ne'] at hLogMulLe
  have hj' := nat_le_log_pp Q (fun i => hOneLeLog2.trans
    (Real.log_le_log (by linarith) (mem_primesBetween_bounds hTPos4.le (hQ i)).1)) j hj
  linarith [hLogQLe15 α]

theorem log_pp_le_of_nonempty {σ : Type} {ch : Finset σ} {T u z : ℝ} {q q' : σ → ℕ} (hTPos4 : 0 ≤ T) (hu : 1 ≤ u)
    (hq' : ∀ α, 1 ≤ q' α) (hLogQLe15 : ∀ α, Real.log (q α) ≤ z) (hz : 0 ≤ z) {Q : Fin m → Nat.Primes}
    (hQLeT4 : ∀ j, ((Q j : ℕ) : ℝ) ≤ T) (hNonzero : ∀ j : Fin m, (badSet3 ch T u q q' Q j).Nonempty) :
    Real.log (pp Q m) ≤ z := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [pp, hz]
  · obtain ⟨α, hα⟩ := hNonzero ⟨m - 1, by omega⟩
    have hα' := (Finset.mem_filter.1 hα).2
    have hsucc := pp_succ Q (j := m - 1) (by omega)
    rw [Nat.sub_add_cancel hm] at hsucc
    have hp0 : (0 : ℝ) < pp Q (m - 1) := by exact_mod_cast pp_pos Q _
    have hle : (pp Q m : ℝ) ≤ q α := by
      rw [hsucc, Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_left (hQLeT4 _) hp0.le).trans
        ((mul_le_mul_factors_of_one_le hp0.le hTPos4 (by exact_mod_cast hq' α) hu).trans hα')
    have hpos : (0 : ℝ) < pp Q m := by exact_mod_cast pp_pos Q m
    exact (Real.log_le_log hpos hle).trans (hLogQLe15 α)

theorem exists_prime_sequence_exhausting_indices {σ : Type} (ch : Finset σ) (T u z S : ℝ) (q q' : σ → ℕ)
    (G : Nat.Primes → Finset σ → Prop) (hTPos4 : 0 < T) (hOneLeLog2 : 1 ≤ Real.log (T / 4)) (hu : 1 ≤ u)
    (hq' : ∀ α, 1 ≤ q' α) (hLogQLe15 : ∀ α, Real.log (q α) ≤ z) (hzLeS : z ≤ S)
    (hS : S * Real.log T ≤ T / 8)
    (hLogSum5 : ∀ E : Finset Nat.Primes, (E.card : ℝ) * Real.log T ≤ T / 8 →
      T / 8 ≤ ∑ P ∈ primesBetween (T / 4) T \ E, Real.log P)
    (hG : ∀ (A : Finset σ) (Ps : Finset Nat.Primes), Ps ⊆ primesBetween (T / 4) T →
      T / 8 ≤ ∑ P ∈ Ps, Real.log P → ∃ P ∈ Ps, G P A) :
    ∃ (m : ℕ) (Q : Fin m → Nat.Primes), Good ch T u q q' G Q ∧
      ∀ α ∈ ch, ¬ ((pp Q m : ℝ) * T * q' α * u ≤ q α) := by
  classical
  have hOneLeLogT : 1 ≤ Real.log T := hOneLeLog2.trans (Real.log_le_log (by linarith) (by linarith))
  let Pm : ℕ → Prop := fun k => ∃ Q : Fin k → Nat.Primes, Good ch T u q q' G Q
  have hPmLeFloor : ∀ k, Pm k → k ≤ ⌊z⌋₊ := by
    rintro k ⟨Q, hQ⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact Nat.zero_le _
    · obtain ⟨α, hα⟩ := hQ.ne ⟨k - 1, by omega⟩
      have hb := index_add_log_le_of_mem_remaining hTPos4 hOneLeLog2 hu hq' hLogQLe15 hQ.mem (j := k - 1) (by omega) hα
      have hc : ((k - 1 : ℕ) : ℝ) + 1 = k := by exact_mod_cast Nat.sub_add_cancel hk
      exact Nat.le_floor (by linarith)
  have h0 : Pm 0 := ⟨Fin.elim0, ⟨Function.injective_of_subsingleton _, fun i => Fin.elim0 i,
    fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
  have hspec := Nat.findGreatest_spec (P := Pm) (Nat.zero_le ⌊z⌋₊) h0
  have hgr : ∀ k', Nat.findGreatest Pm ⌊z⌋₊ < k' → k' ≤ ⌊z⌋₊ → ¬ Pm k' :=
    fun k' h1 h2 => Nat.findGreatest_is_greatest h1 h2
  generalize Nat.findGreatest Pm ⌊z⌋₊ = k at hspec hgr
  obtain ⟨Q, hQ⟩ := hspec
  refine ⟨k, Q, hQ, fun α hα hF => ?_⟩
  have hAlphaMemFilter : α ∈ badSet3 ch T u q q' Q k := Finset.mem_filter.2 ⟨hα, hF⟩
  have hb := index_add_log_le_of_mem_remaining hTPos4 hOneLeLog2 hu hq' hLogQLe15 hQ.mem le_rfl hAlphaMemFilter
  have hSuccLeFloor : k + 1 ≤ ⌊z⌋₊ := Nat.le_floor (by push_cast; linarith)
  apply hgr (k + 1) (Nat.lt_succ_self k) hSuccLeFloor
  let E : Finset Nat.Primes := Finset.univ.image Q
  have hE : (E.card : ℝ) * Real.log T ≤ T / 8 := by
    have h1 : (E.card : ℝ) ≤ k := by exact_mod_cast Finset.card_image_le.trans (by simp)
    calc (E.card : ℝ) * Real.log T ≤ S * Real.log T :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ ≤ T / 8 := hS
  obtain ⟨P, hPs, hPG⟩ := hG (badSet3 ch T u q q' Q k) (primesBetween (T / 4) T \ E) Finset.sdiff_subset
    (hLogSum5 E hE)
  obtain ⟨hP, hPNotMem⟩ := Finset.mem_sdiff.1 hPs
  refine ⟨Fin.snoc (α := fun _ => Nat.Primes) Q P, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i j hij
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact absurd (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hij.symm⟩) hPNotMem
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact absurd (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hij⟩) hPNotMem
      | cast j =>
        simp only [Fin.snoc_castSucc] at hij
        rw [hQ.inj hij]
  · intro j
    induction j using Fin.lastCases with
    | last => simpa using hP
    | cast j => simpa using hQ.mem j
  · intro j
    induction j using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last, Fin.val_last]
      rw [survivingSet_snoc_of_le _ _ _ _ _ _ _ le_rfl]
      exact hPG
    | cast j =>
      simp only [Fin.snoc_castSucc, Fin.val_castSucc]
      rw [survivingSet_snoc_of_le _ _ _ _ _ _ _ j.2.le]
      exact hQ.auxiliary_structure_of_components j
  · intro j
    induction j using Fin.lastCases with
    | last =>
      simp only [Fin.val_last]
      rw [survivingSet_snoc_of_le _ _ _ _ _ _ _ le_rfl]
      exact ⟨α, hAlphaMemFilter⟩
    | cast j =>
      simp only [Fin.val_castSucc]
      rw [survivingSet_snoc_of_le _ _ _ _ _ _ _ j.2.le]
      exact hQ.ne j

end PrimeSelection

end ZetaTheory
