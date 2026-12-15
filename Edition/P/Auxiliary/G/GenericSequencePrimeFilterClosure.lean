/- Reading edition
Defines a property as holding for generic sequences when it holds on some set in the prime
density filter. Shows closure under implication, finite and countable conjunctions, and
prime-range membership, which gives bounded depth.
-/

module
public import P.Auxiliary.P.PrimeWindowDensityFilter
public import P.Auxiliary.H.HeightModelAndLocalPointAxiomsPart2

@[expose] public section

open Filter Topology

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm
namespace GrowthScale
variable {R : GrowthScale} {Q Q' : (ℕ → ℕ) → Prop}

def ForGenericSequence (R : GrowthScale) (Q : (ℕ → ℕ) → Prop) : Prop :=
  ∃ A ∈ R.primeDensityFilter, ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), (i, P i) ∈ A) → Q P

namespace ForGenericSequence

theorem mono (h : R.ForGenericSequence Q) (imp : ∀ P, Q P → Q' P) : R.ForGenericSequence Q' :=
  let ⟨A, hA, hQ⟩ := h
  ⟨A, hA, fun P hP => imp P (hQ P hP)⟩

theorem conj2 (h : R.ForGenericSequence Q) (h' : R.ForGenericSequence Q') : R.ForGenericSequence fun P => Q P ∧ Q' P := by
  obtain ⟨A, hA, hQ⟩ := h
  obtain ⟨B, hB, hQ'⟩ := h'
  exact ⟨A ∩ B, inter_mem hA hB,
    fun P hP => ⟨hQ P (hP.mono fun _ h => h.1), hQ' P (hP.mono fun _ h => h.2)⟩⟩

theorem of_forall2 (h : ∀ P, Q P) : R.ForGenericSequence Q := ⟨Set.univ, univ_mem, fun P _ => h P⟩

theorem imp_of_const {p : Prop} (h : p → R.ForGenericSequence Q) : R.ForGenericSequence fun P => p → Q P := by
  by_cases hp : p
  · exact (h hp).mono fun _ hQ _ => hQ
  · exact of_forall2 fun _ h' => absurd h' hp

theorem all {ι : Type*} [Countable ι] {Q : ι → (ℕ → ℕ) → Prop} (h : ∀ t, R.ForGenericSequence (Q t)) :
    R.ForGenericSequence fun P => ∀ t, Q t P := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact of_forall2 fun _ t => isEmptyElim t
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  choose A hA hQ using h
  obtain ⟨𝒢, -, h𝒢, hBounds2⟩ := R.exists_diagonal_goodPrimes (fun m => A (e m)) fun m => hA (e m)
  refine ⟨_, h𝒢, fun P hP t => ?_⟩
  obtain ⟨m, rfl⟩ := he t
  exact hQ _ P ((hP.and (hBounds2 m)).mono fun i hi => hi.2 _ hi.1)

theorem forall_mem_countable {ι : Type*} {s : Set ι} (hs : s.Countable) {Q : ι → (ℕ → ℕ) → Prop} (h : ∀ t ∈ s, R.ForGenericSequence (Q t)) :
    R.ForGenericSequence fun P => ∀ t ∈ s, Q t P := by
  have : Countable s := hs.to_subtype
  exact (all (Q := fun (t : s) => Q t) fun t => h t t.2).mono fun P hP t ht => hP ⟨t, ht⟩

theorem exists_finset_witness (h : R.ForGenericSequence Q) : ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.joinShiftedUnit i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.primeDensityFilter ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) → Q P := by
  obtain ⟨A, hA, hQ⟩ := h
  obtain ⟨𝒢, hFamilyCondition, h𝒢, hBounds2⟩ := R.exists_diagonal_goodPrimes (fun _ => A) fun _ => hA
  exact ⟨𝒢, hFamilyCondition, h𝒢, fun P hP => hQ P ((hP.and (hBounds2 0)).mono fun i hi => hi.2 _ hi.1)⟩
end ForGenericSequence

theorem exists_prime_sequence_of_eventually {q : ℕ × Nat.Primes → Prop} (h : ∀ᶠ p in R.indexedPrimeFilter, q p) : R.ForGenericSequence fun P =>
    ∃ ℓ : ℕ → Nat.Primes, ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i ∧ q (i, ℓ i) := by
  classical
  have hprime : ∀ᶠ p in R.primeDensityFilter, p.2.Prime := R.eventually_mem_primeWindow.mono fun _ hp => (Finset.mem_filter.1 hp).2
  refine ⟨_, hprime.and (R.eventually_primesFilter_iff.1 h), fun P hP => ?_⟩
  refine ⟨fun i => if hi : (P i).Prime then ⟨P i, hi⟩ else ⟨2, Nat.prime_two⟩, hP.mono fun i hi => ?_⟩
  obtain ⟨hp, hq⟩ : (P i).Prime ∧ ∀ h : (P i).Prime, q (i, ⟨P i, h⟩) := hi
  simp only [hp, ↓reduceDIte]
  exact ⟨trivial, hq hp⟩

theorem eventually_mem_prime_range : R.ForGenericSequence fun P => ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.joinShiftedUnit i :=
  ⟨_, R.eventually_mem_primeWindow, fun _ hP => hP⟩

theorem withinBounds_of_mem_prime_range {P : ℕ → ℕ} (h : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.joinShiftedUnit i) : (Place2.fin P).withinBounds R := by
  have hEventuallyOneLe := tendsto_scale_atTop (R := R) |>.eventually_ge_atTop 1
  refine ⟨h.mono fun i hi => (Finset.mem_filter.1 hi).2.two_le, ⟨11, ?_⟩, fun _ h' => Place2.noConfusion h'⟩
  filter_upwards [h, hEventuallyOneLe] with i hi hJi
  have hP : (P i : ℝ) ≤ 2 * R.J i ^ 10 := (R.mem_coefficient_window_iff hi hJi).2.2.1
  have h1 := Real.add_one_le_exp (R.J i)
  have hPowTenLeExpPowTen : R.J i ^ 10 ≤ Real.exp (R.J i) ^ 10 := pow_le_pow_left₀ (by linarith) (by linarith) 10
  have hsplit : Real.exp (11 * R.J i) = Real.exp (R.J i) * Real.exp (R.J i) ^ 10 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  rw [hsplit]
  simp only [Place2.u, constantLift, Int.cast_natCast, Nat.abs_cast]
  nlinarith [pow_nonneg (show (0 : ℝ) ≤ R.J i by linarith) 10]

theorem generic_finite_withinBounds : R.ForGenericSequence fun P => (Place2.fin P).withinBounds R := eventually_mem_prime_range.mono fun _ => withinBounds_of_mem_prime_range

end GrowthScale
end AuxiliaryTheory.EffectiveMixedShimuraModelForm
