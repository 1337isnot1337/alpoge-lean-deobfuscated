import Mathlib.Tactic.FinCases
import RationalAbc.Weights.Frame

/-!
# The power substitution in the first slot

The first input is the Teichmüller lift of the head variable times
the e-th power of the vector with head 1. The second input stays fixed.

Use signed weights to read off two exact quantities in each output term.
The first head exponent becomes the original first slot degree, and
the second slot keeps its degree. The level weight j pʲ cannot increase.
At e = 1 a separate factor of two gives the base case for the support
inequality, which the kernel construction needs only for larger e.
-/

open MvPolynomial

namespace RationalAbcReading.WeightedCount.Support

-- Project 11 · P.M03202 · lines 8–53
variable {p : ℕ} {K : Type} [Field K] {m : ℕ}

-- The indicator of the first head extracts its exponent.
private theorem weight_first_head (b : WittMultiIndex (constantDepth 2 (m + 1))) :
    Finsupp.weight (fun v : WittCoordIdx (constantDepth 2 (m + 1)) => if v.1 = (0, 0) then 1 else 0) b =
      b ⟨(0, 0), Nat.succ_pos m⟩ := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_single ⟨(0, 0), Nat.succ_pos m⟩]
  · simp
  · intro v _ hne
    rw [ite_eq_right_iff.2 fun h => absurd (Subtype.ext h) hne]
    simp
  · intro h
    simp [Finsupp.notMem_support_iff.1 h]

private theorem second_slot_bound {u : WittCoordIdx (constantDepth 2 (m + 1)) → ℤ} {c : ℕ → ℤ}
    (hle : ∀ j (hj : j < m + 1), u ⟨(1, j), hj⟩ ≤ c j) (j : ℕ) :
    (wittVariables p (constantDepth 2 (m + 1)) K 1).coeff j ∈ (weightFiltration K u).F (c j) := by
  simp only [wittVariables, WittVector.coeff_mk]
  split_ifs with hj
  · exact weightFiltration_mono u (hle j hj) (variable_mem u _)
  · exact zero_mem _

-- The unit part contributes at most eδ and the Teichmüller factor contributes the head weight.
private theorem first_slot_bound [Fact p.Prime] (e : ℕ) {u : WittCoordIdx (constantDepth 2 (m + 1)) → ℤ} {δ : ℤ}
    (hδ : 0 ≤ δ)
    (hle : ∀ j (hj : j < m + 1), 0 < j → u ⟨(0, j), hj⟩ ≤ δ * (p : ℤ) ^ j) :
    DegreeBound (weightFiltration K u) (u ⟨(0, 0), Nat.succ_pos m⟩ + e * δ) m
      (WittVector.teichmuller p (X ⟨(0, 0), Nat.succ_pos m⟩ : WittCoordinatePolynomial K (constantDepth 2 (m + 1))) *
        unitVector p (wittVariables p (constantDepth 2 (m + 1)) K 0).coeff ^ e) :=
  have hUnit : DegreeBound (weightFiltration K u) δ m (unitVector p (wittVariables p (constantDepth 2 (m + 1)) K 0).coeff) :=
    fun j _ => unitVector_coeff_mem 0 (c := fun j => δ * (p : ℤ) ^ j) (by simpa using hδ) hle j
  (DegreeBound.teichmuller (variable_mem u _)).mul (hUnit.pow e)

-- Combine the two variable estimates before evaluating a monomial.
private theorem weight_of_substitution [Fact p.Prime] (e : ℕ) {u ω : WittCoordIdx (constantDepth 2 (m + 1)) → ℤ}
    (hFirst : ∀ j (hj : j < m + 1),
      (WittVector.teichmuller p (X ⟨(0, 0), Nat.succ_pos m⟩ : WittCoordinatePolynomial K (constantDepth 2 (m + 1))) *
        unitVector p (wittVariables p (constantDepth 2 (m + 1)) K 0).coeff ^ e).coeff j ∈
        (weightFiltration K u).F (ω ⟨(0, j), hj⟩))
    (hSecond : ∀ j (hj : j < m + 1),
      (wittVariables p (constantDepth 2 (m + 1)) K 1).coeff j ∈ (weightFiltration K u).F (ω ⟨(1, j), hj⟩))
    (a : WittMultiIndex (constantDepth 2 (m + 1))) :
    ∀ b ∈ (substitutePower p K m e (monomial a 1)).support, Finsupp.weight u b ≤ Finsupp.weight ω a := by
  rw [substitutePower, Coord.coeff_lt_depth (dep := constantDepth 2 (m + 1)) (l := 0) (Nat.succ_pos m)]
  refine weight_of_evaluation (fun v => ?_) a
  obtain ⟨⟨l, j⟩, hj⟩ := v
  fin_cases l
  · exact hFirst j hj
  · exact hSecond j hj

-- Project 11 · P.M03202 · lines 55–99
-- Measure just the first head in the output and the whole first degree in the input.
private theorem first_head_scaled_le [Fact p.Prime] (s : ℤ) (e : ℕ)
    (a : WittMultiIndex (constantDepth 2 (m + 1))) :
    ∀ b ∈ (substitutePower p K m e (monomial a 1)).support,
      s * b ⟨(0, 0), Nat.succ_pos m⟩ ≤ s * slotDegree p a 0 := by
  intro b hb
  let u : WittCoordIdx (constantDepth 2 (m + 1)) → ℤ := fun v => s * ((if v.1 = (0, 0) then 1 else 0 : ℕ) : ℤ)
  have hFirst := first_slot_bound (p := p) (K := K) e (u := u) le_rfl fun j _ hj0 => by
    simp [u, hj0.ne']
  have hWeight := weight_of_substitution (u := u)
    (ω := fun v => s * ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)) e
    (fun j hj => by simpa [u] using hFirst j (Nat.lt_succ_iff.mp hj))
    (fun j hj => by
      simpa [u] using
        second_slot_bound (m := m) (u := u) (c := fun _ => 0) (fun j hj => by simp [u]) j)
    a b hb
  rwa [weight_scale, weight_scale, weight_first_head] at hWeight

-- Use the same weight on both sides for the unchanged second slot.
private theorem second_degree_scaled_le [Fact p.Prime] (s : ℤ) (e : ℕ)
    (a : WittMultiIndex (constantDepth 2 (m + 1))) :
    ∀ b ∈ (substitutePower p K m e (monomial a 1)).support, s * slotDegree p b 1 ≤ s * slotDegree p a 1 := by
  intro b hb
  let u : WittCoordIdx (constantDepth 2 (m + 1)) → ℤ := fun v => s * ((if v.1.1 = 1 then p ^ v.1.2 else 0 : ℕ) : ℤ)
  have hFirst := first_slot_bound (p := p) (K := K) e (u := u) le_rfl fun j _ _ => by simp [u]
  have hWeight := weight_of_substitution (u := u) (ω := u) e
    (fun j hj => by simpa [u] using hFirst j (Nat.lt_succ_iff.mp hj))
    (fun j hj => by
      simpa [u] using second_slot_bound (m := m) (u := u) (c := fun j => s * (p : ℤ) ^ j)
        (fun j hj => by simp [u]) j) a b hb
  rwa [weight_scale, weight_scale] at hWeight

-- At e = 1 the head and the unit each contribute at most one copy of the degree.
private theorem first_degree_at_one [Fact p.Prime] (a : WittMultiIndex (constantDepth 2 (m + 1))) :
    ∀ b ∈ (substitutePower p K m 1 (monomial a 1)).support, slotDegree p b 0 ≤ 2 * slotDegree p a 0 := by
  intro b hb
  let u : WittCoordIdx (constantDepth 2 (m + 1)) → ℤ := fun v => ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)
  have hFirst := first_slot_bound (p := p) (K := K) 1 (u := u) zero_le_one fun j _ _ => by simp [u]
  have hWeight := weight_of_substitution (u := u)
    (ω := fun v => 2 * ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)) 1
    (fun j hj => by simpa [u] using hFirst j (Nat.lt_succ_iff.mp hj))
    (fun j hj => by
      simpa [u] using
        second_slot_bound (m := m) (u := u) (c := fun _ => 0) (fun j hj => by simp [u]) j)
    a b hb
  rw [weight_scale, weight_cast] at hWeight
  unfold slotDegree
  exact_mod_cast hWeight

-- Project 11 · P.M03202 · lines 101–134
-- The head has zero level weight. A power of the unit still has level bound zero.
private theorem substitution_weight_le [Fact p.Prime] [CharP K p] (e : ℕ) (a : WittMultiIndex (constantDepth 2 (m + 1))) :
    ∀ b ∈ (substitutePower p K m e (monomial a 1)).support, monomialWeight p m b ≤ monomialWeight p m a := by
  intro b hb
  let u : WittCoordIdx (constantDepth 2 (m + 1)) → ℤ := fun v => ((v.1.2 * p ^ v.1.2 : ℕ) : ℤ)
  have hm := weightFiltration_mono (R := K) u
  have hUnit : LevelBound (weightFiltration K u) 0 m (unitVector p (wittVariables p (constantDepth 2 (m + 1)) K 0).coeff) :=
    fun j _ => by
      simpa using unitVector_coeff_mem (dep := constantDepth 2 (m + 1)) 0 (c := fun j => j * (p : ℤ) ^ j)
        (by simp) (fun j hj _ => by simp [u]) j
  have hTeich : LevelBound (weightFiltration K u) 0 m
      (WittVector.teichmuller p (X ⟨(0, 0), Nat.succ_pos m⟩ : WittCoordinatePolynomial K (constantDepth 2 (m + 1)))) :=
    DegreeBound.toLevelBound hm
      (DegreeBound.teichmuller (by simpa [u] using variable_mem (R := K) u ⟨(0, 0), Nat.succ_pos m⟩))
  have hFirst := LevelBound.mul hm hTeich (LevelBound.pow hm hUnit e)
  have hWeight := weight_of_substitution (u := u) (ω := u) e
    (fun j hj => by simpa [u] using hFirst j (Nat.lt_succ_iff.mp hj))
    (fun j hj => second_slot_bound (m := m) (u := u) (c := fun j => ((j * p ^ j : ℕ) : ℤ))
      (fun j hj => le_rfl) j) a b hb
  rw [weight_cast, weight_cast] at hWeight
  exact_mod_cast hWeight

theorem substitution_support : SubstitutionSupport := by
  intro p _ K _ _ m e a
  refine ⟨fun b hb => ⟨?_, ?_, substitution_weight_le e a b hb⟩, fun b hb => ?_⟩
  -- For each exact equality, apply the signed inequality at both 1 and −1.
  · have hle := first_head_scaled_le 1 e a b hb
    have hge := first_head_scaled_le (-1) e a b hb
    omega
  · have hle := second_degree_scaled_le 1 e a b hb
    have hge := second_degree_scaled_le (-1) e a b hb
    omega
  ·
    have hge := first_head_scaled_le (-1) 1 a b hb
    have hDouble := first_degree_at_one a b hb
    omega

end RationalAbcReading.WeightedCount.Support
