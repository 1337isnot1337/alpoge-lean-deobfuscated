import Notes.PlaceBounds.Proof
import P.Arithmetic.C.CommonPlaceBoundForFiniteFamilies
import Lean

open NumberField ArithmeticCore.Complete2 ArithmeticCore.Complete2.WeilFiniteSupportReduction

namespace PlaceBounds

variable {F : Type} [Field F] [NumberField F]

-- Project 01 · P.M32194 · lines 18–23 · adapted
theorem infinite_iff (v : InfinitePlace F) (N : ℕ+) (x : F) :
    IndexSet.norm (Sum.inl v : IndexSet F) x ≤ IndexSet.bound (Sum.inl v : IndexSet F) N ↔
      v x ≤ ((N : ℕ) : ℝ) := by
  have h1 : (1 : ℝ) ≤ ((N : ℕ) : ℝ) ^ v.mult := one_le_pow₀ (Nat.one_le_cast.2 N.pos)
  simp only [IndexSet.bound, IndexSet.norm, InfinitePlace.map_natCast]
  rw [max_eq_left ((inv_le_one_of_one_le₀ h1).trans h1)]
  exact pow_le_pow_iff_left₀ (apply_nonneg v x) (Nat.cast_nonneg _) InfinitePlace.mult_ne_zero

-- Project 01 · P.M32194 · lines 11–16 and 24–29 · adapted
theorem finite_eq (v : FinitePlace F) (N : ℕ+) :
    IndexSet.bound (Sum.inr v : IndexSet F) N = (v ((N : ℕ) : F))⁻¹ := by
  have h0 : 0 < v ((N : ℕ) : F) := FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr N.ne_zero)
  have h1 : v ((N : ℕ) : F) ≤ 1 := by
    rw [← FinitePlace.norm_embedding_eq]
    simpa using FinitePlace.norm_le_one F v.maximalIdeal ((N : ℕ) : 𝓞 F)
  simp only [IndexSet.bound, IndexSet.norm]
  exact max_eq_right (h1.trans ((one_le_inv₀ h0).mpr h1))

-- Project 01 · P.M55956 · lines 41–65 · converse included
theorem bound_iff (N : ℕ+) (x : F) :
    (∀ w : IndexSet F, w.norm x ≤ w.bound N) ↔
      IsIntegral ℤ (((N : ℕ) : F) * x) ∧ ∀ v : InfinitePlace F, v x ≤ ((N : ℕ) : ℝ) := by
  rw [Sum.forall, and_comm]
  refine and_congr ?_ (forall_congr' fun v => infinite_iff v N x)
  rw [← finite_bound_iff]
  refine forall_congr' fun v => ?_
  rw [finite_eq]
  rfl

-- Project 01 · P.M55956 · lines 67–73 · same statement via a common multiple
theorem source : type_of% @exists_common_place_bound := by
  intro F ι _ _ _ x
  obtain ⟨N, hN⟩ := exists_bound x
  exact ⟨N, fun w i => (bound_iff N (x i)).mpr (hN i) w⟩

theorem rat_integral (N : ℕ+) (x : ℚ) :
    IsIntegral ℤ (((N : ℕ) : ℚ) * x) ↔ x.den ∣ (N : ℕ) := by
  rw [IsIntegrallyClosed.isIntegral_iff]
  constructor
  · rintro ⟨z, hz⟩
    have hq : Rat.divInt z ((N : ℕ) : ℤ) = x := by
      rw [Rat.divInt_eq_div, Int.cast_natCast, div_eq_iff (Nat.cast_ne_zero.mpr N.ne_zero), mul_comm x]
      exact hz
    have hd := Rat.den_dvd z ((N : ℕ) : ℤ)
    rw [hq, Int.natCast_dvd_natCast] at hd
    exact hd
  · rintro ⟨m, hm⟩
    refine ⟨x.num * (m : ℤ), ?_⟩
    change ((x.num * (m : ℤ) : ℤ) : ℚ) = _
    rw [hm, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, ← Rat.mul_den_eq_num]
    ring

theorem rational (N : ℕ+) (x : ℚ) :
    (∀ w : IndexSet ℚ, w.norm x ≤ w.bound N) ↔ x.den ∣ (N : ℕ) ∧ ‖x‖ ≤ ((N : ℕ) : ℝ) := by
  rw [bound_iff, rat_integral]
  have value (v : InfinitePlace ℚ) : v x = ‖x‖ := by simpa only [Rat.cast_id] using v.map_ratCast x
  simp only [value, forall_const]

theorem fortyOne (N : ℕ+) :
    (∀ w : IndexSet ℚ, w.norm (41 / 6) ≤ w.bound N) ↔ 6 ∣ (N : ℕ) ∧ 7 ≤ (N : ℕ) := by
  rw [rational, show (41 / 6 : ℚ).den = 6 by norm_num, ← Rat.norm_cast_real, Real.norm_eq_abs]
  push_cast
  rw [abs_of_pos (by norm_num), div_le_iff₀ (by norm_num)]
  have size : 41 ≤ (N : ℕ) * 6 ↔ 7 ≤ (N : ℕ) := by omega
  exact and_congr_right' (by exact_mod_cast size)

theorem twelve_and_thirteen :
    (∀ w : IndexSet ℚ, w.norm (41 / 6) ≤ w.bound 12) ∧
      ¬ (∀ w : IndexSet ℚ, w.norm (41 / 6) ≤ w.bound 13) := by
  rw [fortyOne, fortyOne]
  decide

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let steps := [(``source, [``exists_bound, ``bound_iff]), (``exists_bound, [``denominator]),
    (``bound_iff, [``infinite_iff, ``finite_eq, ``finite_bound_iff]), (``finite_bound_iff, [``integral_iff]),
    (``rational, [``bound_iff, ``rat_integral]), (``fortyOne, [``rational]), (``twelve_and_thirteen, [``fortyOne])]
  for name in [``exists_common_place_bound, ``source, ``twelve_and_thirteen] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do throwError "Unexpected axioms in {name}: {axioms}"
  for (name, required) in steps do
    let deps := (← getConstInfo name).getUsedConstantsAsSet
    for step in required do
      unless deps.contains step do throwError "Missing {step} in {name}"
    if deps.contains ``exists_common_place_bound then throwError "{name} uses the original theorem"

end PlaceBounds
