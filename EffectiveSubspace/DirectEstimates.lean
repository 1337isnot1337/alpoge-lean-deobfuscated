import EffectiveSubspace.SubspaceBranchA
import EffectiveSubspace.WittAuxiliary
import Mathlib.NumberTheory.NumberField.House
import Batteries.Tactic.OpenPrivate

/-!
# Two direct estimates in project 11

The logarithmic house bound also follows by induction in `P.M52899`.
Here we use the exact formula for the house of a power from `P.M26910`.
For Witt substitution, `P.M51462` takes the floor before multiplying by the
coefficient bound. This keeps the intermediate integer estimate visible.
-/

noncomputable section

namespace EffectiveSubspaceReading

open NumberField

-- Project 11 · P.M26910 · lines 85–93
theorem ringIntLogHouse_pow_le_of_house_pow {F : Type} [Field F] [NumberField F]
    (x : 𝓞 F) (n : ℕ) : ringIntLogHouse (x ^ n) ≤ n * ringIntLogHouse x := by
  unfold ringIntLogHouse
  have hnonneg : 0 ≤ house (x : F) := house_nonneg _
  have hmax : max 1 (house (x : F) ^ n) ≤ (max 1 (house (x : F))) ^ n :=
    max_le (one_le_pow₀ (le_max_left _ _)) (pow_le_pow_left₀ hnonneg (le_max_right _ _) n)
  calc
    Real.log (max 1 (house ((x ^ n : 𝓞 F) : F))) = Real.log (max 1 (house (x : F) ^ n)) := by
      push_cast
      rw [house_pow]
    _ ≤ Real.log ((max 1 (house (x : F))) ^ n) := Real.log_le_log (by positivity) hmax
    _ = n * Real.log (max 1 (house (x : F))) := Real.log_pow _ _

open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.Membership RationalAbcReading.WeightedCount.Support
open private weightAtMost_of_mem_digitFiltration from EffectiveSubspace.WittAuxiliary

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]

-- Project 11 · P.M51462 · lines 56–95
theorem evalWitt_weightAtMost_of_digitFloor {ι' : Type} [Fintype ι'] [DecidableEq ι'] {m : ℕ}
    (z : WittFamily p ι (WittCoordinatePolynomial K fun _ : ι' => m + 1)) (c : ℕ)
    (hz : ∀ l, DegreeBound (digitFiltration p (fun _ : ι' => m + 1) K (m + 1) Finset.univ) (c : ℤ) m (z l))
    {Q : WittCoordinatePolynomial K fun _ : ι => m + 1} {γ : ℝ}
    (hQ : Q ∈ weightAtMost p (fun _ : ι => m + 1) K 1 γ) :
    evalWitt K (fun _ : ι => m + 1) z Q ∈ weightAtMost p (fun _ : ι' => m + 1) K 1 (c * γ) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  -- A variable at digit j has image of filtration degree at most c p^j.
  have hmem : evalWitt K (fun _ : ι => m + 1) z Q ∈
      (digitFiltration p (fun _ : ι' => m + 1) K (m + 1) Finset.univ).F
        ((c : ℤ) * ⌊γ * (p : ℝ) ^ m⌋) := by
    show aeval (fun v : WittCoordIdx (fun _ : ι => m + 1) => (z v.1.1).coeff v.1.2) Q ∈ _
    refine aeval_of_le_weight _ filtration_mono (fun b => filtration_constant b)
      (fun v : WittCoordIdx (fun _ : ι => m + 1) => (c : ℤ) * (digitWeight p (m + 1) Finset.univ v : ℤ))
      _ _ Q (fun v _ => ?_) (fun a ha => ?_)
    · have h := hz v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
      have hw : (digitWeight p (m + 1) Finset.univ v : ℤ) = (p : ℤ) ^ v.1.2 := by simp [digitWeight]
      rw [hw]
      exact h
    · -- At depth m + 1 the integer digit weight is the normalized weight times p^m.
      have hscale := scaled_weight_eq (p := p) (dep := fun _ : ι => m + 1) (n := m + 1)
          (fun _ => le_rfl) Finset.univ a
      rw [indicator_univ] at hscale
      have hbound : indexWeight p 1 a ≤ γ := mem_weightAtMost_iff.1 hQ a ha
      have hdigit : (Finsupp.weight (digitWeight p (m + 1) Finset.univ) a : ℝ) ≤ γ * (p : ℝ) ^ m := by
        have hmul : (Finsupp.weight (digitWeight p (m + 1) Finset.univ) a : ℝ) * p ≤
            γ * (p : ℝ) ^ m * p := by
          rw [hscale, mul_assoc, ← pow_succ]
          exact mul_le_mul_of_nonneg_right hbound (by positivity)
        exact le_of_mul_le_mul_right hmul hp
      have hfloor : (Finsupp.weight (digitWeight p (m + 1) Finset.univ) a : ℤ) ≤ ⌊γ * (p : ℝ) ^ m⌋ :=
        Int.le_floor.2 (by exact_mod_cast hdigit)
      have hfactor : Finsupp.weight (fun v : WittCoordIdx (fun _ : ι => m + 1) =>
          (c : ℤ) * (digitWeight p (m + 1) Finset.univ v : ℤ)) a =
          (c : ℤ) * (Finsupp.weight (digitWeight p (m + 1) Finset.univ) a : ℤ) := by
        simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Nat.cast_sum, mul_left_comm]
      rw [hfactor]
      exact mul_le_mul_of_nonneg_left hfloor (by positivity)
  -- Convert the integer bound back to normalized weight.
  refine weightAtMost_of_mem_digitFiltration hmem ?_
  have hf := Int.floor_le (γ * (p : ℝ) ^ m)
  push_cast
  calc
    (c : ℝ) * ⌊γ * (p : ℝ) ^ m⌋ * p / (p : ℝ) ^ (m + 1) ≤
        c * (γ * (p : ℝ) ^ m) * p / (p : ℝ) ^ (m + 1) := by gcongr
    _ = c * γ := by field_simp; ring

end EffectiveSubspaceReading
