import RationalAbc.FiniteBoxLaw
import RationalAbc.LiftAddition

/-!
# A lift for one coordinate from the separate geometric levels

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M27798.
The cost of a single lift is linear in the lower endpoint. Scaling
by that endpoint introduces the second factor in the quadratic mass.
The reduction error for the combined lift includes both rounding
and the defect of reduction under addition.
-/

open scoped NNReal BigOperators
noncomputable section
namespace RationalAbcReading.Preliminary.Levels
open ResidueSampling

variable {A : ArithmeticData} {n : ℕ} (G : Geometry A)

abbrev Weights (Λ : Finset ℝ) (n : ℕ) := Unit × Λ × Fin n → ℝ≥0

open Classical in
def basis {Λ : Finset ℝ} (l : Λ) (j : Fin n) : Weights Λ n :=
  fun q => if q.2 = (l, j) then 1 else 0

-- P.M48730:117–123. Every coefficient has exactly one possible level.
theorem weights_eq_sum {Λ : Finset ℝ} (η : ℝ) (j : Fin n) :
    (fun q : Unit × Λ × Fin n => (Pi.single ((), j) 1 : Unit × Fin n → ℝ≥0) (q.1, q.2.2) *
      (levelLo η q.2.1).toNNReal) = ∑ l : Λ, (levelLo η l).toNNReal • basis l j := by
  classical
  funext ⟨u, l, j'⟩
  unfold basis
  rw [Finset.sum_apply, Finset.sum_eq_single l (fun l' _ ne => by simp [ne.symm]) (by simp)]
  by_cases e : j' = j <;> simp [e]

-- P.M48730:124–137. A single step radius works for the whole sum.
theorem step_budget {t : ℝ} (ht : 3 ≤ t) (b : ℕ) {N : ℕ} (hN : (N : ℝ) ≤ 2 * t ^ 2) :
    N * (⌈t ^ b * (t + 2)⌉₊ + 1) ≤ ⌊t ^ (b + 5)⌋₊ := by
  have u : 1 ≤ t ^ b := one_le_pow₀ (by linarith)
  have ceil := (Nat.ceil_lt_add_one (show 0 ≤ t ^ b * (t + 2) by positivity)).le
  have cubic : 2 * (t + 4) ≤ t ^ 3 := by nlinarith [mul_le_mul ht ht (by norm_num) (by linarith)]
  refine Nat.le_floor ?_
  push_cast
  calc (N : ℝ) * (⌈t ^ b * (t + 2)⌉₊ + 1) ≤ 2 * t ^ 2 * (t ^ b * (t + 4)) := by
        gcongr
        linarith
    _ = t ^ b * t ^ 2 * (2 * (t + 4)) := by ring
    _ ≤ t ^ b * t ^ 2 * t ^ 3 := by gcongr
    _ = t ^ (b + 5) := by ring

/-- The part of P.M27798:21–22, 43 used with a singleton index.
Only the weights are added. The residue family E stays fixed. -/
structure Combinations (W : SizeWindow A n) where
  comb : ∀ P : Nat.Primes, W.J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * W.J ^ 10 →
    (Unit → A.Ω → ZMod ((P : ℕ) ^ n)) → Weights W.Λ n → A.Fibre P
  zero : ∀ (P : Nat.Primes) h₁ h₂ (E : Unit → A.Ω → ZMod ((P : ℕ) ^ n)), (A.uniform fun ω α => E α ω) → comb P h₁ h₂ E 0 = A.reduce P G.origin
  add : ∀ (P : Nat.Primes) h₁ h₂ (E : Unit → A.Ω → ZMod ((P : ℕ) ^ n)) (u v : Weights W.Λ n), (A.uniform fun ω α => E α ω) →
    comb P h₁ h₂ E (u + v) = G.localAdd P (comb P h₁ h₂ E u) (comb P h₁ h₂ E v)
  scale : ∀ (P : Nat.Primes) h₁ h₂ (E : Unit → A.Ω → ZMod ((P : ℕ) ^ n)) (a : ℝ≥0) (u : Weights W.Λ n), (A.uniform fun ω α => E α ω) →
    comb P h₁ h₂ E (a • u) = G.localScale P a (comb P h₁ h₂ E u)
  induced : ∀ (P : Nat.Primes) h₁ h₂ (E : Unit → A.Ω → ZMod ((P : ℕ) ^ n)) (a : Unit × Fin n → ℝ≥0),
    W.ζ P E a = comb P h₁ h₂ E (fun q => a (q.1, q.2.2) * (levelLo (mesh W.t) q.2.1).toNNReal)

/-- P.M27798:26–34 and 62–64. The two endpoint cutoffs give boundedness.
For a local L and uniform E the finite mismatch test can be expressed
using the full probability, by Coordinates.finite_mismatch. -/
structure SingleLift (W : SizeWindow A n) (F : Combinations G W) (l : W.Λ) (j : Fin n)
    (z : ℝ) (L : A.Ω → ℤ) (y : A.Global) (bad : Finset ℕ) : Prop where
  regular : A.regular y
  mean : G.mean y = 0
  bounded : G.bounded y (W.t + 2)
  degree : A.degree y ≤ (1 + 3 / √W.t) * (j + 1) * levelLo (mesh W.t) l * logRatio (mesh W.t) * z + W.t ^ W.C
  exceptional_card : (bad.card : ℝ) ≤ W.t⁻¹ ^ 5 * primeCount W.J
  red : ∀ (P : Nat.Primes) h₁ h₂, P.1 ∉ bad → ∀ E : A.Ω → ZMod ((P : ℕ) ^ n), A.uniform E →
    (A.probability fun ω => E ω ≠ (L ω : ZMod _)) ≤ W.J⁻¹ ^ 4 →
    A.distance P (A.reduce P y) (F.comb P h₁ h₂ (fun _ => E) (basis l j)) ≤ 2 * W.t⁻¹ ^ 5

-- P.M27798:39–45. Decode exactly the single-level data used below
-- from the abstract predicate hidden in W.liftData.lifts.
def SingleSupply : Prop := ∀ {n : ℕ} (W : SizeWindow A n), ∃ F : Combinations G W,
  ∀ (l : W.Λ) (j : Fin n) (z : ℝ) (L : A.Ω → ℤ), W.C * W.t ≤ z → z ≤ 2 * W.J →
    (fromArithmetic A).BoxTest W.J z L → ∃ y bad, SingleLift G W F l j z L y bad

-- P.M27798:67–78. There is only one coordinate of E.
theorem SingleLift.red_unit {G : Geometry A} {W : SizeWindow A n} {F : Combinations G W}
    {l : W.Λ} {j : Fin n} {z : ℝ} {L : A.Ω → ℤ} {y : A.Global} {bad : Finset ℕ}
    (lift : SingleLift G W F l j z L y bad) (h : fromArithmetic A = Coordinates.experiment)
    {P : Nat.Primes} (h₁ h₂) (hP : P.1 ∉ bad) {E : Unit → A.Ω → ZMod ((P : ℕ) ^ n)}
    (hE : A.uniform fun ω α => E α ω)
    (hat : (A.probability fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ W.J⁻¹ ^ 4) :
    A.distance P (A.reduce P y) (F.comb P h₁ h₂ E (basis l j)) ≤ 2 * W.t⁻¹ ^ 5 := by
  have em : (fun ω => E () ω ≠ (L ω : ZMod _)) = (fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) := by
    funext ω
    exact propext ⟨fun a => ⟨(), a⟩, fun ⟨u, hu⟩ => by cases u; exact hu⟩
  have eq : (fun _ : Unit => E ()) = E := funext fun | () => rfl
  have hr := lift.red P h₁ h₂ hP (E ()) (Coordinates.uniform_unit h hE) (by rw [em]; exact hat)
  rwa [eq] at hr

-- P.M27798:80–152. Keep the mean bound, even though later uses drop it.
theorem assemble (h : fromArithmetic A = Coordinates.experiment) (supply : SingleSupply G)
    (W : SizeWindow A n) (j : Fin n) {z : ℝ} {L : A.Ω → ℤ}
    (hz : W.C * W.t ≤ z) (hz' : z ≤ 2 * W.J) (size : (fromArithmetic A).BoxTest W.J z L) :
    ∃ y exceptional err, (A.regular y ∧ A.stepBound y ⌊W.t ^ (W.b + 5)⌋₊) ∧
      |G.mean y| ≤ 4 * W.t ^ 2 ∧ LiftEstimate A W.c₀ W.b W.C W.J W.t
        (quadraticMass W.t W.Λ) W.ζ j z L y exceptional err := by
  classical
  obtain ⟨F, single⟩ := supply W
  have ht := W.liftData.t_large
  obtain ⟨hη, hη'⟩ := mesh_bounds ht
  have hΛ : ∀ l ∈ W.Λ, 0 ≤ levelLo (mesh W.t) l ∧ levelLo (mesh W.t) l ≤ W.t ^ W.b := by
    intro l hl
    obtain ⟨pos, upper⟩ := W.liftData.mem l hl
    unfold levelLo
    unfold levelHi at upper
    exact ⟨mul_nonneg pos.le (by linarith),
      le_trans (mul_le_mul_of_nonneg_left (by linarith) pos.le) upper⟩
  choose y₀ bad lift using fun l => single l j z L hz hz' size
  choose y₁ fin steps degree round using fun l : W.Λ =>
    round_level G (lift l).regular (lift l).bounded (levelLo (mesh W.t) l).toNNReal
  have coe : ∀ l : W.Λ, ((levelLo (mesh W.t) l).toNNReal : ℝ) = levelLo (mesh W.t) l :=
    fun l => Real.coe_toNNReal _ (hΛ l l.2).1
  simp only [coe] at steps degree
  have t₀ : 0 < W.t := by linarith
  have card : ((Finset.univ : Finset W.Λ).card : ℝ) ≤ 2 * W.t ^ 2 := by
    rw [Finset.card_univ, Fintype.card_coe]
    exact W.liftData.card
  have total : ∀ {f : W.Λ → ℝ} {m : ℝ}, 0 ≤ m → (∀ l, f l ≤ m) →
      ∑ l, f l ≤ 2 * W.t ^ 2 * m := fun hm hf =>
    (Finset.sum_le_card_nsmul _ _ _ fun l _ => hf l).trans
      ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right card hm))
  have budget := step_budget ht W.b card
  have floor : (⌊W.t ^ (W.b + 5)⌋₊ : ℝ) ≤ W.t ^ (W.b + 5) := Nat.floor_le (by positivity)
  obtain ⟨y, err, stepY, sum⟩ := add_levels G y₁ W.hA (r := ⌈W.t ^ W.b * (W.t + 2)⌉₊ + 1)
    (Nat.le_floor (by exact_mod_cast one_le_pow₀ (by linarith : 1 ≤ W.t))) fin
    (fun l => G.steps_mono (steps l) (by gcongr; exact (hΛ l l.2).2)) Finset.univ budget
  refine ⟨y, Finset.univ.biUnion bad, err, ⟨sum.regular, G.steps_mono stepY budget⟩,
    ?_, sum.nonneg, fun T => ?_, ?_, fun P h₁ h₂ hP E hE hat => ?_⟩
  · have one : ∀ l, |G.mean (y₁ l)| ≤ 2 := fun l => by
      have := (G.mean_lipschitz _ _).trans (round l)
      rwa [G.mean_scale, (lift l).mean, mul_zero, sub_zero] at this
    rw [sum.mean]
    linarith [Finset.abs_sum_le_sum_abs (fun l => G.mean (y₁ l)) Finset.univ, total zero_le_two one]
  · have one : ∀ l : W.Λ, A.degree (y₁ l) - (1 + 3 / √W.t) * (j + 1) *
        (levelLo (mesh W.t) l ^ 2 * logRatio (mesh W.t)) * z ≤ W.t ^ W.b * W.t ^ W.C := fun l => by
      linarith [degree l, mul_le_mul_of_nonneg_left (lift l).degree (hΛ l l.2).1,
        mul_le_mul_of_nonneg_right (hΛ l l.2).2 (pow_pos t₀ W.C).le]
    have all := total (by positivity) one
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_coe_sort W.Λ fun l => levelLo (mesh W.t) l ^ 2 * logRatio (mesh W.t)] at all
    have cost : (Finset.univ : Finset W.Λ).card * (2 * W.c₀ * (⌊W.t ^ (W.b + 5)⌋₊ : ℝ) ^ 2) ≤
        2 * W.t ^ 2 * (2 * W.c₀ * (W.t ^ (W.b + 5)) ^ 2) := by
      have := A.height_nonneg W.hA
      gcongr
    unfold quadraticMass
    linarith [sum.height T]
  · have union : ((Finset.univ.biUnion bad).card : ℝ) ≤ ∑ l, ((bad l).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine union.trans ((total (by positivity) fun l => (lift l).exceptional_card).trans_eq ?_)
    field_simp
  · have main := sum.red P (F.comb P h₁ h₂ E)
      (fun l => (levelLo (mesh W.t) l).toNNReal • basis l j) (F.zero P h₁ h₂ E hE)
      fun u v => F.add P h₁ h₂ E u v hE
    have one : ∀ l : W.Λ, A.distance P (A.reduce P (y₁ l)) (F.comb P h₁ h₂ E
        ((levelLo (mesh W.t) l).toNNReal • basis l j)) ≤
        2 + W.t ^ W.b * (2 * W.t⁻¹ ^ 5) := fun l => by
      have near := (G.reduce_dist P _ _).trans (round l)
      have red := (lift l).red_unit h h₁ h₂
        (fun hb => hP (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, hb⟩)) hE hat
      rw [F.scale P h₁ h₂ E _ _ hE]
      rw [G.reduce_scale] at near
      refine (G.local_triangle P _ _ _).trans (add_le_add near ?_)
      rw [G.local_scale_dist, coe]
      exact mul_le_mul (hΛ l l.2).2 red (G.local_nonneg P _ _) (by positivity)
    have defect : (Finset.univ : Finset W.Λ).card * √(8 * (⌊W.t ^ (W.b + 5)⌋₊ : ℝ) * err P) ≤
        2 * W.t ^ 2 * √(8 * W.t ^ (W.b + 5) * err P) := by
      have := sum.nonneg P
      gcongr
    rw [F.induced P h₁ h₂, weights_eq_sum]
    linarith [total (by positivity) one]

-- P.M15264:9–21. Recover the original range of sizes and the mean bound.
theorem canonical_assemble (h : fromArithmetic A = Coordinates.experiment) (supply : SingleSupply G)
    (W : SizeWindow A n) (j : Fin n) (z : ℝ) (hz : W.t ^ 2 ≤ z) (hz' : z ≤ 2 * W.J) :
    ∃ y exceptional err, (A.regular y ∧ A.stepBound y ⌊W.t ^ (W.b + 5)⌋₊) ∧
      |G.mean y| ≤ 4 * W.t ^ 2 ∧ LiftEstimate A W.c₀ W.b W.C W.J W.t
        (quadraticMass W.t W.Λ) W.ζ j z (A.integerSample z 0) y exceptional err := by
  have hC : (W.C : ℝ) * W.t ≤ z :=
    (mul_le_mul_of_nonneg_right W.bounds.parameters.1 (by linarith [W.liftData.t_large] : 0 ≤ W.t)).trans
      ((sq W.t).symm.le.trans hz)
  exact assemble G h supply W j hC hz'
    (Coordinates.canonical_box_test h (by linarith [W.bounds.J_large]) ((sq_nonneg _).trans hz))

-- LevelLiftEstimate uses the wider range C * t ≤ z with z nonnegative.
theorem level_lift_estimate (h : fromArithmetic A = Coordinates.experiment) (supply : SingleSupply G) :
    LevelLiftEstimate A := by
  intro n W j z hz hz' hz₀
  have box := Coordinates.canonical_box_test h (J := W.J) (by linarith [W.bounds.J_large]) hz₀
  obtain ⟨y, bad, err, step, _, lift⟩ := assemble G h supply W j hz hz' box
  exact ⟨y, bad, err, step, lift⟩

theorem size_construction_of_single_supply (h : fromArithmetic A = Coordinates.experiment)
    (hc : A.heightBound 2000) (supply : ArithmeticSupply A)
    (degree_nn : ∀ {y}, A.regular y → 0 ≤ A.degree y) (single : SingleSupply G)
    (first : FirstFamilyLaws A) (exchange : ExchangeLaw A) : SizeConstruction (CertifiedSizes A) :=
  Coordinates.size_construction_of_coordinates h hc supply degree_nn
    (level_lift_estimate G h single) first exchange

end RationalAbcReading.Preliminary.Levels
