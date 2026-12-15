/- Reading edition
Recursively extends initial point coordinates and bounds their seminorms to construct
bounded integer polynomial equations characterizing which initial coordinates extend to
points.
-/

import P.GeometricBounds.M.MarkedHeightReductionDependencies
import P.GeometricBounds.G.GenusScaleProductBounds

noncomputable section

open MvPolynomial ArithmeticCore.V.Vojta
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.StepBounds.Scheme2
open Genus2 Genus2.HasUniversalTranslatedEvaluator.GenusScaleBounds

section Sequence
variable {A : Type} [CommRing A]

private def extendPointCoordinates (g : ℕ) (F : ℕ → A⸨X⸩) (v : ℕ → A) (j : ℕ) : A :=
  if j < 4 * g + 2 ∨ g = 0 then v j else
    extendPointCoordinates g F v (2 * g) * extendPointCoordinates g F v (j - 2 * g) -
      ∑ l : Fin j, (F (2 * g) * F (j - 2 * g)).coeff (-((l : ℕ) : ℤ)) * extendPointCoordinates g F v l
termination_by j
decreasing_by all_goals omega

private def laurentMapRingHom {B : Type} [CommRing B] (ρ : A →+* B) : A⸨X⸩ →+* B⸨X⸩ where
  toFun y := y.map ρ
  map_one' := HahnSeries.map_one ρ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul (ρ : A →ₙ+* B)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

private theorem coeff_mul_mapped_series {B : Type} [CommRing B] (ρ : A →+* B) (y z : A⸨X⸩) (n : ℤ) :
    (y.map ρ * z.map ρ).coeff n = ρ ((y * z).coeff n) := by
  change (laurentMapRingHom ρ y * laurentMapRingHom ρ z).coeff n = _
  rw [← map_mul]
  exact HahnSeries.map_coeff _ _ _

private theorem coeff_mul_eq_zero_below_sum {y z : A⸨X⸩} {a b : ℤ}
    (hy : ∀ n < a, y.coeff n = 0) (hz : ∀ n < b, z.coeff n = 0) : ∀ n < a + b, (y * z).coeff n = 0 := by
  intro n hn
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun pair2 hij => ?_
  simp only [Finset.mem_antidiagonal, HahnSeries.mem_support] at hij
  rcases lt_or_ge pair2.1 a with h | h
  · rw [hy _ h, zero_mul]
  · rw [hz _ (by omega), mul_zero]

private theorem extend_point_eq_of_initial_or_zero {g j : ℕ} (F : ℕ → A⸨X⸩) (v : ℕ → A) (h : j < 4 * g + 2 ∨ g = 0) :
    extendPointCoordinates g F v j = v j := by
  rw [extendPointCoordinates.eq_1 g F v j]
  simp only [h, ↓reduceIte]

private theorem extend_point_eq_of_lt {g j : ℕ} (F : ℕ → A⸨X⸩) (v : ℕ → A) (hj : j < 4 * g + 2) :
    extendPointCoordinates g F v j = v j :=
  extend_point_eq_of_initial_or_zero F v (Or.inl hj)

private theorem extend_point_recursion {g j : ℕ} (F : ℕ → A⸨X⸩) (v : ℕ → A) (hg : 0 < g) (hj : 4 * g + 2 ≤ j) :
    extendPointCoordinates g F v j = extendPointCoordinates g F v (2 * g) * extendPointCoordinates g F v (j - 2 * g) -
      ∑ l ∈ Finset.range j, (F (2 * g) * F (j - 2 * g)).coeff (-(l : ℤ)) * extendPointCoordinates g F v l := by
  have h : ¬(j < 4 * g + 2 ∨ g = 0) := by omega
  rw [extendPointCoordinates.eq_1 g F v j]
  simp only [h, ↓reduceIte]
  rw [Fin.sum_univ_eq_sum_range (fun l => (F (2 * g) * F (j - 2 * g)).coeff (-(l : ℤ)) * extendPointCoordinates g F v l) j]

private theorem map_extend_point_coordinates {B : Type} [CommRing B] (ρ : A →+* B) (g : ℕ) (F : ℕ → A⸨X⸩) (v : ℕ → A) (j : ℕ) :
    ρ (extendPointCoordinates g F v j) = extendPointCoordinates g (fun i => (F i).map ρ) (ρ ∘ v) j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases h : j < 4 * g + 2 ∨ g = 0
    · rw [extend_point_eq_of_initial_or_zero _ _ h, extend_point_eq_of_initial_or_zero _ _ h]
      rfl
    · have hg : 0 < g := by omega
      have hj : 4 * g + 2 ≤ j := by omega
      rw [extend_point_recursion _ _        hg hj, extend_point_recursion _ _ hg hj, map_sub, map_mul, map_sum,
        ih _ (by omega), ih _ (by omega)]
      congr 1
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [map_mul, ih _ (Finset.mem_range.mp hl), coeff_mul_mapped_series]

private theorem value_basis_mul_eq_bounded_sum {g : ℕ} (C : SaturatedFiltration A g) (hE : C.IsAdmissibleZeta) {a b : ℕ} (ha : a ≤ 4 * g + 1)
    (hb : b ≤ 4 * g + 1) (p : ℕ → A) : StepBounds.nonpositiveCoeffPairing p (C.f a * C.f b) =
      ∑ l ∈ Finset.range (8 * g + 3), (C.f a * C.f b).coeff (-(l : ℤ)) * p l := by
  have hCoeffZero : ∀ k : ℕ, ∀ n < -(k : ℤ), (C.f k).coeff n = 0 := fun k n hn => by
    have := hE k (n + k) (by omega)
    simpa [SaturatedFiltration.c] using this
  have hMul := coeff_mul_eq_zero_below_sum (hCoeffZero a) (hCoeffZero b)
  unfold StepBounds.nonpositiveCoeffPairing
  apply finsum_eq_sum_of_support_subset
  intro l hl
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h
  apply hl
  show (C.f a * C.f b).coeff (-(l : ℤ)) * p l = 0
  rw [hMul _ (by omega), zero_mul]

private theorem exists_point_iff_extension_tests (hCriterion6 : PointRecurrenceAndUniqueness) {g : ℕ} (hg : 0 < g) (C : SaturatedFiltration A g) (hC : C.IsStandard)
    (v : Fin (4 * g + 2) → A) :
    (∃ p, StepBounds.IsPoint2 C p ∧ ∀ j, p j.1 = v j) ↔
      (extendPointCoordinates g C.f (fun j => if h : j < 4 * g + 2 then v ⟨j, h⟩ else 0) 0 = 1 ∧
        (∀ j ∈ C.order_nonpos_and_gap_encard_eq, extendPointCoordinates g C.f (fun j => if h : j < 4 * g + 2 then v ⟨j, h⟩ else 0) j = 0) ∧
        ∀ a ≤ 4 * g + 1, ∀ b ≤ 4 * g + 1,
          extendPointCoordinates g C.f (fun j => if h : j < 4 * g + 2 then v ⟨j, h⟩ else 0) a *
            extendPointCoordinates g C.f (fun j => if h : j < 4 * g + 2 then v ⟨j, h⟩ else 0) b =
          StepBounds.nonpositiveCoeffPairing (extendPointCoordinates g C.f (fun j => if h : j < 4 * g + 2 then v ⟨j, h⟩ else 0)) (C.f a * C.f b)) := by
  set w : ℕ → A := fun j => if h : j < 4 * g + 2 then v ⟨j, h⟩ else 0 with hw
  set q := extendPointCoordinates g C.f w with hq
  constructor
  · rintro ⟨p, hp, hPEq⟩
    obtain ⟨h0, hBoundsEq, hrec, hmul⟩ := ((hCriterion6 A g C p hg hC).1).mp hp
    have hpq : ∀ j, p j = q j := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        by_cases hj : j < 4 * g + 2
        · rw [hq, extend_point_eq_of_lt _ _ hj, hw]
          simp only [hj, ↓reduceDIte]
          exact hPEq ⟨j, hj⟩
        · rw [hrec j (by omega), hq, extend_point_recursion _ _ hg (by omega), ← hq, ih _ (by omega), ih _ (by omega)]
          congr 1
          exact Finset.sum_congr rfl fun l hl => by rw [ih _ (Finset.mem_range.mp hl)]
    have hpq' : p = q := funext hpq
    subst hpq'
    exact ⟨h0, hBoundsEq, fun a ha b hb => hmul a ha b hb⟩
  · rintro ⟨h0, hBoundsEq, hmul⟩
    refine ⟨q, ((hCriterion6 A g C q hg hC).1).mpr ⟨h0, hBoundsEq, fun j hj => ?_, hmul⟩, fun j => ?_⟩
    · rw [hq, extend_point_recursion _ _ hg (by omega)]
    · rw [hq, extend_point_eq_of_lt _ _ j.2, hw]
      simp [j.2]


private theorem seminorm_sum_range_le (ν : RingSeminorm A) (f : ℕ → A) (K : ℕ) :
    ν (∑ l ∈ Finset.range K, f l) ≤ ∑ l ∈ Finset.range K, ν (f l) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact (map_add_le_add ν _ _).trans (by linarith)

private theorem seminorm_mul_sub_sum_le (ν : RingSeminorm A) {x y : A} (c p : ℕ → A) {K s T : ℕ} (hLeT7 : s ≤ T)
    (hx : ν x ≤ 2 ^ T) (hy : ν y ≤ 2 ^ T) (hc : ∀ l < K, ν (c l) ≤ 2 ^ s) (hp : ∀ l < K, ν (p l) ≤ 2 ^ T) :
    ν (x * y - ∑ l ∈ Finset.range K, c l * p l) ≤ 2 ^ (2 * T + K) := by
  have hPowDouble : (2 : ℝ) ^ T * 2 ^ T = 2 ^ (2 * T) := by rw [← pow_add]; ring_nf
  have h1 : ν (x * y) ≤ 2 ^ (2 * T) :=
    (map_mul_le_mul ν x y).trans (hPowDouble ▸ mul_le_mul hx hy (apply_nonneg _ _) (by positivity))
  have h2 : ∑ l ∈ Finset.range K, ν (c l * p l) ≤ ∑ _l ∈ Finset.range K, (2 : ℝ) ^ (2 * T) := by
    refine Finset.sum_le_sum fun l hl => (map_mul_le_mul ν _ _).trans ?_
    have hl' := Finset.mem_range.1 hl
    calc ν (c l) * ν (p l) ≤ 2 ^ s * 2 ^ T := mul_le_mul (hc l hl') (hp l hl') (apply_nonneg _ _) (by positivity)
      _ = 2 ^ (s + T) := by rw [pow_add]
      _ ≤ 2 ^ (2 * T) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  have hK : ((K + 1 : ℕ) : ℝ) ≤ 2 ^ K := by exact_mod_cast Nat.lt_two_pow_self
  push_cast at hK
  calc ν (x * y - ∑ l ∈ Finset.range K, c l * p l)
      ≤ ν (x * y) + ν (∑ l ∈ Finset.range K, c l * p l) := map_sub_le_add ν _ _
    _ ≤ 2 ^ (2 * T) + K * 2 ^ (2 * T) := add_le_add h1 ((seminorm_sum_range_le ν _ K).trans h2)
    _ = (K + 1) * 2 ^ (2 * T) := by ring
    _ ≤ 2 ^ K * 2 ^ (2 * T) := mul_le_mul_of_nonneg_right hK (by positivity)
    _ = 2 ^ (2 * T + K) := by rw [← pow_add, add_comm]

private theorem seminorm_extend_point_le {g s : ℕ} (hg : 0 < g) (ν : RingSeminorm A) (F : ℕ → A⸨X⸩) (v : ℕ → A)
    (hWitness : ∀ j < 4 * g + 2, ν (v j) ≤ 2)
    (hc : ∀ j ≤ 8 * g + 2, ∀ l : ℕ, ν ((F (2 * g) * F (j - 2 * g)).coeff (-(l : ℤ))) ≤ 2 ^ s) :
    ∀ n ≤ 8 * g + 2, ∀ j ≤ n, ν (extendPointCoordinates g F v j) ≤ 2 ^ ((s + 2) * 4 ^ n) := by
  have hbase : ∀ n j, j < 4 * g + 2 → ν (extendPointCoordinates g F v j) ≤ 2 ^ ((s + 2) * 4 ^ n) := by
    intro n j hj
    rw [extend_point_eq_of_lt F v hj]
    refine (hWitness j hj).trans ?_
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ((s + 2) * 4 ^ n) := pow_le_pow_right₀ (by norm_num) (Nat.one_le_iff_ne_zero.2 (by positivity))
  intro n
  induction n with
  | zero =>
    intro _ j hj
    exact hbase 0 j (by omega)
  | succ n ih =>
    intro hn j hj
    have ih' := ih (by omega)
    have hmono : (s + 2) * 4 ^ n ≤ (s + 2) * 4 ^ (n + 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    rcases Nat.lt_or_ge n j with hjn | hjn
    · have hj1 : j = n + 1 := by omega
      subst hj1
      rcases Nat.lt_or_ge (n + 1) (4 * g + 2) with hlt | hle
      · exact hbase _ _ hlt
      rw [extend_point_recursion F v hg hle]
      have hA : s ≤ (s + 2) * 4 ^ n := le_trans (by omega) (Nat.le_mul_of_pos_right _ (by positivity))
      refine (seminorm_mul_sub_sum_le ν           _ _ hA (ih' _ (by omega)) (ih' _ (by omega))
        (fun l _ => hc (n + 1) hn l) (fun l hl => ih' l (by omega))).trans
        (pow_le_pow_right₀ (by norm_num) ?_)
      have h4 : n < 4 ^ n := Nat.lt_pow_self (by norm_num)
      rw [pow_succ]
      nlinarith
    · exact (ih' j hjn).trans (pow_le_pow_right₀ (by norm_num) hmono)

end Sequence

private theorem scaled_iterate_bound_le_ex_add_one {g : ℕ} (hg : 0 < g) :
    2 * ((ex (ex (ex^[20 * (9 * g + 3)] g)) + 2) * 4 ^ (8 * g + 2)) + (8 * g + 3) ≤ ex (towerBound6 g) + 1 := by
  have hsq := four_mul_add_two_sq_le_iterate_ex g
  have h1 := two_mul_add_one_le_ex (ex^[20 * (9 * g + 3)] g)
  have h2 := two_mul_add_one_le_ex (ex (ex^[20 * (9 * g + 3)] g))
  unfold towerBound6
  generalize ex^[20 * (9 * g + 3)] g = s0 at hsq h1 h2 ⊢
  generalize ex (ex s0) = x at h2 ⊢
  have hx : 16 * g + 8 ≤ x := by nlinarith
  have h4 : 4 ^ (8 * g + 2) ≤ 2 ^ x := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlt : x < 2 ^ x := Nat.lt_two_pow_self
  have hA : 2 * ((x + 2) * 4 ^ (8 * g + 2)) + (8 * g + 3) ≤ (x + 2) * 2 ^ (x + 2) := by
    have e : 2 ^ (x + 2) = 2 ^ x * 4 := by rw [pow_add]; norm_num
    rw [e]
    have h5 : (x + 2) * 4 ^ (8 * g + 2) ≤ (x + 2) * 2 ^ x := Nat.mul_le_mul_left _ h4
    have hLeMulPow : x + 2 ≤ (x + 2) * 2 ^ x := Nat.le_mul_of_pos_right _ (by positivity)
    nlinarith
  have hB : (x + 2) * 2 ^ (x + 2) ≤ (8 * x + 2) ^ (8 * x + 2) :=
    calc (x + 2) * 2 ^ (x + 2) ≤ (8 * x + 2) * (8 * x + 2) ^ (x + 2) :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
      _ = (8 * x + 2) ^ (x + 3) := by ring
      _ ≤ (8 * x + 2) ^ (8 * x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  unfold ex
  omega

private theorem quadratic_le_iteration_bound {g : ℕ} (hg : 0 < g) : 1 + (4 * g + 2) + (4 * g + 2) * (4 * g + 2) ≤ genusBound2 g := by
  have h := scaled_genus_square_le_bound hg
  have h2 : (4 * g + 2) ^ 2 ≤ (4 * g + 2) ^ 2 * (2 * towerBound6 g + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  nlinarith

private theorem map_aeval_int {σ S T : Type} [CommRing S] [CommRing T] (φ : S →+* T) (x : σ → S)
    (P : MvPolynomial σ ℤ) : φ (aeval x P) = aeval (φ ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C n => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP]

theorem bounded_point_equations : BoundedPointEquationReduction := by
  intro hE hCriterion6 g N S co hg hS hinj hSelection
  classical
  obtain ⟨R, _, t, C, ht, hTProp, hCS, hsurj, hLiftSpec12, hCTail⟩ := hE.saturated_of_lift_base g N S co hg hS hSelection
  set γ : Option (Fin N ⊕ Fin (4 * g + 2)) → MvPolynomial (Fin (4 * g + 2)) R :=
    fun o => o.elim (MvPolynomial.C t) (Sum.elim (fun p => MvPolynomial.C (C.coordValue3 co p)) X) with hγ
  have hSurj : Function.Surjective (aeval γ : MvPolynomial _ ℤ → MvPolynomial (Fin (4 * g + 2)) R) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C r =>
      obtain ⟨Q, hQ⟩ := hsurj r
      refine ⟨rename (Option.map Sum.inl) Q, ?_⟩
      have hc : γ ∘ Option.map Sum.inl = (MvPolynomial.C ∘ fun o : Option (Fin N) => o.elim t (C.coordValue3 co)) := by
        funext o
        cases o <;> rfl
      rw [aeval_rename, ← hQ, map_aeval_int MvPolynomial.C, hc]
      rfl
    | add P Q hP hQ =>
      obtain ⟨a, rfl⟩ := hP
      obtain ⟨b, rfl⟩ := hQ
      exact ⟨a + b, map_add _ _ _⟩
    | mul_X P j hP =>
      obtain ⟨a, rfl⟩ := hP
      exact ⟨a * X (some (Sum.inr j)), by simp [γ]⟩
  obtain ⟨ν, hNuNorm, hNuBound, hlift⟩ := hE.norm.1 _ _ γ hSurj
  have hF := hCTail _ MvPolynomial.C ν hNuNorm (hNuBound none) (fun p => hNuBound (some (Sum.inl p)))
  set F : ℕ → (MvPolynomial (Fin (4 * g + 2)) R)⸨X⸩ := fun j => (C.map MvPolynomial.C).f j with hFDef
  obtain ⟨-, hy, -, -, -⟩ := hE.rowSchedule _ ν hNuNorm
  set s0 := ex^[20 * (9 * g + 3)] g with hs0
  have hFBound : ∀ j ≤ 8 * g + 2, HasBoundedCoeffs ν s0 (F j) := fun j hj =>
    (hy _ _ (hF j)).1 _ (monotone_iterate_ex g (by omega))
  have hpc : ∀ i ≤ 8 * g + 2, ∀ j ≤ 8 * g + 2, ∀ l : ℕ, ν ((F i * F j).coeff (-(l : ℤ))) ≤ 2 ^ ex (ex s0) :=
    fun i hi j hj l => (hy _ _ ((hy _ _ ((hy _ _ (hFBound i hi)).2.2.2.2.1 _ (hFBound j hj))).1 _
      (two_mul_add_one_le_ex s0))).2.2.2.2.2 _ (by omega)
  set v₀ : ℕ → MvPolynomial (Fin (4 * g + 2)) R := fun j => if h : j < 4 * g + 2 then X ⟨j, h⟩ else 0 with hv₀
  set p := extendPointCoordinates g F v₀ with hp
  have hWitness : ∀ j < 4 * g + 2, ν (v₀ j) ≤ 2 := fun j hj => by
    rw [show v₀ j = γ (some (Sum.inr ⟨j, hj⟩)) by simp [v₀, hj, γ]]
    exact hNuBound _
  set T := (ex (ex s0) + 2) * 4 ^ (8 * g + 2) with hT
  have hpT : ∀ j ≤ 8 * g + 2, ν (p j) ≤ 2 ^ T :=
    seminorm_extend_point_le hg ν F v₀ hWitness (fun j hj l => hpc _ (by omega) _ (by omega) l) _ le_rfl
  have hLeT7 : ex (ex s0) ≤ T := by
    exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by positivity))
  have hSZero := scaled_iterate_bound_le_ex_add_one hg
  rw [← hs0] at hSZero
  set σ := ex (towerBound6 g) + 1 with hσ
  have hPowLe : (2 : ℝ) ^ (2 * T + (8 * g + 3)) ≤ 2 ^ σ := pow_le_pow_right₀ (by norm_num) hSZero
  have hSumLe : (2 : ℝ) ^ T + 2 ^ T ≤ 2 ^ σ := by
    rw [← two_mul, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  set eqn : Unit ⊕ (Fin (4 * g + 2) ⊕ Fin (4 * g + 2) × Fin (4 * g + 2)) → MvPolynomial (Fin (4 * g + 2)) R :=
    Sum.elim (fun _ => p 0 - 1) (Sum.elim (fun j => if (j : ℕ) ∈ S then p j else 0)
      fun pair => p pair.1 * p pair.2 - ∑ l ∈ Finset.range (8 * g + 3), (F pair.1 * F pair.2).coeff (-(l : ℤ)) * p l) with hVPrimeSq
  have hbound : ∀ e, ν (eqn e) ≤ 2 ^ σ := by
    rintro (_ | j | ⟨a, b⟩)
    · refine (map_sub_le_add ν _ _).trans ?_
      have h1 : ν 1 ≤ 2 ^ T := hNuNorm.trans (one_le_pow₀ (by norm_num))
      exact (add_le_add (hpT 0 (by omega)) h1).trans hSumLe
    · simp only [eqn, Sum.elim_inr, Sum.elim_inl]
      split_ifs
      · exact (hpT _ (by omega)).trans ((le_add_of_nonneg_right (by positivity)).trans hSumLe)
      · rw [map_zero]; positivity
    · simp only [eqn, Sum.elim_inr]
      exact (seminorm_mul_sub_sum_le ν _ _ hLeT7 (hpT _ (by omega)) (hpT _ (by omega))
        (fun l hl => hpc _ (by omega) _ (by omega) l) (fun l hl => hpT _ (by omega))).trans hPowLe
  have hQ : ∀ e, ∃ Q, Bounded2 (σ + 1) Q ∧ aeval γ Q = eqn e := fun e => hlift _ σ (hbound e)
  choose Q hQ using hQ
  have hP : ∀ e, ∃ P : MvPolynomial (Fin N ⊕ Fin (4 * g + 2)) ℤ, Bounded2 (genusBound2 g) P ∧
      ∀ (L : Type) [CommRing L] (x : Fin N ⊕ Fin (4 * g + 2) → L) (t' : L), (small g : L) * t' = 1 →
        aeval x P = (small g : L) ^ (σ + 1) * aeval (fun o => o.elim t' x) (Q e) := by
    intro e
    obtain ⟨P, hP1, hP2⟩ := hE.norm.2 _ (small g) _ (Q e) (hQ e).1
    refine ⟨P, ⟨hP1.1.trans ?_, hP1.2.trans (Nat.pow_le_pow_right two_pos ?_)⟩, fun L _ x t' ht' => hP2 L x t' ht'⟩
    all_goals exact scale_small_product_le_bound hg
  choose P hPb hPe using hP
  have hcard : Fintype.card (Unit ⊕ (Fin (4 * g + 2) ⊕ Fin (4 * g + 2) × Fin (4 * g + 2))) ≤ genusBound2 g := by
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
    have := quadratic_le_iteration_bound hg
    omega
  set eq := Fintype.equivFin (Unit ⊕ (Fin (4 * g + 2) ⊕ Fin (4 * g + 2) × Fin (4 * g + 2)))
  refine ⟨fun k => if h : k.1 < Fintype.card (Unit ⊕ (Fin (4 * g + 2) ⊕ Fin (4 * g + 2) × Fin (4 * g + 2)))
    then P (eq.symm ⟨k.1, h⟩) else 0, fun k => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact hPb _
    · exact ⟨by simp, by simp⟩
  intro L _ _ D v hD
  obtain ⟨hDProp, hDE, hDN, hDTail⟩ := hD
  have hs : (small g : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  obtain ⟨ρ, rfl⟩ := hLiftSpec12 L D hs hDProp hDN hDTail
  set ρ' : MvPolynomial (Fin (4 * g + 2)) R →+* L := MvPolynomial.eval₂Hom ρ v with hRhoBound2
  have hRhoT : ρ t = (small g : L)⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    simpa using congrArg ρ ht
  have hRhoComp : ρ' ∘ γ = fun o => o.elim (small g : L)⁻¹ (Sum.elim ((C.map ρ).coordValue3 co) v) := by
    funext o
    rcases o with _ | p | j
    · simp [γ, ρ', hRhoT]
    · simp [γ, ρ', SaturatedFiltration.coordValue3, SaturatedFiltration.c, SaturatedFiltration.map, HahnSeries.map_coeff]
    · simp [γ, ρ']
  have hEqnIff : ∀ e, aeval (Sum.elim ((C.map ρ).coordValue3 co) v) (P e) = 0 ↔ ρ' (eqn e) = 0 := by
    intro e
    rw [hPe e L _ _ (mul_inv_cancel₀ hs), ← hRhoComp, ← map_aeval_int]
    erw [(hQ e).2]
    rw [mul_eq_zero]
    simp [hs]
  set vExt : ℕ → L := fun j => if h : j < 4 * g + 2 then v ⟨j, h⟩ else 0 with hFactorEq13
  have hFMap : (fun i => (F i).map ρ') = (C.map ρ).f := by
    funext i
    ext n
    simp [F, ρ', SaturatedFiltration.map, HahnSeries.map_coeff]
  have hVZero : ρ' ∘ v₀ = vExt := by
    funext j
    by_cases h : j < 4 * g + 2 <;> simp [v₀, vExt, h, ρ']
  have hpL : ∀ j, ρ' (p j) = extendPointCoordinates g (C.map ρ).f vExt j := fun j => by
    rw [hp, map_extend_point_coordinates, hFMap, hVZero]
  have hCoeffMul : ∀ a b (n : ℤ), ρ' ((F a * F b).coeff n) = ((C.map ρ).f a * (C.map ρ).f b).coeff n := by
    intro a b n
    rw [← coeff_mul_mapped_series, ← congrFun hFMap a, ← congrFun hFMap b]
  have hEqnsIff : (∀ e, ρ' (eqn e) = 0) ↔ (extendPointCoordinates g (C.map ρ).f vExt 0 = 1 ∧
      (∀ j ∈ (C.map ρ).order_nonpos_and_gap_encard_eq, extendPointCoordinates g (C.map ρ).f vExt j = 0) ∧ ∀ a ≤ 4 * g + 1, ∀ b ≤ 4 * g + 1,
        extendPointCoordinates g (C.map ρ).f vExt a * extendPointCoordinates g (C.map ρ).f vExt b =
          StepBounds.nonpositiveCoeffPairing (extendPointCoordinates g (C.map ρ).f vExt) ((C.map ρ).f a * (C.map ρ).f b)) := by
    have e1 : ρ' (eqn (Sum.inl ())) = extendPointCoordinates g (C.map ρ).f vExt 0 - 1 := by simp [eqn, hpL]
    have e2 : ∀ j : Fin (4 * g + 2), ρ' (eqn (Sum.inr (Sum.inl j))) =
        if (j : ℕ) ∈ S then extendPointCoordinates g (C.map ρ).f vExt j else 0 := fun j => by
      simp only [eqn, Sum.elim_inr, Sum.elim_inl]
      split_ifs <;> simp [hpL]
    have hEqnPair : ∀ a b : Fin (4 * g + 2), ρ' (eqn (Sum.inr (Sum.inr (a, b)))) =
        extendPointCoordinates g (C.map ρ).f vExt a * extendPointCoordinates g (C.map ρ).f vExt b -
          StepBounds.nonpositiveCoeffPairing (extendPointCoordinates g (C.map ρ).f vExt) ((C.map ρ).f a * (C.map ρ).f b) := fun a b => by
      rw [value_basis_mul_eq_bounded_sum _ hDE (by omega) (by omega)]
      simp [eqn, hpL, hCoeffMul, map_sum]
    have hBoundsEq : (C.map ρ).order_nonpos_and_gap_encard_eq = S := hDTail
    constructor
    · intro h
      refine ⟨sub_eq_zero.mp (e1 ▸ h _), fun j hj => ?_, fun a ha b hb => ?_⟩
      · have hj' : j < 4 * g + 2 := by have := (hS.2 j (hBoundsEq ▸ hj)).2; omega
        have hJMem : j ∈ S := hBoundsEq ▸ hj
        have := e2 ⟨j, hj'⟩
        rw [h] at this
        simp only [hJMem, ↓reduceIte] at this
        exact this.symm
      · have := hEqnPair ⟨a, by omega⟩ ⟨b, by omega⟩
        rw [h] at this
        exact sub_eq_zero.mp this.symm
    · rintro ⟨h0, hgp, hab⟩ (_ | j | ⟨a, b⟩)
      · rw [e1, h0, sub_self]
      · rw [e2]
        split_ifs with hj
        · exact hgp _ (hBoundsEq ▸ hj)
        · rfl
      · rw [hEqnPair, hab _ (by omega) _ (by omega), sub_self]
  rw [← exists_point_iff_extension_tests hCriterion6 hg _ hDProp v] at hEqnsIff
  rw [← hEqnsIff]
  constructor
  · intro hk e
    have hi := (eq e).2
    have := hk ⟨_, hi.trans_le hcard⟩
    simp only [hi, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply] at this
    exact (hEqnIff e).1 this
  · intro hk k
    dsimp only
    split_ifs with h
    · exact (hEqnIff _).2 (hk _)
    · simp

end ArithmeticCore.MilnorWood2.StepBounds.Scheme2
