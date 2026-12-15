/- Reading edition
Proves that a midpoint-convex real sequence bounded above by a linear function of slope s
has first increment at most s. Also derives a closedness-based bound from height and
origin hypotheses.
-/

import P.SurfaceInequalities.H.HeightVolumeStatementsAndReductions
import P.SurfaceInequalities.U.UnitNormsAndMonomialOrderFacts
import P.Arithmetic.F.FrameDerivationAtUniformizer

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem first_diff_le_slope_of_convex (d : ℕ → ℝ) (s C : ℝ) (h : ∀ j, 2 * d (j + 1) ≤ d j + d (j + 2)) (hb : ∀ j, d j ≤ j * s + C) :
    d 1 - d 0 ≤ s := by
  have h1 : ∀ j, d 1 - d 0 ≤ d (j + 1) - d j := fun j => by
    induction j with
    | zero => exact le_rfl
    | succ j ih => linarith [h j]
  have h2 : ∀ j : ℕ, d 0 + j * (d 1 - d 0) ≤ d j := fun j => by
    induction j with
    | zero => simp
    | succ j ih => push_cast; linarith [h1 j]
  by_contra hn
  push Not at hn
  obtain ⟨j, hj⟩ := exists_nat_gt ((C - d 0) / (d 1 - d 0 - s))
  rw [div_lt_iff₀ (by linarith)] at hj
  linarith [h2 j, hb j]

theorem weight_level_one : WeightLevelOneReduction := by
  intro hMain38 hAux hLocalRefinement hExtra L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy Y ι _ _ _ _ _ Λ N hT l D a hl hm hP hH
  have := hx.closed
  obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hl
  obtain ⟨_, p, hp⟩ := hT.orderedProjections
  have hF := hMain38 L Ω K t x ht hx B hB
  set A := finsetDivisor K ({1, u} : Finset F) with hA
  have eA : Vojta L Ω A := effective_valClosure (hasNonzero_pair_one u)
  have hAdjEq : listPoleDivisor K [u] = A := by simp [listPoleDivisor, hA]
  rw [hAdjEq] at hH
  let E : ℕ → RationalDivisor K := fun j => D + (j : ℚ) • A
  have hEStep : ∀ j, E (j + 1) = E j + A := fun j => by simp only [E]; push_cast; module
  have hpos : ∀ j i, IsHighDegreeRepresentable L t y B (N i + E j) := fun j i => by
    have e : N i + E j = N i + D + (j : ℚ) • A := (add_assoc _ _ _).symm
    refine ⟨e ▸ (hP i).1.add ((towerSubmodules_valClosure (hasNonzero_pair_one u)).nat_cast_smul j), (hP i).2.trans ?_⟩
    have := hF.2.2.2.2 _ (effective_qsmul_of_nonneg (q := j) (by positivity) eA)
    rw [e, scaledIntersection, scaledIntersection, map_add _ (N i + D)]
    gcongr; linarith
  let r : ℕ → ℝ := fun j => ∑ i, fiberEulerCharacteristic t y B (N i + E j)
  have hr : ∀ j, r j + r (j + 2) = 2 * r (j + 1) := fun j => by
    simp only [r, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hEStep, fiberEulerCharacteristic, scaledIntersection, map_add]; ring
  let S : ℕ → Set ℝ := fun j => {z | ∃ (ν : NormalizedPlace L t → Y → ℝ≥0) (U : Submodule Ω Y), NormBallContained (Λ (E j)) ν U ∧
    (finrank Ω U : ℝ) = r j ∧ avgLogCovolume ν U = z}
  choose C hC using fun i => hExtra L Ω K t x ht hx B hB F y hy (N i + D) u (hP i) hm
  have hb : ∀ j, ∀ z ∈ S j, z ≤ j * (∑ i, scaledIntersection Ω y B (N i + D) A) + ∑ i, C i := by
    rintro j _ ⟨ν, U, h1, h2, rfl⟩
    obtain ⟨ν', U', -, e, hRefine, hRefineSpec⟩ := hLocalRefinement L Ω K t x ht hx B hB F y hy Y ι _ p _ ν U (hp (E j)) h1
    rw [e, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => hC i j _ _ ?_ ?_
    · rw [add_assoc]; exact (hRefine i).1
    · rw [add_assoc]; exact (hRefineSpec (hpos j)).2 h2 i
  have hs : ∀ j, ∀ z ∈ S (j + 1), ∃ z₀ ∈ S j, ∃ z₂ ∈ S (j + 2), z₀ + z₂ = 2 * z := by
    rintro j _ ⟨ν, U, h1, h2, rfl⟩
    obtain ⟨nuStart, ν₂, U₀, U₂, a₀, a₂, e1, e2, k₀, k₂⟩ := hAux L Ω t ht Y ν U
      ((LinearMap.lsmul F Y u).restrictScalars Ω) h1.1
    have i₀ : NormBallContained (Λ (E j)) nuStart U₀ := ⟨a₀, fun b V hV φ hφ hn => by
      obtain ⟨m1, hDeriv38, hDerivEq33, hTail33⟩ := k₀ b φ hφ hn
      have n1 := h1.2 b V hV _ m1 hDeriv38
      have hApplied := h1.2 b V hV _ hDerivEq33 hTail33
      rw [hEStep] at n1 hApplied
      exact hT.down _ u V φ n1 hApplied⟩
    have i₂ : NormBallContained (Λ (E (j + 2))) ν₂ U₂ := ⟨a₂, fun b V hV φ hφ hn => by
      obtain ⟨ψ, m1, χ, hDeriv38, hDerivEq33, hTail33, rfl⟩ := k₂ b φ hφ hn
      rw [hEStep]
      exact hT.up _ u V ψ (h1.2 b V hV _ m1 hDerivEq33) χ (h1.2 b V hV _ hDeriv38 hTail33)⟩
    obtain ⟨_, _, -, -, -, k⟩ := hLocalRefinement L Ω K t x ht hx B hB F y hy Y ι _ p _ nuStart U₀ (hp _) i₀
    obtain ⟨_, _, -, -, -, k'⟩ := hLocalRefinement L Ω K t x ht hx B hB F y hy Y ι _ p _ ν₂ U₂ (hp _) i₂
    have b₀ : (finrank Ω U₀ : ℝ) ≤ r j := (k (hpos j)).1
    have b₂ : (finrank Ω U₂ : ℝ) ≤ r (j + 2) := (k' (hpos _)).1
    have hRankSum : (finrank Ω U₀ : ℝ) + finrank Ω U₂ = 2 * finrank Ω U := by exact_mod_cast e1
    exact ⟨_, ⟨nuStart, U₀, i₀, by linarith [hr j], rfl⟩, _, ⟨ν₂, U₂, i₂, by linarith [hr j], rfl⟩, e2⟩
  obtain ⟨ν, U, h1, h2, h3⟩ := hH
  have e1 : E 1 = D + A := by simp [E]
  have e0 : E 0 = D := by simp [E]
  have m1 : avgLogCovolume ν U ∈ S 1 := ⟨ν, U, e1 ▸ h1, by simp only [r, e1]; exact h2, rfl⟩
  have hNonempty : ∀ j, (S (j + 1)).Nonempty := fun j => by
    induction j with
    | zero => exact ⟨_, m1⟩
    | succ j ih =>
      obtain ⟨z, hz⟩ := ih
      obtain ⟨_, -, z₂, h, -⟩ := hs j z hz
      exact ⟨z₂, h⟩
  have ne : ∀ j, (S j).Nonempty := fun j => by
    obtain ⟨z, hz⟩ := hNonempty j
    obtain ⟨z₀, h, -⟩ := hs j z hz
    exact ⟨z₀, h⟩
  have hBdd : ∀ j, BddAbove (S j) := fun j => ⟨_, hb j⟩
  have key := first_diff_le_slope_of_convex (fun j => sSup (S j)) _ _ (fun j => by
    have : sSup (S (j + 1)) ≤ (sSup (S j) + sSup (S (j + 2))) / 2 := csSup_le (ne _) fun z hz => by
      obtain ⟨z₀, h₀, z₂, h₂, e⟩ := hs j z hz
      linarith [le_csSup (hBdd _) h₀, le_csSup (hBdd _) h₂]
    linarith) fun j => csSup_le (ne j) (hb j)
  obtain ⟨_, ⟨nuStart, U₀, i₀, r₀, rfl⟩, hz⟩ := exists_lt_of_lt_csSup (ne 0) (sub_one_lt (sSup (S 0)))
  refine ⟨nuStart, U₀, e0 ▸ i₀, by simpa only [r, e0] using r₀, ?_⟩
  have h4 := le_csSup (hBdd 1) m1
  have h5 : ∑ i, scaledIntersection Ω y B (N i + D) (N i + D) / 2 + ∑ i, scaledIntersection Ω y B (N i + D) A ≤
      ∑ i, scaledIntersection Ω y B (N i + (D + A)) (N i + (D + A)) / 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (finrank Ω⟮y⟯ F)) (pairing_closure_effective_nonneg hB (hasNonzero_pair_one u) eA)
    rw [← add_assoc]
    generalize N i + D = M
    simp only [scaledIntersection, map_add, LinearMap.add_apply, hB.symm A M]
    linarith
  simp only [List.length_singleton, Nat.cast_one] at key ⊢
  linarith

theorem bound_of_closed_height_origin : SingleShiftInductionReduction := by
  intro hMain38 hAux2 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy Y ι _ _ _ _ _ Λ N hT l
  have := hx.closed
  have hF := hMain38 L Ω K t x ht hx B hB
  induction l with
  | nil => intro D a _ _ _ h; simpa [listPoleDivisor_nil] using h
  | cons u l ih =>
    intro D a _ hm hP h
    rw [listPoleDivisor_cons, ← add_assoc] at h
    have h1 := ih _ a trivial (fun v hWitness => hm v (by simp [hWitness])) (fun i => by
      rw [← add_assoc]
      refine ⟨(hP i).1.add (towerSubmodules_valClosure (hasNonzero_pair_one u)), (hP i).2.trans ?_⟩
      have := hF.2.2.2.2 _ (effective_valClosure (hasNonzero_pair_one u))
      rw [scaledIntersection, scaledIntersection, map_add _ (N i + D)]
      gcongr; linarith) h
    have h2 := hAux2 L Ω K t x ht hx B hB F y hy Y ι Λ N hT [u] D (a + l.length) rfl
      (fun v hWitness => hm v (by simp [List.mem_singleton.mp hWitness])) hP (by simpa [listPoleDivisor] using h1)
    simpa [add_assoc] using h2

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
