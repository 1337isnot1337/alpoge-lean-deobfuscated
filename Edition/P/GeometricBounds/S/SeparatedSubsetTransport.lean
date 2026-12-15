/- Reading edition
Uses lexicographic sorting permutations of injective complex configurations and the floor
of angle over π to build locally constant, 2π-periodic transported boundary points for
every proper separated index subset.
-/

import P.GeometricBounds.O.OrderAndAnalyticReductionAssembly

noncomputable section

open Set Filter Topology Equiv

namespace ArithmeticCore.MilnorWood2.Order
open Hyperbolic2 (ComplexVec)

variable {d : ℕ}

private def lexCoordinates (y : ComplexVec d) (i : Fin d) : ℝ ×ₗ ℝ := toLex ((y i).re, (y i).im)

private def lexRankPerm (y : ComplexVec d) : Perm (Fin d) := (Tuple.sort (lexCoordinates y))⁻¹

private theorem lex_key_lt_iff (y y' : ComplexVec d) (i j : Fin d) :
    lexCoordinates y i < lexCoordinates y' j ↔ (y i).re < (y' j).re ∨ (y i).re = (y' j).re ∧ (y i).im < (y' j).im :=
  Prod.Lex.toLex_lt_toLex

private theorem lex_coordinates_injective {y : ComplexVec d} (hy : Function.Injective y) :
    Function.Injective (lexCoordinates y) := by
  intro i j h
  apply hy
  simp only [lexCoordinates, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  exact Complex.ext h.1 h.2

private theorem sort_perm_lt_iff {y : ComplexVec d} (hy : Function.Injective y) (i j : Fin d) :
    lexRankPerm y i < lexRankPerm y j ↔ lexCoordinates y i < lexCoordinates y j := by
  have hm : StrictMono (lexCoordinates y ∘ Tuple.sort (lexCoordinates y)) :=
    (Tuple.monotone_sort _).strictMono_of_injective
      ((lex_coordinates_injective hy).comp (Tuple.sort _).injective)
  have h := hm.lt_iff_lt (a := lexRankPerm y i) (b := lexRankPerm y j)
  simp only [Function.comp_apply, lexRankPerm, Perm.inv_def, Equiv.apply_symm_apply] at h
  exact h.symm

private def PreservesCoordinateOrders (y y' : ComplexVec d) : Prop :=
  ∀ i j, ((y i).re < (y j).re → (y' i).re < (y' j).re) ∧ ((y i).im < (y j).im → (y' i).im < (y' j).im)

private theorem eventually_small_diff_perturbation (y : ComplexVec d) : ∀ᶠ y' in 𝓝 y, PreservesCoordinateOrders y y' := by
  unfold PreservesCoordinateOrders
  simp only [eventually_all]
  intro i j
  have hReCont : ∀ k, Continuous fun y' : ComplexVec d => (y' k).re := fun k =>
    Complex.continuous_re.comp (continuous_apply k)
  have hContIm : ∀ k, Continuous fun y' : ComplexVec d => (y' k).im := fun k =>
    Complex.continuous_im.comp (continuous_apply k)
  refine Eventually.and ?_ ?_
  · by_cases h : (y i).re < (y j).re
    · filter_upwards [(hReCont i).continuousAt.eventually_lt (hReCont j).continuousAt h] with y' h' _ using h'
    · exact Eventually.of_forall fun _ h' => absurd h' h
  · by_cases h : (y i).im < (y j).im
    · filter_upwards [(hContIm i).continuousAt.eventually_lt (hContIm j).continuousAt h] with y' h' _ using h'
    · exact Eventually.of_forall fun _ h' => absurd h' h

private theorem exp_neg_mul_I_re (φ : ℝ) (w : ℂ) :
    (Complex.exp (-φ * Complex.I) * w).re = w.re * Real.cos φ + w.im * Real.sin φ := by
  rw [show -(φ : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_im, Complex.I_re, Complex.I_im, Real.cos_neg, Real.sin_neg]
  ring

private theorem separated_pos_projection {S : Finset (Fin d)} {y : ComplexVec d} {φ : ℝ} (h : IsSeparatedByAngle S y φ) {i j : Fin d}
    (hi : i ∈ S) (hj : j ∉ S) : 0 < (y j - y i).re * Real.cos φ + (y j - y i).im * Real.sin φ := by
  have := h i hi j hj
  rwa [exp_neg_mul_I_re] at this

private theorem sin_sign_of_floor_parity (φ : ℝ) :
    (Even ⌊φ / Real.pi⌋ → 0 ≤ Real.sin φ) ∧ (¬Even ⌊φ / Real.pi⌋ → Real.sin φ ≤ 0) := by
  set k := ⌊φ / Real.pi⌋
  have hk : (k : ℝ) * Real.pi ≤ φ := by
    have := Int.floor_le (φ / Real.pi)
    rwa [le_div_iff₀ Real.pi_pos] at this
  have hk' : φ < (k + 1) * Real.pi := by
    have := Int.lt_floor_add_one (φ / Real.pi)
    rwa [div_lt_iff₀ Real.pi_pos] at this
  have hSinShift : Real.sin φ = (-1) ^ k * Real.sin (φ - k * Real.pi) := by
    rw [← Real.sin_add_int_mul_pi, sub_add_cancel]
  have ht : 0 ≤ Real.sin (φ - k * Real.pi) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  refine ⟨fun he => ?_, fun ho => ?_⟩
  · rw [hSinShift, he.neg_one_zpow, one_mul]
    exact ht
  · rw [hSinShift, (Int.not_even_iff_odd.mp ho).neg_one_zpow]
    linarith

private theorem re_order_of_separated_pi_multiple {S : Finset (Fin d)} {y : ComplexVec d} {k : ℤ} (h : IsSeparatedByAngle S y (k * Real.pi))
    {i j : Fin d} (hi : i ∈ S) (hj : j ∉ S) :
    (Even k → (y i).re < (y j).re) ∧ (¬Even k → (y j).re < (y i).re) := by
  have := separated_pos_projection h hi hj
  rw [Real.sin_int_mul_pi, Real.cos_int_mul_pi, mul_zero, add_zero, Complex.sub_re] at this
  refine ⟨fun he => ?_, fun ho => ?_⟩
  · rw [he.neg_one_zpow] at this
    linarith
  · rw [(Int.not_even_iff_odd.mp ho).neg_one_zpow] at this
    linarith

private theorem lift_one (B : PermutationLiftSystem d) : B.lift 1 = 1 := by
  have h := B.lift_mul 1 1 fun p q hpq hqp => absurd hqp (by simpa using hpq.le)
  rw [mul_one] at h
  exact left_eq_mul.mp h

private theorem sort_perm_preserves_inversions {x x' x'' : ComplexVec d} (hx : Function.Injective x)
    (hx' : Function.Injective x') (hx'' : Function.Injective x'') (h₁ : PreservesCoordinateOrders x x')
    (h₂ : PreservesCoordinateOrders x' x'') : PreservesInversions (lexRankPerm x' * (lexRankPerm x)⁻¹) (lexRankPerm x'' * (lexRankPerm x')⁻¹) := by
  intro p q hpq hqp
  obtain ⟨i, rfl⟩ := (lexRankPerm x).surjective p
  obtain ⟨j, rfl⟩ := (lexRankPerm x).surjective q
  simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply] at hqp ⊢
  rw [sort_perm_lt_iff hx, lex_key_lt_iff] at hpq
  rw [sort_perm_lt_iff hx', lex_key_lt_iff] at hqp
  rw [sort_perm_lt_iff hx'', lex_key_lt_iff]
  rcases hpq with h | ⟨-, h⟩
  · have := (h₁ i j).1 h
    rcases hqp with h' | ⟨h', -⟩ <;> linarith
  · have hContIm := (h₁ i j).2 h
    rcases hqp with h' | ⟨-, h'⟩
    · exact Or.inl ((h₂ j i).1 h')
    · linarith

private def sortTransition (B : PermutationLiftSystem d) (y y' : {y : ComplexVec d // Function.Injective y}) : B.G :=
  B.lift (lexRankPerm y'.1 * (lexRankPerm y.1)⁻¹)

private theorem sort_transition_weighted (B : PermutationLiftSystem d) : HasWeightedTransitions (sortTransition B) := by
  refine ⟨fun x => by simp [sortTransition, lift_one], fun x => ?_⟩
  filter_upwards [(continuous_subtype_val.tendsto x).eventually (eventually_small_diff_perturbation x.1)] with x' h₁
  filter_upwards [(continuous_subtype_val.tendsto x').eventually (eventually_small_diff_perturbation x'.1)] with x'' h₂
  simp only [sortTransition]
  rw [← B.lift_mul _ _ (sort_perm_preserves_inversions x.2 x'.2 x''.2 h₁ h₂)]
  congr 1
  group

private def levelPoint2 (B : PermutationLiftSystem d) (P : Finset (Fin d)) (k : ℤ) : B.T :=
  (B.z ^ (k / 2)) (if Even k then B.low P else B.high P)

private theorem smul_zpow_comm (B : PermutationLiftSystem d) (g : B.G) (n : ℤ) (t : B.T) :
    g • (B.z ^ n) t = (B.z ^ n) (g • t) := by
  have hc : Commute B.z (MulAction.toPerm g) := Equiv.ext fun t => by
    simp [Perm.mul_apply, B.equivariant2]
  have := congrArg (fun f : Perm B.T => f t) (hc.zpow_left n).eq
  simpa [Perm.mul_apply] using this.symm

private theorem level_point_add_two (B : PermutationLiftSystem d) (P : Finset (Fin d)) (k : ℤ) :
    levelPoint2 B P (k + 2) = B.z (levelPoint2 B P k) := by
  have h₁ : (k + 2) / 2 = 1 + k / 2 := by omega
  have h₂ : Even (k + 2) ↔ Even k := by simp [parity_simps]
  simp only [levelPoint2, h₁, h₂, zpow_add, zpow_one, Perm.mul_apply]

private theorem map_sort_perm_proper {S : Finset (Fin d)} (hS : S.Nonempty) (hS' : S ≠ Finset.univ) (y : ComplexVec d) :
    (S.map (lexRankPerm y).toEmbedding).Nonempty ∧ S.map (lexRankPerm y).toEmbedding ≠ Finset.univ := by
  refine ⟨hS.map, fun h => hS' ?_⟩
  ext i
  have := h ▸ Finset.mem_univ (lexRankPerm y i)
  simpa [Finset.mem_map_equiv] using this

private theorem map_sort_perm_comp (y y' : ComplexVec d) (S : Finset (Fin d)) :
    (S.map (lexRankPerm y).toEmbedding).map (lexRankPerm y' * (lexRankPerm y)⁻¹).toEmbedding = S.map (lexRankPerm y').toEmbedding := by
  rw [Finset.map_map]
  congr 1
  ext i
  simp

private theorem level_point_transport (B : PermutationLiftSystem d) {S : Finset (Fin d)} (hS : S.Nonempty)
    (hS' : S ≠ Finset.univ) {y y' : ComplexVec d} (hy : Function.Injective y) (hy' : Function.Injective y')
    (hn : PreservesCoordinateOrders y y') {φ : ℝ} (hsep : IsSeparatedByAngle S y φ) :
    levelPoint2 B (S.map (lexRankPerm y').toEmbedding) ⌊φ / Real.pi⌋ =
      B.lift (lexRankPerm y' * (lexRankPerm y)⁻¹) • levelPoint2 B (S.map (lexRankPerm y).toEmbedding) ⌊φ / Real.pi⌋ := by
  obtain ⟨hP, hP'⟩ := map_sort_perm_proper hS hS' y
  have hBEq14 := B.lift_low _ hP hP'
  simp only [levelPoint2, smul_zpow_comm]
  congr 1
  split_ifs with he
  · rw [(hBEq14.1 _ ?_), map_sort_perm_comp]
    intro p hp q hq hqp
    obtain ⟨i, rfl⟩ := (lexRankPerm y).surjective p
    obtain ⟨j, rfl⟩ := (lexRankPerm y).surjective q
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply] at hp hq
    simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
    rw [sort_perm_lt_iff hy, lex_key_lt_iff] at hqp
    rw [sort_perm_lt_iff hy', lex_key_lt_iff]
    rcases hqp with h | ⟨h, h'⟩
    · exact Or.inl ((hn j i).1 h)
    · have := separated_pos_projection hsep hp hq
      have hs := (sin_sign_of_floor_parity φ).1 he
      rw [Complex.sub_re, h, sub_self, zero_mul, zero_add, Complex.sub_im] at this
      nlinarith
  · rw [(hBEq14.2.1 _ ?_), map_sort_perm_comp]
    intro p hp q hq hpq
    obtain ⟨i, rfl⟩ := (lexRankPerm y).surjective p
    obtain ⟨j, rfl⟩ := (lexRankPerm y).surjective q
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply] at hp hq
    simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
    rw [sort_perm_lt_iff hy, lex_key_lt_iff] at hpq
    rw [sort_perm_lt_iff hy', lex_key_lt_iff]
    rcases hpq with h | ⟨h, h'⟩
    · exact Or.inl ((hn i j).1 h)
    · have := separated_pos_projection hsep hp hq
      have hs := (sin_sign_of_floor_parity φ).2 he
      rw [Complex.sub_re, h, sub_self, zero_mul, zero_add, Complex.sub_im] at this
      nlinarith

private theorem level_point_sub_one (B : PermutationLiftSystem d) {S : Finset (Fin d)} (hS : S.Nonempty)
    (hS' : S ≠ Finset.univ) {y : ComplexVec d} (hy : Function.Injective y) {k : ℤ}
    (h : ∀ i ∈ S, ∀ j ∉ S, (Even k → (y i).re < (y j).re) ∧ (¬Even k → (y j).re < (y i).re)) :
    levelPoint2 B (S.map (lexRankPerm y).toEmbedding) (k - 1) = levelPoint2 B (S.map (lexRankPerm y).toEmbedding) k := by
  obtain ⟨hP, hP'⟩ := map_sort_perm_proper hS hS' y
  have hBEq14 := B.lift_low _ hP hP'
  simp only [levelPoint2]
  by_cases he : Even k
  · have ho : ¬Even (k - 1) := by simp [he]
    have hq : (k - 1) / 2 = k / 2 - 1 := by obtain ⟨m, rfl⟩ := he; omega
    simp only [ho, he, ↓reduceIte]
    rw [hq, hBEq14.2.2.2 ?_, zpow_sub_one, Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
    intro p hp q hq
    obtain ⟨i, rfl⟩ := (lexRankPerm y).surjective p
    obtain ⟨j, rfl⟩ := (lexRankPerm y).surjective q
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply] at hp hq
    rw [sort_perm_lt_iff hy, lex_key_lt_iff]
    exact Or.inl ((h i hp j hq).1 he)
  · have ho : Even (k - 1) := by simpa [Int.even_sub] using he
    have hq : (k - 1) / 2 = k / 2 := by
      obtain ⟨m, rfl⟩ := Int.not_even_iff_odd.mp he; omega
    simp only [ho, he, ↓reduceIte]
    rw [hq, hBEq14.2.2.1 ?_]
    intro p hp q hq
    obtain ⟨i, rfl⟩ := (lexRankPerm y).surjective p
    obtain ⟨j, rfl⟩ := (lexRankPerm y).surjective q
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply] at hp hq
    rw [sort_perm_lt_iff hy, lex_key_lt_iff]
    exact Or.inl ((h i hp j hq).2 he)

private theorem floor_div_pi_eventually (φ : ℝ) : ∀ᶠ φ' in 𝓝 φ, ⌊φ' / Real.pi⌋ = ⌊φ / Real.pi⌋ ∨
    (⌊φ' / Real.pi⌋ = ⌊φ / Real.pi⌋ - 1 ∧ φ = ⌊φ / Real.pi⌋ * Real.pi) := by
  set k := ⌊φ / Real.pi⌋
  have hc : Tendsto (fun φ' : ℝ => φ' / Real.pi) (𝓝 φ) (𝓝 (φ / Real.pi)) :=
    (continuous_id.div_const _).tendsto φ
  have hlo := Int.floor_le (φ / Real.pi)
  have hhi := Int.lt_floor_add_one (φ / Real.pi)
  have h₁ : ∀ᶠ φ' in 𝓝 φ, (k : ℝ) - 1 < φ' / Real.pi := hc.eventually (lt_mem_nhds (by linarith))
  have h₂ : ∀ᶠ φ' in 𝓝 φ, φ' / Real.pi < k + 1 := hc.eventually (gt_mem_nhds hhi)
  by_cases hk : (k : ℝ) < φ / Real.pi
  · filter_upwards [h₂, hc.eventually (lt_mem_nhds hk)] with φ' a b
    left
    rw [Int.floor_eq_iff]
    exact ⟨b.le, a⟩
  · have hr : φ / Real.pi = k := le_antisymm (not_lt.mp hk) hlo
    filter_upwards [h₁, h₂] with φ' a b
    by_cases hk' : (k : ℝ) ≤ φ' / Real.pi
    · left
      rw [Int.floor_eq_iff]
      exact ⟨hk', b⟩
    · right
      refine ⟨?_, ?_⟩
      · rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      · rw [div_eq_iff Real.pi_ne_zero] at hr
        exact hr

private theorem floor_add_two_pi (φ : ℝ) :
    ⌊(φ + 2 * Real.pi) / Real.pi⌋ = ⌊φ / Real.pi⌋ + 2 := by
  rw [add_div, mul_div_assoc, div_self Real.pi_ne_zero, mul_one, Int.floor_add_ofNat]

theorem separated_subset_transport : SeparatedSubsetTransport := by
  intro d B
  refine ⟨sortTransition B, sort_transition_weighted B, fun S hS hS' =>
    ⟨fun x => levelPoint2 B (S.map (lexRankPerm x.1.1).toEmbedding) ⌊x.2 / Real.pi⌋, fun x hx => ?_,
      fun y φ => ?_⟩⟩
  · obtain ⟨⟨y, hy⟩, φ⟩ := x
    have hEventually : ∀ᶠ x' : {y : ComplexVec d // Function.Injective y} × ℝ in 𝓝 (⟨y, hy⟩, φ),
        PreservesCoordinateOrders y x'.1.1 :=
      ((continuous_subtype_val.comp continuous_fst).tendsto _).eventually (eventually_small_diff_perturbation y)
    have hangle : ∀ᶠ x' : {y : ComplexVec d // Function.Injective y} × ℝ in 𝓝 (⟨y, hy⟩, φ),
        ⌊x'.2 / Real.pi⌋ = ⌊φ / Real.pi⌋ ∨
          (⌊x'.2 / Real.pi⌋ = ⌊φ / Real.pi⌋ - 1 ∧ φ = ⌊φ / Real.pi⌋ * Real.pi) :=
      Tendsto.eventually (continuous_snd.tendsto ((⟨y, hy⟩, φ) : {y : ComplexVec d // Function.Injective y} × ℝ))
        (floor_div_pi_eventually φ)
    filter_upwards [hEventually, hangle] with x' h₁ h₂
    simp only [sortTransition]
    rw [← level_point_transport B hS hS' hy x'.1.2 h₁ hx]
    rcases h₂ with h | ⟨h, hφ⟩
    · rw [h]
    · rw [h]
      refine level_point_sub_one B hS hS' x'.1.2 fun i hi j hj => ?_
      have hs := re_order_of_separated_pi_multiple (hφ ▸ hx : IsSeparatedByAngle S y (⌊φ / Real.pi⌋ * Real.pi)) hi hj
      exact ⟨fun he => (h₁ i j).1 (hs.1 he), fun ho => (h₁ j i).1 (hs.2 ho)⟩
  · simp only
    rw [floor_add_two_pi]
    exact level_point_add_two B _ _

end ArithmeticCore.MilnorWood2.Order
