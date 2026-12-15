/- Reading edition
Indexes a finite system of integer equations encoding standard filtrations with prescribed
gap set, bounds their values under a seminorm, and shows they vanish under a ring map
exactly when a matching form exists.
-/

import P.GeometricBounds.C.CellDecompositionStepInterfaces
import P.GeometricBounds.G.GenusScaleProductBounds

noncomputable section

open MvPolynomial ArithmeticCore.V.Vojta
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator
open LaurentFiltrations GenusScaleBounds

private def equationIndex (g : ℕ) (S : Finset ℕ) (B : ℕ) : Finset (ℕ × ℕ × ℕ × ℤ) :=
  ((coordinateBox g).image fun q => (0, q.1, 0, q.2)) ∪
  (((Finset.range (4 * g + 2) ×ˢ Finset.range (4 * g + 2)).filter fun p => p.1 ∉ S ∧ p.2 ∉ S).image
    fun p => (1, p.1, p.2, 0)) ∪
  (((Finset.range (2 * g) ×ˢ S).filter fun p => p.1 < p.2).image fun p => (2, p.1, p.2, 0)) ∪
  (((Finset.range (2 * g)).filter fun h => h ∉ S).image fun h => (3, h, 0, 0)) ∪
  ((Finset.range (4 * g + 2) ×ˢ Finset.range (4 * g + 2) ×ˢ Finset.Icc (-(B : ℤ)) B).image
    fun p => (4, p.1, p.2.1, p.2.2))

private theorem card_equationIndex_le {g : ℕ} {S : Finset ℕ} (hS : IsGapSet g S) {B : ℕ}
    (hB : (4 * g + 2) ^ 2 ≤ B) : (equationIndex g S B).card ≤ 5 * ((4 * g + 2) ^ 2 * (2 * B + 1)) := by
  have hsq : 4 * g + 2 ≤ (4 * g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hM : (4 * g + 2) ^ 2 ≤ (4 * g + 2) ^ 2 * (2 * B + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h0 : ((coordinateBox g).image fun q => ((0 : ℕ), q.1, (0 : ℕ), q.2)).card ≤
      (4 * g + 2) ^ 2 * (2 * B + 1) := by
    refine Finset.card_image_le.trans ?_
    have e : ((4 * (g : ℤ) + 2) ^ 2 + 1 - -(2 * (g : ℤ))) = (((4 * g + 2) ^ 2 + 2 * g + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    simp only [coordinateBox, Finset.card_product, Finset.card_range, Int.card_Icc, e, Int.toNat_natCast]
    calc (4 * g + 2) * ((4 * g + 2) ^ 2 + 2 * g + 1) ≤ (4 * g + 2) * (2 * B + 1) :=
          Nat.mul_le_mul_left _ (by omega)
      _ ≤ (4 * g + 2) * (4 * g + 2) * (2 * B + 1) :=
          Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
      _ = (4 * g + 2) ^ 2 * (2 * B + 1) := by ring
  have h1 : (((Finset.range (4 * g + 2) ×ˢ Finset.range (4 * g + 2)).filter fun p => p.1 ∉ S ∧ p.2 ∉ S).image
      fun p => ((1 : ℕ), p.1, p.2, (0 : ℤ))).card ≤ (4 * g + 2) ^ 2 * (2 * B + 1) := by
    refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    simp only [Finset.card_product, Finset.card_range]
    rw [← pow_two]
    exact hM
  have h2 : (((Finset.range (2 * g) ×ˢ S).filter fun p => p.1 < p.2).image
      fun p => ((2 : ℕ), p.1, p.2, (0 : ℤ))).card ≤ (4 * g + 2) ^ 2 * (2 * B + 1) := by
    refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    simp only [Finset.card_product, Finset.card_range, hS.1]
    nlinarith
  have h3 : (((Finset.range (2 * g)).filter fun h => h ∉ S).image
      fun h => ((3 : ℕ), h, (0 : ℕ), (0 : ℤ))).card ≤ (4 * g + 2) ^ 2 * (2 * B + 1) := by
    refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    simp only [Finset.card_range]
    omega
  have h4 : ((Finset.range (4 * g + 2) ×ˢ Finset.range (4 * g + 2) ×ˢ Finset.Icc (-(B : ℤ)) B).image
      fun p => ((4 : ℕ), p.1, p.2.1, p.2.2)).card ≤ (4 * g + 2) ^ 2 * (2 * B + 1) := by
    refine Finset.card_image_le.trans ?_
    have e : ((B : ℤ) + 1 - -(B : ℤ)) = ((2 * B + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    simp only [Finset.card_product, Finset.card_range, Int.card_Icc, e, Int.toNat_natCast]
    rw [pow_two, mul_assoc]
  unfold equationIndex
  refine (Finset.card_union_le _ _).trans ?_
  refine (Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)) _).trans ?_
  omega

private theorem bounded_mono218 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 a P) (hab : a ≤ b) :
    Bounded2 b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right two_pos hab)⟩

variable {R : Type} [CommRing R] {g : ℕ}

private def equationValue2 (C : SaturatedFiltration R g) (x : ℕ × ℤ → R) (ω : ℕ × ℕ × ℕ × ℤ) : R :=
  if ω.1 = 0 then C.c ω.2.1 ω.2.2.2 - x (ω.2.1, ω.2.2.2)
  else if ω.1 = 1 then (C.f ω.2.1).coeff (-(ω.2.2.1 : ℤ)) - if ω.2.2.1 = ω.2.1 then 1 else 0
  else if ω.1 = 2 then (C.f ω.2.1).coeff (-(ω.2.2.1 : ℤ))
  else if ω.1 = 3 then (C.f (C.top + 2 * g - ω.2.1)).coeff (-(C.top : ℤ))
  else (C.combined_hypotheses ω.2.1 ω.2.2.1).coeff ω.2.2.2

private theorem equation_values_bounded (hSeries3 : SeminormBoundRules) (ν : RingSeminorm R) (hν : ν 1 ≤ 1) (hg : 0 < g) (S : Finset ℕ)
    (hS : IsGapSet g S) (C : SaturatedFiltration R g) (hCS : C.order_nonpos_and_gap_encard_eq = S) (x : ℕ × ℤ → R) (hx : ∀ p, ν (x p) ≤ 2)
    (hf : ∀ j, HasBoundedCoeffs ν (ex^[20 * (g + j + 1)] g) (C.f j)) :
    (∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, ∀ n < -(towerBound6 g : ℤ), (C.combined_hypotheses i j).coeff n = 0) ∧
    ∀ ω ∈ equationIndex g S (towerBound6 g), ν (equationValue2 C x ω) ≤ 2 ^ (ex (towerBound6 g) + 1) := by
  obtain ⟨-, hy, hsum, -, -⟩ := hSeries3 R ν hν
  have hLinApproach : ∀ j ≤ 8 * g + 2, HasBoundedCoeffs ν (ex^[20 * (9 * g + 3)] g) (C.f j) := fun j hj =>
    (hy _ _ (hf j)).1 _ (monotone_iterate_ex g (by omega))
  have hsq : (4 * g + 2) ^ 2 ≤ ex^[20 * (9 * g + 3)] g := four_mul_add_two_sq_le_iterate_ex g
  have hB : towerBound6 g = 8 * ex (ex (ex^[20 * (9 * g + 3)] g)) := rfl
  rw [hB]
  generalize ex^[20 * (9 * g + 3)] g = s0 at hLinApproach hsq ⊢
  have hExBound : 2 * s0 + 1 ≤ ex s0 := two_mul_add_one_le_ex s0
  have hExExBound : 2 * ex s0 + 1 ≤ ex (ex s0) := two_mul_add_one_le_ex _
  have hExMono : ex s0 ≤ ex (8 * ex (ex s0)) := monotone_ex (by omega)
  have h1B : 1 ≤ ex (8 * ex (ex s0)) := by have := two_mul_add_one_le_ex (8 * ex (ex s0)); omega
  generalize hBoundEq4 : ex (8 * ex (ex s0)) = eB at hExMono h1B ⊢
  generalize hIndexEq7 : ex (ex s0) = s2 at hExExBound hBoundEq4 ⊢
  have hProductApprox : ∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, HasBoundedCoeffs ν (ex s0) (C.f i * C.f j) := fun i hi j hj =>
    (hy _ _ ((hy _ _ (hLinApproach i (by omega))).2.2.2.2.1 _ (hLinApproach j (by omega)))).1 _ hExBound
  have hpc : ∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, ∀ l : ℕ, ν ((C.f i * C.f j).coeff (-(l : ℤ))) ≤ 2 ^ s2 :=
    fun i hi j hj l => hIndexEq7 ▸ (hy _ _ (hProductApprox i hi j hj)).2.2.2.2.2 _ (by omega)
  have hcard : 8 * g + 3 ≤ 2 ^ (2 * s2) := by
    have h1 : s2 < 2 ^ s2 := Nat.lt_two_pow_self
    have h2 : 2 ^ s2 ≤ 2 ^ (2 * s2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  have hCombLin : ∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, HasBoundedCoeffs ν (8 * s2) (C.combined_hypotheses i j) := by
    intro i hi j hj
    have hTermLin : ∀ l ∈ Finset.range (8 * g + 3),
        HasBoundedCoeffs ν (2 * s2) ((C.f i * C.f j).coeff (-(l : ℤ)) • C.f l) := fun l hl =>
      (hy _ _ ((hy _ _ (hLinApproach l (by simp at hl; omega))).1 s2 (by omega))).2.2.2.1 _ (hpc i hi j hj l)
    have hS2 := hsum ℕ (Finset.range (8 * g + 3)) _ (2 * s2) (by simpa using hcard) hTermLin
    have hP : HasBoundedCoeffs ν (4 * s2) (C.f i * C.f j) := (hy _ _ (hProductApprox i hi j hj)).1 _ (by omega)
    have hN : HasBoundedCoeffs ν (4 * s2) (-∑ l ∈ Finset.range (8 * g + 3), (C.f i * C.f j).coeff (-(l : ℤ)) • C.f l) := by
      have := (hy _ _ hS2).2.1
      rwa [show 2 * (2 * s2) = 4 * s2 by ring] at this
    have h2 := hsum (Fin 2) Finset.univ ![C.f i * C.f j, -∑ l ∈ Finset.range (8 * g + 3),
      (C.f i * C.f j).coeff (-(l : ℤ)) • C.f l] (4 * s2)
      (by simp; exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ 4 * s2)))
      (by
        intro k _
        fin_cases k
        · exact hP
        · exact hN)
    have : 2 * (4 * s2) = 8 * s2 := by ring
    rw [this, Fin.sum_univ_two] at h2
    simpa [SaturatedFiltration.combined_hypotheses, sub_eq_add_neg] using h2
  refine ⟨fun i hi j hj n hn => (hCombLin i hi j hj).1 n (by exact_mod_cast hn), ?_⟩
  have h2B : (2 : ℝ) ≤ 2 ^ eB := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ eB := pow_le_pow_right₀ (by norm_num) h1B
  have hCoeffBound52 : ∀ j ≤ 4 * g + 1, ∀ n : ℤ, n ≤ s0 → ν ((C.f j).coeff n) ≤ 2 ^ eB :=
    fun j hj n hn => ((hy _ _ (hLinApproach j (by omega))).2.2.2.2.2 n hn).trans
      (pow_le_pow_right₀ (by norm_num) hExMono)
  have hPowSucc : (2 : ℝ) ^ (eB + 1) = 2 ^ eB + 2 ^ eB := by
    ring
  have htop : C.top < 2 * g := by
    unfold SaturatedFiltration.top
    rw [Finset.sup_lt_iff (by simp; omega)]
    intro i hi
    exact (hS.2 i (hCS ▸ hi)).2
  intro ω hω
  simp only [equationIndex, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, Finset.mem_Icc, coordinateBox] at hω
  rcases hω with (((⟨q, ⟨hMem152, hLe51⟩, rfl⟩ | ⟨p, ⟨⟨hp1, hp2⟩, -⟩, rfl⟩) | ⟨p, ⟨⟨hp1, -⟩, hp3⟩, rfl⟩) |
    ⟨h, ⟨hh, -⟩, rfl⟩) | ⟨p, ⟨hp1, hp2, hp3⟩, rfl⟩
  · simp only [equationValue2, ite_true]
    refine (map_sub_le_add ν _ _).trans ?_
    rw [hPowSucc]
    gcongr
    · exact hCoeffBound52 _ (by omega) _ (by
      have h : (4 * (g : ℤ) + 2) ^ 2 ≤ (s0 : ℤ) := by exact_mod_cast hsq
      have : (0 : ℤ) ≤ q.1 := by positivity
      linarith [hLe51.2])
    · exact (hx _).trans h2B
  · simp only [equationValue2, show (1 : ℕ) ≠ 0 from one_ne_zero, ite_false, ite_true]
    refine (map_sub_le_add ν _ _).trans ?_
    rw [hPowSucc]
    gcongr
    · exact hCoeffBound52 _ (by omega) _ (by omega)
    · split_ifs
      · exact hν.trans (by linarith)
      · rw [map_zero]; positivity
  · simp only [equationValue2, show (2 : ℕ) ≠ 0 from by norm_num, show (2 : ℕ) ≠ 1 from by norm_num, ite_false,
      ite_true]
    exact (hCoeffBound52 _ (by omega) _ (by omega)).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · simp only [equationValue2, show (3 : ℕ) ≠ 0 from by norm_num, show (3 : ℕ) ≠ 1 from by norm_num,
      show (3 : ℕ) ≠ 2 from by norm_num, ite_false, ite_true]
    exact (hCoeffBound52 _ (by omega) _ (by omega)).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · simp only [equationValue2, show (4 : ℕ) ≠ 0 from by norm_num, show (4 : ℕ) ≠ 1 from by norm_num,
      show (4 : ℕ) ≠ 2 from by norm_num, show (4 : ℕ) ≠ 3 from by norm_num, ite_false]
    exact ((hy _ _ (hCombLin _ (by omega) _ (by omega))).2.2.2.2.2 _ (by exact_mod_cast hp3.2)).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))

private def mapRingHom4 {K : Type} [CommRing K] (ρ : R →+* K) : R⸨X⸩ →+* K⸨X⸩ where
  toFun y := y.map ρ
  map_one' := HahnSeries.map_one ρ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul (ρ : R →ₙ+* K)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

private theorem laurentMap_apply2 {K : Type} [CommRing K] (ρ : R →+* K) (y : R⸨X⸩) :
    mapRingHom4 ρ y = y.map ρ := rfl

private theorem laurentMap_smul {K : Type} [CommRing K] (ρ : R →+* K) (a : R) (y : R⸨X⸩) :
    mapRingHom4 ρ (a • y) = ρ a • mapRingHom4 ρ y := by
  ext n
  simp [laurentMap_apply2]

private theorem map_residual {K : Type} [CommRing K] (C : SaturatedFiltration R g) (ρ : R →+* K) (i j : ℕ) :
    (C.map ρ).combined_hypotheses i j = (C.combined_hypotheses i j).map ρ := by
  have hc : ∀ n, ((C.f i).map ρ * (C.f j).map ρ).coeff n = ρ ((C.f i * C.f j).coeff n) := fun n => by
    rw [← laurentMap_apply2, ← laurentMap_apply2, ← map_mul, laurentMap_apply2, HahnSeries.map_coeff]
  show (C.f i).map ρ * (C.f j).map ρ - ∑ l ∈ Finset.range (8 * g + 3),
      ((C.f i).map ρ * (C.f j).map ρ).coeff (-(l : ℤ)) • (C.f l).map ρ = _
  conv_rhs => rw [SaturatedFiltration.combined_hypotheses, ← laurentMap_apply2, map_sub, map_sum, map_mul]
  simp only [laurentMap_smul]
  simp only [laurentMap_apply2, hc]

private theorem coeff_mul_eq_zero_of_lt_add3 {K : Type} [CommRing K] {y z : K⸨X⸩} {a b : ℤ}
    (hy : ∀ n < a, y.coeff n = 0) (hz : ∀ n < b, z.coeff n = 0) : ∀ n < a + b, (y * z).coeff n = 0 := by
  intro n hn
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun pair hij => ?_
  simp only [Finset.mem_antidiagonal, HahnSeries.mem_support] at hij
  rcases lt_or_ge pair.1 a with h | h
  · rw [hy _ h, zero_mul]
  · rw [hz _ (by omega), mul_zero]

private theorem residual_eq_zero_of_standard (hBase14 : FiltrationProperties) {K : Type} [Field K] (C : SaturatedFiltration K g) (hV : C.IsStandard) (hE : C.IsAdmissibleZeta)
    {i j : ℕ} (hi : i ≤ 4 * g + 1) (hj : j ≤ 4 * g + 1) : C.combined_hypotheses i j = 0 := by
  have affine_height_le_projection_add_const : ∀ k : ℕ, ∀ n < -(k : ℤ), (C.f k).coeff n = 0 := fun k n hn => by
    have := hE k (n + k) (by omega)
    simpa [SaturatedFiltration.c] using this
  have hmem : C.f i * C.f j ∈ C.ring :=
    C.ring.mul_mem (Algebra.subset_adjoin (Set.mem_range_self i)) (Algebra.subset_adjoin (Set.mem_range_self j))
  have hMemSpec := ((hBase14.hReduce K g C hV).1 _).1 hmem
  have hProductApprox := coeff_mul_eq_zero_of_lt_add3 (affine_height_le_projection_add_const i) (affine_height_le_projection_add_const j)
  unfold SaturatedFiltration.combined_hypotheses
  rw [sub_eq_zero]
  conv_lhs => rw [hMemSpec]
  apply finsum_eq_sum_of_support_subset
  intro l hl
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h
  apply hl
  show (C.f i * C.f j).coeff (-(l : ℤ)) • C.f l = 0
  rw [hProductApprox _ (by omega), zero_smul]

private theorem equations_vanish_iff_exists_form (hBase14 : FiltrationProperties) (hCutoff3 : CombinedOrderBound) (hStandardness : FiniteStandardnessCriterion) {L : Type} [Field L]
    (hg : 0 < g) {S : Finset ℕ} (hS : IsGapSet g S) (C : SaturatedFiltration R g) (hCS : C.order_nonpos_and_gap_encard_eq = S) (x : ℕ × ℤ → R) (ρ : R →+* L)
    (hT : (C.map ρ).IsRecursivelyGenerated)
    (hu : ∀ C' : SaturatedFiltration L g, C'.IsStandard → C'.MatchedGenerated → C'.order_nonpos_and_gap_encard_eq = S → (∀ p ∈ coordinateBox g, C'.c p.1 p.2 = ρ (x p)) →
      C.map ρ = C')
    (affine_height_le_projection_add_const : ∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, ∀ n < -(towerBound6 g : ℤ), (C.combined_hypotheses i j).coeff n = 0) :
    (∀ ω ∈ equationIndex g S (towerBound6 g), ρ (equationValue2 C x ω) = 0) ↔
      ∃ C' : SaturatedFiltration L g, C'.IsForm2 S ∧ ∀ p ∈ coordinateBox g, C'.c p.1 p.2 = ρ (x p) := by
  classical
  have hDf : ∀ j n, ((C.map ρ).f j).coeff n = ρ ((C.f j).coeff n) := fun j n => by simp [SaturatedFiltration.map]
  have hc : ∀ j w, (C.map ρ).c j w = ρ (C.c j w) := fun j w => hDf j _
  have hCoeffMap : ∀ i j n, ((C.map ρ).combined_hypotheses i j).coeff n = ρ ((C.combined_hypotheses i j).coeff n) := fun i j n => by
    rw [map_residual]; simp
  have hMapS : (C.map ρ).order_nonpos_and_gap_encard_eq = S := hCS
  have m0 : ∀ q ∈ coordinateBox g, ((0, q.1, 0, q.2) : ℕ × ℕ × ℕ × ℤ) ∈ equationIndex g S (towerBound6 g) :=
    fun q hq => by
      unfold equationIndex
      refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ ?_)))
      exact Finset.mem_image_of_mem _ hq
  have m1 : ∀ j < 4 * g + 2, ∀ i < 4 * g + 2, j ∉ S → i ∉ S →
      ((1, j, i, 0) : ℕ × ℕ × ℕ × ℤ) ∈ equationIndex g S (towerBound6 g) := fun j hj i hi hIndexMem6 hiS => by
    unfold equationIndex
    refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ ?_)))
    exact Finset.mem_image.2 ⟨(j, i), by simp [hj, hi, hIndexMem6, hiS], rfl⟩
  have hMemTwo : ∀ j < 2 * g, ∀ i ∈ S, j < i →
      ((2, j, i, 0) : ℕ × ℕ × ℕ × ℤ) ∈ equationIndex g S (towerBound6 g) := fun j hj i hiS hji => by
    unfold equationIndex
    refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
    exact Finset.mem_image.2 ⟨(j, i), by simp [hj, hiS, hji], rfl⟩
  have hMemThree : ∀ k < 2 * g, k ∉ S → ((3, k, 0, 0) : ℕ × ℕ × ℕ × ℤ) ∈ equationIndex g S (towerBound6 g) :=
    fun k hk hkNotS => by
      unfold equationIndex
      refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      exact Finset.mem_image.2 ⟨k, by simp [hk, hkNotS], rfl⟩
  have hCoeffRange : ∀ i < 4 * g + 2, ∀ j < 4 * g + 2, ∀ n : ℤ, -(towerBound6 g : ℤ) ≤ n → n ≤ towerBound6 g →
      ((4, i, j, n) : ℕ × ℕ × ℕ × ℤ) ∈ equationIndex g S (towerBound6 g) := fun i hi j hj n hn1 hn2 => by
    unfold equationIndex
    refine Finset.mem_union_right _ ?_
    exact Finset.mem_image.2 ⟨(i, j, n), by simp [hi, hj, hn1, hn2], rfl⟩
  have v0 : ∀ a b, equationValue2 C x ((0, a, 0, b) : ℕ × ℕ × ℕ × ℤ) = C.c a b - x (a, b) := fun a b => by
    simp [equationValue2]
  have v1 : ∀ j i, equationValue2 C x ((1, j, i, 0) : ℕ × ℕ × ℕ × ℤ) =
      (C.f j).coeff (-(i : ℤ)) - if i = j then 1 else 0 := fun j i => by simp [equationValue2]
  have v2 : ∀ j i, equationValue2 C x ((2, j, i, 0) : ℕ × ℕ × ℕ × ℤ) = (C.f j).coeff (-(i : ℤ)) := fun j i => by
    simp [equationValue2]
  have v3 : ∀ k, equationValue2 C x ((3, k, 0, 0) : ℕ × ℕ × ℕ × ℤ) =
      (C.f (C.top + 2 * g - k)).coeff (-(C.top : ℤ)) := fun k => by simp [equationValue2]
  have hEvalFour : ∀ i j n, equationValue2 C x ((4, i, j, n) : ℕ × ℕ × ℕ × ℤ) = (C.combined_hypotheses i j).coeff n := fun i j n => by
    simp [equationValue2]
  constructor
  · intro h
    have h0 : ∀ q ∈ coordinateBox g, (C.map ρ).c q.1 q.2 = ρ (x q) := fun q hq => by
      have := h _ (m0 q hq)
      rw [v0, map_sub, sub_eq_zero] at this
      rw [hc]; exact this
    have h1 : ∀ j ≤ 4 * g + 1, ∀ i ≤ 4 * g + 1, j ∉ (C.map ρ).order_nonpos_and_gap_encard_eq → i ∉ (C.map ρ).order_nonpos_and_gap_encard_eq →
        ((C.map ρ).f j).coeff (-(i : ℤ)) = if i = j then 1 else 0 := fun j hj i hi hIndexMem6 hiS => by
      rw [hMapS] at hIndexMem6 hiS
      have := h _ (m1 j (by omega) i (by omega) hIndexMem6 hiS)
      rw [v1, map_sub, sub_eq_zero] at this
      rw [hDf, this]
      split_ifs <;> simp
    have h2 : ∀ j < 2 * g, ∀ i ∈ S, j < i → ((C.map ρ).f j).coeff (-(i : ℤ)) = 0 := fun j hj i hiS hji => by
      have := h _ (hMemTwo j hj i hiS hji)
      rw [v2] at this
      rw [hDf, this]
    have h4 : ∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, (C.map ρ).combined_hypotheses i j = 0 := by
      intro i hi j hj
      by_contra hNonzero
      have hTB2 := hCutoff3 L g (C.map ρ) hg hT i hi j hj
      have hB : (ex (ex (4 * g)) : ℤ) ≤ towerBound6 g := by exact_mod_cast double_ex_four_genus_le_scale g
      have hnz : ((C.map ρ).combined_hypotheses i j).coeff ((C.map ρ).combined_hypotheses i j).order ≠ 0 :=
        fun h0 => hNonzero (HahnSeries.coeff_order_eq_zero.1 h0)
      set o := ((C.map ρ).combined_hypotheses i j).order with ho
      apply hnz
      rw [hCoeffMap]
      rcases lt_or_ge o (-(towerBound6 g : ℤ)) with hl | hl
      · rw [affine_height_le_projection_add_const i hi j hj _ hl, map_zero]
      · have := h _ (hCoeffRange i (by omega) j (by omega) o hl (by omega))
        rw [hEvalFour] at this
        exact this
    have hV : (C.map ρ).IsStandard := hStandardness L g (C.map ρ) hg (by rw [hMapS]; exact hS) hT h1 h4
    have hE : (C.map ρ).IsAdmissibleZeta := by
      intro j w hw
      by_cases hInSupport2 : j ∈ (C.map ρ).order_nonpos_and_gap_encard_eq
      · rw [SaturatedFiltration.c, hV.zero j hInSupport2]; rfl
      obtain ⟨i, hi⟩ : ∃ i : ℕ, w - (j : ℤ) = -(i : ℤ) := ⟨(j - w).toNat, by omega⟩
      have hji : j < i := by omega
      rw [SaturatedFiltration.c, hi]
      by_cases hig : i ∈ (C.map ρ).order_nonpos_and_gap_encard_eq
      · have hiS : i ∈ S := hMapS ▸ hig
        exact h2 j (by have := (hS.2 i hiS).2; omega) i hiS hji
      · rw [hV.coeffSingle j hInSupport2 i hig]
        simp [show i ≠ j by omega]
    have hN : (C.map ρ).MatchedGenerated := by
      refine ⟨hT.base.2.2, fun k hk hkMem => ?_⟩
      have := h _ (hMemThree k hk (hMapS ▸ hkMem))
      rw [v3] at this
      show ((C.map ρ).f (C.top + 2 * g - k)).coeff (-(C.top : ℤ)) = 0
      rw [hDf, this]
    exact ⟨C.map ρ, ⟨hV, hE, hN, hMapS⟩, h0⟩
  · rintro ⟨C', ⟨hV', hNoCurve2, hN', hg'⟩, hc'⟩
    have hD := hu C' hV' hN' hg' hc'
    intro ω hω
    simp only [equationIndex, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, Finset.mem_Icc] at hω
    rcases hω with ((((⟨q, hq, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨p, hp, rfl⟩)
    · rw [v0, map_sub, ← hc, hD, hc' q hq, sub_self]
    · rw [v1, map_sub, ← hDf, hD, hV'.coeffSingle _ (by rw [hg']; exact hp.2.1) _ (by rw [hg']; exact hp.2.2)]
      split_ifs <;> simp
    · rw [v2, ← hDf, hD]
      have := hNoCurve2 p.1 ((p.1 : ℤ) - p.2) (by omega)
      simpa [SaturatedFiltration.c] using this
    · rw [v3, ← hDf, show C.top = (C.map ρ).top from rfl, hD]
      exact hN'.2 k hk.1 (by rw [hg']; exact hk.2)
    · rw [hEvalFour, ← hCoeffMap, hD, residual_eq_zero_of_standard hBase14 C' hV' hNoCurve2 (by omega) (by omega)]
      rfl

theorem bounded_form_equations : FormEquationStep := by
  intro hBase14 hNoCurve hSeries3 hTrans hCutoff3 hStandardness g N S co hg hS hinj hCoeffBound52
  classical
  set I : Ideal (MvPolynomial (Option (Fin N)) ℤ) :=
    Ideal.span {MvPolynomial.C (small g : ℤ) * X none - 1} with hI
  let γ : Option (Fin N) → MvPolynomial (Option (Fin N)) ℤ ⧸ I := fun o => Ideal.Quotient.mk I (X o)
  have hγ : ∀ P, aeval γ P = Ideal.Quotient.mk I P := by
    intro P
    have h : (aeval γ : MvPolynomial (Option (Fin N)) ℤ →ₐ[ℤ] _) = Ideal.Quotient.mkₐ ℤ I :=
      MvPolynomial.algHom_ext fun o => by simp [γ]
    rw [h]
    rfl
  have hsurj : Function.Surjective (aeval γ : MvPolynomial (Option (Fin N)) ℤ → _ ⧸ I) := by
    intro a
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨P, hγ P⟩
  have ht : (small g : MvPolynomial (Option (Fin N)) ℤ ⧸ I) * γ none = 1 := by
    have h : MvPolynomial.C (small g : ℤ) * X none - 1 ∈ I := Ideal.subset_span rfl
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, sub_eq_zero] at h
    simpa using h
  let xR : ℕ × ℤ → MvPolynomial (Option (Fin N)) ℤ ⧸ I := fun q =>
    if h : q ∈ Set.range co then γ (some h.choose) else 0
  have hxR : ∀ p, xR (co p) = γ (some p) := by
    intro p
    have h : co p ∈ Set.range co := ⟨p, rfl⟩
    simp only [xR, h, ↓reduceDIte]
    rw [hinj h.choose_spec]
  obtain ⟨C, hCS, hHeight, hBounded⟩ := hTrans _ g S (γ none) xR hg hS ht
  obtain ⟨ν, hLower, hNuUpper, hlift⟩ := hNoCurve.1 _ (Option (Fin N)) γ hsurj
  have hNuLe : ∀ p, ν (xR p) ≤ 2 := by
    intro p
    simp only [xR]
    split_ifs
    · exact hNuUpper _
    · simp
  obtain ⟨affine_height_le_projection_add_const, hNuEq2⟩ := equation_values_bounded hSeries3 ν hLower hg S hS C hCS xR hNuLe (hBounded ν hLower (hNuUpper none) hNuLe)
  set Ω := equationIndex g S (towerBound6 g)
  have hLeEx : ∀ n, n ≤ ex n := fun n => by have := two_mul_add_one_le_ex n; omega
  have hcard : Ω.card ≤ genusBound2 g := by
    refine (card_equationIndex_le hS ?_).trans (scaled_genus_square_le_bound hg)
    refine (four_mul_add_two_sq_le_iterate_ex g).trans ((hLeEx _).trans ((hLeEx _).trans ?_))
    unfold towerBound6
    omega
  have hQ : ∀ ω, ∃ Q : MvPolynomial (Option (Fin N)) ℤ, ω ∈ Ω →
      Bounded2 (ex (towerBound6 g) + 2) Q ∧ aeval γ Q = equationValue2 C xR ω := by
    intro ω
    by_cases h : ω ∈ Ω
    · obtain ⟨Q, hQSpec, hQEval⟩ := hlift _ _ (hNuEq2 ω h)
      exact ⟨Q, fun _ => ⟨hQSpec, hQEval⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose Q hQ using hQ
  have hP : ∀ ω, ∃ P : MvPolynomial (Fin N) ℤ, ω ∈ Ω →
      Bounded2 (genusBound2 g) P ∧ ∀ (L : Type) [CommRing L] (x : Fin N → L) (t : L), (small g : L) * t = 1 →
        aeval x P = (small g : L) ^ (ex (towerBound6 g) + 2) * aeval (fun o : Option (Fin N) => o.elim t x) (Q ω) := by
    intro ω
    by_cases h : ω ∈ Ω
    · obtain ⟨P, hP1, hP2⟩ := hNoCurve.2 (Fin N) (small g) _ (Q ω) (hQ ω h).1
      exact ⟨P, fun _ => ⟨bounded_mono218 hP1 (scale_small_product_le_bound hg), fun L _ x t ht => hP2 L x t ht⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose P hP using hP
  refine ⟨fun k => if h : k.1 < Ω.card then P (Ω.equivFin.symm ⟨k.1, h⟩) else 0, fun k => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact (hP _ (Ω.equivFin.symm ⟨k.1, h⟩).2).1
    · exact ⟨by simp, by simp⟩
  intro L _ _ x
  have hs : (small g : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hst : (small g : L) * (small g : L)⁻¹ = 1 := mul_inv_cancel₀ hs
  let ρ : (MvPolynomial (Option (Fin N)) ℤ ⧸ I) →+* L :=
    Ideal.Quotient.lift I (aeval fun o : Option (Fin N) => o.elim (small g : L)⁻¹ x).toRingHom (by
      intro a ha
      rw [hI, Ideal.mem_span_singleton'] at ha
      obtain ⟨b, rfl⟩ := ha
      simp [hst])
  have hρ : ∀ F : MvPolynomial (Option (Fin N)) ℤ, ρ (aeval γ F) = aeval (fun o : Option (Fin N) => o.elim (small g : L)⁻¹ x) F := by
    intro F
    rw [hγ]
    rfl
  have hRhoComp : ∀ p, ρ (xR (co p)) = x p := by
    intro p
    rw [hxR]
    have h := hρ (X (some p))
    rw [aeval_X, aeval_X] at h
    exact h
  have key : (∀ k : Fin (genusBound2 g), aeval x (if h : k.1 < Ω.card then P (Ω.equivFin.symm ⟨k.1, h⟩) else 0) = 0) ↔
      ∀ ω ∈ Ω, ρ (equationValue2 C xR ω) = 0 := by
    have hω : ∀ ω ∈ Ω, (aeval x (P ω) = 0 ↔ ρ (equationValue2 C xR ω) = 0) := by
      intro ω h
      rw [(hP ω h).2 L x _ hst, ← (hQ ω h).2, hρ, mul_eq_zero]
      simp [hs]
    constructor
    · intro hk ω h
      have hi := (Ω.equivFin ⟨ω, h⟩).2
      have := hk ⟨_, hi.trans_le hcard⟩
      simp only [hi, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply] at this
      exact (hω ω h).1 this
    · intro hk k
      split_ifs with h
      · exact (hω _ (Ω.equivFin.symm ⟨k.1, h⟩).2).2 (hk _ (Ω.equivFin.symm ⟨k.1, h⟩).2)
      · simp
  rw [key, equations_vanish_iff_exists_form hBase14 hCutoff3 hStandardness hg hS C hCS xR ρ (hHeight L ρ).1
    (fun C' h1 h2 h3 h4 => (hHeight L ρ).2 C' inferInstance h1 h2 h3 h4) affine_height_le_projection_add_const]
  constructor
  · rintro ⟨C', hF, hc⟩
    refine ⟨C', hF, funext fun p => ?_⟩
    have hp : co p ∈ coordinateBox g := by
      rw [← Finset.mem_coe, ← hCoeffBound52]
      exact ⟨p, rfl⟩
    simp only [SaturatedFiltration.coordValue3]
    rw [hc _ hp, hRhoComp]
  · rintro ⟨C', hF, hc⟩
    refine ⟨C', hF, fun q hq => ?_⟩
    obtain ⟨p, rfl⟩ : q ∈ Set.range co := by
      rw [hCoeffBound52]
      exact hq
    rw [hRhoComp, ← hc]
    rfl

end ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator
