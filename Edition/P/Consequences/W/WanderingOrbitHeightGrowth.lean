/- Reading edition
Shows orbits of a non-preperiodic point under a homogeneous plane map are injective in
projective terms, and bounds the length of orbit segments of bounded normalized height.
-/

module
public import P.Consequences.P.ProjectiveOrbitPrimitivePrimeReductions
public import P.Consequences.A.AffineProjectiveHeightAgreement
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section

namespace ArithmeticResults.HomogeneousMap

open Module StatementData ProjectiveDynamics ArithmeticCore.V.Vojta

variable {F : Type} [Field F] {d : ℕ}

private theorem orbit_succ (f : ProjectiveDynamics F d) (α : Fin 2 → F) (m : ℕ) :
    f.iterateApply α (m + 1) = f.apply (f.iterateApply α m) :=
  Function.iterate_succ_apply' _ _ _

private theorem eq_of_orbit_second_zero (f : ProjectiveDynamics F d) {α : Fin 2 → F}
    (hα : ¬ f.isPreperiodic2 α) {m k : ℕ} (hm : f.iterateApply α m 1 = 0) (hk : f.iterateApply α k 1 = 0) :
    m = k := by
  by_contra hNonzero
  rcases lt_or_gt_of_ne hNonzero with h | h
  · exact hα ⟨m, k, h, by simp [projectiveDet, hm, hk]⟩
  · exact hα ⟨k, m, h, by simp [projectiveDet, hm, hk]⟩

private theorem eq_of_orbit_ratio_eq (f : ProjectiveDynamics F d) {α : Fin 2 → F} (hα : ¬ f.isPreperiodic2 α)
    {m k : ℕ} (hm : f.iterateApply α m 1 ≠ 0) (hk : f.iterateApply α k 1 ≠ 0)
    (h : affineRatio (f.iterateApply α m) = affineRatio (f.iterateApply α k)) : m = k := by
  rw [affineRatio, affineRatio, div_eq_div_iff hm hk] at h
  by_contra hNonzero
  rcases lt_or_gt_of_ne hNonzero with hlt | hlt
  · exact hα ⟨m, k, hlt, by rw [projectiveDet]; linear_combination h⟩
  · exact hα ⟨k, m, hlt, by rw [projectiveDet]; linear_combination -h⟩

variable [NumberField F]

private theorem normalized_height_nonneg (x : Fin 2 → F) : 0 ≤ normalizedProjectiveHeight x :=
  div_nonneg (Height.logHeight_nonneg x) (Nat.cast_nonneg _)

section Growth

variable {f : ProjectiveDynamics F d} {α : Fin 2 → F} {C : ℝ} (hd : 2 ≤ d)
  (h : ∀ x, d * normalizedProjectiveHeight x ≤ normalizedProjectiveHeight (f.apply x) + C)
include hd h

private theorem two_mul_height_le_succ_height_add (m : ℕ) :
    2 * normalizedProjectiveHeight (f.iterateApply α m) ≤ normalizedProjectiveHeight (f.iterateApply α (m + 1)) + C := by
  rw [orbit_succ]
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith [h (f.iterateApply α m), normalized_height_nonneg (f.iterateApply α m)]

private theorem sum_iterate_heights_le (N : ℕ) :
    ∑ m ∈ Finset.range N, normalizedProjectiveHeight (f.iterateApply α m) ≤
      normalizedProjectiveHeight (f.iterateApply α N) - normalizedProjectiveHeight (f.iterateApply α 0) + N * C := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    push_cast
    linarith [two_mul_height_le_succ_height_add hd h (α := α) N]

private theorem pow_mul_height_sub_le_iterate_height_sub (m k : ℕ) :
    2 ^ k * (normalizedProjectiveHeight (f.iterateApply α m) - C) ≤ normalizedProjectiveHeight (f.iterateApply α (m + k)) - C := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← add_assoc]
    linarith [two_mul_height_le_succ_height_add hd h (α := α) (m + k)]

end Growth

private theorem orbit_length_le_of_bounded_height {G : ℕ → ℕ} (hpc : BoundedHeightCount2 G) {g : ℕ} (hF : finrank ℚ F ≤ g)
    {f : ProjectiveDynamics F d} {α : Fin 2 → F} (hα : ¬ f.isPreperiodic2 α) {C n : ℕ}
    (hn : ∀ m ≤ n, normalizedProjectiveHeight (f.iterateApply α m) ≤ C + 1) : n ≤ G (C + 1 + g) := by
  classical
  set S := (Finset.range (n + 1)).filter fun m => f.iterateApply α m 1 ≠ 0
  have hT : ((Finset.range (n + 1)).filter fun m => ¬ f.iterateApply α m 1 ≠ 0).card ≤ 1 := by
    refine Finset.card_le_one.2 fun m hm k hk => ?_
    simp only [Finset.mem_filter, not_not] at hm hk
    exact eq_of_orbit_second_zero f hα hm.2 hk.2
  have hS := Finset.card_filter_add_card_filter_not (s := Finset.range (n + 1))
    (fun m => f.iterateApply α m 1 ≠ 0)
  have hinj : Set.InjOn (fun m => affineRatio (f.iterateApply α m)) S := fun m hm k hk hEq =>
    eq_of_orbit_ratio_eq f hα (Finset.mem_filter.1 hm).2 (Finset.mem_filter.1 hk).2 hEq
  have hsub : (↑(S.image fun m => affineRatio (f.iterateApply α m)) : Set F) ⊆
      {x : F | ht x ≤ ((C + 1 + g : ℕ) : ℝ)} := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    simp only [S, Finset.mem_filter, Finset.mem_range] at hm
    simp only [Set.mem_ofPred_eq]
    rw [affine_height_eq_projective_height F _ hm.2]
    have := hn m (by omega)
    push_cast
    linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have hcard := (Set.encard_le_encard hsub).trans (hpc (C + 1 + g) F (by omega))
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injOn hinj] at hcard
  have := ENat.natCast_le_natCast.1 hcard
  rw [Finset.card_range] at hS
  change S.card + _ = n + 1 at hS
  omega

theorem wandering_orbit_height_bound : OrbitGrowthFromHeightAndCount := by
  intro G G' hGG' hGProp hpc g F _ _ d f α hF hd hf _ hα N
  have hG := hGG'.1
  have hAux := hGProp g F d f (by omega) hf
  set K := G (G g + 1 + g)
  have h1 : G g ≤ G^[1] g := by simp
  have h0 : 1 ≤ G^[1] g := by
    have := hG.add_two_le_growth g
    rw [Function.iterate_one]
    omega
  have hK : K + 1 ≤ G' g := by
    have h2 : G g + 1 ≤ G^[2] g := hG.val_add_le h1 h0
    have h3 : G g + 1 + g ≤ G^[3] g := hG.val_add_le h2 (hG.le_growth_iterate 2 g)
    exact hGG'.le (hG.val_add_le (hG.growth_le_step h3) (hG.up h0 (by norm_num))) (by norm_num)
  have hHeightGap : 1 < normalizedProjectiveHeight (f.iterateApply α (K + 1)) - G g := by
    by_contra hle
    refine absurd (orbit_length_le_of_bounded_height hpc hF hα (n := K + 1) (C := G g) fun m hm => ?_) (by omega)
    have hCollisionBound := pow_mul_height_sub_le_iterate_height_sub hd hAux (α := α) m (K + 1 - m)
    rw [Nat.add_sub_cancel' hm] at hCollisionBound
    have hOneLePow : (1 : ℝ) ≤ 2 ^ (K + 1 - m) := one_le_pow₀ one_le_two
    nlinarith [normalized_height_nonneg (f.iterateApply α m)]
  refine ⟨(sum_iterate_heights_le hd hAux N).trans ?_, fun hN => ?_⟩
  · have hGLeG : (G g : ℝ) ≤ G' g := by exact_mod_cast hGG'.le h1 (by norm_num)
    have := mul_le_mul_of_nonneg_left hGLeG (Nat.cast_nonneg (α := ℝ) N)
    linarith [normalized_height_nonneg (f.iterateApply α         0)]
  · have hCollisionBound := pow_mul_height_sub_le_iterate_height_sub hd hAux (α := α) (K + 1) (N - (K + 1))
    rw [Nat.add_sub_cancel' (by omega)] at hCollisionBound
    have h2 : (2 : ℝ) ^ (N - G' g) ≤ 2 ^ (N - (K + 1)) := pow_le_pow_right₀ one_le_two (by omega)
    have hpos : (0 : ℝ) < 2 ^ (N - (K + 1)) := by positivity
    have := mul_lt_mul_of_pos_left hHeightGap hpos
    linarith [(Nat.cast_nonneg (G g) : (0 : ℝ) ≤ G g)]

end ArithmeticResults.HomogeneousMap
