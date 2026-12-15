/- Reading edition
Studies sets of points with two bounded-level relations, showing monotonicity, Galois
stability and algebraicity, then combines level bounds and counting inputs to prove
finiteness on curves.
-/

import Mathlib
import P.AdditionalResults.M.ModularZilberPinkReductionInterfaces

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.C

namespace Isogeny

theorem exists_level_of_strict_constraint (hIndexJ : ModularUnlikelyIntersections.J.CMIffSelfIsogeny) {n : ℕ} {x : Fin n → ℂ} {i k : Fin n} (h : strictConstraint x i k) :
    ∃ N : ℕ, IsTranslationBound N x i k := by
  unfold strictConstraint at h
  by_cases hik : i = k
  · subst hik
    rw [if_pos rfl] at h
    obtain ⟨N, hN, hm⟩ := (hIndexJ _).1 h
    exact ⟨N, hm, fun _ => hN⟩
  · rw [if_neg hik] at h
    obtain ⟨N, hN⟩ := h.2
    exact ⟨N, hN, fun h' => (hik h').elim⟩

theorem boundedPairSet_mono {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (i k i' k' : Fin n) {X Y : ℝ} (h : X ≤ Y) :
    doublyModularPoints p i k i' k' X ⊆ doublyModularPoints p i k i' k' Y := by
  rintro x ⟨hx, N, N', h1, h2, r1, r2⟩
  exact ⟨hx, N, N', h1.trans h, h2.trans h, r1, r2⟩

theorem automorphism_preserves_bounded_pairs (hG : ModularUnlikelyIntersections.G.HeckeRelationGaloisEquivariant) {L : Type} [Field L] [Algebra L ℂ] {K : Type} [Field K]
    [Algebra K ℂ] {n : ℕ} {p : Ideal (MvPolynomial (Fin n) K)} {i k i' k' : Fin n}
    (hσ : ∀ σ : ℂ →ₐ[L] ℂ, ∀ x ∈ complexZeroLocus p, (fun a => σ (x a)) ∈ complexZeroLocus p) (σ : ℂ →ₐ[L] ℂ) {X : ℝ}
    {x : Fin n → ℂ} (hx : x ∈ doublyModularPoints p i k i' k' X) :
    (fun a => σ (x a)) ∈ doublyModularPoints p i k i' k' X := by
  obtain ⟨hV, N, N', h1, h2, r1, r2⟩ := hx
  exact ⟨hσ σ x hV, N, N', h1, h2, ⟨hG σ.toRingHom N _ _ r1.1, r1.2⟩,
    ⟨hG σ.toRingHom N' _ _ r2.1, r2.2⟩⟩

theorem bounded_pair_coords_algebraic (hOneLe2 : PointMorphisms) (hG : ModularUnlikelyIntersections.G.HeckeRelationGaloisEquivariant) {L : Type} [Field L] [Algebra L ℂ] {K : Type}
    [Field K] [Algebra K ℂ] {n : ℕ} {p : Ideal (MvPolynomial (Fin n) K)} {i k i' k' : Fin n}
    (hσ : ∀ σ : ℂ →ₐ[L] ℂ, ∀ x ∈ complexZeroLocus p, (fun a => σ (x a)) ∈ complexZeroLocus p) {X : ℝ}
    (hfin : (doublyModularPoints p i k i' k' X).Finite) {x : Fin n → ℂ} (hx : x ∈ doublyModularPoints p i k i' k' X)
    (a : Fin n) : IsAlgebraic L (x a) := by
  by_contra hTrdeg2
  choose σ hAnalytic using fun m : ℤ => hOneLe2 L (x a) hTrdeg2 m
  refine (Set.infinite_of_injective_forall_mem (f := fun m : ℤ => fun b => σ m (x b)) ?_
    (fun m => automorphism_preserves_bounded_pairs hG hσ (σ m) hx)) hfin
  intro m m' h
  have h1 := congrFun h a
  simp only [hAnalytic] at h1
  exact_mod_cast add_left_cancel h1

theorem finrank_adjoin_le_ncard (hGNeZero2 : hG7) (hG : ModularUnlikelyIntersections.G.HeckeRelationGaloisEquivariant) {L : Type} [Field L] [CharZero L] [Algebra L ℂ] {K : Type}
    [Field K] [Algebra K ℂ] {n : ℕ} {p : Ideal (MvPolynomial (Fin n) K)} {i k i' k' : Fin n}
    (hσ : ∀ σ : ℂ →ₐ[L] ℂ, ∀ x ∈ complexZeroLocus p, (fun a => σ (x a)) ∈ complexZeroLocus p) {X : ℝ}
    (hfin : (doublyModularPoints p i k i' k' X).Finite) {x : Fin n → ℂ} (hx : x ∈ doublyModularPoints p i k i' k' X)
    [FiniteDimensional L (IntermediateField.adjoin L (Set.range x))] :
    Module.finrank L (IntermediateField.adjoin L (Set.range x)) ≤
      (doublyModularPoints p i k i' k' X).ncard := by
  set F := IntermediateField.adjoin L (Set.range x) with hF
  haveI : Algebra.IsAlgebraic L F := Algebra.IsAlgebraic.of_finite L F
  haveI := hfin.to_subtype
  have hmem : ∀ a, x a ∈ F := fun a => IntermediateField.subset_adjoin L _ ⟨a, rfl⟩
  let φ : (F →ₐ[L] ℂ) → doublyModularPoints p i k i' k' X := fun ι => ⟨fun a => ι ⟨x a, hmem a⟩, by
      obtain ⟨σ, hSigma⟩ := hGNeZero2.1 L F F.val ι
      have he : (fun a => ι ⟨x a, hmem a⟩) = fun a => σ (x a) := by
        funext a
        rw [← hSigma]
        rfl
      rw [he]
      exact automorphism_preserves_bounded_pairs hG hσ σ hx⟩
  have hinj : Function.Injective φ := by
    intro ι ι' h
    apply IntermediateField.adjoin_algHom_ext
    rintro y ⟨a, rfl⟩
    exact congrFun (congrArg Subtype.val h) a
  rw [← AlgHom.card L F ℂ, Fintype.card_eq_nat_card, ← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective φ hinj

set_option synthInstance.maxHeartbeats 200000 in
theorem is_algebraic_and_minpoly_degree_le {E : IntermediateField ℚ ℂ} (K0 : IntermediateField E ℂ) [FiniteDimensional E K0]
    (F : IntermediateField K0 ℂ) [FiniteDimensional K0 F] (y : ℂ) (hy : y ∈ F) :
    IsAlgebraic E y ∧ (minpoly E y).natDegree ≤ Module.finrank E K0 * Module.finrank K0 F := by
  haveI : IsScalarTower E F ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : FiniteDimensional E F := Module.Finite.trans K0 F
  have h1 : (minpoly E (⟨y, hy⟩ : F)).natDegree ≤ Module.finrank E F := minpoly.natDegree_le _
  have h2 : minpoly E (⟨y, hy⟩ : F) = minpoly E y :=
    (minpoly.algebraMap_eq (algebraMap F ℂ).injective _).symm
  rw [Module.finrank_mul_finrank E K0 F]
  refine ⟨?_, h2 ▸ h1⟩
  have hi : IsIntegral E (⟨y, hy⟩ : F) := IsIntegral.of_finite E _
  exact (hi.map (IsScalarTower.toAlgHom E F ℂ)).isAlgebraic

theorem exists_bounded_translation {r : ℕ} {t : Fin r → ℂ} {c κ : ℝ} {m : ℕ}
    (h1 : ∀ (x y : ℂ) (N : ℕ), IsAlgebraic (DescentData t) x → IsAlgebraic (DescentData t) y →
      (minpoly (DescentData t) x).natDegree ≤ m → (minpoly (DescentData t) y).natDegree ≤ m →
        ¬ IsCM2 x → IsModularRelated N x y → (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ))
    (h2 : ∀ x : ℂ, IsAlgebraic (DescentData t) x → (minpoly (DescentData t) x).natDegree ≤ m → IsCM2 x →
      ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ) ∧ IsModularRelated N x x)
    {n : ℕ} {x : Fin n → ℂ}
    (hdeg : ∀ a, IsAlgebraic (DescentData t) (x a) ∧ (minpoly (DescentData t) (x a)).natDegree ≤ m)
    {i k : Fin n} (h : strictConstraint x i k) : ∃ N : ℕ, (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ) ∧ IsTranslationBound N x i k := by
  unfold strictConstraint at h
  by_cases hik : i = k
  · subst hik
    rw [if_pos rfl] at h
    obtain ⟨N, hN2, hNSpec, hm⟩ := h2 _ (hdeg i).1 (hdeg i).2 h
    exact ⟨N, hNSpec, hm, fun _ => hN2⟩
  · rw [if_neg hik] at h
    obtain ⟨N, hN⟩ := h.2
    exact ⟨N, h1 _ _ N (hdeg i).1 (hdeg k).1 (hdeg i).2 (hdeg k).2 h.1 hN, hN,
      fun h' => (hik h').elim⟩

theorem le_sq_of_rpow_bound {C0 c c0 κ d : ℝ} (hκ : 1 ≤ κ) (hc : 1 ≤ c) (hc0 : 1 ≤ c0) (hd : 1 ≤ d)
    (h : d ≤ C0 * (c * (c0 * d) ^ (2 * κ)) ^ (1 / (4 * κ))) :
    d ≤ (C0 * c ^ (1 / (4 * κ)) * c0 ^ (1 / 2 : ℝ)) ^ 2 := by
  have hKappaPos : 0 < κ := by linarith
  have e1 : (c * (c0 * d) ^ (2 * κ)) ^ (1 / (4 * κ)) =
      c ^ (1 / (4 * κ)) * (c0 ^ (1 / 2 : ℝ) * d ^ (1 / 2 : ℝ)) := by
    rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul (by positivity),
      show 2 * κ * (1 / (4 * κ)) = (1 / 2 : ℝ) by field_simp; ring,
      Real.mul_rpow (by linarith) (by linarith)]
  rw [e1] at h
  have hs : (d ^ (1 / 2 : ℝ)) ^ 2 = d := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hs0 : 0 < d ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have h' : (d ^ (1 / 2 : ℝ)) ^ 2 ≤ (C0 * c ^ (1 / (4 * κ)) * c0 ^ (1 / 2 : ℝ)) * d ^ (1 / 2 : ℝ) := by
    rw [hs]
    calc d ≤ _ := h
      _ = _ := by ring
  have h3 : d ^ (1 / 2 : ℝ) ≤ C0 * c ^ (1 / (4 * κ)) * c0 ^ (1 / 2 : ℝ) := by nlinarith
  rw [← hs]
  exact pow_le_pow_left₀ hs0.le h3 2

end Isogeny

open Isogeny in
theorem curve_finiteness_of_inputs (hOneLe2 : PointMorphisms) (hGNeZero2 : hG7) (hG : ModularUnlikelyIntersections.G.HeckeRelationGaloisEquivariant) (hIndexJ : ModularUnlikelyIntersections.J.CMIffSelfIsogeny) (hBase11 : CountingImpliesAnalyticArc)
    (hL : DegreePolynomialLevelBound) (hT : FinitelyGeneratedDefinitionField) : uniformLevelBound := by
  intro A B hA hU K _ _ _ n p hp hdim i k i' k' hPowNeZero hKSpec
  obtain ⟨r, t, ht, K0, hK0, hσ⟩ := hT K n p
  obtain ⟨κ, hκ, hLSpec⟩ := hL B
  obtain ⟨c, hc, hLc⟩ := hLSpec A hA hU
  have hKappaPos : 0 < κ := by linarith
  obtain ⟨C0, hCZero⟩ := hBase11 K n p hp hdim i k i' k' hPowNeZero hKSpec (1 / (4 * κ)) (by positivity)
  have hc0 : 1 ≤ Module.finrank (DescentData t) K0 := Module.finrank_pos
  haveI : CharZero K0 := RingHom.charZero (algebraMap K0 ℂ)
  refine (hCZero (max 1 (c * ((Module.finrank (DescentData t) K0 : ℝ) *
      (C0 * c ^ (1 / (4 * κ)) * (Module.finrank (DescentData t) K0 : ℝ) ^ (1 / 2 : ℝ)) ^ 2) ^ (2 * κ)))
      (le_max_left _ _)).1.subset ?_
  rintro x ⟨hx, h1, h2⟩
  obtain ⟨N, r1⟩ := exists_level_of_strict_constraint hIndexJ h1
  obtain ⟨N', r2⟩ := exists_level_of_strict_constraint hIndexJ h2
  have hx0 : x ∈ doublyModularPoints p i k i' k' (max 1 (max (N : ℝ) N')) :=
    ⟨hx, N, N', (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _), r1, r2⟩
  have halg : ∀ a, IsAlgebraic K0 (x a) :=
    bounded_pair_coords_algebraic hOneLe2 hG hσ (hCZero _ (le_max_left _ _)).1 hx0
  haveI finiteDimAdjoin : FiniteDimensional K0 (IntermediateField.adjoin K0 (Set.range x)) :=
    IntermediateField.finiteDimensional_adjoin (by rintro y ⟨a, rfl⟩; exact (halg a).isIntegral)
  have hd : 1 ≤ Module.finrank K0 (IntermediateField.adjoin K0 (Set.range x)) :=
    Module.finrank_pos
  have hdeg := fun a => is_algebraic_and_minpoly_degree_le K0 (IntermediateField.adjoin K0 (Set.range x)) (x a)
    (IntermediateField.subset_adjoin K0 _ ⟨a, rfl⟩)
  obtain ⟨hLOne, hL2⟩ := hLc r t ht (Module.finrank (DescentData t) K0 *
    Module.finrank K0 (IntermediateField.adjoin K0 (Set.range x)))
  obtain ⟨M, hM, s1⟩ := exists_bounded_translation hLOne hL2 hdeg h1
  obtain ⟨M', hM', s2⟩ := exists_bounded_translation hLOne hL2 hdeg h2
  set c0 := Module.finrank (DescentData t) K0 with hc0Def
  set d := Module.finrank K0 (IntermediateField.adjoin K0 (Set.range x)) with hdDef2
  have hcd : (1 : ℝ) ≤ ((c0 * d : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  have hOneLe20 : 1 ≤ c * ((c0 * d : ℕ) : ℝ) ^ (2 * κ) :=
    one_le_mul_of_one_le_of_one_le hc (Real.one_le_rpow hcd (by linarith))
  have hxd : x ∈ doublyModularPoints p i k i' k' (c * ((c0 * d : ℕ) : ℝ) ^ (2 * κ)) :=
    ⟨hx, M, M', hM, hM', s1, s2⟩
  have hcard := finrank_adjoin_le_ncard hGNeZero2 hG hσ (hCZero _ hOneLe20).1 hxd
  have hb : (d : ℝ) ≤ C0 * (c * ((c0 : ℝ) * d) ^ (2 * κ)) ^ (1 / (4 * κ)) := by
    have h3 := (Nat.cast_le.2 hcard).trans (hCZero _ hOneLe20).2
    rwa [Nat.cast_mul] at h3
  have hEst := le_sq_of_rpow_bound hκ hc (by exact_mod_cast hc0) (by exact_mod_cast hd) hb
  refine boundedPairSet_mono p i k i' k' ?_ hxd
  refine le_trans ?_ (le_max_right _ _)
  push_cast
  gcongr

theorem curve_finiteness_step_holds : CurveFinitenessStep := fun hOneLe2 hGNeZero2 hG hIndexJ hBase11 hL hT =>
  curve_finiteness_of_inputs hOneLe2 hGNeZero2 hG hIndexJ hBase11 hL hT

end ModularUnlikelyIntersections.C
