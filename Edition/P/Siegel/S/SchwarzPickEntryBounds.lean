/- Reading edition
Uses a Schwarz–Pick inequality on the upper half-plane, polarization and Cauchy–Schwarz
for quadratic forms to bound entries of analytic Siegel curves, their imaginary-part
inverses, and the associated real matrices.
-/

import Mathlib
import P.Siegel.A.AnalyticGeometryInputStatements

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace Siegel2.AnalyticUniformization

private lemma one_le_weight {u : ℂ} (hu : u ∈ upperHalf) : 1 ≤ ackermannBound2 u := by
  have hy : 0 < u.im := hu
  have h1 : u.im + 1 ≤ ‖u + I‖ := by
    have := Complex.abs_im_le_norm (u + I)
    simp only [add_im, I_im] at this
    linarith [le_abs_self (u.im + 1)]
  have h2 := mul_le_mul h1 h1 (by linarith) (norm_nonneg _)
  unfold ackermannBound2
  rw [le_div_iff₀ hy]
  nlinarith

private lemma polarization_four_mul {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] (A : Matrix n n R)
    (hA : Aᵀ = A) (i j : n) :
    (Pi.single i 1 + Pi.single j 1) ⬝ᵥ A *ᵥ (Pi.single i 1 + Pi.single j 1) -
      (Pi.single i 1 - Pi.single j 1) ⬝ᵥ A *ᵥ (Pi.single i 1 - Pi.single j 1) = 4 * A i j := by
  have hji : A j i = A i j := by simpa using congrFun (congrFun hA i) j
  simp only [mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
    mulVec_single_one, single_one_dotProduct, col_apply]
  rw [hji]
  ring

private lemma ofReal_comp_single_add {n : Type} [DecidableEq n] (i j : n) :
    ofReal ∘ (Pi.single i 1 + Pi.single j 1 : n → ℝ) = Pi.single i 1 + Pi.single j 1 := by
  ext k
  simp only [Function.comp_apply, Pi.add_apply, Pi.single_apply]
  split_ifs <;> simp

private lemma ofReal_comp_single_sub {n : Type} [DecidableEq n] (i j : n) :
    ofReal ∘ (Pi.single i 1 - Pi.single j 1 : n → ℝ) = Pi.single i 1 - Pi.single j 1 := by
  ext k
  simp only [Function.comp_apply, Pi.sub_apply, Pi.single_apply]
  split_ifs <;> simp

private lemma im_quadForm_ofReal {n : Type} [Fintype n] (τ : Matrix n n ℂ) (w : n → ℝ) :
    ((ofReal ∘ w) ⬝ᵥ τ *ᵥ (ofReal ∘ w)).im = w ⬝ᵥ τ.map im *ᵥ w := by
  simp only [dotProduct, mulVec, Function.comp, im_sum, map_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

private lemma posSemidef_transpose_eq {n : Type} [Fintype n] {A : Matrix n n ℝ}
    (hA : A.PosSemidef) : Aᵀ = A := by
  simpa [conjTranspose_eq_transpose_of_trivial] using hA.1.eq

private lemma quadForm_symm {n R : Type} [Fintype n] [CommSemiring R] (A : Matrix n n R)
    (hA : Aᵀ = A) (y z : n → R) : z ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ z := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]

private lemma cauchySchwarz_posSemidef {n : Type} [Fintype n] (A : Matrix n n ℝ) (hA : A.PosSemidef)
    (y z : n → ℝ) : (y ⬝ᵥ A *ᵥ z) ^ 2 ≤ (y ⬝ᵥ A *ᵥ y) * (z ⬝ᵥ A *ᵥ z) := by
  have hs := quadForm_symm A (posSemidef_transpose_eq hA) y z
  have h := discrim_le_zero (a := z ⬝ᵥ A *ᵥ z) (b := 2 * (y ⬝ᵥ A *ᵥ z)) (c := y ⬝ᵥ A *ᵥ y)
    fun t => by
      have := hA.dotProduct_mulVec_nonneg (y + t • z)
      simp only [star_trivial, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, hs] at this
      nlinarith [this]
  rw [discrim] at h
  nlinarith [h]

private lemma inv_quadForm_le_of_le {n : Type} [Fintype n] [DecidableEq n] (Y approxPoint : Matrix n n ℝ)
    (k : ℝ) (hk : 0 ≤ k) (hY : Y.PosDef) (hHermPos : approxPoint.PosDef)
    (hle : ∀ z, z ⬝ᵥ approxPoint *ᵥ z ≤ k * (z ⬝ᵥ Y *ᵥ z)) (w : n → ℝ) :
    w ⬝ᵥ Y⁻¹ *ᵥ w ≤ k * (w ⬝ᵥ approxPoint⁻¹ *ᵥ w) := by
  have hPosSemi := posSemidef_transpose_eq hHermPos.posSemidef
  have hYInv : Y *ᵥ (Y⁻¹ *ᵥ w) = w := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hY.isUnit), one_mulVec]
  have hLiftInv : approxPoint *ᵥ (approxPoint⁻¹ *ᵥ w) = w := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hHermPos.isUnit), one_mulVec]
  have hQuadNonneg : 0 ≤ w ⬝ᵥ Y⁻¹ *ᵥ w := by simpa using hY.inv.posSemidef.dotProduct_mulVec_nonneg w
  set z := Y⁻¹ *ᵥ w
  set y := approxPoint⁻¹ *ᵥ w
  have hqz : z ⬝ᵥ Y *ᵥ z = w ⬝ᵥ z := by rw [hYInv, dotProduct_comm]
  have hDotEq : y ⬝ᵥ approxPoint *ᵥ z = w ⬝ᵥ z := by
    rw [← quadForm_symm approxPoint hPosSemi y z, hLiftInv]
    exact dotProduct_comm _ _
  have hpy : y ⬝ᵥ approxPoint *ᵥ y = w ⬝ᵥ y := by rw [hLiftInv, dotProduct_comm]
  have hp0 : 0 ≤ w ⬝ᵥ y := by
    rw [← hpy]
    simpa using hHermPos.posSemidef.dotProduct_mulVec_nonneg y
  have hcs := cauchySchwarz_posSemidef approxPoint hHermPos.posSemidef y z
  rw [hDotEq, hpy] at hcs
  have hz := hle z
  rw [hqz] at hz
  have h1 : (w ⬝ᵥ z) ^ 2 ≤ (w ⬝ᵥ y) * (k * (w ⬝ᵥ z)) :=
    hcs.trans (mul_le_mul_of_nonneg_left hz hp0)
  nlinarith [mul_nonneg hk hp0]

private lemma differentiableOn_quadForm_sym {g : ℕ} (β : ℂ → Point3 g) (hβ : AnalyticOnNhd ℂ β upperHalf)
    (c : Fin g → ℂ) : DifferentiableOn ℂ (fun u => c ⬝ᵥ sym (β u) *ᵥ c) upperHalf := by
  have hp := differentiableOn_pi.mp hβ.differentiableOn
  have hc : ∀ i j : Fin g, DifferentiableOn ℂ (fun u => sym (β u) i j) upperHalf := by
    intro i j
    by_cases h : i ≤ j
    · simpa [sym, h] using hp ⟨(i, j), h⟩
    · simpa [sym, h] using hp ⟨(j, i), le_of_not_ge h⟩
  simp only [dotProduct, mulVec]
  exact DifferentiableOn.fun_sum fun i _ =>
    (DifferentiableOn.fun_sum fun j _ => (hc i j).mul_const _).const_mul _

private lemma schwarzPick_quadForm_bounds (hS : SchwarzPickUpperHalfPlane) {g : ℕ} (β : ℂ → Point3 g) (hβ : AnalyticOnNhd ℂ β upperHalf)
    (hMapEq12 : Set.MapsTo β upperHalf (heightSubmodule g)) (w : Fin g → ℝ) {u : ℂ} (hu : u ∈ upperHalf) :
    w ⬝ᵥ (sym (β I)).map im *ᵥ w ≤ ackermannBound2 u * (w ⬝ᵥ (sym (β u)).map im *ᵥ w) ∧
    ‖(ofReal ∘ w) ⬝ᵥ sym (β u) *ᵥ (ofReal ∘ w)‖ ≤
      ackermannBound2 u * (‖(ofReal ∘ w) ⬝ᵥ sym (β I) *ᵥ (ofReal ∘ w)‖ + w ⬝ᵥ (sym (β I)).map im *ᵥ w) := by
  have hk := one_le_weight hu
  rcases eq_or_ne w 0 with rfl | hw
  · have h0 : (ofReal ∘ (0 : Fin g → ℝ)) = 0 := by
      ext
      simp
    simp [h0]
  set f : ℂ → ℂ := fun v => (ofReal ∘ w) ⬝ᵥ sym (β v) *ᵥ (ofReal ∘ w)
  have hImEq : ∀ v, (f v).im = w ⬝ᵥ (sym (β v)).map im *ᵥ w := fun v => im_quadForm_ofReal _ _
  have hmaps : Set.MapsTo f upperHalf upperHalf := fun v hv2 => by
    have hv' : (sym (β v)).IsSymm ∧ ((sym (β v)).map im).PosDef := hMapEq12 hv2
    show 0 < (f v).im
    rw [hImEq]
    simpa using hv'.2.dotProduct_mulVec_pos hw
  obtain ⟨h1, h2⟩ := hS f (differentiableOn_quadForm_sym β hβ _) hmaps u hu
  have hPos : 0 < ackermannBound2 u := by linarith
  rw [div_le_iff₀ hPos] at h1
  rw [← hImEq, ← hImEq]
  refine ⟨by linarith, ?_⟩
  have h3 : ‖f u‖ ≤ ‖f u - (starRingEnd ℂ) (f I)‖ + ‖f I‖ := by
    calc ‖f u‖ = ‖(f u - (starRingEnd ℂ) (f I)) + (starRingEnd ℂ) (f I)‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ = _ := by rw [Complex.norm_conj]
  have h4 : 0 ≤ ‖f I‖ := norm_nonneg _
  nlinarith

private lemma entry_le_double_sum {n : Type} [Fintype n] (f : n → n → ℝ) (hf : ∀ i j, 0 ≤ f i j) (i j : n) :
    f i j ≤ ∑ i, ∑ j, f i j :=
  (Finset.single_le_sum (fun j _ => hf i j) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, f i j)
      (fun i _ => Finset.sum_nonneg fun j _ => hf i j) (Finset.mem_univ i))

private lemma exists_sym_bound_on_upperHalfPlane (hS : SchwarzPickUpperHalfPlane) {g : ℕ} (v0 : Point3 g) (hvMem11 : v0 ∈ heightSubmodule g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ β : ℂ → Point3 g, AnalyticOnNhd ℂ β upperHalf → Set.MapsTo β upperHalf (heightSubmodule g) → β I = v0 →
      ∀ u ∈ upperHalf, ∀ i j, ‖sym (β u) i j‖ ≤ ackermannBound2 u * K := by
  have hSymPos : (sym v0).IsSymm ∧ ((sym v0).map im).PosDef := hvMem11
  let b : (Fin g → ℝ) → ℝ := fun w =>
    ‖(ofReal ∘ w) ⬝ᵥ sym v0 *ᵥ (ofReal ∘ w)‖ + w ⬝ᵥ (sym v0).map im *ᵥ w
  have hb : ∀ w, 0 ≤ b w := fun w => add_nonneg (norm_nonneg _) (by
    simpa using hSymPos.2.posSemidef.dotProduct_mulVec_nonneg w)
  refine ⟨∑ i, ∑ j, (b (Pi.single i 1 + Pi.single j 1) + b (Pi.single i 1 - Pi.single j 1)),
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (hb _) (hb _), ?_⟩
  intro β hβ hMapEq12 hI u hu i j
  have hq : ∀ w, ‖(ofReal ∘ w) ⬝ᵥ sym (β u) *ᵥ (ofReal ∘ w)‖ ≤ ackermannBound2 u * b w := fun w => by
    simpa [hI] using (schwarzPick_quadForm_bounds hS β hβ hMapEq12 w hu).2
  have hu' : (sym (β u)).IsSymm ∧ ((sym (β u)).map im).PosDef := hMapEq12 hu
  have h4 := polarization_four_mul (sym (β u)) hu'.1 i j
  rw [← ofReal_comp_single_add, ← ofReal_comp_single_sub] at h4
  have hk : 0 ≤ ackermannBound2 u := zero_le_one.trans (one_le_weight hu)
  have hsum := entry_le_double_sum (fun i j => b (Pi.single i 1 + Pi.single j 1) + b (Pi.single i 1 - Pi.single j 1))
    (fun _ _ => add_nonneg (hb _) (hb _)) i j
  have h1 : 4 * ‖sym (β u) i j‖ ≤ ackermannBound2 u * (b (Pi.single i 1 + Pi.single j 1) +
      b (Pi.single i 1 - Pi.single j 1)) := by
    have e : ‖(4 : ℂ) * sym (β u) i j‖ = 4 * ‖sym (β u) i j‖ := by simp
    rw [← e, ← h4, mul_add]
    exact (norm_sub_le _ _).trans (add_le_add (hq _) (hq _))
  have h2 := mul_le_mul_of_nonneg_left hsum hk
  nlinarith [norm_nonneg (sym (β u) i j)]

private lemma inverse_imag_entries_bounded (hS : SchwarzPickUpperHalfPlane) {g : ℕ} (v0 : Point3 g) (hvMem11 : v0 ∈ heightSubmodule g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ β : ℂ → Point3 g, AnalyticOnNhd ℂ β upperHalf → Set.MapsTo β upperHalf (heightSubmodule g) → β I = v0 →
      ∀ u ∈ upperHalf, ∀ i j, |((sym (β u)).map im)⁻¹ i j| ≤ ackermannBound2 u * K := by
  have hSymPos : (sym v0).IsSymm ∧ ((sym v0).map im).PosDef := hvMem11
  let p : (Fin g → ℝ) → ℝ := fun w => w ⬝ᵥ ((sym v0).map im)⁻¹ *ᵥ w
  have hp : ∀ w, 0 ≤ p w := fun w => by
    simpa using hSymPos.2.inv.posSemidef.dotProduct_mulVec_nonneg w
  refine ⟨∑ i, ∑ j, (p (Pi.single i 1 + Pi.single j 1) + p (Pi.single i 1 - Pi.single j 1)),
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (hp _) (hp _), ?_⟩
  intro β hβ hMapEq12 hI u hu i j
  have hu' : (sym (β u)).IsSymm ∧ ((sym (β u)).map im).PosDef := hMapEq12 hu
  have hk : 0 ≤ ackermannBound2 u := zero_le_one.trans (one_le_weight hu)
  have hle : ∀ z, z ⬝ᵥ (sym v0).map im *ᵥ z ≤ ackermannBound2 u * (z ⬝ᵥ (sym (β u)).map im *ᵥ z) := fun z => by
    simpa [hI] using (schwarzPick_quadForm_bounds hS β hβ hMapEq12 z hu).1
  have hinv := inv_quadForm_le_of_le _ _ _ hk hu'.2 hSymPos.2 hle
  set M := ((sym (β u)).map im)⁻¹
  have hMs : Mᵀ = M := posSemidef_transpose_eq hu'.2.inv.posSemidef
  have hQuadNonneg2 : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w := fun w => by
    simpa using hu'.2.inv.posSemidef.dotProduct_mulVec_nonneg w
  have h4 := polarization_four_mul M hMs i j
  have hsum := entry_le_double_sum (fun i j => p (Pi.single i 1 + Pi.single j 1) + p (Pi.single i 1 - Pi.single j 1))
    (fun _ _ => add_nonneg (hp _) (hp _)) i j
  have ha := hinv (Pi.single i 1 + Pi.single j 1)
  have hb := hinv (Pi.single i 1 - Pi.single j 1)
  have ha0 := hQuadNonneg2 (Pi.single i 1 + Pi.single j 1)
  have hDiff := hQuadNonneg2 (Pi.single i 1 - Pi.single j 1)
  have hpa := mul_nonneg hk (hp (Pi.single i 1 + Pi.single j 1))
  have hpb := mul_nonneg hk (hp (Pi.single i 1 - Pi.single j 1))
  have h1 : 4 * |M i j| ≤ ackermannBound2 u * (p (Pi.single i 1 + Pi.single j 1) +
      p (Pi.single i 1 - Pi.single j 1)) := by
    rw [← abs_of_pos (four_pos : (0 : ℝ) < 4), ← abs_mul, ← h4, abs_le]
    constructor <;> nlinarith
  have h2 := mul_le_mul_of_nonneg_left hsum hk
  nlinarith [abs_nonneg (M i j)]

private lemma abs_mul_entry_le5 {n : Type} [Fintype n] (A B : Matrix n n ℝ) (a b : ℝ)
    (hA : ∀ i j, |A i j| ≤ a) (hB : ∀ i j, |B i j| ≤ b) (i j : n) :
    |(A * B) i j| ≤ Fintype.card n * (a * b) := by
  rw [mul_apply]
  calc |∑ k, A i k * B k j| ≤ ∑ k, |A i k * B k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : n, a * b := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul (hA i k) (hB k j) (abs_nonneg _) ((abs_nonneg _).trans (hA i k))
    _ = _ := by simp

private lemma abs_evalSup_entry_le {g : ℕ} (τ : CoordinateFamily g) (a : ℝ) (ha : 1 ≤ a)
    (hX : ∀ i j, |τ.map re i j| ≤ a) (hY : ∀ i j, |τ.map im i j| ≤ a)
    (hM : ∀ i j, |(τ.map im)⁻¹ i j| ≤ a) (i j : Fin g ⊕ Fin g) :
    |evalSup τ i j| ≤ 2 * ((g : ℝ) + 1) ^ 2 * a ^ 3 := by
  have hEntryLe := abs_mul_entry_le5 _ _ _ _ hX hM
  have hEntryLe2 := abs_mul_entry_le5 _ _ _ _ hM hX
  have hCardEq15 := abs_mul_entry_le5 _ _ _ _ hEntryLe hX
  simp only [Fintype.card_fin] at hEntryLe hEntryLe2 hCardEq15
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  set t : ℝ := (g : ℝ) + 1
  have hTGe : 1 ≤ t := by linarith
  have hgt : (g : ℝ) ≤ t := by linarith
  have hNonneg : 0 ≤ t ^ 2 * a ^ 3 := by positivity
  have hSqLeCube : a * a ≤ a ^ 3 := by nlinarith
  have hga : (g : ℝ) * (a * a) ≤ t ^ 2 * a ^ 3 := by
    have h1 : t ≤ t ^ 2 := by nlinarith
    calc (g : ℝ) * (a * a) ≤ t * a ^ 3 := mul_le_mul hgt hSqLeCube (by positivity) (by positivity)
      _ ≤ t ^ 2 * a ^ 3 := mul_le_mul_of_nonneg_right h1 (by positivity)
  have hALe : a ≤ t ^ 2 * a ^ 3 := by
    have : a ≤ a ^ 3 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ t ^ 2 by nlinarith) (show 0 ≤ a ^ 3 by positivity)]
  have hCubeBound12 : (g : ℝ) * ((g : ℝ) * (a * a) * a) ≤ t ^ 2 * a ^ 3 := by
    have : (g : ℝ) * ((g : ℝ) * (a * a) * a) = ((g : ℝ) * (g : ℝ)) * a ^ 3 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [evalSup, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.neg_apply, abs_neg, Matrix.add_apply]
  · linarith [hEntryLe i j]
  · linarith [abs_add_le (τ.map im i j) ((τ.map re * (τ.map im)⁻¹ * τ.map re) i j), hY i j, hCardEq15 i j]
  · linarith [hM i j]
  · linarith [hEntryLe2 i j]

theorem imag_bound_from_schwarz_pick : ImagBoundFromSchwarzPick := by
  intro hS g v0 hvMem11
  obtain ⟨K1, hK1, h1⟩ := exists_sym_bound_on_upperHalfPlane hS v0 hvMem11
  obtain ⟨K2, hK2, h2⟩ := inverse_imag_entries_bounded hS v0 hvMem11
  refine ⟨2 * ((g : ℝ) + 1) ^ 2 * (1 + K1 + K2) ^ 3, fun β hβ hMapEq12 hI u hu i j => ?_⟩
  have hk := one_le_weight hu
  have hL : 1 ≤ ackermannBound2 u * (1 + K1 + K2) := by nlinarith
  have hb : ∀ z : ℂ, ‖z‖ ≤ ackermannBound2 u * K1 → |z.re| ≤ ackermannBound2 u * (1 + K1 + K2) ∧
      |z.im| ≤ ackermannBound2 u * (1 + K1 + K2) := fun z hz =>
    ⟨(abs_re_le_norm z).trans (hz.trans (by nlinarith)),
      (abs_im_le_norm z).trans (hz.trans (by nlinarith))⟩
  have key := abs_evalSup_entry_le (sym (β u)) _ hL
    (fun i j => by simpa using (hb _ (h1 β hβ hMapEq12 hI u hu i j)).1)
    (fun i j => by simpa using (hb _ (h1 β hβ hMapEq12 hI u hu i j)).2)
    (fun i j => (h2 β hβ hMapEq12 hI u hu i j).trans (by nlinarith)) i j
  calc |imagPartMatrix (β u) i j| = |evalSup (sym (β u)) i j| := rfl
    _ ≤ _ := key
    _ = _ := by ring

end Siegel2.AnalyticUniformization
