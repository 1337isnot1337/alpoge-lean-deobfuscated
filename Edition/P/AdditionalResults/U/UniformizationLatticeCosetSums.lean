/- Reading edition
Identifies the finite subgroup arising from an enlarged lattice and decomposes lattice
sums into cosets to obtain translated Weierstrass series identities.
-/

import Mathlib
import P.AdditionalResults.W.WeierstrassUniformizationAndIsogenies
import P.AdditionalResults.S.ShiftedXTranslationSumFormulas
import P.AdditionalResults.P.PeriodMatrixPrimitivityAndIntegrality

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod.LatticeEndomorphismDescent

open Polynomial WeierstrassCurve.Affine CyclicIsogenyBounds.PeriodMethod.U

noncomputable section

example (l : ℂ) (P : (CellSide l).toAffine.Point) : ((CellSide l).toAffine⁄ℂ).Point := P

theorem complex_base_change_point_eq_self (l : ℂ) (T : (CellSide l).toAffine.Point) : CyclicIsogenyBounds.V.quarterMin l ℂ T = T := by
  rcases T with _ | ⟨x, y, h⟩ <;> rfl

section adjustedDegree

variable (l : ℂ) (L : PeriodPair)

theorem sub_mem_lattice2 (logHeight_add_le_add : ∀ a b : ℂ, uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) (a + b) =
      uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) a + uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) b) (a b : ℂ) :
    uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) (a - b) = uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) a - uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) b := by
  have := logHeight_add_le_add (a - b) b
  rw [sub_add_cancel] at this
  rw [this]; abel

theorem uniformization_eq_affine_of_off_lattice (hKer : ∀ z : ℂ, uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) z = 0 ↔ z ∈ L.lattice) (z : ℂ)
    (hz : z ∉ L.lattice) :
    ∃ h : (CellSide l).toAffine.Nonsingular (hxPowPos L (alpha_vanishes_on_grade_two l) z) (weierstrassY2 L z),
      uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) z = .some _ _ h := by
  have hNonzero : uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) z ≠ 0 := fun h0 => hz ((hKer z).mp h0)
  unfold uniformizationPoint2 at hNonzero ⊢
  split_ifs at hNonzero ⊢ with hc
  · exact ⟨hc.2, rfl⟩
  · exact absurd rfl hNonzero

theorem uniformization_coords_off_lattice (hKer : ∀ z : ℂ, uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) z = 0 ↔ z ∈ L.lattice) (z : ℂ)
    (hz : z ∉ L.lattice) : xc (uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) z) = hxPowPos L (alpha_vanishes_on_grade_two l) z ∧
      CyclicIsogenyBounds.V.hInvLogMulLe (uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) z) = weierstrassY2 L z := by
  obtain ⟨h, e⟩ := uniformization_eq_affine_of_off_lattice l L hKer z hz
  rw [e]; exact ⟨rfl, rfl⟩

theorem deriv_weierstrass_zero_half_period (w : ℂ) (hw : w ∈ L.lattice) : PeriodPair.derivWeierstrassP L (w / 2) = 0 := by
  have h1 := PeriodPair.derivWeierstrassP_sub_coe L (w / 2) ⟨w, hw⟩
  have h2 := PeriodPair.derivWeierstrassP_neg L (w / 2)
  have e : w / 2 - w = -(w / 2) := by ring
  simp only at h1
  rw [e, h2] at h1
  linear_combination -h1 / 2

theorem simple_root_of_nonsingular_zero_y (x : ℂ) (h : (CellSide l).toAffine.Nonsingular x 0) :
    x * (x - 1) * (x - l) = 0 ∧ 3 * x ^ 2 - 2 * (1 + l) * x + l ≠ 0 := by
  rw [nonsingular_iff'] at h
  obtain ⟨he, hn⟩ := h
  rw [equation_iff] at he
  simp only [CellSide, alpha_vanishes_on_grade_two] at he hn
  refine ⟨by linear_combination -he, ?_⟩
  rcases hn with hn | hn
  · intro h0; apply hn; linear_combination -h0
  · simp at hn

theorem x_inr_ne_zero (logHeight_add_le_add : ∀ a b : ℂ, uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) (a + b) =
      uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) a + uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) b)
    (hKer : ∀ z : ℂ, uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) z = 0 ↔ z ∈ L.lattice) : l ≠ 0 ∧ l ≠ 1 := by
  have cellsFromWires : ∀ a b : ℚ, (a.den = 1 → False) ∨ (b.den = 1 → False) →
      ((a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂) ∉ L.lattice := by
    intro a b hab hm
    rw [PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice] at hm
    rcases hab with h | h
    · exact h hm.1
    · exact h hm.2
  have hden : ((1 : ℚ) / 2).den = 1 → False := by norm_num
  have hDenom : ((-1 : ℚ) / 2).den = 1 → False := by norm_num
  have hDenAux : ((0 : ℚ)).den = 1 := rfl
  set u1 : ℂ := ((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((0 : ℚ) : ℂ) * L.ω₂
  set hLeMul3 : ℂ := ((0 : ℚ) : ℂ) * L.ω₁ + ((1 / 2 : ℚ) : ℂ) * L.ω₂
  set hLeU : ℂ := ((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((1 / 2 : ℚ) : ℂ) * L.ω₂
  have n1 : u1 ∉ L.lattice := cellsFromWires _ _ (Or.inl hden)
  have hFirstBound4 : hLeMul3 ∉ L.lattice := cellsFromWires _ _ (Or.inr hden)
  have sampleDegrees : hLeU ∉ L.lattice := cellsFromWires _ _ (Or.inl hden)
  have isIndex_prod_components : u1 - hLeMul3 ∉ L.lattice := by
    have := cellsFromWires (1 / 2) (-1 / 2) (Or.inl hden); intro hm; apply this; convert hm using 1
    simp only [u1, hLeMul3]; push_cast; ring
  have hNe13 : u1 - hLeU ∉ L.lattice := by
    have := cellsFromWires 0 (-1 / 2) (Or.inr hDenom); intro hm; apply this; convert hm using 1
    simp only [u1, hLeU]; push_cast; ring
  have hNe23 : hLeMul3 - hLeU ∉ L.lattice := by
    have := cellsFromWires (-1 / 2) 0 (Or.inl hDenom); intro hm; apply this; convert hm using 1
    simp only [hLeMul3, hLeU]; push_cast; ring
  have hyPos : ∀ u : ℂ, u ∉ L.lattice → (∃ w ∈ L.lattice, u = w / 2) → weierstrassY2 L u = 0 := by
    rintro u - ⟨w, hw, rfl⟩
    simp [weierstrassY2, deriv_weierstrass_zero_half_period L w hw]
  have exp_neg_nat_le_one : ∃ w ∈ L.lattice, u1 = w / 2 := ⟨L.ω₁, L.ω₁_mem_lattice, by simp [u1]; ring⟩
  have truncatedExp : ∃ w ∈ L.lattice, hLeMul3 = w / 2 := ⟨L.ω₂, L.ω₂_mem_lattice, by simp [hLeMul3]; ring⟩
  have one_le_mul_of_exp_neg_le : ∃ w ∈ L.lattice, hLeU = w / 2 :=
    ⟨L.ω₁ + L.ω₂, add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice, by simp [hLeU]; ring⟩
  have pt : ∀ u : ℂ, u ∉ L.lattice → (∃ w ∈ L.lattice, u = w / 2) →
      hxPowPos L (alpha_vanishes_on_grade_two l) u * (hxPowPos L (alpha_vanishes_on_grade_two l) u - 1) * (hxPowPos L (alpha_vanishes_on_grade_two l) u - l) = 0 ∧
      3 * hxPowPos L (alpha_vanishes_on_grade_two l) u ^ 2 - 2 * (1 + l) * hxPowPos L (alpha_vanishes_on_grade_two l) u + l ≠ 0 := by
    intro u hu hw
    obtain ⟨h, -⟩ := uniformization_eq_affine_of_off_lattice l L hKer u hu
    rw [hyPos u hu hw] at h
    exact simple_root_of_nonsingular_zero_y l _ h
  have dist : ∀ u v : ℂ, u ∉ L.lattice → v ∉ L.lattice → u - v ∉ L.lattice →
      (∃ w ∈ L.lattice, u = w / 2) → (∃ w ∈ L.lattice, v = w / 2) →
      hxPowPos L (alpha_vanishes_on_grade_two l) u ≠ hxPowPos L (alpha_vanishes_on_grade_two l) v := by
    intro u v hu hWitness huv hwu hwv he
    apply huv
    rw [← hKer, sub_mem_lattice2 l L logHeight_add_le_add]
    obtain ⟨h1, e1⟩ := uniformization_eq_affine_of_off_lattice l L hKer u hu
    obtain ⟨h2, e2⟩ := uniformization_eq_affine_of_off_lattice l L hKer v hWitness
    rw [e1, e2, sub_eq_zero]
    simp only [hyPos u hu hwu, hyPos v hWitness hwv] at h1 h2 ⊢
    congr 1
  obtain ⟨p1, hFirstProduct⟩ := pt u1 n1 exp_neg_nat_le_one
  obtain ⟨p2, hSecondProduct⟩ := pt hLeMul3 hFirstBound4 truncatedExp
  obtain ⟨hStep16, hDeltaLe4⟩ := pt hLeU sampleDegrees one_le_mul_of_exp_neg_le
  have main_assembly2 := dist u1 hLeMul3 n1 hFirstBound4 isIndex_prod_components exp_neg_nat_le_one truncatedExp
  have hRatioAux8 := dist u1 hLeU n1 sampleDegrees hNe13 exp_neg_nat_le_one one_le_mul_of_exp_neg_le
  have hPair23Aux2 := dist hLeMul3 hLeU hFirstBound4 sampleDegrees hNe23 truncatedExp one_le_mul_of_exp_neg_le
  generalize hxPowPos L (alpha_vanishes_on_grade_two l) u1 = x1 at *
  generalize hxPowPos L (alpha_vanishes_on_grade_two l) hLeMul3 = scaled_C_zero_add_beta_le_C_zero_aux at *
  generalize hxPowPos L (alpha_vanishes_on_grade_two l) hLeU = cubic_constant_bound_le_n at *
  constructor
  · rintro rfl
    have c : ∀ x : ℂ, x * (x - 1) * (x - 0) = 0 → 3 * x ^ 2 - 2 * (1 + 0) * x + 0 ≠ 0 → x = 1 := by
      intro x hx hx'
      rcases mul_eq_zero.mp hx with hx | hx
      · rcases mul_eq_zero.mp hx with hx | hx
        · exact absurd (by rw [hx]; ring) hx'
        · linear_combination hx
      · exact absurd (by rw [sub_zero] at hx; rw [hx]; ring) hx'
    exact main_assembly2 ((c x1 p1 hFirstProduct).trans (c scaled_C_zero_add_beta_le_C_zero_aux p2 hSecondProduct).symm)
  · rintro rfl
    have c : ∀ x : ℂ, x * (x - 1) * (x - 1) = 0 → 3 * x ^ 2 - 2 * (1 + 1) * x + 1 ≠ 0 → x = 0 := by
      intro x hx hx'
      rcases mul_eq_zero.mp hx with hx | hx
      · rcases mul_eq_zero.mp hx with hx | hx
        · exact hx
        · exact absurd (by rw [sub_eq_zero.mp hx]; ring) hx'
      · exact absurd (by rw [sub_eq_zero.mp hx]; ring) hx'
    exact main_assembly2 ((c x1 p1 hFirstProduct).trans (c scaled_C_zero_add_beta_le_C_zero_aux p2 hSecondProduct).symm)

def augmentationUnitHom (logHeight_add_le_add : ∀ a b : ℂ, uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) (a + b) =
      uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) a + uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) b) : ℂ →+ (CellSide l).toAffine.Point :=
  AddMonoidHom.mk' (uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l)) logHeight_add_le_add

variable (L' : PeriodPair)

theorem lattice_subgroup_eq_map (logHeight_add_le_add : ∀ a b : ℂ, uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) (a + b) =
      uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) a + uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) b) :
    latticeImageSubgroup L L' (alpha_vanishes_on_grade_two l) (CellSide l) = L'.lattice.toAddSubgroup.map (augmentationUnitHom l L logHeight_add_le_add) := by
  unfold latticeImageSubgroup
  have : uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) '' (L'.lattice : Set ℂ) =
      ((L'.lattice.toAddSubgroup.map (augmentationUnitHom l L logHeight_add_le_add) : AddSubgroup _) : Set _) := by
    rw [AddSubgroup.coe_map]; rfl
  rw [this, AddSubgroup.closure_eq]

theorem mem_lattice_subgroup_iff (logHeight_add_le_add : ∀ a b : ℂ, uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) (a + b) =
      uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) a + uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) b) (T : (CellSide l).toAffine.Point) :
    T ∈ latticeImageSubgroup L L' (alpha_vanishes_on_grade_two l) (CellSide l) ↔ ∃ w ∈ L'.lattice, uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) w = T := by
  rw [lattice_subgroup_eq_map l L L' logHeight_add_le_add, AddSubgroup.mem_map]
  rfl

theorem exists_coordinate_denominator (hPairNondeg : L.lattice ≤ L'.lattice) :
    ∃ d : ℕ, 0 < d ∧ ∀ w ∈ L'.lattice, (d : ℂ) * w ∈ L.lattice := by
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp (hPairNondeg L.ω₁_mem_lattice)
  obtain ⟨c, e, hce⟩ := PeriodPair.mem_lattice.mp (hPairNondeg L.ω₂_mem_lattice)
  set M : Matrix (Fin 2) (Fin 2) ℤ := !![a, b; c, e]
  have h0 : L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂ := by simp [M, hab]
  have h1 : L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂ := by simp [M, hce]
  have hd := chart_matrix_det_ne_zero L L' M h0 h1
  have hm := factor_mul_det_mul_mem_lattice L L' M h0 h1 1 one_ne_zero M (fun i j => by simp)
  refine ⟨M.det.natAbs, Int.natAbs_pos.mpr hd, fun w hw => ?_⟩
  have := hm w hw
  rw [one_mul] at this
  rcases Int.natAbs_eq M.det with h | h
  · have e1 : ((M.det.natAbs : ℕ) : ℂ) = ((M.det : ℤ) : ℂ) := by
      rw [← Int.cast_natCast]; congr 1; omega
    rw [e1]; exact this
  · have e1 : ((M.det.natAbs : ℕ) : ℂ) = -((M.det : ℤ) : ℂ) := by
      rw [← Int.cast_natCast, ← Int.cast_neg]; congr 1; omega
    rw [e1, neg_mul]; exact L.lattice.neg_mem this

theorem uniformization_eq_iff_sub_mem (logHeight_add_le_add : ∀ a b : ℂ, uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) (a + b) =
      uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) a + uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) b)
    (hKer : ∀ z : ℂ, uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) z = 0 ↔ z ∈ L.lattice) (a b : ℂ) :
    uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) a = uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) b ↔ a - b ∈ L.lattice := by
  rw [← hKer, sub_mem_lattice2 l L logHeight_add_le_add, sub_eq_zero]

theorem finite_lattice_subgroup (logHeight_add_le_add : ∀ a b : ℂ, uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) (a + b) =
      uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) a + uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) b)
    (hKer : ∀ z : ℂ, uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) z = 0 ↔ z ∈ L.lattice) (hPairNondeg : L.lattice ≤ L'.lattice) :
    Finite (latticeImageSubgroup L L' (alpha_vanishes_on_grade_two l) (CellSide l)) := by
  obtain ⟨d, hd, hdm⟩ := exists_coordinate_denominator L L' hPairNondeg
  have hsub : (latticeImageSubgroup L L' (alpha_vanishes_on_grade_two l) (CellSide l) : Set _) ⊆
      (fun p : ℕ × ℕ => uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) ((p.1 : ℂ) * L'.ω₁ + (p.2 : ℂ) * L'.ω₂)) ''
        ((Finset.range d ×ˢ Finset.range d : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro T hT
    obtain ⟨w, hw, rfl⟩ := (mem_lattice_subgroup_iff l L L' logHeight_add_le_add T).mp hT
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hw
    have hd' : (0 : ℤ) < d := by exact_mod_cast hd
    refine ⟨((m % d).toNat, (n % d).toNat), ?_, ?_⟩
    · simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
      have a1 := Int.emod_lt_of_pos m hd'
      have a2 := Int.emod_lt_of_pos n hd'
      have b1 := Int.emod_nonneg m (show (d : ℤ) ≠ 0 by omega)
      have b2 := Int.emod_nonneg n (show (d : ℤ) ≠ 0 by omega)
      constructor <;> omega
    · simp only
      rw [uniformization_eq_iff_sub_mem l L logHeight_add_le_add hKer]
      have em : (((m % d).toNat : ℕ) : ℂ) = ((m % d : ℤ) : ℂ) := by
        rw [← Int.cast_natCast]; congr 1; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
      have en : (((n % d).toNat : ℕ) : ℂ) = ((n % d : ℤ) : ℂ) := by
        rw [← Int.cast_natCast]; congr 1; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
      rw [em, en]
      have := hdm ((-(m / d) : ℤ) * L'.ω₁ + (-(n / d) : ℤ) * L'.ω₂)
        (PeriodPair.mem_lattice.mpr ⟨_, _, rfl⟩)
      convert this using 1
      have hm' : ((m % d : ℤ) : ℂ) = (m : ℂ) - (d : ℂ) * ((m / d : ℤ) : ℂ) := by
        rw [Int.emod_def]; push_cast; ring
      have hn' : ((n % d : ℤ) : ℂ) = (n : ℂ) - (d : ℂ) * ((n / d : ℤ) : ℂ) := by
        rw [Int.emod_def]; push_cast; ring
      rw [hm', hn']; push_cast; ring
  exact Set.finite_coe_iff.mpr (((Finset.range d ×ˢ Finset.range d).finite_toSet.image _).subset hsub)

open Classical in
def rep (T : (CellSide l).toAffine.Point) : ℂ :=
  if h : ∃ w ∈ L'.lattice, uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) w = T then h.choose else 0

theorem rep_mem_and_uniformization_eq (logHeight_add_le_add : ∀ a b : ℂ, uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) (a + b) =
      uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) a + uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) b) (T : (CellSide l).toAffine.Point)
    (hT : T ∈ latticeImageSubgroup L L' (alpha_vanishes_on_grade_two l) (CellSide l)) :
    rep l L L' T ∈ L'.lattice ∧ uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) (rep l L L' T) = T := by
  have h := (mem_lattice_subgroup_iff l L L' logHeight_add_le_add T).mp hT
  unfold rep
  rw [dif_pos h]
  exact h.choose_spec

theorem has_sum_eq_sum_lattice_cosets (logHeight_add_le_add : ∀ a b : ℂ, uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) (a + b) =
      uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) a + uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) b)
    (hKer : ∀ z : ℂ, uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) z = 0 ↔ z ∈ L.lattice) (hPairNondeg : L.lattice ≤ L'.lattice)
    (hfin : (latticeImageSubgroup L L' (alpha_vanishes_on_grade_two l) (CellSide l) : Set (CellSide l).toAffine.Point).Finite)
    (F : ℂ → ℂ) (a : ℂ) (hF : HasSum (fun w : L'.lattice => F w) a) :
    a = ∑ T ∈ hfin.toFinset, ∑' u : L.lattice, F (rep l L L' T + u) := by
  classical
  have h1 := hF.tsum_fiberwise (fun w : L'.lattice => uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) w)
  have hG : ∀ T, (∑' b : (fun w : L'.lattice => uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) w) ⁻¹' {T}, F b) =
      if T ∈ latticeImageSubgroup L L' (alpha_vanishes_on_grade_two l) (CellSide l) then ∑' u : L.lattice, F (rep l L L' T + u) else 0 := by
    intro T
    split_ifs with hT
    · obtain ⟨hw, hψ⟩ := rep_mem_and_uniformization_eq l L L' logHeight_add_le_add T hT
      let e : L.lattice ≃ ((fun w : L'.lattice => uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) w) ⁻¹' {T}) :=
        { toFun := fun u => ⟨⟨rep l L L' T + u, L'.lattice.add_mem hw (hPairNondeg u.2)⟩, by
              simp only [Set.mem_preimage, Set.mem_singleton_iff]
              rw [logHeight_add_le_add, hψ, (hKer _).mpr u.2, add_zero]⟩
          invFun := fun b => ⟨(b : ℂ) - rep l L L' T, by
              rw [← uniformization_eq_iff_sub_mem l L logHeight_add_le_add hKer, hψ]
              exact b.2⟩
          left_inv := fun u => by ext; simp
          right_inv := fun b => by ext; simp }
      rw [← e.tsum_eq]
      rfl
    · have : IsEmpty ((fun w : L'.lattice => uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) w) ⁻¹' {T}) :=
        ⟨fun b => hT ((mem_lattice_subgroup_iff l L L' logHeight_add_le_add T).mpr ⟨b.1.1, b.1.2, b.2⟩)⟩
      exact tsum_empty
  have h2 : HasSum (fun T => if T ∈ latticeImageSubgroup L L' (alpha_vanishes_on_grade_two l) (CellSide l) then
      ∑' u : L.lattice, F (rep l L L' T + u) else 0) a := by
    have hFun : (fun T => if T ∈ latticeImageSubgroup L L' (alpha_vanishes_on_grade_two l) (CellSide l) then
        ∑' u : L.lattice, F (rep l L L' T + u) else 0) =
        fun c => ∑' b : (fun w : L'.lattice => uniformizationPoint2 L (alpha_vanishes_on_grade_two l) (CellSide l) w) ⁻¹' {c}, F b :=
      funext fun T => (hG T).symm
    rw [hFun]; exact h1
  have h3 : HasSum (fun T =>
      if T ∈ latticeImageSubgroup L L' (alpha_vanishes_on_grade_two l) (CellSide l) then ∑' u : L.lattice, F (rep l L L' T + u) else 0)
      (∑ T ∈ hfin.toFinset, if T ∈ latticeImageSubgroup L L' (alpha_vanishes_on_grade_two l) (CellSide l) then
        ∑' u : L.lattice, F (rep l L L' T + u) else 0) :=
    hasSum_sum_of_ne_finset_zero (fun T hT => by rw [if_neg]; simpa using hT)
  rw [h2.unique h3]
  apply Finset.sum_congr rfl
  intro T hT
  rw [if_pos (by simpa using hT)]

omit L' in
theorem translated_weierstrass_p_tsum (z w : ℂ) :
    ∑' u : L.lattice, (1 / (z - (w + u)) ^ 2 - 1 / (w + u) ^ 2) =
      PeriodPair.weierstrassP L (z - w) - PeriodPair.weierstrassP L w := by
  have h1 := L.hasSum_weierstrassP (z - w)
  have h2 := L.hasSum_weierstrassP (-w)
  have h3 := h1.sub h2
  rw [PeriodPair.weierstrassP_neg] at h3
  have hFun : (fun u : L.lattice => (1 / (z - (w + u)) ^ 2 - 1 / (w + u) ^ 2)) =
      fun b : L.lattice => 1 / (z - w - b) ^ 2 - 1 / (b : ℂ) ^ 2 - (1 / (-w - b) ^ 2 - 1 / (b : ℂ) ^ 2) := by
    funext u
    have e1 : z - (w + u) = z - w - u := by ring
    have e2 : (w + (u : ℂ)) ^ 2 = (-w - u) ^ 2 := by ring
    rw [e1, e2]
    ring
  rw [hFun]
  exact h3.tsum_eq

omit L' in
theorem translated_deriv_weierstrass_p_tsum (z w : ℂ) :
    ∑' u : L.lattice, (-2 / (z - (w + u)) ^ 3) = PeriodPair.derivWeierstrassP L (z - w) := by
  have h1 := L.hasSum_derivWeierstrassP (z - w)
  have hFun : (fun u : L.lattice => (-2 / (z - (w + u)) ^ 3)) =
      fun b : L.lattice => -2 / (z - w - b) ^ 3 := by
    funext u; rw [sub_sub]
  rw [hFun]
  exact h1.tsum_eq

end adjustedDegree

end

end CyclicIsogenyBounds.PeriodMethod.LatticeEndomorphismDescent
