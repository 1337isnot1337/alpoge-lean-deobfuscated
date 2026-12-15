/- Reading edition
Derives small multiplicative relations among algebraic coordinates from simultaneous
Dirichlet approximation, rules out full towers, and combines height and root-of-unity
order bounds to localize relation pairs.
-/

import Mathlib
import P.AdditionalResults.H.HeightRadicalsAndCyclicIsogenyBounds
import P.AdditionalResults.H.HeightInvarianceUnderFieldEmbeddings
import P.AdditionalResults.M.ModularCurveUnlikelyIntersections
import P.AdditionalResults.M.ModularDefectAndFinitenessStatements
import P.AdditionalResults.M.ModularMultiplicativeUnlikelyIntersections
import P.AdditionalResults.Z.ZilberPinkReductionInterfaces

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.ZilberPinkReductionInterfaces.TorusRelationReduction

open ModularFiniteness ModularFiniteness.ZilberPinkReductionInterfaces

noncomputable section

theorem simultaneous_approx_holds : ModularFiniteness.ZilberPinkReductionInterfaces.simultaneousDirichlet2 := by
  intro k θ Q hQ
  have hQPos : (0 : ℝ) < Q := by exact_mod_cast hQ
  let f : ℕ → (Fin k → ℤ) := fun u j => ⌊Int.fract ((u : ℝ) * θ j) * (Q : ℝ)⌋
  let s : Finset ℕ := Finset.range (Q ^ k + 1)
  let t : Finset (Fin k → ℤ) := Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) (Q : ℤ)
  have ht : t.card = Q ^ k := by simp [t, Fintype.card_piFinset, Int.card_Ico]
  have hmaps : ∀ u ∈ s, f u ∈ t := by
    intro u _
    simp only [t, f, Fintype.mem_piFinset, Finset.mem_Ico]
    intro j
    refine ⟨Int.floor_nonneg.mpr (mul_nonneg (Int.fract_nonneg _) hQPos.le), ?_⟩
    rw [Int.floor_lt]
    push_cast
    calc Int.fract ((u : ℝ) * θ j) * (Q : ℝ) < 1 * (Q : ℝ) :=
          mul_lt_mul_of_pos_right (Int.fract_lt_one _) hQPos
      _ = (Q : ℝ) := one_mul _
  have hc : t.card < s.card := by rw [ht, Finset.card_range]; omega
  obtain ⟨u1, hu1, otherPoint, hu2, hNe, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hmaps
  have key : ∀ v w : ℕ, v ∈ s → w ∈ s → v < w → f v = f w →
      ∃ (u : ℕ) (b : Fin k → ℤ), 1 ≤ u ∧ u ≤ Q ^ k ∧
        ∀ j : Fin k, |(u : ℝ) * θ j - (b j : ℝ)| < 1 / (Q : ℝ) := by
    intro v w hVMem hw hvw hf
    refine ⟨w - v, fun j => ⌊(w : ℝ) * θ j⌋ - ⌊(v : ℝ) * θ j⌋, by omega, ?_, ?_⟩
    · simp only [s, Finset.mem_range] at hVMem hw; omega
    · intro j
      have h1 : ⌊Int.fract ((v : ℝ) * θ j) * (Q : ℝ)⌋ = ⌊Int.fract ((w : ℝ) * θ j) * (Q : ℝ)⌋ :=
        congrFun hf j
      have h2 := Int.abs_sub_lt_one_of_floor_eq_floor h1
      have h3 : |Int.fract ((v : ℝ) * θ j) * (Q : ℝ) - Int.fract ((w : ℝ) * θ j) * (Q : ℝ)| =
          |Int.fract ((w : ℝ) * θ j) - Int.fract ((v : ℝ) * θ j)| * (Q : ℝ) := by
        rw [← sub_mul, abs_mul, abs_of_pos hQPos, abs_sub_comm]
      have e : ((w - v : ℕ) : ℝ) * θ j - (((⌊(w : ℝ) * θ j⌋ - ⌊(v : ℝ) * θ j⌋ : ℤ)) : ℝ) =
          Int.fract ((w : ℝ) * θ j) - Int.fract ((v : ℝ) * θ j) := by
        rw [Nat.cast_sub hvw.le]; push_cast; unfold Int.fract; ring
      rw [e, lt_div_iff₀ hQPos]
      linarith
  rcases Nat.lt_or_gt_of_ne hNe with h | h
  · exact key u1 otherPoint hu1 hu2 h heq
  · exact key otherPoint u1 hu2 hu1 h heq.symm

theorem torusCharacter_zsmul_add {n k : ℕ} (P : Fin n ⊕ Fin k → ℂ) (hP : ∀ j, P (Sum.inr j) ≠ 0) (s t : ℤ)
    (a a' : Fin k → ℤ) :
    torusCharacter (fun l => s * a l + t * a' l) P = torusCharacter a P ^ s * torusCharacter a' P ^ t := by
  unfold torusCharacter
  rw [← Finset.prod_zpow, ← Finset.prod_zpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [zpow_add₀ (hP j), mul_comm s, mul_comm t, zpow_mul, zpow_mul]

theorem exists_nonzero_minor_of_independent2 {k : ℕ} (a a' : Fin k → ℤ) (hind : LinearIndependent ℤ ![a, a']) :
    ∃ i i' : Fin k, wedgeMinor a a' i i' ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  have ha0 : a ≠ 0 := by simpa using hind.ne_zero 0
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha0
  have hrel : a' i • a + (-(a i)) • a' = 0 := by
    funext l
    have := hcon i l
    unfold wedgeMinor at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linear_combination -this
  have := (LinearIndependent.pair_iff.mp hind) (a' i) (-(a i)) hrel
  exact hi (by simpa using this.2)

theorem small_relations_of_two_independent : ModularFiniteness.ZilberPinkReductionInterfaces.rankTwoRelationMinors := by
  intro n k P a a' hP hind ha ha'
  obtain ⟨i0, hI0Mem, hNe36⟩ := exists_nonzero_minor_of_independent2 a a' hind
  obtain ⟨⟨j, j'⟩, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k × Fin k))
    (fun p => |wedgeMinor a a' p.1 p.2|) ⟨(i0, hI0Mem), Finset.mem_univ _⟩
  have hMaxAbs : ∀ l l' : Fin k, |wedgeMinor a a' l l'| ≤ |wedgeMinor a a' j j'| :=
    fun l l' => hmax (l, l') (Finset.mem_univ _)
  have hM : wedgeMinor a a' j j' ≠ 0 := by
    intro h0
    have := hMaxAbs i0 hI0Mem
    rw [h0, abs_zero] at this
    exact hNe36 (abs_nonpos_iff.mp this)
  have hNe35 : j ≠ j' := by
    rintro rfl
    apply hM
    unfold wedgeMinor; ring
  refine ⟨j, j', fun l => a' j' * a l + (-(a j')) * a' l, fun l => a j * a' l + (-(a' j)) * a l,
    hNe35, hM, hMaxAbs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold wedgeMinor; ring
  · ring
  · ring
  · unfold wedgeMinor; ring
  · intro l
    have e : a' j' * a l + (-(a j')) * a' l = wedgeMinor a a' l j' := by unfold wedgeMinor; ring
    show |a' j' * a l + (-(a j')) * a' l| ≤ _
    rw [e]; exact hMaxAbs l j'
  · intro l
    have e : a j * a' l + (-(a' j)) * a l = wedgeMinor a a' j l := by unfold wedgeMinor; ring
    show |a j * a' l + (-(a' j)) * a l| ≤ _
    rw [e]; exact hMaxAbs j l
  · rw [torusCharacter_zsmul_add P hP, ha, ha', one_zpow, one_zpow, one_mul]
  · rw [torusCharacter_zsmul_add P hP, ha, ha', one_zpow, one_zpow, one_mul]

theorem affine_height_nonneg {F : Type*} [Field F] [CharZero F] (t : F) : 0 ≤ CyclicIsogenyBounds.affineHeight2 t := by
  unfold CyclicIsogenyBounds.affineHeight2 NumberField.absLogHeight₁
  apply Real.log_nonneg
  unfold NumberField.absMulHeight₁
  split_ifs with h
  · have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {t}) :=
      IntermediateField.adjoin.finiteDimensional h
    have : NumberField (IntermediateField.adjoin ℚ {t}) := {}
    exact Real.one_le_rpow (Height.one_le_mulHeight₁ _) (by positivity)
  · exact le_refl _

theorem mul_height_le_of_pow_eq {n k : ℕ} (P : Fin n ⊕ Fin k → ℂ) (hP0 : ∀ j, P (Sum.inr j) ≠ 0)
    (halg : ∀ j, IsAlgebraic ℚ (P (Sum.inr j))) (b e : Fin k → ℤ) (m : ℕ)
    (hm : torusCharacter b P ^ m = torusCharacter e P) :
    (m : ℝ) * CyclicIsogenyBounds.affineHeight2 (torusCharacter b P) ≤ ∑ j, |(e j : ℝ)| * CyclicIsogenyBounds.affineHeight2 (P (Sum.inr j)) := by
  classical
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range fun j => P (Sum.inr j))
  have hS : ∀ z ∈ Set.range (fun j => P (Sum.inr j)), IsIntegral ℚ z := by
    rintro _ ⟨j, rfl⟩; exact (halg j).isIntegral
  haveI : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin hS
  haveI : NumberField K := {}
  let x : Fin k → K := fun j => ⟨P (Sum.inr j), IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩
  have hx : ∀ j, algebraMap K ℂ (x j) = P (Sum.inr j) := fun j => rfl
  have hEvalProd : ∀ c : Fin k → ℤ, torusCharacter c P = algebraMap K ℂ (∏ j, x j ^ c j) := by
    intro c; unfold torusCharacter; rw [map_prod]; simp only [map_zpow₀, hx]
  have hHeightAlg : ∀ z : K, CyclicIsogenyBounds.affineHeight2 (algebraMap K ℂ z) = CyclicIsogenyBounds.affineHeight2 z :=
    fun z => CyclicIsogenyBounds.G.affine_height_map K ℂ (algebraMap K ℂ) z
  have hb1 : ∀ z : K, Height.logHeight₁ z = (Module.finrank ℚ K : ℝ) * CyclicIsogenyBounds.affineHeight2 z :=
    CyclicIsogenyBounds.G.log_height_one_eq_degree_mul_affine K
  have hD : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
    have := Module.finrank_pos (R := ℚ) (M := K); exact_mod_cast this
  have hPowProd : (∏ j, x j ^ b j) ^ m = ∏ j, x j ^ e j := by
    apply (algebraMap K ℂ).injective
    rw [map_pow, ← hEvalProd, ← hEvalProd, hm]
  have hL : (m : ℝ) * Height.logHeight₁ (∏ j, x j ^ b j) ≤
      ∑ j, |(e j : ℝ)| * Height.logHeight₁ (x j) := by
    rw [← Height.logHeight₁_pow, hPowProd]
    refine le_trans (Height.logHeight₁_prod_le _ _) (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Height.logHeight₁_zpow, Nat.cast_natAbs, Int.cast_abs]
  rw [hb1] at hL
  simp only [hb1] at hL
  rw [hEvalProd b, hHeightAlg]
  have hxj : ∀ j, CyclicIsogenyBounds.affineHeight2 (P (Sum.inr j)) = CyclicIsogenyBounds.affineHeight2 (x j) := fun j => by rw [← hx j, hHeightAlg]
  simp only [hxj]
  have e1 : (m : ℝ) * ((Module.finrank ℚ K : ℝ) * CyclicIsogenyBounds.affineHeight2 (∏ j, x j ^ b j)) =
      (Module.finrank ℚ K : ℝ) * ((m : ℝ) * CyclicIsogenyBounds.affineHeight2 (∏ j, x j ^ b j)) := by ring
  have e2 : ∑ j, |(e j : ℝ)| * ((Module.finrank ℚ K : ℝ) * CyclicIsogenyBounds.affineHeight2 (x j)) =
      (Module.finrank ℚ K : ℝ) * ∑ j, |(e j : ℝ)| * CyclicIsogenyBounds.affineHeight2 (x j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  rw [e1, e2] at hL
  exact le_of_mul_le_mul_left hL hD

theorem no_full_tower_of_simultaneous_approx : ModularFiniteness.ZilberPinkReductionInterfaces.SmallHeightApproximationImplication := by
  intro exists_simultaneous_approx n k P a H Q hP0 hAlg hAlgebraic28 ha0 hHeight22 hQ
  classical
  have hQPos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hInvQLe : 1 / (Q : ℝ) ≤ 1 := by rw [div_le_one hQPos]; exact_mod_cast hQ
  obtain ⟨i0, hNe36⟩ := Function.ne_iff.mp ha0
  have hA1 : 1 ≤ maxAbsEntry a := le_trans (Int.natAbs_pos.mpr hNe36) (nat_abs_le_max_abs_entry a i0)
  have hNormPos : (0 : ℝ) < (maxAbsEntry a : ℝ) := by exact_mod_cast hA1
  have hAbsLeMax : ∀ j, |(a j : ℝ)| ≤ (maxAbsEntry a : ℝ) := by
    intro j
    have h := nat_abs_le_max_abs_entry a j
    have h' : ((a j).natAbs : ℝ) ≤ (maxAbsEntry a : ℝ) := by exact_mod_cast h
    rwa [Nat.cast_natAbs, Int.cast_abs] at h'
  obtain ⟨maxIndex, -, hjm⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin k))
    ⟨i0, Finset.mem_univ _⟩ (fun j => (a j).natAbs)
  obtain ⟨u, b, hu1, hUBound, hb⟩ := exists_simultaneous_approx k (fun j => (a j : ℝ) / (maxAbsEntry a : ℝ)) Q hQ
  have hOneLeU : (1 : ℝ) ≤ u := by exact_mod_cast hu1
  have hbz : ∀ j, a j = 0 → b j = 0 := by
    intro j hj
    have h := hb j
    simp only [hj, Int.cast_zero, zero_div, mul_zero, zero_sub, abs_neg] at h
    have h' : |(b j : ℝ)| < 1 := lt_of_lt_of_le h hInvQLe
    have h'' : |b j| < 1 := by exact_mod_cast h'
    exact Int.abs_lt_one_iff.mp h''
  have hMaxCoeffNeZero : ∀ j, (a j).natAbs = maxAbsEntry a → b j ≠ 0 := by
    intro j hj hbZero3
    have h := hb j
    rw [hbZero3, Int.cast_zero, sub_zero, abs_mul, abs_div, abs_of_pos hNormPos] at h
    have h2 : |(a j : ℝ)| = (maxAbsEntry a : ℝ) := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs, hj]
    rw [h2, div_self hNormPos.ne', mul_one, abs_of_pos (by linarith)] at h
    linarith
  refine ⟨b, ?_, ?_, hbz, hMaxCoeffNeZero, ?_⟩
  · intro h0
    have hsup : maxAbsEntry a = (a maxIndex).natAbs := hjm
    exact hMaxCoeffNeZero maxIndex hsup.symm (by rw [h0]; rfl)
  · intro j
    have h := hb j
    have hx : |(u : ℝ) * ((a j : ℝ) / (maxAbsEntry a : ℝ))| ≤ (u : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ u), abs_div, abs_of_pos hNormPos]
      calc (u : ℝ) * (|(a j : ℝ)| / (maxAbsEntry a : ℝ)) ≤ (u : ℝ) * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [div_le_one hNormPos]; exact hAbsLeMax j
        _ = u := mul_one _
    have hr : |(b j : ℝ)| < ((Q : ℝ) ^ k) + 1 := by
      have huLePow2 : (u : ℝ) ≤ (Q : ℝ) ^ k := by exact_mod_cast hUBound
      have := abs_sub_abs_le_abs_sub ((u : ℝ) * ((a j : ℝ) / (maxAbsEntry a : ℝ))) (b j : ℝ)
      rw [abs_sub_comm] at this
      have h3 := abs_sub_abs_le_abs_sub (b j : ℝ) ((u : ℝ) * ((a j : ℝ) / (maxAbsEntry a : ℝ)))
      rw [abs_sub_comm] at h3
      linarith
    have hr' : |b j| < (Q : ℤ) ^ k + 1 := by exact_mod_cast hr
    exact Int.lt_add_one_iff.mp hr'
  · let e : Fin k → ℤ := fun l => (maxAbsEntry a : ℤ) * b l + (-(u : ℤ)) * a l
    have hm : torusCharacter b P ^ (maxAbsEntry a) = torusCharacter e P := by
      rw [torusCharacter_zsmul_add P hP0, hHeight22, one_zpow, mul_one, zpow_natCast]
    have hle := mul_height_le_of_pow_eq P hP0 hAlg b e (maxAbsEntry a) hm
    have he : ∀ j, |(e j : ℝ)| ≤ (maxAbsEntry a : ℝ) / (Q : ℝ) := by
      intro j
      have h := hb j
      have e1 : (e j : ℝ) = -((maxAbsEntry a : ℝ) * ((u : ℝ) * ((a j : ℝ) / (maxAbsEntry a : ℝ)) - (b j : ℝ))) := by
        simp only [e]; push_cast; field_simp; ring
      rw [e1, abs_neg, abs_mul, abs_of_pos hNormPos]
      have : (maxAbsEntry a : ℝ) * |(u : ℝ) * ((a j : ℝ) / (maxAbsEntry a : ℝ)) - (b j : ℝ)| <
          (maxAbsEntry a : ℝ) * (1 / (Q : ℝ)) := mul_lt_mul_of_pos_left h hNormPos
      rw [mul_one_div] at this
      exact this.le
    have hsum : ∑ j, |(e j : ℝ)| * CyclicIsogenyBounds.affineHeight2 (P (Sum.inr j)) ≤
        ∑ _j : Fin k, (maxAbsEntry a : ℝ) / (Q : ℝ) * H := by
      refine Finset.sum_le_sum fun j _ => ?_
      exact mul_le_mul (he j) (hAlgebraic28 j) (affine_height_nonneg _) (by positivity)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    rw [le_div_iff₀ hQPos]
    have hScaledLe : (maxAbsEntry a : ℝ) * (CyclicIsogenyBounds.affineHeight2 (torusCharacter b P) * (Q : ℝ)) ≤ (maxAbsEntry a : ℝ) * ((k : ℝ) * H) := by
      calc (maxAbsEntry a : ℝ) * (CyclicIsogenyBounds.affineHeight2 (torusCharacter b P) * (Q : ℝ))
          = ((maxAbsEntry a : ℝ) * CyclicIsogenyBounds.affineHeight2 (torusCharacter b P)) * (Q : ℝ) := by ring
        _ ≤ ((k : ℝ) * ((maxAbsEntry a : ℝ) / (Q : ℝ) * H)) * (Q : ℝ) :=
            mul_le_mul_of_nonneg_right (le_trans hle hsum) hQPos.le
        _ = (maxAbsEntry a : ℝ) * ((k : ℝ) * H) := by field_simp
    exact le_of_mul_le_mul_left hScaledLe hNormPos

theorem no_full_tower_without_characters_holds : ModularFiniteness.ZilberPinkReductionInterfaces.SmallHeightMonomialApproximation := no_full_tower_of_simultaneous_approx simultaneous_approx_holds

theorem bounded_multiplicative_relation_of_bounds (h1 : ModularFiniteness.ZilberPinkReductionInterfaces.coefficientNorm2) (h2 : ModularFiniteness.ZilberPinkReductionInterfaces.GramDeterminantBounds) : ModularFiniteness.ZilberPinkReductionInterfaces.BoundedMultiplicativeRelation := by
  intro n k P a H Q d F hDegree25 hIntegral70 hAlg14 hP0 hAlgebraic28 ha0 hHeight22 hQ hProdLeQ2
  classical
  have hint : ∀ z : ℂ, z ∈ F → IsIntegral ℚ z := fun z hz =>
    (IntermediateField.isIntegral_iff (x := (⟨z, hz⟩ : F))).mp (IsIntegral.of_finite ℚ _)
  have halg : ∀ j, IsAlgebraic ℚ (P (Sum.inr j)) := fun j => (hint _ (hAlg14 j)).isAlgebraic
  obtain ⟨b, hbZero3, hBProp, hbz, hMaxCoeffNeZero, hHeightBound⟩ := no_full_tower_without_characters_holds n k P a H Q hP0 halg hAlgebraic28 ha0 hHeight22 hQ
  have hQPos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hEvalMemF : torusCharacter b P ∈ F := by
    unfold torusCharacter
    exact prod_mem fun j _ => zpow_mem (hAlg14 j) (b j)
  have hα0 : torusCharacter b P ≠ 0 := by
    unfold torusCharacter
    exact Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hP0 j)
  have hMinpolyDegLe : (minpoly ℚ (torusCharacter b P)).natDegree ≤ d := by
    have e : minpoly ℚ (torusCharacter b P) = minpoly ℚ (⟨torusCharacter b P, hEvalMemF⟩ : F) :=
      minpoly.algebraMap_eq (algebraMap F ℂ).injective (⟨torusCharacter b P, hEvalMemF⟩ : F)
    rw [e]
    exact le_trans (minpoly.natDegree_le _) hIntegral70
  have hMinpolyDegPos : 1 ≤ (minpoly ℚ (torusCharacter b P)).natDegree := minpoly.natDegree_pos (hint _ hEvalMemF)
  have hOneLeD : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_trans hMinpolyDegPos hMinpolyDegLe
  have hExistsPowOne : ∃ m : ℕ, 0 < m ∧ torusCharacter b P ^ m = 1 := by
    by_contra hcon
    push_neg at hcon
    have hL := h1 (torusCharacter b P) hα0 (hint _ hEvalMemF).isAlgebraic hcon
    have he1 : (1 : ℝ) ≤ ((minpoly ℚ (torusCharacter b P)).natDegree : ℝ) := by exact_mod_cast hMinpolyDegPos
    have hed : ((minpoly ℚ (torusCharacter b P)).natDegree : ℝ) ≤ (d : ℝ) := by exact_mod_cast hMinpolyDegLe
    have hlt : (k : ℝ) * H / (Q : ℝ) < 1 / (50 * (d : ℝ) ^ 3) := by
      rw [div_lt_div_iff₀ hQPos (by positivity)]
      have : (k : ℝ) * H * (50 * (d : ℝ) ^ 3) = 50 * (k : ℝ) * H * (d : ℝ) ^ 3 := by ring
      linarith
    have hle : 1 / (50 * (d : ℝ) ^ 3) ≤ 1 / (50 * ((minpoly ℚ (torusCharacter b P)).natDegree : ℝ) ^ 3) := by
      apply one_div_le_one_div_of_le (by positivity)
      gcongr
    linarith
  obtain ⟨m, hm, hPowEqOne⟩ := hExistsPowOne
  have hfin : IsOfFinOrder (torusCharacter b P) := isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hPowEqOne⟩
  have ho : 0 < orderOf (torusCharacter b P) := hfin.orderOf_pos
  have hOrderLe : orderOf (torusCharacter b P) ≤ 2 * d ^ 2 := h2 (torusCharacter b P) m d hm hPowEqOne hMinpolyDegLe
  have hOrderBoundInt : ((orderOf (torusCharacter b P) : ℕ) : ℤ) ≤ 2 * (d : ℤ) ^ 2 := by exact_mod_cast hOrderLe
  refine ⟨fun j => (orderOf (torusCharacter b P) : ℤ) * b j, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    apply hbZero3
    funext j
    have hj := congrFun h0 j
    simp only [Pi.zero_apply, mul_eq_zero, Nat.cast_eq_zero] at hj
    rcases hj with h' | h'
    · omega
    · exact h'
  · have e : torusCharacter (fun j => (orderOf (torusCharacter b P) : ℤ) * b j) P = torusCharacter b P ^ orderOf (torusCharacter b P) := by
      unfold torusCharacter
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only
      rw [mul_comm, zpow_mul, zpow_natCast]
    rw [e]
    exact pow_orderOf_eq_one _
  · intro j
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul hOrderBoundInt (hBProp j) (abs_nonneg _) (by positivity)
  · intro j hj
    simp [hbz j hj]
  · intro j hj
    exact mul_ne_zero (by exact_mod_cast ho.ne') (hMaxCoeffNeZero j hj)

theorem natAbs_eq_maxNorm_of_max {k : ℕ} (c : Fin k → ℤ) (j : Fin k) (h : ∀ l, |c l| ≤ |c j|) :
    (c j).natAbs = maxAbsEntry c := by
  apply le_antisymm (nat_abs_le_max_abs_entry c j)
  unfold maxAbsEntry
  apply Finset.sup_le
  intro l _
  have := h l
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at this
  exact_mod_cast this

theorem pair_relation_bound_of_height_inputs (h1 : ModularFiniteness.ZilberPinkReductionInterfaces.coefficientNorm2) (h2 : ModularFiniteness.ZilberPinkReductionInterfaces.GramDeterminantBounds) : ModularFiniteness.ZilberPinkReductionInterfaces.rankTwoRelationsSmall := by
  intro n k P a a' H Q d F hDegree25 hIntegral70 hAlg14 hP0 hAlgebraic28 hind ha ha' hQ hProdLeQ2
  obtain ⟨j, j', c, c', hNe35, hM, -, hcj, hCAux, hcPrimeAux2, hChartAux5, hClosed, hClosedAux, hyc, hTransform⟩ :=
    small_relations_of_two_independent n k P a a' hP0 hind ha ha'
  have hc0 : c ≠ 0 := fun h0 => hM (by rw [← hcj, h0]; rfl)
  have hCPrimeNeZero : c' ≠ 0 := fun h0 => hM (by rw [← hChartAux5, h0]; rfl)
  obtain ⟨e, -, hEBound, hESpec, hEProp, heAux11⟩ :=
    bounded_multiplicative_relation_of_bounds h1 h2 n k P c H Q d F hDegree25 hIntegral70 hAlg14 hP0 hAlgebraic28 hc0 hyc hQ hProdLeQ2
  obtain ⟨e', -, hePrime3, hEPrimeSpec, hEPrimeProp, hePrimeAux⟩ :=
    bounded_multiplicative_relation_of_bounds h1 h2 n k P c' H Q d F hDegree25 hIntegral70 hAlg14 hP0 hAlgebraic28 hCPrimeNeZero hTransform hQ hProdLeQ2
  refine ⟨j, j', e, e', hNe35, ?_, hEProp j' hCAux, hEPrimeProp j hcPrimeAux2, ?_, hESpec, hEPrimeSpec, hEBound, hePrime3⟩
  · exact heAux11 j (natAbs_eq_maxNorm_of_max c j (by rw [hcj]; exact hClosed))
  · exact hePrimeAux j' (natAbs_eq_maxNorm_of_max c' j' (by rw [hChartAux5]; exact hClosedAux))

end

end ModularFiniteness.ZilberPinkReductionInterfaces.TorusRelationReduction
