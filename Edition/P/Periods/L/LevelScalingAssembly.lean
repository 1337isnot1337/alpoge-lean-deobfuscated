/- Reading edition
Collects arithmetic for the level scaling step, including Galois proportionality of
rescaled fixed vectors, subadditivity of prime log sums, a degree bound inequality, and
assembles the level scaling statement from component hypotheses.
-/

import P.Periods.A.ArithmeticThetaSystemHomomorphisms
import P.Periods.C.ConcreteEstimateInterfaces
import P.Periods.R.ResidueReductionConjugation
import P.Periods.N.NumberFieldEmbeddingFactorization
import P.Periods.D.DiscriminantBoundFromSmallHeights

namespace PeriodLatticeRealization.ConcreteEstimates

open Transcendence.K Torsion5 AbelianVarietyGalois NumberField Height Module ArithmeticThetaSystem Finset

namespace LevelScaling

theorem exists_scalar_of_fixed_multiple {ι : Type} {σ : RingAut ℂ} {v w : ι → ℂ} {c : ℂ} (c₀ : c ≠ 0) (hWitness : v = c • w)
    (hw : ∀ b, σ (w b) = w b) : ∃ κ : ℂ, σ ∘ v = κ • v :=
  ⟨σ c / c, funext fun b => by
    simp only [hWitness, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, hw]
    field_simp⟩

theorem sum_log_union_le (S T : Finset ℕ) :
    ∑ p ∈ S ∪ T, Real.log p ≤ ∑ p ∈ S, Real.log p + ∑ p ∈ T, Real.log p := by
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p)

theorem level_bound_le_height_increment {e C : ℕ → ℕ → ℕ} {d t g k : ℕ} (hg : g ≤ t) (hk : k ≤ t) :
    (fieldDegreeHeightOverhead (factorialDegreeBound3 g k d) + 2 * 64 ^ g + 2) * (((16 * (2 * reductionConstant g * k) ^ 2) ^ g) ^ 2 +
      (4 ^ g * factorialDegreeBound3 g k d + 2) * thetaLowerLengthBound e C g (2 * reductionConstant g) (factorialDegreeBound3 g k d)) *
        (factorialDegreeBound3 g k d * (2 * reductionConstant g) ^ 2) + factorialDegreeBound3 g k d ≤ heightIncrementBound e C d t := by
  let f : ℕ → ℕ → ℕ := fun g k =>
    (fieldDegreeHeightOverhead (factorialDegreeBound3 g k d) + 2 * 64 ^ g + 2) * (((16 * (2 * reductionConstant g * k) ^ 2) ^ g) ^ 2 +
      (4 ^ g * factorialDegreeBound3 g k d + 2) * thetaLowerLengthBound e C g (2 * reductionConstant g) (factorialDegreeBound3 g k d)) *
        (factorialDegreeBound3 g k d * (2 * reductionConstant g) ^ 2) + factorialDegreeBound3 g k d
  have e : heightIncrementBound e C d t = ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1), f g k := rfl
  rw [e]
  exact (Finset.single_le_sum (f := fun k => f g k) (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))).trans
    (Finset.single_le_sum (f := fun g => ∑ k ∈ range (t + 1), f g k) (fun _ _ => Nat.zero_le _)
      (mem_range.2 (by omega)))

theorem final_bound_arith {η fL N2 M2 sc degScale D sixtyFour slope h0 hn T lb : ℝ} (hNonneg52 : 0 ≤ η) (hFLNonneg : 0 ≤ fL) (hFlLe : fL ≤ D)
    (hN2Nonneg : 0 ≤ N2) (hM2Nonneg : 0 ≤ M2) (hScNonneg : 0 ≤ sc) (hSlopeNonneg : 0 ≤ slope) (hCoeffNonneg4 : 0 ≤ sixtyFour) (hCutoffNonneg : 0 ≤ degScale)
    (hH0Nonneg : 0 ≤ h0) (D₀ : 0 ≤ D) (low : 1 + h0 ≤ sc * (fL * (N2 * η))) (hn₀ : hn ≤ h0)
    (hT : T = (slope + 2 * sixtyFour + 2) * (M2 + (degScale * D + 2) * sc) * (D * N2) + D) (torsion_le_of_dvd : T ≤ lb) :
    hn ≤ lb * η ∧ ∀ routing_lower_bound s1 s2 : ℝ, routing_lower_bound ≤ 1 → s1 ≤ 2 * sixtyFour * hn →
      s2 ≤ slope * (fL * (N2 * η) * M2 + h0 + degScale * D + 1) → 1 + (routing_lower_bound + s1 + s2) ≤ lb * η := by
  set η' := fL * (N2 * η) with hHalf
  have hEtaPrimeNonneg : 0 ≤ η' := by positivity
  set Q := (M2 + (degScale * D + 2) * sc) * η' with hQ
  have one : 1 ≤ sc * η' := by linarith
  have hScEtaNonneg : 0 ≤ sc * η' := by positivity
  have hScEtaLeQ : sc * η' ≤ Q := by
    rw [hQ]
    nlinarith [mul_nonneg hM2Nonneg hEtaPrimeNonneg, mul_nonneg (by positivity : (0 : ℝ) ≤ degScale * D + 1) hScEtaNonneg]
  have hSumLeQ : η' * M2 + h0 + degScale * D + 1 ≤ Q := by
    rw [hQ]
    nlinarith [mul_le_mul_of_nonneg_left one (by positivity : (0 : ℝ) ≤ degScale * D)]
  set A := slope + 2 * sixtyFour + 2 with hA
  have A₁ : 1 ≤ A := by rw [hA]; linarith
  have Q₀ : 0 ≤ Q := le_trans (le_trans zero_le_one one) hScEtaLeQ
  have hAQLe : A * Q ≤ lb * η := by
    have P₀ : 0 ≤ A * (M2 + (degScale * D + 2) * sc) := by positivity
    have h1 : η' ≤ D * N2 * η := by
      rw [hHalf, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFlLe hN2Nonneg) hNonneg52
    have step : A * Q ≤ A * (M2 + (degScale * D + 2) * sc) * (D * N2 * η) := by
      rw [hQ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 P₀
    have h2 : T * η ≤ lb * η := mul_le_mul_of_nonneg_right torsion_le_of_dvd hNonneg52
    rw [hT] at h2
    nlinarith [mul_nonneg D₀ hNonneg52]
  refine ⟨by nlinarith [mul_le_mul_of_nonneg_right A₁ Q₀], fun routing_lower_bound s1 s2 hl hs1 hs3 => ?_⟩
  have d1 : s2 ≤ slope * Q := hs3.trans (mul_le_mul_of_nonneg_left hSumLeQ hSlopeNonneg)
  have d2 : s1 ≤ 2 * sixtyFour * Q := hs1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have : A * Q = slope * Q + 2 * sixtyFour * Q + 2 * Q := by rw [hA]; ring
  linarith

end LevelScaling

open LevelScaling

theorem level_scaling_of_components : PackedMaskCompatible → NormalTorsionKernel → FixedHeightRules → ShiftHeightGrowth → DeterminingOrbitConsequences → ResidueCongruenceRigidity →
    BadPrimesBounded → LevelScaling := by
  intro unique field rules bound hBoundAux red hRed e C hC2 g k Γ X d t a η g₀ hgt i₀ hd fixed height hDivAux2
  have hNonneg52 : 0 ≤ η := height.1
  set N := 2 * reductionConstant g with hN
  have four : 4 ∣ N := ⟨2 ^ (g + 3) * (g + 2).factorial, by simp only [hN, reductionConstant]; ring⟩
  obtain ⟨c8, hMulEight⟩ : ∃ c, c * 8 = N := ⟨2 ^ (g + 2) * (g + 2).factorial, by simp only [hN, reductionConstant]; ring⟩
  have N₀ : N ≠ 0 := by simp only [hN, reductionConstant]; positivity
  have hEightFactorPos : 0 < c8 := Nat.pos_of_ne_zero fun h => N₀ (by rw [← hMulEight, h, zero_mul])
  have even : Even N := even_two_mul _
  set D := factorialDegreeBound3 g k d with hD
  obtain ⟨rat, -, hRatSpec⟩ := field g k Γ X N N₀ even
  obtain ⟨L, _, _, i, hL, rep⟩ := hRatSpec d i₀ hd
  have hL' : finrank ℚ L ≤ D := hL
  have fix (j : ℕ) : X.IsGaloisFixed (j • a) := by
    rcases Nat.eq_zero_or_pos j with rfl | j₀
    · intro σ
      simpa [withTensor_zero] using (unique g k Γ X σ).2.1 0 0 (by rw [QuotientAddGroup.mk_zero, map_zero])
    · exact ((rules g k Γ X a η fixed).2 j _ j₀.ne' (by rw [sub_self]; exact zero_mem _)).1
  choose y hy using fun j : ℕ => rep _ (fix j)
  set a₀ : V (Fin g) := (N : ℝ) • a
  have repr (j : ℕ) : LatticeDescription i (y j) (trivialAbelianVariety N X.Ω (j • a₀)) := by
    have e : trivialAbelianVariety N X.Ω (j • a₀) = (scaledThetaCoordinate N X.Ω · (j • a)) := funext fun b => by
      simp only [scaledThetaCoordinate, a₀, smul_comm j (N : ℝ) a]
    rw [e]
    exact hy j
  have fL : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  set η' : ℝ := finrank ℚ L * (N ^ 2 * η) with hHalf
  have hEtaPrimeNonneg : 0 ≤ η' := by positivity
  have hEta : HasQuadraticHeightGrowth y η' := by
    intro ε ε₀
    filter_upwards [(height.2 N (LayeredIndex (Fin g) N) (scaledThetaCoordinate N X.Ω) rat) (ε / finrank ℚ L) (by positivity)]
      with j hj
    refine (hj L i (y j) (hy j)).trans (le_of_eq ?_)
    rw [hHalf]
    field_simp
  have hModulusNeZero : evenFactorialBound e C d t ≠ 0 := by unfold evenFactorialBound; positivity
  have dvd : ((auxiliaryHeightSum e C g N D + 2) * N ^ 2).factorial ∣ evenFactorialBound e C d t := by
    unfold evenFactorialBound
    refine Dvd.dvd.mul_left (Nat.factorial_dvd_factorial ?_) 2
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (show g < t + 1 by omega)))
    exact Finset.single_le_sum (f := fun k' => (auxiliaryHeightSum e C g (2 * reductionConstant g) (factorialDegreeBound3 g k' d) + 2) *
      (2 * reductionConstant g) ^ 2) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (show k < t + 1 by omega))
  obtain ⟨antisymTestSet, keep⟩ := hBoundAux g k Γ X (evenFactorialBound e C d t) N (auxiliaryHeightSum e C g N D) a N₀ even hModulusNeZero dvd hDivAux2
  obtain ⟨hBoundMain, hBoundSpec2⟩ := bound e C g N D X.Ω a₀ L i y η' hC2 g₀ le_rfl four X.siegelProof hL' repr hEta antisymTestSet
  set yBase : LayeredIndex (Fin g) 8 → L := y 0 ∘ scaleIndex hEightFactorPos hMulEight
  have hModel : LatticeDescription i yBase (thetaNullValue 8 X.Ω) := by
    obtain ⟨κ, hKappaNe6, hκ⟩ := repr 0
    rw [zero_smul] at hκ
    refine ⟨κ, hKappaNe6, funext fun b => ?_⟩
    rw [theta_char_eq_level_zero hEightFactorPos hMulEight X.siegelProof.1, hκ]
    rfl
  have hLogLe : logHeight yBase ≤ logHeight (y 0) := logHeight_comp_le _ _
  set M := (16 * (N * k) ^ 2) ^ g
  set μ : ℝ := η' * (M : ℝ) ^ 2 + logHeight (y 0) + 4 ^ g * D with hμ
  have hLogHeightLeMu (j : Fin M) : logHeight (y j) ≤ μ := by
    have hj : ((j : ℕ) : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by gcongr; exact_mod_cast j.2.le
    refine (hBoundSpec2 j).trans ?_
    rw [hμ]
    gcongr
  have M₀ : 0 < M := Nat.pos_of_ne_zero (pow_ne_zero _ (mul_ne_zero (by norm_num)
    (pow_ne_zero _ (mul_ne_zero N₀ X.ne_zero))))
  have μ₀ : 0 ≤ μ := (logHeight_nonneg _).trans (hLogHeightLeMu ⟨0, M₀⟩)
  obtain ⟨F, _, _, f, x, -, hxSpec, hx⟩ := exists_small_discr_field_of_heights (α := Fin M) (y := fun j => y j) hL' μ₀ hLogHeightLeMu
  obtain ⟨S₁, s₁, hSSpec5⟩ := (hRed L).1 (LayeredIndex (Fin g) 8) yBase
  obtain ⟨S₂, s₂, hSSpec⟩ := (hRed F).2.1
  have arith := final_bound_arith (η := η) (fL := finrank ℚ L) (N2 := (N : ℝ) ^ 2) (M2 := (M : ℝ) ^ 2)
    (sc := ((thetaLowerLengthBound e C g N D : ℕ) : ℝ)) (degScale := 4 ^ g) (D := D) (sixtyFour := 64 ^ g)
    (slope := fieldDegreeHeightOverhead D) (h0 := logHeight (y 0)) (hn := logHeight yBase)
    (T := (((fieldDegreeHeightOverhead D + 2 * 64 ^ g + 2) * (M ^ 2 + (4 ^ g * D + 2) * thetaLowerLengthBound e C g N D) *
      (D * N ^ 2) + D : ℕ) : ℝ))
    (lb := heightIncrementBound e C d t) hNonneg52 fL.le (by exact_mod_cast hL') (by positivity) (by positivity) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (by positivity) (by positivity) (logHeight_nonneg _) (by positivity) hBoundMain hLogLe
    (by push_cast; ring) (by exact_mod_cast level_bound_le_height_increment (by omega) (by omega))
  have hLogHeightBound : logHeight yBase ≤ heightIncrementBound e C d t * η := arith.1
  refine ⟨⟨L, inferInstance, inferInstance, i, yBase, hModel, ?_, hLogHeightBound⟩, {2} ∪ S₁ ∪ S₂, ?_, ?_⟩
  · exact hL'.trans (le_trans (Nat.le_add_left _ _) (level_bound_le_height_increment (e := e) (C := C) (by omega) (by omega)))
  · intro e' p _ ι σ γ hp hσ hγ
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hp
    obtain ⟨⟨p₂, p₁⟩, p₂'⟩ := hp
    obtain ⟨phiBase, hPhiBaseEq⟩ := LevelScaling.exists_embedding_comp_eq i e'
    obtain ⟨phiAlg, hPhiEq⟩ := LevelScaling.exists_embedding_comp_eq (i.comp f) e'
    have hSigmaFixed : X.CancelsOnSteps σ (scaledThetaCoordinate N X.Ω) := keep σ fixed fun j hj => by
      obtain ⟨κ₁, hKappaMem, h₁⟩ := hy j
      obtain ⟨κ₂, hKappaTwoNeZero, h₂⟩ := (hx ⟨j, hj⟩).1
      refine exists_scalar_of_fixed_multiple (w := i ∘ f ∘ x ⟨j, hj⟩) (mul_ne_zero hKappaMem ((map_ne_zero i).2 hKappaTwoNeZero)) ?_ fun b => ?_
      · rw [h₁]
        funext b
        have := congrFun h₂ b
        simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply] at this ⊢
        rw [this, map_mul]
        ring
      · have e₁ := RingHom.congr_fun hPhiEq (x ⟨j, hj⟩ b)
        simp only [RingHom.comp_apply, Function.comp_apply] at e₁ ⊢
        rw [← e₁, hσ, hSSpec p phiAlg ι γ p₂' hγ]
    refine residue_conjugation_of_reduction red N₀ four rat.form p₂ hσ hγ (y := phiBase ∘ yBase) ?_ ?_ hSigmaFixed
    · obtain ⟨κ, hKappaNe6, hκ⟩ := hModel
      refine ⟨κ, hKappaNe6, hκ.trans (funext fun b => ?_)⟩
      simp only [Pi.smul_apply, Function.comp_apply, ← hPhiBaseEq, RingHom.comp_apply]
    · intro b b' hb hb'
      exact hSSpec5 p (ι.comp phiBase) p₁ b b' (fun h => hb (by simp [h])) (fun h => hb' (by simp [h]))
  · have s : ∑ p ∈ {2} ∪ S₁ ∪ S₂, Real.log p ≤ Real.log 2 + ∑ p ∈ S₁, Real.log p + ∑ p ∈ S₂, Real.log p := by
      refine (sum_log_union_le _ _).trans (add_le_add ((sum_log_union_le _ _).trans (le_of_eq ?_)) le_rfl)
      rw [Finset.sum_singleton, Nat.cast_ofNat]
    have card : (Fintype.card (LayeredIndex (Fin g) 8) : ℝ) = 64 ^ g := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      push_cast
      rw [← mul_pow]
      norm_num
    rw [card] at s₁
    have hLogTwoLeOne : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have := arith.2 (Real.log 2) (∑ p ∈ S₁, Real.log p) (∑ p ∈ S₂, Real.log p) hLogTwoLeOne s₁
      (s₂.trans (by rw [hμ, hHalf] at hxSpec; exact hxSpec))
    linarith

end PeriodLatticeRealization.ConcreteEstimates
