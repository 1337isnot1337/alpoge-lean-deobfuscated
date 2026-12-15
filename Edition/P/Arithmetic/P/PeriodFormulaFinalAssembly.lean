/- Reading edition
Combines auxiliary data existence, scaled value realization, an additional identity and
Witt evaluation compatibility to establish the final period formula reduction.
-/

import P.Arithmetic.E.ExtendedSystemCoefficientBounds
import P.Arithmetic.W.WeightedScalingAndWittUnits
import P.NumberFields.N.NormalizedLogNormIdentitiesPart2
import P.NumberFields.F.FrobeniusPowerEvaluationAtWittUnitsPart2

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.Flat
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField HeightElimination ArithmeticCore.NumberFields Module IsDedekindDomain

set_option maxHeartbeats 1600000 in
theorem final_assembly2 : FinalAssembly2 := by
  intro hAuxExists hFiber hLiftAux hBaseBounds E n a B hn ha hCApplied
  intro F _ _ ι κ Φ Ψ _ _ _ _ k c M0 hι hκ hΦ hΨ hak hMBound hThetaBound16 hθ
  have hThreeLeK : 3 ≤ k := ha.trans hak
  have hCardPhiLeK : Fintype.card Φ ≤ k := hΦ.trans hak
  obtain ⟨H⟩ := hAuxExists F ι κ Φ Ψ n k c hn hCardPhiLeK
  have hFieldSpec := ArithmeticCore.NumberFields.CoordDual.Data2.log_norm_properties F
  obtain ⟨hDiscNeZero, hU, hMNe2, hThetaPos⟩ := H.ne
  obtain ⟨-, hFortyLe, hHeightM, hUHeight, hSmallSpec⟩ := H.small
  obtain ⟨-, hUBound⟩ := H.place
  have hThetaNonneg : 0 ≤ c.θ := by linarith
  have hThreeLeKReal : (3 : ℝ) ≤ k := by exact_mod_cast hThreeLeK
  have hKLeSquare : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hSquareLeCube : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hCubeLeQuarticR : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hkLeSq : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  have hkSqCube : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hCubeLeQuartic : k ^ 3 ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  set k' : ℕ := degreeScale2 k with hk'
  have hKPrimeCast : (k' : ℝ) = 1000 * (k : ℝ) ^ 4 := by simp [hk', degreeScale2]
  have hKPrimeLowerBound : (81000 : ℝ) ≤ k' := by rw [hKPrimeCast]; nlinarith
  have hKPrimePos : (0 : ℝ) < k' := by linarith
  set J : ℝ := (k' : ℝ) * c.θ with hIndexJ
  have hJPos : 0 < J := mul_pos hKPrimePos (by linarith)
  set t : ℝ := c.θ / J with ht
  have htJ : t * J = c.θ := div_mul_cancel₀ _ hJPos.ne'
  have ht' : t = 1 / k' := by rw [ht, hIndexJ]; field_simp
  have htNonneg : 0 ≤ t := by rw [ht']; positivity
  have hOneLeFinrank : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hX1 : (1 : ℝ) ≤ (1 + Real.log (finrank ℚ F)) ^ E := one_le_pow₀ (by linarith [Real.log_nonneg hOneLeFinrank])
  have hConstLeTheta : ((constantFromBound B k : ℕ) : ℝ) ≤ c.θ :=
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hX1) hθ
  have hBkLeConst : B k' ≤ constantFromBound B k := by
    have h1 : B k' + 1 ≤ 100 * k' * (B k' + 1) := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) (by exact_mod_cast hKPrimePos))
    exact (Nat.le_succ _).trans (h1.trans (Nat.le_self_pow (by norm_num) _))
  have hBkLeTheta : (B k' : ℝ) ≤ c.θ := le_trans (by exact_mod_cast hBkLeConst) hConstLeTheta
  have hLogBoundLeJ : (B k' : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E ≤ J :=
    calc (B k' : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E
        ≤ (constantFromBound B k : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hBkLeConst) (le_trans zero_le_one hX1)
      _ ≤ c.θ := hθ
      _ ≤ J := by rw [hIndexJ]; nlinarith
  have hExtCardBound : Fintype.card (Ext ι Φ Ψ) ≤ 5 * a ^ 2 := by
    simp only [Ext, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul hΦ hΨ]
  have hIndexCardBound : Fintype.card (κ ⊕ Unit ⊕ Φ × Ψ × Bool) ≤ 5 * a ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul hΦ hΨ]
  have h5 : 5 * a ^ 2 ≤ k' := by
    have : a ^ 2 ≤ k ^ 4 := (Nat.pow_le_pow_left hak 2).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
    simp only [hk', degreeScale2]; linarith
  have h1s : 1 ≤ 5 * a ^ 2 := by nlinarith
  let N : Φ → Ψ → ℕ := fun f ψ => 10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)
  have hNBounds : ∀ f ψ, 1 ≤ N f ψ ∧ 4 * N f ψ ≤ k' ∧ c.E + c.lam f ≤ 10 * k ^ 3 := by
    intro f ψ
    have hE := c.size.2.1
    have hl := (c.lead f).1.2.2.2
    have hm := min_le_right (c.mu f ψ) (k ^ 2)
    simp only [N, hk', degreeScale2]
    generalize min (c.mu f ψ) (k ^ 2) = m at *
    generalize k ^ 2 = K2 at *
    generalize k ^ 3 = ProductExpansionNormBounds at *
    generalize k ^ 4 = CliffordSums at *
    omega
  let τ : Ext ι Φ Ψ → ℝ := Sum.elim (fun l => c.w l * t) (Sum.elim (fun j : Fin 4 => if j = 1 then t else 1 / 4)
    (Sum.elim (fun _ => 1 / 4) (fun x : Φ × Ψ × Bool => bif x.2.2 then 1 / 4 else (N x.1 x.2.1 : ℝ) * t)))
  let γ : ℕ → ℝ := fun _ => (((10 * k ^ 3 : ℕ) : ℝ) + 1) * t
  set Θ : 𝓞 F := ∑ f, H.y f * aeval c.z (c.Λ f) with hΘ
  set M' : 𝓞 F := M0 * H.M * Θ * H.U with hM'
  have hJetLeTheta : taylorJetHeightBound n F ≤ c.θ := c.size.1
  have hFourLeJ : 4 * taylorJetHeightBound n F ≤ J := by rw [hIndexJ]; nlinarith
  have hq4 : taylorJetHeightBound n F ≤ 1 / 4 * J := by linarith
  have htMulK : t * k' = 1 := by rw [ht']; field_simp
  have hScaledLeQuarter : ∀ x : ℝ, 4 * x ≤ k' → x * t ≤ 1 / 4 := fun x hx => by
    nlinarith [mul_le_mul_of_nonneg_right hx htNonneg]
  have htLeQuarter : t ≤ 1 / 4 := by simpa using hScaledLeQuarter 1 (by linarith)
  have hτ : ∀ l, taylorJetHeightBound n F ≤ τ l * J ∧ τ l ≤ 1 / 4 := by
    rintro (l | j | x | ⟨f, ψ, _ | _⟩)
    · have hw := c.size.2.2 l
      have hw1 : (1 : ℝ) ≤ c.w l := by exact_mod_cast hw.1
      have hwk : (c.w l : ℝ) ≤ k := by exact_mod_cast hw.2.1
      show taylorJetHeightBound n F ≤ c.w l * t * J ∧ (c.w l : ℝ) * t ≤ 1 / 4
      refine ⟨by rw [mul_assoc, htJ]; nlinarith, hScaledLeQuarter _ (by rw [hKPrimeCast]; nlinarith)⟩
    · show taylorJetHeightBound n F ≤ (if j = 1 then t else 1 / 4) * J ∧ (if j = 1 then t else 1 / 4) ≤ 1 / 4
      split_ifs
      · exact ⟨by rw [htJ]; exact hJetLeTheta, htLeQuarter⟩
      · exact ⟨hq4, le_rfl⟩
    · exact ⟨hq4, le_rfl⟩
    · obtain ⟨h1, h2, -⟩ := hNBounds f ψ
      show taylorJetHeightBound n F ≤ (N f ψ : ℝ) * t * J ∧ (N f ψ : ℝ) * t ≤ 1 / 4
      have hOneLeN : (1 : ℝ) ≤ N f ψ := by exact_mod_cast h1
      have h2' : 4 * (N f ψ : ℝ) ≤ k' := by exact_mod_cast h2
      refine ⟨by rw [mul_assoc, htJ]; nlinarith, hScaledLeQuarter _ h2'⟩
    · exact ⟨hq4, le_rfl⟩
  have hLogNormU : logNorm2 H.U ≤ logHouse H.U := (hFieldSpec H.U H.U hU hU).2.1
  have hStageConds : ∀ j < 1, (1 : ℕ) ≤ k' ∧ H.U ∣ M' ∧ logNorm2 H.U ≤ J / 4 ∧ 0 ≤ γ j ∧
      γ j + 1 / (k' : ℝ) ≤ ((1 : ℕ) : ℝ) * (logNorm2 H.U / J) := by
    intro j _
    refine ⟨Nat.succ_le_of_lt (by exact_mod_cast hKPrimePos), dvd_mul_left _ _, ?_, by positivity, ?_⟩
    · rw [hIndexJ, hKPrimeCast]; nlinarith [mul_le_mul_of_nonneg_right hCubeLeQuarticR hThetaNonneg]
    · have : (10 * (k : ℝ) ^ 3 + 3) * t ≤ logNorm2 H.U / J := by
        rw [le_div_iff₀ hJPos, mul_assoc, htJ]; exact hUBound
      simp only [γ, Nat.cast_one, one_mul, ← ht']; push_cast; linarith
  have hMPrimeNe : M' ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hMBound hMNe2) hThetaPos) hU
  have hLogNormMPrime : logNorm2 M' ≤ (k' : ℝ) * J := by
    rw [hM', (hFieldSpec _ _ (mul_ne_zero (mul_ne_zero hMBound hMNe2) hThetaPos) hU).2.2.1,
      (hFieldSpec _ _ (mul_ne_zero hMBound hMNe2) hThetaPos).2.2.1, (hFieldSpec _ _ hMBound hMNe2).2.2.1]
    have hMPairProp := (hFieldSpec H.M H.M hMNe2 hMNe2).2.1
    rw [hIndexJ, hKPrimeCast]
    nlinarith [mul_le_mul_of_nonneg_right hCubeLeQuarticR hThetaNonneg, mul_le_mul_of_nonneg_right hSquareLeCube hThetaNonneg,
      mul_le_mul_of_nonneg_right hKLeSquare hThetaNonneg]
  have hSystemSolution := hCApplied F (Ext ι Φ Ψ) (κ ⊕ Unit ⊕ Φ × Ψ × Bool) 1 k' J hExtCardBound hIndexCardBound h1s h5 hLogBoundLeJ
  obtain ⟨q, hq, hqBound, hq'⟩ := hSystemSolution (fun _ => .inr (.inl 0)) (fun _ => H.U) (fun _ => 1) τ γ M' hFourLeJ hτ hStageConds hMPrimeNe hLogNormMPrime
  have hlq := FinalAssembly2.log_prime_bounds k (B k') c.θ hThreeLeK hConstLeTheta q hq.two_le hqBound
  have hLogQPos : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  set i : ℕ := ⌊c.θ / Real.log q⌋₊ with hi
  have hi1 : (i : ℝ) * Real.log q ≤ c.θ := by
    have := Nat.floor_le (div_nonneg hThetaNonneg hLogQPos.le); rwa [le_div_iff₀ hLogQPos] at this
  have hThetaLeLog : c.θ ≤ ((i : ℝ) + 1) * Real.log q := by
    have := Nat.lt_floor_add_one (c.θ / Real.log q); rw [div_lt_iff₀ hLogQPos] at this; exact this.le
  have hiPos : 0 < i := Nat.floor_pos.mpr (by rw [le_div_iff₀ hLogQPos, one_mul]; exact hlq.1)
  obtain ⟨Y, e, hYInitial, hDiffHas, hYComparison, hSmallBound, hYSpec, hYBound, hYSpecExtra⟩ :=
    hFiber F ι κ Φ Ψ n k c H q i hThreeLeK hCardPhiLeK hq.two_le hi1 hThetaLeLog hiPos
  have hThetaQuarterJ : 200 * (k : ℝ) ^ 4 * c.θ ≤ 1 / 4 * J := by rw [hIndexJ, hKPrimeCast]; nlinarith
  have hsize : ∀ l, HasConstantTaylorJet n (Y l) ∧ e l * Real.log q ≤ τ l * J ∧
      (B k' : ℝ) * (logHouse (Y l) - e l * Real.log q) ≤ J := by
    intro l
    obtain ⟨hfl, hTermBound6, hYLe⟩ := hYBound l
    refine ⟨hfl, ?_, (mul_le_mul_of_nonneg_left hYLe (Nat.cast_nonneg _)).trans hlq.2⟩
    rcases l with l | j | x | ⟨f, ψ, _ | _⟩
    · rw [(hYInitial l).2]
      show ((c.w l * i : ℕ) : ℝ) * Real.log q ≤ c.w l * t * J
      rw [mul_assoc (c.w l : ℝ), htJ, Nat.cast_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left hi1 (Nat.cast_nonneg _)
    · show _ ≤ (if j = 1 then t else 1 / 4) * J
      split_ifs with hj
      · subst hj; rw [hSmallBound, htJ]; exact hi1
      · exact hTermBound6.trans hThetaQuarterJ
    · exact hTermBound6.trans hThetaQuarterJ
    · rw [(hYSpec f ψ).1]
      show ((N f ψ * i : ℕ) : ℝ) * Real.log q ≤ (N f ψ : ℝ) * t * J
      rw [mul_assoc (N f ψ : ℝ), htJ, Nat.cast_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left hi1 (Nat.cast_nonneg _)
    · exact hTermBound6.trans hThetaQuarterJ
  have hSystemHeight : ∀ j, FinalAssembly2.CoeffBound (extendedSystem2 c.ρ c.Λ c.μ c.use j) ((2 * Fintype.card Φ + 3) * 2 ^ k) :=
    FinalAssembly2.coeff_bound_extended_system k _ _ _ _
      (fun i' m => by obtain ⟨⟨D, hD⟩, -⟩ := c.rel i'; exact_mod_cast hD.2.1 m)
      (fun f m => by exact_mod_cast (c.lead f).1.2.1 m)
      (fun f ψ hψ m => by exact_mod_cast (c.term f ψ hψ).1.2.1 m)
  have hSystemDegree : ∀ j, (extendedSystem2 c.ρ c.Λ c.μ c.use j).totalDegree ≤ k + 3 :=
    FinalAssembly2.totalDegree_extended_system_le k _ _ _ _
      (fun i' => by obtain ⟨⟨D, hD⟩, -⟩ := c.rel i'; exact hD.1)
      (fun f => (c.lead f).1.1) (fun f ψ hψ => (c.term f ψ hψ).1.1)
  have hDegLeK : k + 3 ≤ k' := by simp only [hk', degreeScale2]; nlinarith
  have hFourKLe : (4 : ℝ) * k ≤ 1000 * (k : ℝ) ^ 4 := by nlinarith
  have hSystemAdmissible : ∀ j, SmallHeight k' (B k') J (extendedSystem2 c.ρ c.Λ c.μ c.use j) := fun j => by
    refine ⟨(hSystemDegree j).trans hDegLeK, fun m => ?_⟩
    have hb : |(extendedSystem2 c.ρ c.Λ c.μ c.use j).coeff m| ≤ (((2 * k + 3) * 2 ^ k : ℕ) : ℤ) :=
      (hSystemHeight j m).trans (by exact_mod_cast Nat.mul_le_mul_right _ (by omega))
    have hBoundChain := (FinalAssembly2.integer_log_height_le_log (Nat.succ_le_of_lt (by positivity)) hb).trans
      (FinalAssembly2.log_coeff_size_le_four_mul k hThreeLeK)
    have hCoeffNonneg : 0 ≤ ArithmeticCore.integerLogHeight ((extendedSystem2 c.ρ c.Λ c.μ c.use j).coeff m) := by
      unfold ArithmeticCore.integerLogHeight; exact Real.log_nonneg (le_max_left _ _)
    calc (B k' : ℝ) * ArithmeticCore.integerLogHeight ((extendedSystem2 c.ρ c.Λ c.μ c.use j).coeff m) ≤ c.θ * (4 * k) :=
          mul_le_mul hBkLeTheta hBoundChain hCoeffNonneg hThetaNonneg
      _ ≤ J := by rw [hIndexJ, hKPrimeCast]; nlinarith [mul_le_mul_of_nonneg_left hFourKLe hThetaNonneg]
  obtain ⟨p, hp, σ, hpq, hpSpec, hkp, hSigmaSpec⟩ := hq' Y e (extendedSystem2 c.ρ c.Λ c.μ c.use) hsize
    (fun j => ⟨hSystemAdmissible j, hYSpecExtra j⟩) (fun _ _ => hDiffHas)
  obtain ⟨invElt, hInvMul⟩ := (FinalAssembly2.isUnit_prime_natCast_witt (K := PrimeCoordinates.PrimeFieldClosure p) hq hpq).exists_right_inv
  let z' : Ext ι Φ Ψ → ResidueClosureWittVectors p := fun l => invElt ^ e l * σ (Y l)
  have hzPrimeDef : ∀ l, z' l = invElt ^ e l * σ (Y l) := fun _ => rfl
  have hz' : ∀ l, (q : ResidueClosureWittVectors p) ^ e l * z' l = σ (Y l) := fun l => by
    rw [hzPrimeDef, ← mul_assoc, ← mul_pow, hInvMul, one_pow, one_mul]
  have hK := hSigmaSpec z' hz'
  have hInvUnit : IsUnit invElt := ⟨⟨invElt, q, by rw [mul_comm]; exact hInvMul, hInvMul⟩, rfl⟩
  have hσ' : IsUnit (σ M0 * σ H.M * σ Θ * σ H.U) := by simpa only [hM', map_mul] using hpSpec
  have hSigmaMZeroUnit : IsUnit (σ M0) :=
    isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hσ'))
  have hSigmaMUnit : IsUnit (σ H.M) :=
    isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hσ'))
  have hSigmaThetaUnit : IsUnit (σ Θ) := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hσ')
  have hkk' : k < k' := by simp only [hk', degreeScale2]; nlinarith
  have hELamBound : ∀ f, c.E + c.lam f ≤ 10 * k ^ 3 := fun f => by
    have := c.size.2.1; have := (c.lead f).1.2.2.2; linarith
  have hSubAdd : ∀ f, 10 * k ^ 3 - c.E - c.lam f + c.lam f = 10 * k ^ 3 - c.E := fun f =>
    Nat.sub_add_cancel (Nat.le_sub_of_add_le (by linarith [hELamBound f]))
  have hTauBound : ∀ f ψ, τ (.inr (.inr (.inr (f, ψ, false)))) ≤
      (((10 * k ^ 3 : ℕ) : ℝ) - c.E - c.lam f + c.mu f ψ) * t := by
    intro f ψ
    show (N f ψ : ℝ) * t ≤ _
    refine mul_le_mul_of_nonneg_right ?_ htNonneg
    have hm : ((min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) ≤ c.mu f ψ := by exact_mod_cast min_le_left _ _
    show ((10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) ≤ _
    rw [Nat.cast_add, Nat.sub_sub, Nat.cast_sub (hELamBound f), Nat.cast_add]
    linarith
  have hTauOne : τ (.inr (.inl 1)) = t := by
    show (if (1 : Fin 4) = 1 then t else 1 / 4) = t
    rw [if_pos rfl]
  refine ⟨p, hp, σ, invElt ^ i, hInvUnit.pow i, hSigmaMZeroUnit, hkk'.trans hkp, ?_⟩
  intro P hP
  obtain ⟨R, hRSpec12, hRSpec⟩ := hLiftAux p n k k' (10 * k ^ 3) c.E ι κ Φ Ψ c.w c.ρ c.Λ c.lam c.μ c.mu c.use τ t P hn
    hDegLeK htNonneg (fun l => rfl) hTauOne hTauBound hP.1 hP.2
  have h0 := hK _ hRSpec12
  set zPoint : ι → ResidueClosureWittVectors p := fun l => (invElt ^ i) ^ c.w l * σ (c.z l) with hzAux
  have hzPrimeInl : (fun l => z' (.inl l)) = zPoint := funext fun l => by
    show invElt ^ e (.inl l) * σ (Y (.inl l)) = (invElt ^ i) ^ c.w l * σ (c.z l)
    rw [(hYInitial l).1, (hYInitial l).2, ← pow_mul, mul_comm (c.w l) i]
  obtain ⟨hb1, -, hCenterBound, hCenterSpec⟩ := hBaseBounds p n k ι κ c.ρ zPoint hn
  obtain ⟨hB1, -, -, -⟩ := hBaseBounds p n k (Ext ι Φ Ψ) κ (fun j => rename Sum.inl (c.ρ j)) z' hn
  have hEvalFrobenius : ∀ R' : CombinationSystem p n ι, ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ => n) z' (extend2 p n R') =
      ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) zPoint R' := fun R' => by rw [hCenterSpec, hzPrimeInl]
  have hw : ∀ (f : MvPolynomial ι ℤ) (D : ℕ), f.IsWeightedHomogeneous c.w D →
      aeval zPoint f = (invElt ^ i) ^ D * σ (aeval c.z f) := fun f D hf => by
    rw [FinalAssembly2.map_aeval_int]
    exact FinalAssembly2.aeval_weighted_scaling c.w (invElt ^ i) (fun l => σ (c.z l)) f D hf
  have hRhoVanish : ∀ j, aeval zPoint (c.ρ j) = 0 := fun j => by
    obtain ⟨⟨D, hD⟩, hz⟩ := c.rel j
    rw [hw _ D hD.2.2.1, hz, map_zero, mul_zero]
  have hEvalLambda : ∀ f, ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) zPoint (frobeniusSymbol p n (c.Λ f)) =
      ((invElt ^ i) ^ c.lam f * σ (aeval c.z (c.Λ f))).coeff 0 ^ p ^ (n - 1) := fun f => by
    rw [hb1, hw _ _ (c.lead f).1.2.2.1]
  have hEvalMu : ∀ f, ∀ ψ ∈ c.use f, ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) zPoint (frobeniusSymbol p n (c.μ f ψ)) =
      ((invElt ^ i) ^ c.mu f ψ * σ (aeval c.z (c.μ f ψ))).coeff 0 ^ p ^ (n - 1) := fun f ψ hψ => by
    rw [hb1, hw _ _ (c.term f ψ hψ).1.2.2.1]
  have hrel : ∀ f, ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) zPoint (frobeniusSymbol p n (c.Λ f)) *
      ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) zPoint P = ∑ ψ ∈ c.use f,
        ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) zPoint (frobeniusSymbol p n (c.μ f ψ)) *
          ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) zPoint (R f ψ) := fun f => by
    have := hCenterBound hRhoVanish _ (hRSpec f)
    rw [map_sub, sub_eq_zero, map_mul, map_sum] at this
    simpa only [map_mul] using this
  rw [map_mul, map_sum] at h0
  simp only [map_sum, map_mul, hB1, aeval_X, hEvalFrobenius] at h0
  have hzUnit : IsUnit (z' (.inr (.inl 1))) := by rw [hzPrimeDef, hYComparison]; exact (hInvUnit.pow _).mul hSigmaMUnit
  have hsum : ∑ f, ∑ ψ ∈ c.use f, (z' (.inr (.inr (.inr (f, ψ, false))))).coeff 0 ^ p ^ (n - 1) *
      ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) zPoint (R f ψ) = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h (pow_ne_zero _ (ArithmeticCore.NumberFields.CoordDual.FrobeniusPowerNonvanishing.coeff_zero_ne_zero_of_isUnit2 hzUnit))
    · exact h
  have hCoeffSum : ∀ f, ∑ ψ ∈ c.use f, (z' (.inr (.inr (.inr (f, ψ, false))))).coeff 0 ^ p ^ (n - 1) *
      ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) zPoint (R f ψ) = (invElt ^ ((10 * k ^ 3 - c.E) * i) *
        σ (H.y f * aeval c.z (c.Λ f))).coeff 0 ^ p ^ (n - 1) * ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) zPoint P := by
    intro f
    have hsplit : ∀ ψ ∈ c.use f, (z' (.inr (.inr (.inr (f, ψ, false))))).coeff 0 ^ p ^ (n - 1) =
        (invElt ^ ((10 * k ^ 3 - c.E - c.lam f) * i) * σ (H.y f)).coeff 0 ^ p ^ (n - 1) *
          ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) zPoint (frobeniusSymbol p n (c.μ f ψ)) := by
      intro ψ hψ
      rw [hEvalMu f ψ hψ, ← mul_pow, ← WittVector.mul_coeff_zero, hzPrimeDef, (hYSpec f ψ).1, (hYSpec f ψ).2 hψ,
        min_eq_left (c.term f ψ hψ).1.2.2.2, add_mul, pow_add, ← pow_mul, map_mul, mul_comm (c.mu f ψ) i]
      congr 2
      ring
    have heq : invElt ^ ((10 * k ^ 3 - c.E) * i) = invElt ^ ((10 * k ^ 3 - c.E - c.lam f) * i) * (invElt ^ i) ^ c.lam f := by
      rw [← pow_mul, ← pow_add, mul_comm i, ← add_mul, hSubAdd f]
    rw [Finset.sum_congr rfl fun ψ hψ => by rw [hsplit ψ hψ, mul_assoc], ← Finset.mul_sum, ← hrel f, hEvalLambda f,
      ← mul_assoc, ← mul_pow, ← WittVector.mul_coeff_zero, heq, map_mul]
    congr 3
    ring
  rw [Finset.sum_congr rfl fun f _ => hCoeffSum f, ← Finset.sum_mul] at hsum
  have hTotalCoeff : ∑ f, (invElt ^ ((10 * k ^ 3 - c.E) * i) * σ (H.y f * aeval c.z (c.Λ f))).coeff 0 ^ p ^ (n - 1) =
      ((invElt ^ ((10 * k ^ 3 - c.E) * i) * σ Θ).coeff 0) ^ p ^ (n - 1) := by
    rw [hΘ, map_sum, Finset.mul_sum]
    rw [show ((∑ f, invElt ^ ((10 * k ^ 3 - c.E) * i) * σ (H.y f * aeval c.z (c.Λ f))).coeff 0) =
      ∑ f, (invElt ^ ((10 * k ^ 3 - c.E) * i) * σ (H.y f * aeval c.z (c.Λ f))).coeff 0 from
        map_sum (WittVector.constantCoeff (p := p) (R := PrimeCoordinates.PrimeFieldClosure p)) _ _]
    rw [sum_pow_char_pow]
  rw [hTotalCoeff] at hsum
  rcases mul_eq_zero.mp hsum with h | h
  · exact absurd h (pow_ne_zero _ (ArithmeticCore.NumberFields.CoordDual.FrobeniusPowerNonvanishing.coeff_zero_ne_zero_of_isUnit2 ((hInvUnit.pow _).mul hSigmaThetaUnit)))
  · exact h

end ArithmeticCore.Flat
