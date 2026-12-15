/- Reading edition
Proves multiplicativity of point valuations and place norms on powers and inverses,
together with a logarithmic inequality. Uses these to establish the height comparison
input for germs.
-/

import P.Arithmetic.L.LocalJacobianHeightTransferBounds
import P.Vojta.E.EndpointWeightAndGermBasicsPart2

noncomputable section
namespace ArithmeticCore.ExplicitTowerBounds
open StatementData NumberField Module ArithmeticCore.V ArithmeticCore.V.AtlasAssembly ArithmeticCore.Complete2

namespace HeightComparisonInput

theorem val_pow2 {K F : Type} [Field K] [Field F] (z : ArithmeticCore.V.RationalPoint2 K F) {x : K} (hx : x ∈ z.A) (n : ℕ) :
    z.val (x ^ n) = z.val x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, AtlasAssembly.val_one2]
  | succ n ih => rw [pow_succ, pow_succ, AtlasAssembly.mem_and_val_mul z (pow_mem hx n) hx, ih]

theorem val_inv18 {K F : Type} [Field K] [Field F] (z : ArithmeticCore.V.RationalPoint2 K F) {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A)
    (h0 : x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ := by
  have h := AtlasAssembly.mem_and_val_mul z hx hx'
  rw [mul_inv_cancel₀ h0, AtlasAssembly.val_one2] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

section Norms
variable (hPL : ProductFormulaProperties) {F : Type} [Field F] [NumberField F] (w : IndexSet F)
include hPL

theorem norm_one2 : w.norm 1 = 1 := by
  obtain ⟨hm, -⟩ := hPL F
  have h := (hm w 1 1).1
  have h0 : w.norm 1 ≠ 0 := fun h0 => one_ne_zero ((hm w 1 1).2.2.2.1.mp h0)
  rw [mul_one] at h
  exact mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)

theorem norm_pow_eq_norm_list_sum (x : F) (n : ℕ) : w.norm (x ^ n) = w.norm x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, norm_one2 hPL]
  | succ n ih => rw [pow_succ, pow_succ, ((hPL F).1 w _ _).1, ih]

theorem nonUnitLogNorm_le {ι : Type} (x : ι → F) : nonUnitLogNorm w x ≤ w.logNorm2 := by
  unfold nonUnitLogNorm
  split_ifs
  · exact le_rfl
  · exact ((hPL F).2.1 w 1 1).2.2.1

end Norms

theorem neg_log_le_of_one_le_mul {A j J hi H B : ℝ} {num den : ℕ} (hA : 0 < A) (hj : 0 < j) (hIndexJ : 0 ≤ J)
    (hhi : 0 ≤ hi) (hH : hi ≤ H) (hB : 1 ≤ B) (hden : 1 ≤ den)
    (h : 1 ≤ B * ((A * j⁻¹) ^ den * hi ^ num * J ^ den)) :
    -Real.log A - (num / den : ℝ) * Real.log H + Real.log j ≤ Real.log J + Real.log B := by
  have hB0 : 0 < B := by linarith
  have hProdPos : 0 < (A * j⁻¹) ^ den * hi ^ num * J ^ den := by
    by_contra hle
    have := not_lt.mp hle
    nlinarith
  have hJPos13 : 0 < J := by
    rcases hIndexJ.lt_or_eq with h' | h'
    · exact h'
    · rw [← h', zero_pow (by omega), mul_zero] at hProdPos
      exact absurd hProdPos (lt_irrefl 0)
  have hHiPowPos : 0 < hi ^ num := by
    rcases (pow_nonneg hhi num).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', mul_zero, zero_mul] at hProdPos
      exact absurd hProdPos (lt_irrefl 0)
  have hji : 0 < j⁻¹ := inv_pos.2 hj
  have hLogLe := Real.log_le_log one_pos h
  rw [Real.log_one, Real.log_mul hB0.ne' hProdPos.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) hHiPowPos.ne', Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_mul hA.ne' hji.ne', Real.log_inv] at hLogLe
  have hnum : (num : ℝ) * Real.log hi ≤ num * Real.log H := by
    rcases Nat.eq_zero_or_pos num with h0 | h0
    · simp [h0]
    · have hHiPos : 0 < hi := by
        rcases hhi.lt_or_eq with h' | h'
        · exact h'
        · rw [← h', zero_pow h0.ne'] at hHiPowPos
          exact absurd hHiPowPos (lt_irrefl 0)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hHiPos hH) (Nat.cast_nonneg _)
  have hd : (1 : ℝ) ≤ den := by exact_mod_cast hden
  have hDenPos : (0 : ℝ) < den := by linarith
  have hLogBNonneg : 0 ≤ Real.log B := Real.log_nonneg hB
  have hLogBLe : Real.log B ≤ den * Real.log B := by nlinarith
  have expand : (Real.log J + Real.log B - (-Real.log A - (num / den : ℝ) * Real.log H + Real.log j)) * den =
      den * Real.log J + den * Real.log B + den * Real.log A + num * Real.log H - den * Real.log j := by
    field_simp
    ring
  have hScaledNonneg : 0 ≤ (Real.log J + Real.log B - (-Real.log A - (num / den : ℝ) * Real.log H + Real.log j)) * den := by
    rw [expand]
    nlinarith
  have := (mul_nonneg_iff_of_pos_right hDenPos).1 hScaledNonneg
  linarith

end HeightComparisonInput

open HeightComparisonInput in
theorem height_comparison_proof : HeightComparisonInput := by
  intro hPL hSizeAux hPLe F _ _ 𝒢 a L s r Φ t φ κ c h j w N hStageBound hfin hcard hreg ht hφ hκ hCoeffSucc hMainStep hw
  classical
  obtain ⟨hm, hNormProp, -⟩ := hPL F
  have hpos : ∀ x : F, x ≠ 0 → 0 < w.norm x := fun x hx =>
    lt_of_le_of_ne (hm w x x).2.2.1 (Ne.symm fun h0 => hx ((hm w x x).2.2.2.1.mp h0))
  have hSimplexInv : ∀ f, 𝒢.weightedSimplex 2 L f → (f ≠ 0 → 𝒢.z.val f ≠ 0) ∧ 𝒢.weightedSimplex 2 (L + 1) f⁻¹ := fun f hf =>
    (hSizeAux F 𝒢 a 2 L).2.2.2.2.1 f hStageBound hf
  obtain ⟨⟨l₀, hl₀⟩, hMaxAt⟩ := hMainStep
  have : Nonempty (Fin r) := ⟨l₀⟩
  obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun l => w.norm (𝒢.z.val (j l)))
    ⟨l₀, Finset.mem_univ _⟩
  have hNormPos : 0 < w.norm (𝒢.z.val (j l₀)) := hpos _ ((hSimplexInv _ (hreg _ (hCoeffSucc l₀).2)).1 hl₀)
  have hjl : j l ≠ 0 := by
    intro h0
    have := hl l₀ (Finset.mem_univ _)
    rw [h0, AtlasAssembly.val_zero2, ((hm w 0 0).2.2.2.1).mpr rfl] at this
    linarith
  have hSupEq : (⨆ l', w.norm (𝒢.z.val (j l'))) = w.norm (𝒢.z.val (j l)) :=
    le_antisymm (ciSup_le fun l' => hl l' (Finset.mem_univ _))
      (le_ciSup (f := fun l' => w.norm (𝒢.z.val (j l'))) (Set.finite_range _).bddAbove l)
  let β := {x : 𝒢.K // x ∈ Φ ∧ ∃ (u : Fin 𝒢.s → 𝒢.K) (i : Fin r),
    x = (κ / (φ * j l)) ^ c.den * h i ^ c.num * logJacobianDet 𝒢.D u ^ c.den ∧ (∀ e, u e ∈ Φ) ∧ logJacobianDet 𝒢.D u ∈ Φ}
  haveI := hfin.to_subtype
  have hinj : Function.Injective fun x : β => (⟨x.1, x.2.1⟩ : Φ) := by
    intro x y hxy
    apply Subtype.ext
    have := congrArg (fun p : Φ => (p : 𝒢.K)) hxy
    simpa using this
  haveI : Finite β := Finite.of_injective _ hinj
  letI : Fintype β := Fintype.ofFinite β
  have hβ : Fintype.card β ≤ Φ.ncard := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective _ hinj
  obtain ⟨⟨bv, hBounded, u, i, rfl, hUSpec17, hPhiEq⟩, hBaseNe, hle⟩ := hPLe F (Fin s) β 𝒢 a L t (fun x : β => x.1) hStageBound
    (by rw [Fintype.card_fin]; omega) (fun i => hreg _ (ht i)) (fun x => hreg _ x.2.1)
    (fun O hO => by
      obtain ⟨u, i, hu, hIndexJ, hb, hNormLe⟩ := hMaxAt l hjl O hO
      exact ⟨⟨_, hb, u, i, rfl, hu, hIndexJ⟩, hNormLe⟩) w N hw
  have hden := c.den_pos
  have hJPos13 : logJacobianDet 𝒢.D u ≠ 0 := fun h0 => hBaseNe (by simp only; rw [h0, zero_pow hden.ne', mul_zero])
  have hPhiNe : φ ≠ 0 := fun h0 => hBaseNe (by simp only; rw [h0, zero_mul, div_zero, zero_pow hden.ne', zero_mul, zero_mul])
  have hKappaNe : κ ≠ 0 := fun h0 => hBaseNe (by simp only; rw [h0, zero_div, zero_pow hden.ne', zero_mul, zero_mul])
  have hA : ∀ f ∈ Φ, f ∈ 𝒢.z.A := fun f hf => (hreg f hf).1
  have hPhiInvMem : φ⁻¹ ∈ 𝒢.z.A := ((hSimplexInv φ (hreg φ hφ)).2).1
  have hji : (j l)⁻¹ ∈ 𝒢.z.A := ((hSimplexInv _ (hreg _ (hCoeffSucc l).2)).2).1
  have hKappaA := hA κ hκ
  have hφA := hA φ hφ
  have hJlA := hA _ (hCoeffSucc l).2
  have hJiA := hA _ (hCoeffSucc i).1
  have hFormA := hA _ hPhiEq
  have hq : κ / (φ * j l) = κ * φ⁻¹ * (j l)⁻¹ := by rw [div_eq_mul_inv, mul_inv, ← mul_assoc]
  have hQuotMem : κ * φ⁻¹ * (j l)⁻¹ ∈ 𝒢.z.A := mul_mem (mul_mem hKappaA hPhiInvMem) hji
  have hbv : 𝒢.z.val ((κ / (φ * j l)) ^ c.den * h i ^ c.num * logJacobianDet 𝒢.D u ^ c.den) =
      (𝒢.z.val κ / 𝒢.z.val φ * (𝒢.z.val (j l))⁻¹) ^ c.den * 𝒢.z.val (h i) ^ c.num *
        𝒢.z.val (logJacobianDet 𝒢.D u) ^ c.den := by
    rw [hq, AtlasAssembly.mem_and_val_mul _ (mul_mem (pow_mem hQuotMem _) (pow_mem hJiA _)) (pow_mem hFormA _),
      AtlasAssembly.mem_and_val_mul _ (pow_mem hQuotMem _) (pow_mem hJiA _), HeightComparisonInput.val_pow2 _ hQuotMem,
      HeightComparisonInput.val_pow2 _ hJiA, HeightComparisonInput.val_pow2 _ hFormA,
      AtlasAssembly.mem_and_val_mul _ (mul_mem hKappaA hPhiInvMem) hji, AtlasAssembly.mem_and_val_mul _ hKappaA hPhiInvMem,
      HeightComparisonInput.val_inv18 _ hφA hPhiInvMem hPhiNe, HeightComparisonInput.val_inv18 _ hJlA hji hjl, div_eq_mul_inv]
  have hNormEq : w.norm (𝒢.z.val ((κ / (φ * j l)) ^ c.den * h i ^ c.num * logJacobianDet 𝒢.D u ^ c.den)) =
      (w.norm (𝒢.z.val κ / 𝒢.z.val φ) * (w.norm (𝒢.z.val (j l)))⁻¹) ^ c.den * w.norm (𝒢.z.val (h i)) ^ c.num *
        w.norm (𝒢.z.val (logJacobianDet 𝒢.D u)) ^ c.den := by
    rw [hbv, (hm w _ _).1, (hm w _ _).1, HeightComparisonInput.norm_pow_eq_norm_list_sum hPL, HeightComparisonInput.norm_pow_eq_norm_list_sum hPL,
      HeightComparisonInput.norm_pow_eq_norm_list_sum hPL, (hm w _ _).1,
      (hm w (𝒢.z.val (j l)) (𝒢.z.val (j l))).2.1]
  have hle' := hle
  simp only at hle'
  rw [hNormEq] at hle'
  have hKappaNorm := (hSimplexInv κ (hreg κ hκ)).1 hKappaNe
  have hPhiNorm := (hSimplexInv φ (hreg φ hφ)).1 hPhiNe
  have hJlNorm := (hSimplexInv _ (hreg _ (hCoeffSucc l).2)).1 hjl
  have hH : w.norm (𝒢.z.val (h i)) ≤ ⨆ i', w.norm (𝒢.z.val (h i')) :=
    le_ciSup (f := fun i' => w.norm (𝒢.z.val (h i'))) (Set.finite_range _).bddAbove i
  have key := HeightComparisonInput.neg_log_le_of_one_le_mul (hpos _ (div_ne_zero hKappaNorm hPhiNorm)) (hpos _ hJlNorm) (hm w _ 0).2.2.1 (hm w _ 0).2.2.1 hH
    (hNormProp w _ 1).1 hden hle'
  have hch := HeightComparisonInput.nonUnitLogNorm_le hPL w (𝒢.z.val ∘ u)
  refine ⟨u, hUSpec17, hJPos13, ?_⟩
  rw [hSupEq, NNRat.cast_def]
  linarith

end ArithmeticCore.ExplicitTowerBounds
