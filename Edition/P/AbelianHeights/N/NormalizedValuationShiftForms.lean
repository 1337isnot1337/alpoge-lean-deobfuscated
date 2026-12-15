/- Reading edition
Develops orders at finite places and their behaviour under extensions, then shows
rescaling a top form by a nonzero scalar shifts its logarithmic norm set and infimum by
the normalized logarithmic absolute value.
-/

module
public import P.AbelianHeights.H.HeightAndThetaIdealStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField IsDedekindDomain Module

section FieldScaling

variable {L : Type} [Field L] [NumberField L]

private theorem place_order_mul2 (w : HeightOneSpectrum (𝓞 L)) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    placeOrder2 w (x * y) = placeOrder2 w x + placeOrder2 w y := by
  unfold placeOrder2
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private theorem place_order_zpow (w : HeightOneSpectrum (𝓞 L)) (x : L) (n : ℤ) :
    placeOrder2 w (x ^ n) = n * placeOrder2 w x := by
  unfold placeOrder2
  rw [map_zpow₀, WithZero.log_zpow, smul_eq_mul]
  ring

private theorem place_order_inv2 (w : HeightOneSpectrum (𝓞 L)) (x : L) :
    placeOrder2 w x⁻¹ = -placeOrder2 w x := by
  unfold placeOrder2
  rw [map_inv₀, WithZero.log_inv]

private theorem placeOrder_pos_iff (w : HeightOneSpectrum (𝓞 L)) {x : L} (hx : x ≠ 0) :
    0 < placeOrder2 w x ↔ w.valuation L x < 1 := by
  unfold placeOrder2
  rw [neg_pos, WithZero.log_lt_iff_lt_exp ((Valuation.ne_zero_iff _).2 hx), WithZero.exp_zero]

private theorem absNorm_cast_ne_zero2 (w : HeightOneSpectrum (𝓞 L)) :
    (Ideal.absNorm w.asIdeal : L) ≠ 0 :=
  Nat.cast_ne_zero.2 fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)

private theorem place_order_abs_norm_pos (w : HeightOneSpectrum (𝓞 L)) :
    0 < placeOrder2 w (Ideal.absNorm w.asIdeal : L) := by
  rw [placeOrder_pos_iff w (absNorm_cast_ne_zero2 w), ← map_natCast (algebraMap (𝓞 L) L)]
  exact (w.valuation_lt_one_iff_mem (K := L) _).2 (Ideal.absNorm_mem w.asIdeal)

variable {L' : Type} [Field L'] [NumberField L'] [Algebra L L']
  {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')}

private theorem placeOrder_pos_iff_of_above (h : IsAbovePlace2 w w') {x : L} (hx : x ≠ 0) :
    0 < placeOrder2 w' (algebraMap L L' x) ↔ 0 < placeOrder2 w x := by
  rw [placeOrder_pos_iff _ ((map_ne_zero _).2 hx), placeOrder_pos_iff _ hx, h]

private theorem placeOrder_eq_zero_of_above (h : IsAbovePlace2 w w') {x : L} (hx : x ≠ 0)
    (h0 : placeOrder2 w x = 0) : placeOrder2 w' (algebraMap L L' x) = 0 := by
  rcases lt_trichotomy (placeOrder2 w' (algebraMap L L' x)) 0 with hlt | heq | hgt
  · have hinv : 0 < placeOrder2 w' (algebraMap L L' x⁻¹) := by
      rw [map_inv₀, place_order_inv2]
      omega
    rw [placeOrder_pos_iff_of_above h (inv_ne_zero hx), place_order_inv2] at hinv
    omega
  · exact heq
  · rw [placeOrder_pos_iff_of_above h hx] at hgt
    omega

private theorem placeOrder_ratio_eq (h : IsAbovePlace2 w w') {x N : L} (hx : x ≠ 0)
    (hN : N ≠ 0) :
    placeOrder2 w' (algebraMap L L' x) * placeOrder2 w N =
      placeOrder2 w x * placeOrder2 w' (algebraMap L L' N) := by
  have hx' : algebraMap L L' x ≠ 0 := (map_ne_zero _).2 hx
  have hN' : algebraMap L L' N ≠ 0 := (map_ne_zero _).2 hN
  have hy : x ^ placeOrder2 w N * N ^ (-placeOrder2 w x) ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ hx) (zpow_ne_zero _ hN)
  have h0 : placeOrder2 w (x ^ placeOrder2 w N * N ^ (-placeOrder2 w x)) = 0 := by
    rw [place_order_mul2 w (zpow_ne_zero _ hx) (zpow_ne_zero _ hN), place_order_zpow, place_order_zpow]
    ring
  have h1 := placeOrder_eq_zero_of_above (L' := L') h hy h0
  rw [map_mul, map_zpow₀, map_zpow₀, place_order_mul2 w' (zpow_ne_zero _ hx') (zpow_ne_zero _ hN'),
    place_order_zpow, place_order_zpow] at h1
  linear_combination h1

private theorem normalizedLogAbs_mul {x y : L'} (hx : x ≠ 0) (hy : y ≠ 0) :
    normalizedLogAbs2 w w' (x * y) = normalizedLogAbs2 w w' x + normalizedLogAbs2 w w' y := by
  unfold normalizedLogAbs2
  rw [place_order_mul2 w' hx hy]
  push_cast
  ring

private theorem normalized_log_abs_algebra_map (h : IsAbovePlace2 w w') {c : L} (hc : c ≠ 0) :
    normalizedLogAbs2 w w' (algebraMap L L' c) =
      -((placeOrder2 w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal)) := by
  have hN := absNorm_cast_ne_zero2 w
  have hPlaceOrderPos : 0 < placeOrder2 w' (algebraMap L L' (Ideal.absNorm w.asIdeal : L)) :=
    (placeOrder_pos_iff_of_above h hN).2 (place_order_abs_norm_pos w)
  have key : (placeOrder2 w' (algebraMap L L' c) : ℝ) * placeOrder2 w (Ideal.absNorm w.asIdeal : L) =
      placeOrder2 w c * placeOrder2 w' (algebraMap L L' (Ideal.absNorm w.asIdeal : L)) := by
    exact_mod_cast placeOrder_ratio_eq h hc hN
  have hPlaceOrderNe : (placeOrder2 w' (algebraMap L L' (Ideal.absNorm w.asIdeal : L)) : ℝ) ≠ 0 := by
    exact_mod_cast hPlaceOrderPos.ne'
  unfold normalizedLogAbs2
  rw [key, mul_div_assoc, div_self hPlaceOrderNe, mul_one, neg_mul]

end FieldScaling

private theorem inLogLattice_smul_iff {g : ℕ} {L' K' : Type} [Field L'] [Field K'] [Algebra L' K']
    (O : ValuationSubring K') {b : K'} (hb : b ≠ 0) (x : K') (ω : ⋀[K']^g Ω[K'⁄L']) :
    InLogLattice2 O x (b • ω) ↔ InLogLattice2 O (x * b⁻¹) ω := by
  constructor
  · rintro ⟨n, a, u, ha, hω⟩
    refine ⟨n, a, u, ha, ?_⟩
    calc ω = b⁻¹ • (b • ω) := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
      _ = _ := by rw [hω, smul_smul, mul_comm]
  · rintro ⟨n, a, u, ha, hω⟩
    refine ⟨n, a, u, ha, ?_⟩
    rw [hω, smul_smul, mul_comm x, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]

private theorem logNormSet_smul (hF : formInSmul) {g : ℕ} {L K : Type} [Field L] [NumberField L]
    [Field K] [Algebra L K] (m : ImportedTopFormModel L K g) {c : L} (hc : c ≠ 0)
    (w : HeightOneSpectrum (𝓞 L)) {L' K' : Type} [Field L'] [NumberField L'] [Algebra L L']
    [Field K'] [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K']
    [IsScalarTower L K K'] (w' : HeightOneSpectrum (𝓞 L')) (O : ValuationSubring K') :
    (m.smul c hc).logNormSet2 w w' O =
      (fun t => t + normalizedLogAbs2 w w' (algebraMap L L' c)) '' m.logNormSet2 w w' O := by
  have hFApplied := hF g L K m c hc L' K'
  have ha : algebraMap L L' c ≠ 0 := (map_ne_zero _).2 hc
  have hb : algebraMap L K' c = algebraMap L' K' (algebraMap L L' c) :=
    IsScalarTower.algebraMap_apply L L' K' c
  have hAlgMapNe : algebraMap L' K' (algebraMap L L' c) ≠ 0 := (map_ne_zero _).2 ha
  ext t
  simp only [ImportedTopFormModel.logNormSet2, Set.mem_ofPred_eq, Set.mem_image]
  rw [hFApplied, hb]
  constructor
  · rintro ⟨c', hc', hCMem7, rfl⟩
    have hScaledNe : c' * (algebraMap L L' c)⁻¹ ≠ 0 := mul_ne_zero hc' (inv_ne_zero ha)
    refine ⟨normalizedLogAbs2 w w' (c' * (algebraMap L L' c)⁻¹), ⟨_, hScaledNe, ?_, rfl⟩, ?_⟩
    · rw [inLogLattice_smul_iff O hAlgMapNe] at hCMem7
      rwa [map_mul, map_inv₀]
    · rw [← normalizedLogAbs_mul hScaledNe ha, inv_mul_cancel_right₀ ha]
  · rintro ⟨s, ⟨c'', hScaledNe, hCMem7, rfl⟩, rfl⟩
    refine ⟨c'' * algebraMap L L' c, mul_ne_zero hScaledNe ha, ?_, (normalizedLogAbs_mul hScaledNe ha).symm⟩
    rw [inLogLattice_smul_iff O hAlgMapNe, map_mul, mul_inv_cancel_right₀ hAlgMapNe]
    exact hCMem7

private def addRealOrderIso (r : ℝ) : EReal ≃o EReal where
  toFun x := x + r
  invFun x := x - r
  left_inv _ := EReal.add_sub_cancel_right
  right_inv _ := EReal.sub_add_cancel
  map_rel_iff' := (EReal.addLECancellable_coe r).add_le_add_iff_right

private theorem addRealOrderIso_apply (r : ℝ) (x : EReal) : addRealOrderIso r x = x + r := rfl

theorem log_norm_inf_smul_shift : finLogNormSmulOfFormIn := by
  intro hF g L K _ _ _ _ m c hc w
  rw [← addRealOrderIso_apply]
  unfold ImportedTopFormModel.finLogNorm2
  simp only [OrderIso.map_iInf, OrderIso.map_iSup]
  refine iInf_congr fun L' => iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun _ =>
    iInf_congr fun K' => iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun _ =>
    iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun w' =>
    iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun hw => iSup_congr fun O =>
    iSup_congr fun _ => iSup_congr fun _ => ?_
  rw [logNormSet_smul hF m hc w w' O, normalized_log_abs_algebra_map hw hc, OrderIso.map_sInf,
    ← sInf_image, Set.image_image, Set.image_image]
  congr 1

end ArithmeticCore.AbelianHeights2
