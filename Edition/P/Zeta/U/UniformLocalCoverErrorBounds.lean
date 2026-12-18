/- Reading edition
Bounds the local mesh error by a constant times the inverse twenty-seventh power of x
for large x, then combines it with a scaled product estimate to obtain the local cover
error bound with an inverse eighth power. The names windowProfileFamily2, bound5,
Support2 and index7 are archive names. Their roles come from the setup types.
-/

module
public import P.Zeta.R.RefinedSetupPiecesAndOutputs

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.LocalCoverErrorBounds.MeshErrorEstimates

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


theorem eventually_local_mesh_error_le : ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ x₀ : ℝ, ∀ (windowProfileFamily2 bound5 upperExponent c : ℕ) (B : ℝ)
    (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
    ∀ p : R.supp,
      (R.L' p).index7 * (R.L' p).g.η + (⌈Support2.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).bandWidth + 2 * (R.L' p).g.η) ≤
        8 * Support2.x ^ (-27 : ℝ) := by
  intro β₀ A a K₀ Q cH
  have hlo : (fun x : ℝ => (3 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| +
      |40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))|) * Real.log x + 3)
      =o[Filter.atTop] id :=
    (Real.isLittleO_log_id_atTop.const_mul_left _).add (Asymptotics.isLittleO_const_id_atTop _)
  have hEventuallyBound : ∀ᶠ x : ℝ in Filter.atTop, Real.exp 2 ≤ x ∧
      (3 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| +
        |40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))|) * Real.log x + 3 ≤ x := by
    filter_upwards [hlo.bound one_pos, Filter.eventually_ge_atTop (Real.exp 2)] with x hx hx2
    refine ⟨hx2, ?_⟩
    have hx0 : 0 ≤ x := (Real.exp_pos 2).le.trans hx2
    simp only [Real.norm_eq_abs, id, one_mul, abs_of_nonneg hx0] at hx
    exact (le_abs_self _).trans hx
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp hEventuallyBound
  refine ⟨x₀, ?_⟩
  intro windowProfileFamily2 bound5 upperExponent c B Support2 R hx
  obtain ⟨hxe, hxl⟩ := hx₀ _ hx
  have hx3 : 3 ≤ Support2.x := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hx1 : 1 ≤ Support2.x := by linarith
  have hxpos : 0 < Support2.x := by linarith
  have hTwoLeLogX2 : 2 ≤ Real.log Support2.x := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hxe
  have ha := R.ha0_2
  have hOneLeCH2 : (1 : ℝ) ≤ cH := by exact_mod_cast R.hOneLeCH
  set qExponent : ℝ := (a + 12) * (cH : ℝ) + 10 * (a + 8) with hCBound3
  set zExponent : ℝ := 40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31)) with hDz
  have hAbsZExpLogXNonneg : 0 ≤ |zExponent| * Real.log Support2.x := mul_nonneg (abs_nonneg _) (by linarith)
  have hAbsQExpLogXNonneg : 0 ≤ |qExponent| * Real.log Support2.x := mul_nonneg (abs_nonneg _) (by linarith)
  have hLogSumLeX : 3 * (|qExponent| * Real.log Support2.x) + |zExponent| * Real.log Support2.x + 3 ≤ Support2.x := by
    have e : (3 * |qExponent| + |zExponent|) * Real.log Support2.x = 3 * (|qExponent| * Real.log Support2.x) + |zExponent| * Real.log Support2.x := by ring
    linarith
  intro p
  have hNOneEqCeil : (R.L' p).N₁ = ⌈Support2.x ^ (2 * (a + 30))⌉₊ := R.hPlanNOneEq p.1 p.2
  have hMOneCeil : (R.L' p).m₁ = ⌈Real.log (p.1.1.P : ℕ) * Support2.x ^ (a + 30)⌉₊ := R.hPlanMOneEq p.1 p.2
  have hProductEqLogP : ((R.L' p).N₁ : ℝ) * (R.L' p).m₁ * (R.L' p).g.η = Real.log ((p.1.1.P : ℕ) : ℝ) :=
    (R.L' p).clippedFloor
  have hKEqNOneMul : (R.L' p).g.K = (R.L' p).N₁ * (R.L' p).index7 := (R.L' p).primeField
  have hExpKEtaLeZ : Real.exp ((R.L' p).g.K * (R.L' p).g.η) ≤ R.Z := (R.L' p).scaled_bound_le
  have hOffsetEq : (R.L' p).bandWidth = (((R.L' p).N₁ : ℝ) - 1) * (R.L' p).g.η := rfl
  have hNPow : (2 : ℝ) ≤ (R.L' p).N₁ := by exact_mod_cast (R.L' p).hFiberCondition
  have hOneLeMOne : (1 : ℝ) ≤ (R.L' p).m₁ := by exact_mod_cast (R.L' p).hFiberBound2
  set n1 : ℝ := ((R.L' p).N₁ : ℝ) with hn1
  set m1 : ℝ := ((R.L' p).m₁ : ℝ) with hm1
  set kPrime : ℝ := ((R.L' p).index7 : ℝ) with hkp
  set η : ℝ := (R.L' p).g.η with hEtaDef
  set t : ℝ := Support2.x ^ (a + 30) with ht
  have hLogPos3 : 0 < Real.log ((p.1.1.P : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast p.1.1.P.2.one_lt)
  have hEtaPos2 : 0 < η := by
    have h0 : 0 < n1 * m1 * η := hProductEqLogP ▸ hLogPos3
    exact pos_of_mul_pos_right h0 (by positivity)
  have hLogMulLe : Real.log ((p.1.1.P : ℕ) : ℝ) * t ≤ m1 := by rw [hm1, hMOneCeil]; exact Nat.le_ceil _
  have hProdLeOne : n1 * η * t ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hLogMulLe (by positivity : (0 : ℝ) ≤ n1 * η)
    have e1 : n1 * η * (Real.log ((p.1.1.P : ℕ) : ℝ) * t) = n1 * η * t * Real.log ((p.1.1.P : ℕ) : ℝ) := by ring
    have e2 : n1 * η * m1 = 1 * Real.log ((p.1.1.P : ℕ) : ℝ) := by rw [← hProductEqLogP]; ring
    rw [e1, e2] at h
    exact le_of_mul_le_mul_right h hLogPos3
  have hXPowSixtyLeNOne : Support2.x ^ (60 : ℕ) ≤ n1 := by
    have h1 : Support2.x ^ ((60 : ℕ) : ℝ) ≤ Support2.x ^ (2 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
    rw [Real.rpow_natCast] at h1
    rw [hn1, hNOneEqCeil]
    exact h1.trans (Nat.le_ceil _)
  have hKPrimeEtaNOneLeLogZ : kPrime * η * n1 ≤ Real.log R.Z := by
    have hK : ((R.L' p).g.K : ℝ) = n1 * kPrime := by rw [hKEqNOneMul]; push_cast; rfl
    have h := Real.log_le_log (Real.exp_pos _) hExpKEtaLeZ
    rw [Real.log_exp, hK] at h
    linarith
  have hZPos : 0 < R.Z := by linarith [R.hundred_le]
  have hLogZLeAbsExpLogX : Real.log R.Z ≤ |zExponent| * Real.log Support2.x := by
    have h := Real.log_le_log hZPos R.hZLe9
    rw [Real.log_rpow hxpos] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  have hXPowPos2 : (0 : ℝ) < Support2.x ^ (27 : ℕ) := by positivity
  have hNOnePos : 0 < n1 := by linarith
  have hXMulPowLePowSixty : Support2.x * Support2.x ^ (27 : ℕ) ≤ Support2.x ^ (60 : ℕ) := by
    rw [← pow_succ']; exact pow_le_pow_right₀ hx1 (by norm_num)
  have hA : kPrime * η * Support2.x ^ (27 : ℕ) ≤ 1 := by
    have h1 : kPrime * η * n1 ≤ Support2.x := by linarith
    have h2 : kPrime * η * n1 * Support2.x ^ (27 : ℕ) ≤ 1 * n1 := by
      linarith [mul_le_mul_of_nonneg_right h1 hXPowPos2.le]
    have h3 : kPrime * η * Support2.x ^ (27 : ℕ) * n1 ≤ 1 * n1 := by linarith [h2]
    exact le_of_mul_le_mul_right h3 hNOnePos
  have hu1 : 1 ≤ Support2.x ^ (a + 3) := Real.one_le_rpow hx1 (by linarith)
  have hCeilXPowLeTwice : (⌈Support2.x ^ (a + 3)⌉₊ : ℝ) ≤ 2 * Support2.x ^ (a + 3) := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ Support2.x ^ (a + 3))
    linarith
  have hut : Support2.x ^ (a + 3) * Support2.x ^ (27 : ℕ) = t := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_add hxpos]; congr 1; push_cast; ring
  have hlen : (R.L' p).bandWidth + 2 * η ≤ 2 * (n1 * η) := by
    rw [hOffsetEq]
    have e : (n1 - 1) * η = n1 * η - η := by ring
    have := le_mul_of_one_le_left hEtaPos2.le (by linarith : (1 : ℝ) ≤ n1)
    linarith
  have hB : (⌈Support2.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).bandWidth + 2 * η) * Support2.x ^ (27 : ℕ) ≤ 4 := by
    have hOffsetAddTwoEtaNonneg : 0 ≤ (R.L' p).bandWidth + 2 * η := by
      rw [hOffsetEq]
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ n1 - 1) hEtaPos2.le
      linarith
    calc (⌈Support2.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).bandWidth + 2 * η) * Support2.x ^ (27 : ℕ)
        ≤ (2 * Support2.x ^ (a + 3)) * (2 * (n1 * η)) * Support2.x ^ (27 : ℕ) := by gcongr
      _ = 4 * (n1 * η * (Support2.x ^ (a + 3) * Support2.x ^ (27 : ℕ))) := by ring
      _ = 4 * (n1 * η * t) := by rw [hut]
      _ ≤ 4 := by linarith
  have hrhs : 8 * Support2.x ^ (-27 : ℝ) = 8 / Support2.x ^ (27 : ℕ) := by
    rw [Real.rpow_neg hxpos.le, ← Real.rpow_natCast]; push_cast; ring
  rw [hrhs, le_div_iff₀ hXPowPos2]
  have e : (kPrime * η + (⌈Support2.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).bandWidth + 2 * η)) * Support2.x ^ (27 : ℕ) =
      kPrime * η * Support2.x ^ (27 : ℕ) + (⌈Support2.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).bandWidth + 2 * η) * Support2.x ^ (27 : ℕ) := by ring
  rw [e]
  linarith


theorem scaled_product_le_error_budget {x G scaleFactor I P errorTerm r n : ℝ} (hx : 1 ≤ x) (hGNonneg : 0 ≤ G) (hG : 320 * G ≤ x) (hScaleFactorNonneg : 0 ≤ scaleFactor)
    (hI : 1 ≤ I) (hP0 : 0 < P) (hP : P ≤ 2 * I * x) (hExprNonneg : 0 ≤ errorTerm) (hErrorBound : errorTerm ≤ 10 * x ^ (-27 : ℝ))
    (hr0 : 0 ≤ r) (hr : r ≤ 2 * x ^ 2) (hnNonneg : 0 ≤ n) (hn : n ≤ 2 * x) :
    G * (r * n * scaleFactor * errorTerm) ≤ I * scaleFactor * x ^ (-8 : ℝ) / (4 * P) := by
  have hx0 : 0 < x := by linarith
  have hu0 : 0 < x ^ (-27 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hNegPowerSplit : x ^ (-8 : ℝ) = x ^ (-27 : ℝ) * x ^ 19 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx0]; norm_num
  have hx2 : 0 ≤ 2 * x ^ 2 := by positivity
  have h1 : r * n ≤ (2 * x ^ 2) * (2 * x) := mul_le_mul hr hn hnNonneg hx2
  have h2 : r * n * scaleFactor ≤ (2 * x ^ 2) * (2 * x) * scaleFactor := mul_le_mul_of_nonneg_right h1 hScaleFactorNonneg
  have h3 : r * n * scaleFactor * errorTerm ≤ (2 * x ^ 2) * (2 * x) * scaleFactor * (10 * x ^ (-27 : ℝ)) :=
    mul_le_mul h2 hErrorBound hExprNonneg (mul_nonneg (mul_nonneg hx2 (by linarith)) hScaleFactorNonneg)
  have h4 : G * (r * n * scaleFactor * errorTerm) ≤ G * ((2 * x ^ 2) * (2 * x) * scaleFactor * (10 * x ^ (-27 : ℝ))) :=
    mul_le_mul_of_nonneg_left h3 hGNonneg
  have hI0 : 0 < I := by linarith
  have hnum : 0 ≤ I * scaleFactor * x ^ (-8 : ℝ) := by
    rw [hNegPowerSplit]; exact mul_nonneg (mul_nonneg hI0.le hScaleFactorNonneg) (mul_nonneg hu0.le (pow_nonneg hx0.le _))
  have h5 : I * scaleFactor * x ^ (-8 : ℝ) / (8 * I * x) ≤ I * scaleFactor * x ^ (-8 : ℝ) / (4 * P) :=
    div_le_div_of_nonneg_left hnum (by linarith) (by linarith)
  have hQuotientEq : I * scaleFactor * x ^ (-8 : ℝ) / (8 * I * x) = scaleFactor * x ^ (-27 : ℝ) * x ^ 18 / 8 := by
    rw [hNegPowerSplit]
    field_simp
  have h7 : 320 * G * x ^ 3 ≤ x ^ 18 := by
    have hXLePowFifteen : x ≤ x ^ 15 := le_self_pow₀ hx (by norm_num)
    calc 320 * G * x ^ 3 ≤ x * x ^ 3 := mul_le_mul_of_nonneg_right hG (by positivity)
      _ ≤ x ^ 15 * x ^ 3 := mul_le_mul_of_nonneg_right hXLePowFifteen (by positivity)
      _ = x ^ 18 := by ring
  have hCoeffNegPowNonneg : 0 ≤ scaleFactor * x ^ (-27 : ℝ) := mul_nonneg hScaleFactorNonneg hu0.le
  have hScaledBound := mul_le_mul_of_nonneg_left h7 hCoeffNegPowNonneg
  have hGProductBound : G * ((2 * x ^ 2) * (2 * x) * scaleFactor * (10 * x ^ (-27 : ℝ))) ≤ scaleFactor * x ^ (-27 : ℝ) * x ^ 18 / 8 := by
    nlinarith [hScaledBound]
  linarith

end ZetaTheory.LocalCoverErrorBounds.MeshErrorEstimates

namespace ZetaTheory.LocalCoverErrorBounds

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem eventually_local_cover_error_le :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily2 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
    ∀ p ∈ R.attachedSuppAtQ,
      (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((R.r' : ℝ) * Support2.sc.n * Support2.a₀ *
          (2 * ((R.L' p).N₁ * (R.L' p).g.η) * Real.log Support2.x + (⌈Support2.x ^ (a + 3)⌉₊ : ℝ) * (R.L' p).bandWidth +
            (R.L' p).index7 * (R.L' p).g.η)) ≤
        Support2.I * Support2.a₀ * Support2.x ^ (-8 : ℝ) / (4 * (Fintype.card R.ComponentIndex2 : ℝ)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨x₁, hx₁⟩ := MeshErrorEstimates.eventually_local_mesh_error_le (L := L) β₀ A a K₀ Q cH
  refine ⟨0, fun bound5 _ windowProfileFamily2 upperExponent c B => ?_⟩
  have hlo : (fun x : ℝ => 3 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| * Real.log x + 3 * Real.log 2)
      =o[Filter.atTop] id :=
    (Real.isLittleO_log_id_atTop.const_mul_left _).add (Asymptotics.isLittleO_const_id_atTop _)
  have hEventuallyBound : ∀ᶠ x : ℝ in Filter.atTop, Real.exp 2 ≤ x ∧ 320 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ x ∧
      3 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| * Real.log x + 3 * Real.log 2 ≤ x := by
    filter_upwards [hlo.bound one_pos, Filter.eventually_ge_atTop (Real.exp 2),
      Filter.eventually_ge_atTop (320 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ))] with x hx hx2 hCardBound
    refine ⟨hx2, hCardBound, ?_⟩
    have hx0 : 0 ≤ x := (Real.exp_pos 2).le.trans hx2
    simp only [Real.norm_eq_abs, id, one_mul, abs_of_nonneg hx0] at hx
    exact (le_abs_self _).trans hx
  obtain ⟨x₂, hx₂⟩ := Filter.eventually_atTop.mp hEventuallyBound
  refine ⟨max x₁ x₂, ?_⟩
  intro Support2 R hx p hp
  obtain ⟨hxe, hCardBound, hxl⟩ := hx₂ _ (le_trans (le_max_right _ _) hx)
  have hb := hx₁ windowProfileFamily2 bound5 upperExponent c B Support2 R (le_trans (le_max_left _ _) hx) p
  have hx3 : 3 ≤ Support2.x := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hx1 : 1 ≤ Support2.x := by linarith
  have hxpos : 0 < Support2.x := by linarith
  have hTwoLeLogX : 2 ≤ Real.log Support2.x := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hxe
  have hLogXLeX : Real.log Support2.x ≤ Support2.x := (Real.log_le_sub_one_of_pos hxpos).trans (by linarith)
  have ha := R.ha0_2
  have hOneLeCH2 : (1 : ℝ) ≤ cH := by exact_mod_cast R.hOneLeCH
  have hPQ : (p.1.1.P : ℕ) = Q := (Finset.mem_filter.1 hp).2
  have hMOneCeil : (R.L' p).m₁ = ⌈Real.log (p.1.1.P : ℕ) * Support2.x ^ (a + 30)⌉₊ := R.hPlanMOneEq p.1 p.2
  have hProductEqLogP : ((R.L' p).N₁ : ℝ) * (R.L' p).m₁ * (R.L' p).g.η = Real.log ((p.1.1.P : ℕ) : ℝ) :=
    (R.L' p).clippedFloor
  have hNPow : (2 : ℝ) ≤ (R.L' p).N₁ := by exact_mod_cast (R.L' p).hFiberCondition
  have hLogPos3 : 0 < Real.log ((p.1.1.P : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast p.1.1.P.2.one_lt)
  have hEtaPos2 : 0 < (R.L' p).g.η := (R.L' p).g.etaPos
  have hProdLeOne : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * Support2.x ^ (a + 30) ≤ 1 := by
    have hLogMulLe : Real.log ((p.1.1.P : ℕ) : ℝ) * Support2.x ^ (a + 30) ≤ (R.L' p).m₁ := by
      rw [hMOneCeil]; exact Nat.le_ceil _
    have h := mul_le_mul_of_nonneg_left hLogMulLe
      (by positivity : (0 : ℝ) ≤ ((R.L' p).N₁ : ℝ) * (R.L' p).g.η)
    have e1 : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * (Real.log ((p.1.1.P : ℕ) : ℝ) * Support2.x ^ (a + 30)) =
        ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * Support2.x ^ (a + 30) * Real.log ((p.1.1.P : ℕ) : ℝ) := by ring
    have e2 : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * (R.L' p).m₁ = 1 * Real.log ((p.1.1.P : ℕ) : ℝ) := by
      rw [← hProductEqLogP]; ring
    rw [e1, e2] at h
    exact le_of_mul_le_mul_right h hLogPos3
  have hNEtaLogXLe : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * Real.log Support2.x ≤ Support2.x ^ (-27 : ℝ) := by
    have hXPowPos2 : (0 : ℝ) < Support2.x ^ (27 : ℕ) := by positivity
    have hXPowLeXPow : Support2.x ^ (28 : ℕ) ≤ Support2.x ^ (a + 30) := by
      have h1 : Support2.x ^ ((28 : ℕ) : ℝ) ≤ Support2.x ^ (a + 30) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
      rwa [Real.rpow_natCast] at h1
    have hNEtaNonneg : (0 : ℝ) ≤ ((R.L' p).N₁ : ℝ) * (R.L' p).g.η := by positivity
    have hk : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * Real.log Support2.x * Support2.x ^ (27 : ℕ) ≤ 1 := by
      have e : Support2.x * Support2.x ^ (27 : ℕ) = Support2.x ^ (28 : ℕ) := by ring
      calc ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * Real.log Support2.x * Support2.x ^ (27 : ℕ)
          ≤ ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * Support2.x * Support2.x ^ (27 : ℕ) := by gcongr
        _ = ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * Support2.x ^ (28 : ℕ) := by rw [mul_assoc _ Support2.x, e]
        _ ≤ ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * Support2.x ^ (a + 30) := mul_le_mul_of_nonneg_left hXPowLeXPow hNEtaNonneg
        _ ≤ 1 := hProdLeOne
    have hNegPowEqInv : Support2.x ^ (-27 : ℝ) = (Support2.x ^ (27 : ℕ))⁻¹ := by
      rw [Real.rpow_neg hxpos.le, ← Real.rpow_natCast]; norm_num
    rw [hNegPowEqInv, ← one_div, le_div_iff₀ hXPowPos2]
    exact hk
  have hCeilNonneg : (0 : ℝ) ≤ (⌈Support2.x ^ (a + 3)⌉₊ : ℝ) := Nat.cast_nonneg _
  have hlen0 : 0 ≤ (R.L' p).bandWidth := by
    have e : (R.L' p).bandWidth = (((R.L' p).N₁ : ℝ) - 1) * (R.L' p).g.η := rfl
    rw [e]; exact mul_nonneg (by linarith) hEtaPos2.le
  have hExprNonneg : 0 ≤ 2 * (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) * Real.log Support2.x +
      (⌈Support2.x ^ (a + 3)⌉₊ : ℝ) * (R.L' p).bandWidth + ((R.L' p).index7 : ℝ) * (R.L' p).g.η := by
    have h1 : 0 ≤ 2 * (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) * Real.log Support2.x := by positivity
    have h2 : 0 ≤ (⌈Support2.x ^ (a + 3)⌉₊ : ℝ) * (R.L' p).bandWidth := mul_nonneg hCeilNonneg hlen0
    have h3 : 0 ≤ ((R.L' p).index7 : ℝ) * (R.L' p).g.η := by positivity
    linarith
  have hErrorBound : 2 * (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) * Real.log Support2.x +
      (⌈Support2.x ^ (a + 3)⌉₊ : ℝ) * (R.L' p).bandWidth + ((R.L' p).index7 : ℝ) * (R.L' p).g.η ≤
      10 * Support2.x ^ (-27 : ℝ) := by
    have hCeilMulEtaNonneg : 0 ≤ (⌈Support2.x ^ (a + 3)⌉₊ : ℝ) * (2 * (R.L' p).g.η) := mul_nonneg hCeilNonneg (by linarith)
    have e : 2 * (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) * Real.log Support2.x =
        2 * (((R.L' p).N₁ : ℝ) * (R.L' p).g.η * Real.log Support2.x) := by ring
    have e2 : (⌈Support2.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).bandWidth + 2 * (R.L' p).g.η) =
        (⌈Support2.x ^ (a + 3)⌉₊ : ℝ) * (R.L' p).bandWidth + (⌈Support2.x ^ (a + 3)⌉₊ : ℝ) * (2 * (R.L' p).g.η) := by ring
    rw [e2] at hb
    rw [e]
    linarith
  have hOneLeT : (1 : ℝ) ≤ Support2.sc.T := by linarith [Support2.sc.hundred_le_T]
  have hOneLeH : 1 ≤ Support2.h := le_trans (one_le_pow₀ hOneLeT) Support2.hSieve2.hPowLeH
  have hScaleFactorNonneg : 0 ≤ Support2.a₀ := by unfold ZeroDensityData.a₀; positivity
  have hr : (R.r' : ℝ) ≤ 2 * Support2.x ^ 2 := by
    have hOneLeHT : 1 ≤ Support2.h * Support2.sc.T := one_le_mul_of_one_le_of_one_le hOneLeH hOneLeT
    have hOneLeLo : 1 ≤ Support2.sc.lo := le_trans (one_le_pow₀ hOneLeHT) Support2.hSieve2.lamLower
    have hOneLeQZero : (1 : ℝ) ≤ (R.q₀ : ℝ) := by exact_mod_cast R.hqZeroPrime.one_lt.le
    have hFiveLeQ2 : (5 : ℝ) ≤ Q := by exact_mod_cast R.hFiveLeQ
    have hQPowLeq : (Q : ℝ) ^ R.r' ≤ Support2.q := by
      have h1 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ Support2.sc.n * Support2.sc.lo ^ 3 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneLeQZero) (one_le_pow₀ hOneLeLo)
      have h2 : (Q : ℝ) ^ R.r' ≤ (Q : ℝ) ^ R.r' * ((R.q₀ : ℝ) ^ Support2.sc.n * Support2.sc.lo ^ 3) :=
        le_mul_of_one_le_right (by positivity) h1
      rw [← mul_assoc] at h2
      exact h2.trans R.hqLower2
    have hOneLeLogQ : 1 ≤ Real.log Q := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have hQPos : (0 : ℝ) < Q := by linarith
    have h3 := Real.log_le_log (by positivity) hQPowLeq
    rw [Real.log_pow] at h3
    have h4 : (R.r' : ℝ) ≤ R.r' * Real.log Q := le_mul_of_one_le_right (Nat.cast_nonneg _) hOneLeLogQ
    linarith [Support2.log_two_mul_cube_le]
  have hn : (Support2.sc.n : ℝ) ≤ 2 * Support2.x := by
    rw [Support2.hSieve2.n_eq]
    have := Nat.ceil_lt_add_one hxpos.le
    linarith
  have hcard : Fintype.card R.ComponentIndex2 = Support2.N + Support2.I * R.componentInterval := by
    simp [RefinedSetup.ComponentIndex2, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hNLeIX : (Support2.N : ℝ) ≤ Support2.I * Support2.x := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin Support2.N)))
      (t := (Finset.univ : Finset (Fin Support2.I))) (f := Support2.matrixBlock) (fun _ _ => Finset.mem_univ _)
    have e : (Support2.N : ℝ) = ((Finset.univ : Finset (Fin Support2.N)).card : ℝ) := by simp
    rw [e, h]
    push_cast
    calc ∑ b : Fin Support2.I, ((Finset.univ.filter fun ν => Support2.matrixBlock ν = b).card : ℝ)
        ≤ ∑ _b : Fin Support2.I, Support2.x := Finset.sum_le_sum fun b _ => Support2.card_fiber_le b
      _ = Support2.I * Support2.x := by simp
  have hSupEtaPos : 0 < Support2.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) Support2.hEtaLower4
  have hOneLeMZero : (1 : ℝ) ≤ R.M₀ := by exact_mod_cast R.hMZeroPos
  have hRatioPos : 0 < R.agreeOn := by unfold RefinedSetup.agreeOn; exact div_pos hSupEtaPos (by linarith)
  have hRatioLeTenth : R.agreeOn ≤ 1 / 10 := by
    unfold RefinedSetup.agreeOn
    have := div_le_self hSupEtaPos.le hOneLeMZero
    linarith [Support2.etaLe]
  have hOneLeExponent : (1 : ℝ) ≤ (a + 12) * (cH : ℝ) + 10 * (a + 8) := by nlinarith
  have hRLower := R.hqZeroLower
  have hRUpper := R.hLogQBound5
  have hxE : 0 < Support2.x ^ ((a + 12) * (cH : ℝ) + 10 * (a + 8)) := Real.rpow_pos_of_pos hxpos _
  have hTwoLeLogTerm : 2 ≤ R.logBaseModulus := by
    unfold RefinedSetup.logBaseModulus
    have h := Real.log_le_log hxE hRLower
    rw [Real.log_rpow hxpos] at h
    nlinarith
  have hLogTermLe : R.logBaseModulus ≤ Real.log 2 + |(a + 12) * (cH : ℝ) + 10 * (a + 8)| * Real.log Support2.x := by
    unfold RefinedSetup.logBaseModulus
    have hQZeroPos : (0 : ℝ) < R.q₀ := by exact_mod_cast R.hqZeroPrime.pos
    have h := Real.log_le_log hQZeroPos hRUpper
    rw [Real.log_mul (by norm_num) hxE.ne', Real.log_rpow hxpos] at h
    have := mul_le_mul_of_nonneg_right (le_abs_self ((a + 12) * (cH : ℝ) + 10 * (a + 8))) (by linarith : (0 : ℝ) ≤ Real.log Support2.x)
    linarith
  have hpc : (R.componentInterval : ℝ) ≤ 3 * R.logBaseModulus := by
    unfold RefinedSetup.componentInterval
    exact blockCount_le hRatioPos hRatioLeTenth hTwoLeLogTerm
  have hOneLeComp : 1 ≤ R.componentInterval := by unfold RefinedSetup.componentInterval blockCount2; omega
  have hI1 : (1 : ℝ) ≤ Support2.I := by exact_mod_cast R.I_pos
  have hP0 : (0 : ℝ) < (Fintype.card R.ComponentIndex2 : ℝ) := by
    rw [hcard]
    have : 1 ≤ Support2.I * R.componentInterval := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by have := R.I_pos; omega) (by omega))
    exact_mod_cast (by omega : 0 < Support2.N + Support2.I * R.componentInterval)
  have hP : (Fintype.card R.ComponentIndex2 : ℝ) ≤ 2 * Support2.I * Support2.x := by
    rw [hcard]
    push_cast
    have h3 : 3 * R.logBaseModulus ≤ Support2.x := by linarith
    have : (Support2.I : ℝ) * R.componentInterval ≤ Support2.I * Support2.x := mul_le_mul_of_nonneg_left (hpc.trans h3) (Nat.cast_nonneg _)
    linarith
  exact MeshErrorEstimates.scaled_product_le_error_budget hx1 (Nat.cast_nonneg _) hCardBound hScaleFactorNonneg hI1 hP0 hP hExprNonneg hErrorBound (Nat.cast_nonneg _) hr
    (Nat.cast_nonneg _) hn

end ZetaTheory.LocalCoverErrorBounds

end
