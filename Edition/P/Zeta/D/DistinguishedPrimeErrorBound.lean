/- Reading edition
Establishes an eventual bound of 8x⁻²⁷ for the combined error expression at support
elements whose underlying prime equals the distinguished value.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.DistinguishedPrimeBounds

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem eventually_distinguished_prime_error_le : ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ x₀ : ℝ, ∀ (windowProfileFamily2 bound5 upperExponent c : ℕ) (B : ℝ)
    (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
    ∀ p : R.supp, (p.1.1.P : ℕ) = R.q₀ →
      (R.L' p).index7 * (R.L' p).g.η + (⌈Support2.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).bandWidth + 2 * (R.L' p).g.η) ≤
        8 * Support2.x ^ (-27 : ℝ) := by
  intro β₀ A a K₀ Q cH
  have hlo : (fun x : ℝ => (3 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| +
      |40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))|) * Real.log x + 3)
      =o[Filter.atTop] id :=
    (Real.isLittleO_log_id_atTop.const_mul_left _).add (Asymptotics.isLittleO_const_id_atTop _)
  have hEventuallyLarge : ∀ᶠ x : ℝ in Filter.atTop, Real.exp 2 ≤ x ∧
      (3 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| +
        |40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))|) * Real.log x + 3 ≤ x := by
    filter_upwards [hlo.bound one_pos, Filter.eventually_ge_atTop (Real.exp 2)] with x hx hx2
    refine ⟨hx2, ?_⟩
    have hx0 : 0 ≤ x := (Real.exp_pos 2).le.trans hx2
    simp only [Real.norm_eq_abs, id, one_mul, abs_of_nonneg hx0] at hx
    exact (le_abs_self _).trans hx
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp hEventuallyLarge
  refine ⟨x₀, ?_⟩
  intro windowProfileFamily2 bound5 upperExponent c B Support2 R hx
  obtain ⟨hxe, hxl⟩ := hx₀ _ hx
  have hx3 : 3 ≤ Support2.x := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hx1 : 1 ≤ Support2.x := by linarith
  have hxpos : 0 < Support2.x := by linarith
  have hTwoLeLogX : 2 ≤ Real.log Support2.x := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hxe
  have ha := R.ha0_2
  have hOneLeCH2 : (1 : ℝ) ≤ cH := by exact_mod_cast R.hOneLeCH
  set qExponent : ℝ := (a + 12) * (cH : ℝ) + 10 * (a + 8) with hCBound3
  set zExponent : ℝ := 40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31)) with hDz
  have hOneLeCoeff : 1 ≤ qExponent := by
    have : 0 ≤ (a + 12) * (cH : ℝ) := by positivity
    linarith
  have hAbsZExpLogXNonneg : 0 ≤ |zExponent| * Real.log Support2.x := mul_nonneg (abs_nonneg _) (by linarith)
  have hAbsQExpLogXNonneg : 0 ≤ |qExponent| * Real.log Support2.x := mul_nonneg (abs_nonneg _) (by linarith)
  have hLogSumLeX : 3 * (|qExponent| * Real.log Support2.x) + |zExponent| * Real.log Support2.x + 3 ≤ Support2.x := by
    have e : (3 * |qExponent| + |zExponent|) * Real.log Support2.x = 3 * (|qExponent| * Real.log Support2.x) + |zExponent| * Real.log Support2.x := by ring
    linarith
  have hXLeQZero : Support2.x ≤ R.q₀ := by
    have h1 : Support2.x ^ (1 : ℝ) ≤ Support2.x ^ qExponent := Real.rpow_le_rpow_of_exponent_le hx1 hOneLeCoeff
    rw [Real.rpow_one] at h1
    exact h1.trans R.hqZeroLower
  have hQZeroPos : (0 : ℝ) < R.q₀ := by linarith
  have hTwoLeLogQZero : 2 ≤ Real.log R.q₀ := hTwoLeLogX.trans (Real.log_le_log hxpos hXLeQZero)
  intro p hP
  have hNOneEqCeil : (R.L' p).N₁ = ⌈Support2.x ^ (2 * (a + 30))⌉₊ := R.hPlanNOneEq p.1 p.2
  have hMOneEqCeil : (R.L' p).m₁ = ⌈Real.log (p.1.1.P : ℕ) * Support2.x ^ (a + 30)⌉₊ := R.hPlanMOneEq p.1 p.2
  rw [hP] at hMOneEqCeil
  have hNOneMOneEtaEqLogQZero : ((R.L' p).N₁ : ℝ) * (R.L' p).m₁ * (R.L' p).g.η = Real.log R.q₀ := by
    rw [← hP]; exact (R.L' p).clippedFloor
  have hKEqNOneMul : (R.L' p).g.K = (R.L' p).N₁ * (R.L' p).index7 := (R.L' p).primeField
  have hExpKEtaLeZ : Real.exp ((R.L' p).g.K * (R.L' p).g.η) ≤ R.Z := (R.L' p).scaled_bound_le
  have hOffsetEq : (R.L' p).bandWidth = (((R.L' p).N₁ : ℝ) - 1) * (R.L' p).g.η := rfl
  have hTwoLeNOne : (2 : ℝ) ≤ (R.L' p).N₁ := by exact_mod_cast (R.L' p).hFiberCondition
  have hOneLeMOne : (1 : ℝ) ≤ (R.L' p).m₁ := by exact_mod_cast (R.L' p).hFiberBound2
  set n1 : ℝ := ((R.L' p).N₁ : ℝ) with hn1
  set m1 : ℝ := ((R.L' p).m₁ : ℝ) with hm1
  set kPrime : ℝ := ((R.L' p).index7 : ℝ) with hkp
  set η : ℝ := (R.L' p).g.η with hEtaDef
  set t : ℝ := Support2.x ^ (a + 30) with ht
  have hLogQZeroPos : 0 < Real.log R.q₀ := by linarith
  have hEtaPos : 0 < η := by
    have h0 : 0 < n1 * m1 * η := hNOneMOneEtaEqLogQZero ▸ hLogQZeroPos
    exact pos_of_mul_pos_right h0 (by positivity)
  have hLogQZeroMulTLeMOne : Real.log R.q₀ * t ≤ m1 := by rw [hm1, hMOneEqCeil]; exact Nat.le_ceil _
  have hNOneEtaTLeOne : n1 * η * t ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hLogQZeroMulTLeMOne (by positivity : (0 : ℝ) ≤ n1 * η)
    have e1 : n1 * η * (Real.log R.q₀ * t) = n1 * η * t * Real.log R.q₀ := by ring
    have e2 : n1 * η * m1 = 1 * Real.log R.q₀ := by rw [← hNOneMOneEtaEqLogQZero]; ring
    rw [e1, e2] at h
    exact le_of_mul_le_mul_right h hLogQZeroPos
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
  have hXPowTwentySevenPos : (0 : ℝ) < Support2.x ^ (27 : ℕ) := by positivity
  have hNOnePos : 0 < n1 := by linarith
  have hXMulPowLePowSixty : Support2.x * Support2.x ^ (27 : ℕ) ≤ Support2.x ^ (60 : ℕ) := by
    rw [← pow_succ']; exact pow_le_pow_right₀ hx1 (by norm_num)
  have hA : kPrime * η * Support2.x ^ (27 : ℕ) ≤ 1 := by
    have h1 : kPrime * η * n1 ≤ Support2.x := by linarith
    have h2 : kPrime * η * n1 * Support2.x ^ (27 : ℕ) ≤ 1 * n1 := by
      linarith [mul_le_mul_of_nonneg_right h1 hXPowTwentySevenPos.le]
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
    have := le_mul_of_one_le_left hEtaPos.le (by linarith : (1 : ℝ) ≤ n1)
    linarith
  have hB : (⌈Support2.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).bandWidth + 2 * η) * Support2.x ^ (27 : ℕ) ≤ 4 := by
    have hOffsetAddTwoEtaNonneg : 0 ≤ (R.L' p).bandWidth + 2 * η := by
      rw [hOffsetEq]
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ n1 - 1) hEtaPos.le
      linarith
    calc (⌈Support2.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).bandWidth + 2 * η) * Support2.x ^ (27 : ℕ)
        ≤ (2 * Support2.x ^ (a + 3)) * (2 * (n1 * η)) * Support2.x ^ (27 : ℕ) := by gcongr
      _ = 4 * (n1 * η * (Support2.x ^ (a + 3) * Support2.x ^ (27 : ℕ))) := by ring
      _ = 4 * (n1 * η * t) := by rw [hut]
      _ ≤ 4 := by linarith
  have hrhs : 8 * Support2.x ^ (-27 : ℝ) = 8 / Support2.x ^ (27 : ℕ) := by
    rw [Real.rpow_neg hxpos.le, ← Real.rpow_natCast]; push_cast; ring
  rw [hrhs, le_div_iff₀ hXPowTwentySevenPos]
  have e : (kPrime * η + (⌈Support2.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).bandWidth + 2 * η)) * Support2.x ^ (27 : ℕ) =
      kPrime * η * Support2.x ^ (27 : ℕ) + (⌈Support2.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).bandWidth + 2 * η) * Support2.x ^ (27 : ℕ) := by ring
  rw [e]
  linarith

end ZetaTheory.DistinguishedPrimeBounds
