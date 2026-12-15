/- Reading edition
Derives a Thue type bound from a uniform abc style hypothesis together with shear and
estimate inputs, by extracting size constants and applying them to binary forms.
-/

import P.GeometricBounds.A.AbcConsequenceAssembly

noncomputable section

namespace ArithmeticCore.MilnorWood2.ArithmeticModel

open NumberField Height Module Polynomial

theorem uniform_abc_implies_thue_bound : ThueHeightBoundReduction := by
  intro hsize hShearEq hEstimate44 d hd ε hε
  obtain ⟨hMemRadical, hAtomCount2⟩ := hsize
  obtain ⟨cs, hVanish14, hcs⟩ := hAtomCount2 d
  obtain ⟨ch, hChartSource, hch⟩ := hShearEq d
  have hdNonneg : (0 : ℝ) < 2 * d := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set e : ℝ := ε / (2 * d) with he
  have he0 : 0 < e := div_pos hε hdNonneg
  obtain ⟨BoxColumn, hBt⟩ := hEstimate44 d hd e he0
  set K : ℝ := cs ^ 2 * ch ^ (2 * d - 1) * ((d : ℝ) + 1) ^ d with hK
  refine ⟨((d : ℝ) + 1) ^ (d - 2) * max BoxColumn 0 * (√cs * ch ^ (2 * d - 3)) * K ^ e, ?_⟩
  intro G L hG hsq hL x y H hxy hV0 hH
  set V := MvPolynomial.eval ![x, y] G with hVDef
  obtain ⟨f, t, ht, hfNeZero2, hfd, hD0, hFrameEstimate, hfG⟩ := hch G L hG hsq hL
  have hcop : IsCoprime x (y - t * x) := by
    have := hxy.add_mul_left_right (-(t : ℤ))
    convert this using 1
    ring
  have hMapAux2 : V = MvPolynomial.eval ![x, y - t * x] (f.homogenize d) := (hfG x y).symm
  have hT := hBt f hfd hD0 x (y - t * x) V hcop hMapAux2 hV0
  obtain ⟨hS1, -, hDBound6, -, -, hVSpec⟩ := hcs f hfNeZero2 hfd
  set S := size f
  set D := f.discr
  set H1 : ℝ := max |(x : ℝ)| |((y - t * x : ℤ) : ℝ)| with hOneLeH
  have ht' : (t : ℝ) ≤ d := by exact_mod_cast ht
  have hDenom2 : ((y - t * x : ℤ) : ℝ) = (y : ℝ) - t * x := by push_cast; ring
  have hxLeHOne : |(x : ℝ)| ≤ H1 := le_max_left _ _
  have hShearLeHOne : |((y - t * x : ℤ) : ℝ)| ≤ H1 := le_max_right _ _
  have hxH : |(x : ℝ)| ≤ H := hH ▸ le_max_left _ _
  have hyHeight : |(y : ℝ)| ≤ H := hH ▸ le_max_right _ _
  have hHOneNonneg : 0 ≤ H1 := (abs_nonneg _).trans hxLeHOne
  have hHeightLeShear : H ≤ ((d : ℝ) + 1) * H1 := by
    rw [hH]
    apply max_le
    · nlinarith [abs_nonneg (x : ℝ)]
    · have : (y : ℝ) = ((y - t * x : ℤ) : ℝ) + t * x := by rw [hDenom2]; ring
      rw [this]
      calc |((y - t * x : ℤ) : ℝ) + t * x|
          ≤ |((y - t * x : ℤ) : ℝ)| + |(t : ℝ) * x| := abs_add_le _ _
        _ = |((y - t * x : ℤ) : ℝ)| + t * |(x : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ t from Nat.cast_nonneg t)]
        _ ≤ H1 + d * H1 := by gcongr
        _ = ((d : ℝ) + 1) * H1 := by ring
  have hShearLeHeight : H1 ≤ ((d : ℝ) + 1) * H := by
    have hHNonneg : 0 ≤ H := (abs_nonneg _).trans hxH
    apply max_le
    · nlinarith [abs_nonneg (x : ℝ)]
    · rw [hDenom2]
      calc |(y : ℝ) - t * x| ≤ |(y : ℝ)| + |(t : ℝ) * x| := abs_sub _ _
        _ = |(y : ℝ)| + t * |(x : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ t from Nat.cast_nonneg t)]
        _ ≤ H + d * H := by gcongr
        _ = ((d : ℝ) + 1) * H := by ring
  have hHeightLe28 : 1 ≤ H := by
    by_cases hx : x = 0
    · subst hx
      have hu : IsUnit y := isCoprime_zero_left.mp hxy
      rcases Int.isUnit_iff.mp hu with h | h <;> subst h <;> simp at hyHeight <;> linarith
    · have : (1 : ℝ) ≤ |(x : ℝ)| := by
        have := Int.one_le_abs hx
        exact_mod_cast this
      linarith
  have hGNeZero : G ≠ 0 := by
    rintro rfl
    exact hV0 (by simp [hVDef])
  have hLBound2 : 1 ≤ L := by
    obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.mp hGNeZero
    have : (1 : ℝ) ≤ |(G.coeff s : ℝ)| := by
      have := Int.one_le_abs hs
      exact_mod_cast this
    exact this.trans (hL s)
  have hSL : S ≤ ch * L := hFrameEstimate
  have hS0 : 0 ≤ S := by linarith
  have hPowLeS : min (radical3 D) √|(D : ℝ)| * S ^ (d - 2) ≤ √cs * ch ^ (2 * d - 3) * L ^ (2 * d - 3) := by
    have hsq : √|(D : ℝ)| ≤ √cs * S ^ (d - 1) := by
      calc √|(D : ℝ)| ≤ √(cs * S ^ (2 * d - 2)) := Real.sqrt_le_sqrt hDBound6
        _ = √cs * S ^ (d - 1) := by
          rw [Real.sqrt_mul (by linarith)]
          congr 1
          have : S ^ (2 * d - 2) = (S ^ (d - 1)) ^ 2 := by
            rw [← pow_mul]; congr 1; omega
          rw [this, Real.sqrt_sq (pow_nonneg hS0 _)]
    calc min (radical3 D) √|(D : ℝ)| * S ^ (d - 2) ≤ √cs * S ^ (d - 1) * S ^ (d - 2) := by
          gcongr
          exact (min_le_right _ _).trans hsq
      _ = √cs * S ^ (2 * d - 3) := by
          rw [mul_assoc, ← pow_add]; congr 2; omega
      _ ≤ √cs * (ch * L) ^ (2 * d - 3) := by gcongr
      _ = √cs * ch ^ (2 * d - 3) * L ^ (2 * d - 3) := by rw [mul_pow]; ring
  have hR : radical3 (V * D) ^ e ≤ K ^ e * (H * L) ^ ε := by
    have hVBound : radical3 (V * D) ≤ |(V : ℝ)| * |(D : ℝ)| := by
      have h1 := (hMemRadical V).2.2 D
      have h2 := (hMemRadical V).2.1 hV0
      have h3 := (hMemRadical D).2.1 hD0
      have h4 := (hMemRadical D).1
      calc radical3 (V * D) ≤ radical3 V * radical3 D := h1
        _ ≤ |(V : ℝ)| * |(D : ℝ)| := mul_le_mul h2 h3 (by linarith) (abs_nonneg _)
    have hAbsVBound : |(V : ℝ)| ≤ cs * S * H1 ^ d := by
      have := hVSpec x (y - t * x)
      rw [← hMapAux2] at this
      simpa [hOneLeH] using this
    have hbound : radical3 (V * D) ≤ K * (H * L) ^ (2 * d) := by
      have hLBound : 0 ≤ L := by linarith
      calc radical3 (V * D) ≤ |(V : ℝ)| * |(D : ℝ)| := hVBound
        _ ≤ (cs * S * H1 ^ d) * (cs * S ^ (2 * d - 2)) := by
          apply mul_le_mul hAbsVBound hDBound6 (abs_nonneg _); positivity
        _ = cs ^ 2 * S ^ (2 * d - 1) * H1 ^ d := by
          have : S ^ (2 * d - 1) = S * S ^ (2 * d - 2) := by
            rw [← pow_succ']; congr 1; omega
          rw [this]; ring
        _ ≤ cs ^ 2 * (ch * L) ^ (2 * d - 1) * (((d : ℝ) + 1) * H) ^ d := by gcongr
        _ = K * (L ^ (2 * d - 1) * H ^ d) := by rw [hK, mul_pow, mul_pow]; ring
        _ ≤ K * (L ^ (2 * d) * H ^ (2 * d)) := by
          have hK0 : 0 ≤ K := by positivity
          gcongr
          · omega
          · omega
        _ = K * (H * L) ^ (2 * d) := by rw [mul_pow]; ring
    have hr0 : 0 ≤ radical3 (V * D) := by linarith [(hMemRadical (V * D)).1]
    have hK0 : 0 ≤ K := by positivity
    have hHL : 0 ≤ H * L := by positivity
    calc radical3 (V * D) ^ e ≤ (K * (H * L) ^ (2 * d)) ^ e := Real.rpow_le_rpow hr0 hbound he0.le
      _ = K ^ e * (H * L) ^ ε := by
        rw [Real.mul_rpow hK0 (pow_nonneg hHL _), ← Real.rpow_natCast, ← Real.rpow_mul hHL]
        congr 2
        rw [he]; push_cast; field_simp
  have hB0 : 0 ≤ max BoxColumn 0 := le_max_right _ _
  have hRadiusVNonneg : 0 ≤ radical3 V := by linarith [(hMemRadical V).1]
  have hm0 : 0 ≤ min (radical3 D) √|(D : ℝ)| * S ^ (d - 2) := by
    have : 0 ≤ min (radical3 D) √|(D : ℝ)| := le_min (by linarith [(hMemRadical D).1]) (Real.sqrt_nonneg _)
    positivity
  have hRadiusPowNonneg : 0 ≤ radical3 (V * D) ^ e := Real.rpow_nonneg (by linarith [(hMemRadical (V * D)).1]) _
  have hT' : H1 ^ (d - 2) ≤ max BoxColumn 0 * radical3 V * (min (radical3 D) √|(D : ℝ)| * S ^ (d - 2)) *
      radical3 (V * D) ^ e := by
    calc H1 ^ (d - 2) ≤ BoxColumn * radical3 V * min (radical3 D) √|(D : ℝ)| * S ^ (d - 2) * radical3 (V * D) ^ e := hT
      _ = BoxColumn * (radical3 V * (min (radical3 D) √|(D : ℝ)| * S ^ (d - 2)) * radical3 (V * D) ^ e) := by ring
      _ ≤ max BoxColumn 0 * (radical3 V * (min (radical3 D) √|(D : ℝ)| * S ^ (d - 2)) * radical3 (V * D) ^ e) := by
        gcongr
        exact le_max_left _ _
      _ = _ := by ring
  have hHNonneg : 0 ≤ H := by linarith
  calc H ^ (d - 2) ≤ (((d : ℝ) + 1) * H1) ^ (d - 2) := pow_le_pow_left₀ hHNonneg hHeightLeShear _
    _ = ((d : ℝ) + 1) ^ (d - 2) * H1 ^ (d - 2) := mul_pow _ _ _
    _ ≤ ((d : ℝ) + 1) ^ (d - 2) * (max BoxColumn 0 * radical3 V * (√cs * ch ^ (2 * d - 3) * L ^ (2 * d - 3)) *
        (K ^ e * (H * L) ^ ε)) := by
      gcongr ((d : ℝ) + 1) ^ (d - 2) * ?_
      exact hT'.trans (by gcongr)
    _ = ((d : ℝ) + 1) ^ (d - 2) * max BoxColumn 0 * (√cs * ch ^ (2 * d - 3)) * K ^ e * radical3 V *
        L ^ (2 * d - 3) * (H * L) ^ ε := by ring

end ArithmeticCore.MilnorWood2.ArithmeticModel
