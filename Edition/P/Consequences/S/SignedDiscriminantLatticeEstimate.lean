/- Reading edition
Slices integer pairs by their first coordinate and combines congruence counts with volume
scaling and truncation estimates for signed discriminant regions.
-/

module

public import P.Consequences.L.LatticeCountsAndLocalDensityStatements

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open ArithmeticResults.DiscriminantCounting MeasureTheory

private lemma abs_cube_le_iff_mem_root_interval {Z : ℝ} (hDataZ : 0 ≤ Z) (A : ℤ) :
    ((|A| ^ 3 : ℤ) : ℝ) ≤ Z ↔
      A ∈ Finset.Icc (-(⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ)) (⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ) := by
  rw [Finset.mem_Icc, ← abs_le, ← Int.natCast_natAbs, Nat.cast_le,
    Nat.le_floor_iff (by positivity), one_div,
    Real.le_rpow_inv_iff_of_pos (by positivity) hDataZ (by norm_num)]
  norm_num

private lemma congruent_pair_count_eq_fiber_sum {σ : ℤ} {V Z : ℝ} (hDataZ : 0 ≤ Z) {m : ℕ} {a b : ℤ}
    (hfin : (truncatedDiscriminantLattice σ V Z).Finite) :
    {q : ℤ × ℤ | q ∈ truncatedDiscriminantLattice σ V Z ∧ q.1 ≡ a [ZMOD m] ∧ q.2 ≡ b [ZMOD m]}.ncard =
      ∑ A ∈ Finset.Icc (-(⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ)) (⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ) with
          A ≡ a [ZMOD m],
        {B : ℤ | B ≡ b [ZMOD m] ∧ 0 < σ * discriminantForm A B ∧
          ((σ * discriminantForm A B : ℤ) : ℝ) ≤ V}.ncard := by
  have hFinite : {q : ℤ × ℤ | q ∈ truncatedDiscriminantLattice σ V Z ∧ q.1 ≡ a [ZMOD m] ∧
      q.2 ≡ b [ZMOD m]}.Finite := hfin.subset fun q hq => hq.1
  rw [Set.ncard_eq_toFinset_card _ hFinite, Finset.card_eq_sum_card_fiberwise (f := Prod.fst)]
  · refine Finset.sum_congr rfl fun A hA => ?_
    obtain ⟨hA, hAa⟩ := Finset.mem_filter.mp hA
    rw [← Set.ncard_coe_finset]
    conv_rhs => rw [← Set.ncard_image_of_injective _ (Prod.mk_right_injective A)]
    refine congrArg Set.ncard ?_
    ext ⟨x, y⟩
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, truncatedDiscriminantLattice, Set.mem_ofPred_eq,
      Set.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨h₁, h₂, -⟩, -, h₃⟩, rfl⟩
      exact ⟨y, ⟨h₃, h₁, h₂⟩, rfl, rfl⟩
    · rintro ⟨y, ⟨h₃, h₁, h₂⟩, rfl, rfl⟩
      exact ⟨⟨⟨h₁, h₂, (abs_cube_le_iff_mem_root_interval hDataZ _).2 hA⟩, hAa, h₃⟩, rfl⟩
  · intro q hq
    obtain ⟨⟨-, -, h⟩, ha, -⟩ := hFinite.mem_toFinset.1 hq
    exact Finset.mem_filter.mpr ⟨(abs_cube_le_iff_mem_root_interval hDataZ q.1).1 h, ha⟩

private lemma truncated_signed_volume_error (hScale9 : DiscriminantVolumeScaling) (htail : DiscriminantVolumeTailBound)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {V Z : ℝ} (hV : 0 < V) (hValBound2 : V ≤ Z) :
    |(volume (truncatedDiscriminantRegion σ V Z)).toReal - unitDiscriminantVolume σ * V ^ ((5 : ℝ) / 6)| ≤
      V * Z ^ (-(1 : ℝ) / 6) := by
  obtain ⟨-, hpos, -, hSigmaSpec18⟩ := hScale9 σ hσ
  have hScaledVNonneg : 0 ≤ V * Z ^ (-(1 : ℝ) / 6) :=
    mul_nonneg hV.le (Real.rpow_nonneg (hV.le.trans hValBound2) _)
  have hCovolumePos2 := hSigmaSpec18 V hV
  have hfin : volume (signedDiscriminantRegion σ V) ≠ ⊤ := by
    intro h
    rw [h, ENNReal.toReal_top] at hCovolumePos2
    have : 0 < unitDiscriminantVolume σ * V ^ ((5 : ℝ) / 6) := by positivity
    linarith
  have hEstimate : truncatedDiscriminantRegion σ V Z ⊆ signedDiscriminantRegion σ V := fun p hp => hp.1
  have hVolumeFinite2 : volume (truncatedDiscriminantRegion σ V Z) ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono hEstimate)
  have hGramUpper : (volume (truncatedDiscriminantRegion σ V Z)).toReal ≤ unitDiscriminantVolume σ * V ^ ((5 : ℝ) / 6) := by
    rw [← hCovolumePos2]
    exact ENNReal.toReal_mono hfin (measure_mono hEstimate)
  have hGramLower2 : unitDiscriminantVolume σ * V ^ ((5 : ℝ) / 6) ≤
      (volume (truncatedDiscriminantRegion σ V Z)).toReal + V * Z ^ (-(1 : ℝ) / 6) := by
    rw [← hCovolumePos2]
    refine ENNReal.toReal_le_of_le_ofReal (add_nonneg ENNReal.toReal_nonneg hScaledVNonneg) ?_
    calc volume (signedDiscriminantRegion σ V)
        ≤ volume (truncatedDiscriminantRegion σ V Z ∪ {p : ℝ × ℝ | p ∈ signedDiscriminantRegion σ V ∧ Z < |p.1| ^ 3}) := by
          refine measure_mono fun p hp => ?_
          rcases le_or_gt (|p.1| ^ 3) Z with h | h
          · exact Or.inl ⟨hp, h⟩
          · exact Or.inr ⟨hp, h⟩
      _ ≤ volume (truncatedDiscriminantRegion σ V Z) + volume {p : ℝ × ℝ | p ∈ signedDiscriminantRegion σ V ∧ Z < |p.1| ^ 3} :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (volume (truncatedDiscriminantRegion σ V Z)).toReal +
            ENNReal.ofReal (V * Z ^ (-(1 : ℝ) / 6)) := by
          rw [ENNReal.ofReal_toReal hVolumeFinite2]
          exact add_le_add le_rfl (htail σ hσ V Z hV hValBound2)
      _ = ENNReal.ofReal ((volume (truncatedDiscriminantRegion σ V Z)).toReal + V * Z ^ (-(1 : ℝ) / 6)) :=
          (ENNReal.ofReal_add ENNReal.toReal_nonneg hScaledVNonneg).symm
  rw [abs_le]
  constructor <;> linarith

theorem signed_lattice_estimate_of_slices : SignedCountFromSliceEstimates := by
  intro hVectorCard cardinality_bounds hGroundAll hSumAux hScale2 hTailContraction truncatedSupportFiber σ hσ V Z hV hValBound2 m hm a b
  have hDataZ : 1 ≤ Z := hV.trans hValBound2
  set R := ⌊Z ^ ((1 : ℝ) / 3)⌋₊ with hRDef
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set S := ∑ A ∈ Finset.Icc (-(R : ℤ)) R, verticalSliceLength σ V A with hS4
  set T := ∑ A ∈ Finset.Icc (-(R : ℤ)) R with A ≡ a [ZMOD m], verticalSliceLength σ V A with hTDef
  set C := (volume (truncatedDiscriminantRegion σ V Z)).toReal with hCEq
  set D := unitDiscriminantVolume σ * V ^ ((5 : ℝ) / 6) with hDDef
  have hEBound : |∑ A ∈ Finset.Icc (-(R : ℤ)) R with A ≡ a [ZMOD m],
      (({B : ℤ | B ≡ b [ZMOD m] ∧ 0 < σ * discriminantForm A B ∧
        ((σ * discriminantForm A B : ℤ) : ℝ) ≤ V}.ncard : ℕ) : ℝ) - T / m| ≤ 2 * (2 * R + 1) := by
    rw [hTDef, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun A _ => hVectorCard σ hσ V (by linarith) m hm A b).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.Icc (-(R : ℤ)) R).card : ℝ) = 2 * R + 1 := by
      rw [Int.card_Icc, show ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 by omega]
      push_cast
      ring
    have hle : ((({A ∈ Finset.Icc (-(R : ℤ)) R | A ≡ a [ZMOD m]}).card : ℕ) : ℝ) ≤ 2 * R + 1 :=
      hcard ▸ Nat.cast_le.mpr (Finset.card_filter_le _ _)
    linarith
  obtain ⟨hbound, c, hmono, hanti⟩ := cardinality_bounds σ hσ V (by linarith)
  have hTwoLeE : |T - S / m| ≤ 4 * V ^ ((1 : ℝ) / 2) :=
    hGroundAll (verticalSliceLength σ V) _ c hbound hmono hanti m hm a _ _
  have hEThree : |S - C| ≤ 4 * V ^ ((1 : ℝ) / 2) := hSumAux σ hσ V Z hV hDataZ
  have hEAux2 : |C - D| ≤ V * Z ^ (-(1 : ℝ) / 6) :=
    truncated_signed_volume_error hScale2 hTailContraction hσ (by linarith) hValBound2
  have hDivEq2 : ∀ x : ℝ, |x / m| ≤ |x| := fun x => by
    rw [abs_div, abs_of_pos hm0]
    exact div_le_self (abs_nonneg x) hm'
  have hMainBound : |T / m - D / (m : ℝ) ^ 2| ≤
      4 * V ^ ((1 : ℝ) / 2) + 4 * V ^ ((1 : ℝ) / 2) + V * Z ^ (-(1 : ℝ) / 6) := by
    have e : T / m - D / (m : ℝ) ^ 2 = (T - S / m + (S - C) / m + (C - D) / m) / m := by
      field_simp
      ring
    rw [e]
    refine (hDivEq2 _).trans ((abs_add_three _ _ _).trans ?_)
    linarith [hDivEq2 (S - C), hDivEq2 (C - D)]
  have hR : (R : ℝ) ≤ Z ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
  have hFirst2 : 1 ≤ Z ^ ((1 : ℝ) / 3) := Real.one_le_rpow hDataZ (by norm_num)
  have hVAux3 : 0 ≤ V ^ ((1 : ℝ) / 2) := by positivity
  have hT₀ : 0 ≤ V * Z ^ (-(1 : ℝ) / 6) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
  rw [congruent_pair_count_eq_fiber_sum (by linarith) (truncatedSupportFiber σ V Z), Nat.cast_sum]
  refine (abs_sub_le _ (T / m) _).trans ?_
  linarith

end ArithmeticResults.ConductorCount2
