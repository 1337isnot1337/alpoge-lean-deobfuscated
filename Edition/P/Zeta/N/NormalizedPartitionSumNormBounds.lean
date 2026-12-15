/- Reading edition
Uses box sum inequalities and partition norm bounds to control normalized weighted sums by
Z⁵ and obtain uniform polynomial norm bounds for three frame expressions.
-/

module

public import P.Zeta.D.DiscretizationPartitionSums
public import P.Zeta.N.NormBoundsForGatheredProfiles
public import P.Zeta.A.AdjacentStepProfileDifferenceBounds
public import P.Auxiliary.C.ConeMetricInnerProductLemmas
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.ZeroEstimates.F.FlatSubconeBoxSumCalculus

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DiscretizationSteps.FrameNormBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace PartitionSumBounds

variable {E : ZeroDensityData2 L}

theorem norm_box_le_add (x y : E.w.W.M.F) : norm2 (x ⊞₂ y) ≤ norm2 x + norm2 y := by
  have h := dist_box_eq_of_compatible x y (0 : E.w.W.M.F) 0
  have h0 : (0 : E.w.W.M.F) ⊞₂ 0 = 0 := by simp
  rw [h0] at h
  exact h

theorem norm_from_zero_foldr_box_le (M : ℝ) : ∀ l : List E.w.W.M.F, (∀ x ∈ l, norm2 x ≤ M) →
    norm2 (l.foldr (· ⊞₂ ·) 0) ≤ l.length * M
  | [], _ => by
    show dist (0 : E.w.W.M.F) 0 ≤ ((0 : ℕ) : ℝ) * M
    simp
  | x :: l, h => by
    have h1 := h x (by simp)
    have h2 := norm_from_zero_foldr_box_le M l (fun y hy => h y (by simp [hy]))
    have h3 := norm_box_le_add (E := E) x (l.foldr (· ⊞₂ ·) 0)
    simp only [List.foldr_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

theorem norm_finsetBoxSum_le {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F) (M : ℝ) (h : ∀ i ∈ s, norm2 (u i) ≤ M) :
    norm2 (coneSum s u) ≤ s.card * M := by
  have h1 := norm_from_zero_foldr_box_le (E := E) M (s.toList.map u) (by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact h i (Finset.mem_toList.1 hi))
  rw [List.length_map, Finset.length_toList] at h1
  exact h1

theorem nondegenerate_initial_x (F : E.DescentStepData) : Uniform2 (F.X.X 0) := by
  have h := F.X.nondegenerate_prefix_suffix 0 (Nat.zero_le _)
  have h1 := Uniform2.toPaired (Uniform2.snd h)
  exact (nondegenerate_family_iff.1 h1).1 ⟨0, by omega⟩

theorem nondegenerate_residual_digit_pair2 (F : E.DescentStepData) : Uniform2 fun ω (j : Fin F.S.r) => (residualDigit F j ω, F.X.U ω j) := by
  have h := F.X.nondegenerate_prefix_suffix F.S.r le_rfl
  let e : ((i : Fin F.S.r) → ResidueVector E.w.D (F.S.N i)) ×
      ((i : Fin (F.S.r + 1 - F.S.r)) → ResidueVector E.w.D (F.S.N (F.S.r + (i : ℕ)))) × (Fin F.S.r → ResidueVector E.w.D F.S.sizeBound3) ≃
      ((j : Fin F.S.r) → ResidueVector E.w.D (F.S.N j) × ResidueVector E.w.D F.S.sizeBound3) ×
        ((i : Fin (F.S.r + 1 - F.S.r)) → ResidueVector E.w.D (F.S.N (F.S.r + (i : ℕ)))) :=
    { toFun := fun p => (fun j => (p.1 j - Local2.ModularCascade.castMod (F.S.N j) (p.2.2 j), p.2.2 j), p.2.1)
      invFun := fun q => (fun j => (q.1 j).1 + Local2.ModularCascade.castMod (F.S.N j) (q.1 j).2, q.2,
        fun j => (q.1 j).2)
      left_inv := fun p => by
        obtain ⟨a, b, c⟩ := p
        simp only [sub_add_cancel]
      right_inv := fun q => by
        obtain ⟨a, b⟩ := q
        refine Prod.ext (funext fun j => ?_) rfl
        simp }
  have h2 : Uniform2 (pair2 (fun ω (j : Fin F.S.r) => (residualDigit F j ω, F.X.U ω j))
      (fun ω (i : Fin (F.S.r + 1 - F.S.r)) => F.X.X (F.S.r + i) ω)) :=
    Locality.nondegenerate_comp_equiv h e
  exact Uniform2.toPaired h2

theorem log_card_copy_sum_le (E : ZeroDensityData2 L) (q : ℕ) [NeZero q] (hq : q ≤ E.top) :
    Real.log (Fintype.card (ResidueVector E.w.D q)) ≤ E.Z ^ 8 := by
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hOneLeZ : (1 : ℝ) ≤ E.Z := by linarith
  have hQPos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hcard : (Fintype.card (ResidueVector E.w.D q) : ℝ) = (q : ℝ) ^ Fintype.card E.w.D := by
    simp [ResidueVector, Fintype.card_pi, ZMod.card]
  have hFiveLeP : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.primeBound
  have hLogPNonneg : 0 ≤ Real.log ((E.p.1.P : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  have hCardLogLe : (Fintype.card E.w.D : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) E.pow_le
  have hLogZLe : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ 2 * E.Z ^ 5 := by
    have := Nat.ceil_lt_add_one (pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 5)
    have h1 : (1 : ℝ) ≤ E.Z ^ 5 := one_le_pow₀ hOneLeZ
    linarith
  have hTopEq : ((E.top : ℕ) : ℝ) = ((E.p.1.P : ℕ) : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by
    simp [ZeroDensityData2.top]
  have hqt : (q : ℝ) ≤ ((E.top : ℕ) : ℝ) := by exact_mod_cast hq
  have hlq : Real.log q ≤ (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ) := by
    rw [← Real.log_pow, ← hTopEq]; exact Real.log_le_log hQPos hqt
  rw [hcard, Real.log_pow]
  have hCardNonneg : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have h2 : (2 : ℝ) ≤ E.Z ^ 2 := by nlinarith
  calc (Fintype.card E.w.D : ℝ) * Real.log q
      ≤ (Fintype.card E.w.D : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hlq hCardNonneg
    _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ)) := by ring
    _ ≤ 2 * E.Z ^ 5 * E.Z :=
        mul_le_mul hceil (hCardLogLe.trans hLogZLe) (mul_nonneg hCardNonneg hLogPNonneg) (by positivity)
    _ ≤ E.Z ^ 2 * E.Z ^ 5 * E.Z := by gcongr
    _ = E.Z ^ 8 := by ring

theorem norm_from_zero_partition_element_le (E : ZeroDensityData2 L) (q : ℕ) [NeZero q] (hq : q ≤ E.top) (V : SampleDomain → ResidueVector E.w.D q)
    (hV : Uniform2 V) : norm2 (partitionValue E.w.W V) ≤ E.Z ^ 4 := by
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have h := ZeroDensityData2.norm_partition_sq_eq_log_card E V hV
  have h2 : norm2 (partitionValue E.w.W V) ^ 2 ≤ (E.Z ^ 4) ^ 2 := by
    rw [h, ← pow_mul]; exact log_card_copy_sum_le E q hq
  exact (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 h2

theorem norm_scaled_partition_sum_le_z_pow_five (E : ZeroDensityData2 L) (F : E.DescentStepData) (q : Fin F.S.r → ℕ) [∀ j, NeZero (q j)]
    (hq : ∀ j, q j ≤ E.top) (V : ∀ j, SampleDomain → ResidueVector E.w.D (q j)) (hV : ∀ j, Uniform2 (V j)) :
    norm2 (E.A⁻¹ • coneSum Finset.univ fun j : Fin F.S.r => (F.σ j).toNNReal • partitionValue E.w.W (V j)) ≤ E.Z ^ 5 := by
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hZPos : (0 : ℝ) < E.Z := by linarith
  have hBetaPos : 0 < E.g.β := E.g.betaPos
  have hANeZero : E.A ≠ 0 := by
    unfold ZeroDensityData2.A; exact (Real.toNNReal_pos.2 (mul_pos hBetaPos hZPos)).ne'
  have hRLeZ2 : (F.S.r : ℝ) ≤ E.Z := by rw [F.r_eq]; exact (Nat.cast_le.2 F.r_le).trans F.hMPrimeLeZ
  rw [ZeroEstimates.smul_box_sum]
  have hScaledNormLeZFourth : ∀ j ∈ (Finset.univ : Finset (Fin F.S.r)),
      norm2 (E.A⁻¹ • ((F.σ j).toNNReal • partitionValue E.w.W (V j))) ≤ E.Z ^ 4 := by
    intro j _
    have hle : (F.σ j).toNNReal ≤ E.A := by
      unfold ZeroDensityData2.A; exact Real.toNNReal_le_toNNReal (F.sigma_le j)
    have h1 : E.A⁻¹ * (F.σ j).toNNReal ≤ 1 :=
      (mul_le_mul_of_nonneg_left hle (by positivity)).trans (inv_mul_cancel₀ hANeZero).le
    have hInvAMulSigmaLeOne : ((E.A⁻¹ * (F.σ j).toNNReal : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast h1
    rw [smul_smul, MetricCone.normOf_smul]
    have hF := norm_from_zero_partition_element_le E (q j) (hq j) (V j) (hV j)
    calc ((E.A⁻¹ * (F.σ j).toNNReal : ℝ≥0) : ℝ) * norm2 (partitionValue E.w.W (V j)) ≤ 1 * E.Z ^ 4 :=
          mul_le_mul hInvAMulSigmaLeOne hF dist_nonneg zero_le_one
      _ = E.Z ^ 4 := one_mul _
  have h := norm_finsetBoxSum_le Finset.univ _ (E.Z ^ 4) hScaledNormLeZFourth
  rw [Finset.card_univ, Fintype.card_fin] at h
  calc _ ≤ (F.S.r : ℝ) * E.Z ^ 4 := h
    _ ≤ E.Z * E.Z ^ 4 := by gcongr
    _ = E.Z ^ 5 := by ring

end PartitionSumBounds

open PartitionSumBounds in
theorem norm_le_of_boundedBy : ∃ κ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.DescentStepData,
    norm2 F.B ≤ E.Z ^ κ ∧
      norm2 (E.combinedOutput (fun j : Fin F.S.r => F.e j) (fun _ => F.S.sizeBound3) (fun j ω => F.X.U ω j) ⊞₂
        E.A⁻¹ • DiscretizationSteps.differencePartitionSum F) ≤ E.Z ^ κ ∧
      norm2 (E.A⁻¹ • DiscretizationSteps.auxPartitionSum F) ≤ E.Z ^ κ := by
  obtain ⟨c₂, h₂⟩ := ZeroDensityData2.norm_gather_sq_le (L := L)
  obtain ⟨c₃, h₃⟩ := ZeroDensityData2.norm_sum_gather_le (L := L) 1
  refine ⟨10, c₂ + c₃, ?_⟩
  intro E hE F
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hOneLeZ : (1 : ℝ) ≤ E.Z := by linarith
  have hZPos : (0 : ℝ) < E.Z := by linarith
  have hRLeZ2 : (F.S.r : ℝ) ≤ E.Z := by rw [F.r_eq]; exact (Nat.cast_le.2 F.r_le).trans F.hMPrimeLeZ
  have hFProperty := nondegenerate_residual_digit_pair2 F
  have hPairNondegenerate : ∀ i : Fin F.S.r, Uniform2 fun ω => (residualDigit F i ω, F.X.U ω i) := fun i => (nondegenerate_family_iff.1 hFProperty).1 i
  have hOneLeUpsilon : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have hNLeTop : ∀ j, j ≤ F.r → F.S.N j ≤ E.top := by
    intro j hj
    rcases (F.side j hj).2.2 with h | h
    · exact (Nat.le_mul_of_pos_right _ hOneLeUpsilon).trans h
    · exact h.le
  have hSizeLeTop : F.S.sizeBound3 ≤ E.top :=
    ((Nat.le_mul_of_pos_left _ hOneLeUpsilon).trans F.hUpsilonMulLeN).trans (hNLeTop F.r le_rfl)
  have hZLeZTenth : E.Z ≤ E.Z ^ 10 := le_self_pow₀ hOneLeZ (by norm_num)
  have hZFifthLeZTenth : E.Z ^ 5 ≤ E.Z ^ 10 := pow_le_pow_right₀ hOneLeZ (by norm_num)
  have hB := h₂ E (hE.mono (by omega)) F.m (F.S.N 0) (E.weight3 F.v) (F.X.X 0) F.initialSizeParams (nondegenerate_initial_x F)
  have hnB : norm2 F.B ≤ E.Z := (pow_le_pow_iff_left₀ dist_nonneg hZPos.le two_ne_zero).1 hB
  have hS := h₃ E (hE.mono (by omega)) F.m' (fun j : Fin F.S.r => F.e j) (fun _ => F.S.sizeBound3)
    (fun j ω => F.X.U ω j) (by rw [Fintype.card_fin, pow_one]; exact hRLeZ2)
    (fun j => ⟨F.hOneLeM6.trans F.mLeN, F.hMPrimeLeN, F.hMPrimeLeZ, Auxiliary28.AdjacentStep.profile_on_grid F j, F.hUpperAdmissible⟩)
    (fun j => Uniform2.snd (hPairNondegenerate j))
  have hFirstScaledNormLe : norm2 (E.A⁻¹ • DiscretizationSteps.differencePartitionSum F) ≤ E.Z ^ 5 :=
    norm_scaled_partition_sum_le_z_pow_five E F (fun j => F.S.N j)
      (fun j => hNLeTop j (by have := j.isLt; have := F.r_eq; omega)) (residualDigit F) (fun j => Uniform2.toPaired (hPairNondegenerate j))
  have hSecondScaledNormLe : norm2 (E.A⁻¹ • DiscretizationSteps.auxPartitionSum F) ≤ E.Z ^ 5 :=
    norm_scaled_partition_sum_le_z_pow_five E F (fun _ => F.S.sizeBound3) (fun _ => hSizeLeTop) (fun j ω => F.X.U ω j)
      (fun j => Uniform2.snd (hPairNondegenerate j))
  refine ⟨hnB.trans hZLeZTenth, ?_, hSecondScaledNormLe.trans hZFifthLeZTenth⟩
  have h := norm_box_le_add (E := E) (E.combinedOutput (fun j : Fin F.S.r => F.e j) (fun _ => F.S.sizeBound3) (fun j ω => F.X.U ω j))
    (E.A⁻¹ • DiscretizationSteps.differencePartitionSum F)
  have hZSqLeZFifth : E.Z ^ (1 + 1) ≤ E.Z ^ 5 := pow_le_pow_right₀ hOneLeZ (by norm_num)
  have h2 : (2 : ℝ) ≤ E.Z ^ 5 := by linarith [le_self_pow₀ hOneLeZ (by norm_num : (5 : ℕ) ≠ 0)]
  have hTwiceZFifthLeZTenth : 2 * E.Z ^ 5 ≤ E.Z ^ 10 := by
    calc 2 * E.Z ^ 5 ≤ E.Z ^ 5 * E.Z ^ 5 := by gcongr
      _ = E.Z ^ 10 := by ring
  linarith

end ZetaTheory.ZeroDensityData2.DiscretizationSteps.FrameNormBounds

end
