/- Reading edition
Combines norm and cardinality estimates to show that the normalized residual partition sum
is flat, polynomially bounded, and fixed by the residual family’s stabilizer.
-/

module

public import P.Zeta.R.ResidualSumNormalization
public import P.Zeta.G.GatheredPartitionSumFlatness
public import P.Zeta.N.NormBoundsForGatheredProfiles
public import P.Zeta.C.CascadeFrameNondegeneracy
public import P.ZeroEstimates.I.IndependentLiftUpdateGramBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DiscretizationSteps.ResidualGramBounds.HeightLemmas2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ResidualNormEstimates

theorem norm_finsetBoxSum_le (E : ZeroDensityData2 L) {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F) :
    norm2 (coneSum s u) ≤ ∑ i ∈ s, norm2 (u i) := by
  have hNormFromZeroAddLe : ∀ x y : E.w.W.M.F, norm2 (x ⊞₂ y) ≤ norm2 x + norm2 y := by
    intro x y
    have h := normOf_box_sq x y
    have hi := (abs_le.mp (abs_inner_le_norm_mul_norm x y)).2
    nlinarith [normOf_nonneg (x ⊞₂ y), normOf_nonneg x, normOf_nonneg y]
  have key : ∀ l : List E.w.W.M.F, norm2 (l.foldr (· ⊞₂ ·) 0) ≤ (l.map norm2).sum := by
    intro l
    induction l with
    | nil => simp [normOf_zero]
    | cons x l ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      exact (hNormFromZeroAddLe _ _).trans (by linarith)
  unfold coneSum
  refine (key _).trans (le_of_eq ?_)
  rw [List.map_map]
  exact Finset.sum_map_toList s _

theorem log_admissible_modulus_le (E : ZeroDensityData2 L) {m r q : ℕ} (h : E.AdmissibleModulus m r q) (hq : 1 ≤ q) :
    Real.log q ≤ (E.Z ^ 5 + 1) * E.Z := by
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hFiveLeP : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.primeBound
  have hqLeTop : q ≤ E.top := by
    rcases h.2.2 with h' | h'
    · have hOneLeUpsilon : 1 ≤ E.Υ := Nat.one_le_pow _ _ (by have := E.primeBound; show 0 < (E.p.1.P : ℕ); omega)
      calc q = q * 1 := (mul_one _).symm
        _ ≤ q * E.Υ := Nat.mul_le_mul_left _ hOneLeUpsilon
        _ ≤ E.top := h'
    · exact h'.le
  have hqRealPos : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : (q : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by
    have h0 : (q : ℝ) ≤ (E.top : ℝ) := by exact_mod_cast hqLeTop
    simpa [ZeroDensityData2.top, ZeroDensityData2.P] using h0
  have h2 := Real.log_le_log hqRealPos h1
  rw [Real.log_pow] at h2
  have h3 : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hLogPNonneg : 0 ≤ Real.log ((E.p.1.P : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  have hPLeZ : ((E.p.1.P : ℕ) : ℝ) ≤ E.Z := by
    have hm : (E.m₁ : ℝ) ≤ E.index7 := by exact_mod_cast E.hFiberRange
    have h1 : Real.log ((E.p.1.P : ℕ) : ℝ) ≤ E.g.K * E.g.η := by
      rw [← E.clippedFloor, E.primeField]; push_cast
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)) E.g.etaPos.le
    calc ((E.p.1.P : ℕ) : ℝ) = Real.exp (Real.log ((E.p.1.P : ℕ) : ℝ)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (E.g.K * E.g.η) := Real.exp_le_exp.2 h1
      _ ≤ E.Z := E.scaled_bound_le
  have hLogPLeZ : Real.log ((E.p.1.P : ℕ) : ℝ) ≤ E.Z :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc Real.log q ≤ (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ) := h2
    _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul h3 hLogPLeZ hLogPNonneg (by positivity)

theorem card_dimension_le (E : ZeroDensityData2 L) : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
  have h1 : (1 : ℝ) + Fintype.card E.w.D * 1 ≤ (1 + 1) ^ Fintype.card E.w.D :=
    one_add_mul_le_pow (by norm_num) _
  have hP : (2 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast le_trans (by norm_num) E.primeBound
  have h2 : (2 : ℝ) ^ Fintype.card E.w.D ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D :=
    pow_le_pow_left₀ (by norm_num) hP _
  have h3 := E.pow_le
  norm_num at h1
  linarith

end ResidualNormEstimates

theorem residual_flat_bounded_fixed : ∃ κ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.DescentStepData,
    E.IsFlatAt (normalizedDifferencePartitionSum F) ∧ norm2 (normalizedDifferencePartitionSum F) ≤ E.Z ^ κ ∧ Invariant2 (fun ω (j : Fin F.S.r) => residualDigit F j ω) (normalizedDifferencePartitionSum F) := by
  obtain ⟨c, hc⟩ := ZetaTheory.GatheredSumEstimates.isFlatAt_boxSum_gather_partition (L := L) 8
  refine ⟨8, c, fun E hE F => ?_⟩
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hOneLeZ : (1 : ℝ) ≤ E.Z := by linarith
  have hrLeZ : (F.S.r : ℝ) ≤ E.Z := by
    rw [F.r_eq]; exact (Nat.cast_le.2 F.r_le).trans F.hMPrimeLeZ
  have hfr : Uniform2 (pair2 (fun ω (i : Fin F.S.r) => F.X.X' i ω)
      (fun ω => ((fun i : Fin (F.S.r + 1 - F.S.r) => F.X.X (F.S.r + i) ω), F.X.U ω))) :=
    Local2.ModularCascade.Frame.nondegenerate_prefix_suffix F.X F.S.r le_rfl
  obtain ⟨hXs, -, hi⟩ := nondegenerate_pair_iff.1 hfr
  have hX' : ∀ j : Fin F.S.r, Uniform2 (F.X.X' j) := fun j => (nondegenerate_family_iff.1 hXs).1 j
  have hForallIndices : ∀ j : Fin F.S.r, Uniform2 (residualDigit F j) := by
    intro j
    have hij : AuxiliaryTheory.PrimeCoordinates.Indep (F.X.X' j) (fun ω => F.X.U ω) :=
      hi.mono (fun x y h => congrFun h j) (fun x y h => congrArg Prod.snd h)
    exact (AuxiliaryTheory.PrimeCoordinates.Indep.shearMatrix (hX' j) hij
      fun u => Equiv.subRight (Local2.ModularCascade.castMod (F.S.N j) (u j))).1
  have hBetaZPos : 0 < E.g.β * E.Z := mul_pos E.g.betaPos (by linarith)
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ hBetaZPos.le
  have hσ : ∀ j : Fin F.S.r, ((F.σ j).toNNReal : ℝ) ≤ E.g.β * E.Z := fun j => by
    rw [Real.coe_toNNReal']; exact max_le (F.sigma_le j) hBetaZPos.le
  have hInvAMulSigmaLeOne : ∀ j : Fin F.S.r, (E.A)⁻¹ * (F.σ j).toNNReal ≤ 1 := by
    intro j
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_inv, hA, NNReal.coe_one,
      inv_mul_le_iff₀ hBetaZPos, mul_one]
    exact hσ j
  have hw : normalizedDifferencePartitionSum F = coneSum Finset.univ fun j : Fin F.S.r =>
      ((E.A)⁻¹ * (F.σ j).toNNReal) • partitionValue E.w.W (residualDigit F j) := by
    show (E.A)⁻¹ • differencePartitionSum F = _
    unfold differencePartitionSum
    rw [PrimeCoordinates.smul_box_sum]
    congr 1
    funext j
    rw [smul_smul]
  have hLogCardLeZPowEight : ∀ j : Fin F.S.r, Real.log (Fintype.card (ResidueVector E.w.D (F.S.N j))) ≤ E.Z ^ 8 := by
    intro j
    have hN1 : 1 ≤ F.S.N j := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    have hj : (j : ℕ) ≤ F.r := by have h1 : (j : ℕ) < F.S.r := j.2; have h2 := F.r_eq; omega
    have hl := ResidualNormEstimates.log_admissible_modulus_le E (F.side j hj) hN1
    have hcd : (Fintype.card (ResidueVector E.w.D (F.S.N j)) : ℝ) = (F.S.N j : ℝ) ^ Fintype.card E.w.D := by
      simp [ResidueVector, Fintype.card_pi, ZMod.card]
    have hLogNNonneg : 0 ≤ Real.log (F.S.N j : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
    have hZPowFiveAddOneLeSixth : E.Z ^ 5 + 1 ≤ E.Z ^ 6 := by
      have h5 : 1 ≤ E.Z ^ 5 := one_le_pow₀ hOneLeZ
      have h7 : 100 * E.Z ^ 5 ≤ E.Z * E.Z ^ 5 := mul_le_mul_of_nonneg_right hDataZ (by positivity)
      have e : E.Z ^ 6 = E.Z * E.Z ^ 5 := by ring
      rw [e]; linarith
    rw [hcd, Real.log_pow]
    calc ((Fintype.card E.w.D : ℕ) : ℝ) * Real.log (F.S.N j) ≤ E.Z * ((E.Z ^ 5 + 1) * E.Z) :=
          mul_le_mul (ResidualNormEstimates.card_dimension_le E) hl hLogNNonneg (by linarith)
      _ ≤ E.Z * (E.Z ^ 6 * E.Z) := by gcongr
      _ = E.Z ^ 8 := by ring
  have hF : ∀ j : Fin F.S.r, norm2 (partitionValue E.w.W (residualDigit F j)) ≤ E.Z ^ 4 := by
    intro j
    have h2 : norm2 (partitionValue E.w.W (residualDigit F j)) ^ 2 ≤ (E.Z ^ 4) ^ 2 := by
      rw [norm_partition_sq_eq_log_card E _ (hForallIndices j), show (E.Z ^ 4) ^ 2 = E.Z ^ 8 by ring]
      exact hLogCardLeZPowEight j
    exact (pow_le_pow_iff_left₀ (normOf_nonneg _) (by positivity) (by norm_num)).1 h2
  refine ⟨?_, ?_, ?_⟩
  · have hT := hc E hE (ν := Empty) (μ := Fin F.S.r) 0 (fun i => i.elim) (fun _ => 1)
      (fun i => i.elim) (fun j => ResidueVector E.w.D (F.S.N j)) (fun j => residualDigit F j) (fun _ => 0)
      (fun j => (E.A)⁻¹ * (F.σ j).toNNReal)
      (by rw [Fintype.card_empty, Nat.cast_zero]; positivity)
      (by rw [Fintype.card_fin]; exact hrLeZ.trans (le_self_pow₀ hOneLeZ (by norm_num)))
      (fun i => i.elim) (fun i => i.elim) hForallIndices hLogCardLeZPowEight (fun i => i.elim) hInvAMulSigmaLeOne
    rw [hw]
    simpa only [Finset.univ_eq_empty, finsetBoxSum_empty, zero_box] using hT
  · rw [hw]
    refine (ResidualNormEstimates.norm_finsetBoxSum_le E _ _).trans ?_
    calc ∑ j : Fin F.S.r, norm2 (((E.A)⁻¹ * (F.σ j).toNNReal) • partitionValue E.w.W (residualDigit F j))
          ≤ ∑ _j : Fin F.S.r, E.Z ^ 4 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [normOf_smul]
          calc _ ≤ 1 * E.Z ^ 4 :=
                mul_le_mul (by exact_mod_cast hInvAMulSigmaLeOne j) (hF j) (normOf_nonneg _) zero_le_one
            _ = E.Z ^ 4 := one_mul _
      _ = F.S.r * E.Z ^ 4 := by simp
      _ ≤ E.Z * E.Z ^ 4 := mul_le_mul_of_nonneg_right hrLeZ (by positivity)
      _ = E.Z ^ 5 := by ring
      _ ≤ E.Z ^ 8 := pow_le_pow_right₀ hOneLeZ (by norm_num)
  · rw [hw]
    refine ZeroEstimates.Field.Quantitative2.LowerBound.MainReduction11.fixed_by_stabilizer_finset_box_sum4 E.w Finset.univ fun j _ => ?_
    have h0 : Invariant2 (fun ω (i : Fin F.S.r) => residualDigit F i ω) (partitionValue E.w.W (residualDigit F j)) :=
      (partitionElement_fixedByStabilizer (hForallIndices j).1).mono fun ω ω' h => congrFun h j
    intro g hg
    rw [smul_comm, h0 g hg]

end ZetaTheory.ZeroDensityData2.DiscretizationSteps.ResidualGramBounds.HeightLemmas2

end
