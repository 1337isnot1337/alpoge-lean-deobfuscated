/- Reading edition
Combines first moment identities, box sum norm inequalities, and logarithmic modulus
bounds to obtain zero first moments and polynomial norm bounds for three frame elements.
-/

module

public import P.Zeta.R.ResidualSumNormalization
public import P.Zeta.N.NormBoundsForGatheredProfiles
public import P.Zeta.A.AdjacentStepProfileDifferenceBounds
public import P.Zeta.C.CascadeFrameNondegeneracy

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DiscretizationSteps.ResidualGramBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem first_moment_finset_box_sum (E : ZeroDensityData2 L) {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F) :
    (coneSum s u).mean2 = ∑ i ∈ s, (u i).mean2 := by
  have key : ∀ l : List E.w.W.M.F, (l.foldr (· ⊞₂ ·) 0).mean2 = (l.map Filtration2.mean2).sum := by
    intro l
    induction l with
    | nil => simpa using Filtration2.first_moment_eq_zero2
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, Filtration2.degree_box, ih]
  unfold coneSum
  rw [key, List.map_map]
  exact Finset.sum_map_toList s _

theorem norm_finset_box_sum_le_sum (E : ZeroDensityData2 L) {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F) :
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

theorem first_moment_gather_eq_zero2 (E : ZeroDensityData2 L) {m q : ℕ} [NeZero q] {a : GaloisWeightFamily L} {X : SampleDomain → ResidueVector E.w.D q}
    (h1 : 1 ≤ m) (hn : m ≤ E.sc.n) (ha : GaloisWeightFamily.On2 E.g m a) (hq : IsAdmissibleExtension E.w E.sc m q) (hX : Uniform2 X) :
    (E.ℛ.evalOrZero a q X).mean2 = 0 :=
  (E.indep.size _ _ ⟨m, q, inferInstance, a, a, X, h1, hn, ha, ha, hq, hX, rfl⟩).1.1

theorem log_modulus_le_of_height_approx (E : ZeroDensityData2 L) {m r q : ℕ} (h : E.AdmissibleModulus m r q) (hq : 1 ≤ q) :
    Real.log q ≤ (E.Z ^ 5 + 1) * E.Z := by
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hFiveLeP : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.primeBound
  have hPLeZ : ((E.p.1.P : ℕ) : ℝ) ≤ E.Z := by
    have hm : (E.m₁ : ℝ) ≤ E.index7 := by exact_mod_cast E.hFiberRange
    have h1 : Real.log ((E.p.1.P : ℕ) : ℝ) ≤ E.g.K * E.g.η := by
      rw [← E.clippedFloor, E.primeField]; push_cast
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)) E.g.etaPos.le
    calc ((E.p.1.P : ℕ) : ℝ) = Real.exp (Real.log ((E.p.1.P : ℕ) : ℝ)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (E.g.K * E.g.η) := Real.exp_le_exp.2 h1
      _ ≤ E.Z := E.scaled_bound_le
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
  have hLogPLeZ : Real.log ((E.p.1.P : ℕ) : ℝ) ≤ E.Z :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc Real.log q ≤ (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ) := h2
    _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul h3 hLogPLeZ hLogPNonneg (by positivity)

theorem residual_first_moment_and_norm_bounds (hH : Quantitative2.BandApproximantExists L) : ∃ κ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.DescentStepData,
    F.B.mean2 = 0 ∧ norm2 F.B ≤ E.Z ^ κ ∧ (u₀ F).mean2 = 0 ∧ norm2 (u₀ F) ≤ E.Z ^ κ ∧
      (normalizedDifferencePartitionSum F).mean2 = 0 ∧ norm2 (normalizedDifferencePartitionSum F) ≤ E.Z ^ κ := by
  obtain ⟨c₁, hc₁⟩ := norm_gather_sq_le (L := L)
  obtain ⟨c₂, hc₂⟩ := norm_sum_gather_le (L := L) 1
  refine ⟨8, c₁ + c₂, fun E hE F => ?_⟩
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hOneLeZ : (1 : ℝ) ≤ E.Z := by linarith
  have hm1 : 1 ≤ F.m' := F.hOneLeM6.trans F.mLeN
  have hrLeZ : (F.S.r : ℝ) ≤ E.Z := by
    rw [F.r_eq]; exact (Nat.cast_le.2 F.r_le).trans F.hMPrimeLeZ
  have hfr : Uniform2 (pair2 (fun ω (i : Fin F.S.r) => F.X.X' i ω)
      (fun ω => ((fun i : Fin (F.S.r + 1 - F.S.r) => F.X.X (F.S.r + i) ω), F.X.U ω))) :=
    Local2.ModularCascade.Frame.nondegenerate_prefix_suffix F.X F.S.r le_rfl
  obtain ⟨hXs, -, hi⟩ := nondegenerate_pair_iff.1 hfr
  have hX' : ∀ j : Fin F.S.r, Uniform2 (F.X.X' j) := fun j => (nondegenerate_family_iff.1 hXs).1 j
  have hX0Nondeg : Uniform2 (F.X.X 0) := by
    have h0 := Local2.ModularCascade.Frame.nondegenerate_prefix_suffix F.X 0 (Nat.zero_le _)
    exact (nondegenerate_family_iff.1 (Locality.nondegenerate_fst_of_pair (Locality.nondegenerate_snd_of_pair h0))).1 ⟨0, by omega⟩
  have hForallIndices : ∀ j : Fin F.S.r, Uniform2 (residualDigit F j) := by
    intro j
    have hij : AuxiliaryTheory.PrimeCoordinates.Indep (F.X.X' j) (fun ω => F.X.U ω) :=
      hi.mono (fun x y h => congrFun h j) (fun x y h => congrArg Prod.snd h)
    exact (AuxiliaryTheory.PrimeCoordinates.Indep.shearMatrix (hX' j) hij
      fun u => Equiv.subRight (Local2.ModularCascade.castMod (F.S.N j) (u j))).1
  have hadm : ∀ j : Fin F.S.r, IsAdmissibleExtension E.w E.sc F.m' (F.S.N j) := fun j =>
    F.adm j (by have h1 : (j : ℕ) < F.S.r := j.2; have h2 := F.r_eq; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact first_moment_gather_eq_zero2 E F.initialSizeParams.1 F.initialSizeParams.2.1 F.initialSizeParams.2.2.2.1 F.initialSizeParams.2.2.2.2 hX0Nondeg
  · have h : norm2 F.B ^ 2 ≤ E.Z ^ 2 :=
      hc₁ E (hE.mono (by omega)) F.m (F.S.N 0) (E.weight3 F.v) (F.X.X 0) F.initialSizeParams hX0Nondeg
    have hle : norm2 F.B ≤ E.Z := (pow_le_pow_iff_left₀ (normOf_nonneg _) (by linarith) (by norm_num)).1 h
    exact hle.trans (le_self_pow₀ hOneLeZ (by norm_num))
  · show (coneSum Finset.univ fun j : Fin F.S.r => E.ℛ.evalOrZero (F.e j) (F.S.N j) (F.X.X' j)).mean2 = 0
    rw [first_moment_finset_box_sum E]
    exact Finset.sum_eq_zero fun j _ =>
      first_moment_gather_eq_zero2 E hm1 F.hMPrimeLeN (Auxiliary28.AdjacentStep.profile_on_grid F j) (hadm j) (hX' j)
  · have hcard : (Fintype.card (Fin F.S.r) : ℝ) ≤ E.Z ^ 1 := by
      rw [Fintype.card_fin, pow_one]; exact hrLeZ
    have h := hc₂ E (hE.mono (by omega)) F.m' (fun j : Fin F.S.r => F.e j) (fun j => F.S.N j)
      (fun j => F.X.X' j) hcard
      (fun j => ⟨hm1, F.hMPrimeLeN, F.hMPrimeLeZ, Auxiliary28.AdjacentStep.profile_on_grid F j, hadm j⟩) hX'
    exact h.trans (pow_le_pow_right₀ hOneLeZ (by norm_num))
  · show ((E.A)⁻¹ • differencePartitionSum F).mean2 = 0
    rw [Filtration2.degree_smul]
    have h0 : (differencePartitionSum F).mean2 = 0 := by
      unfold differencePartitionSum
      rw [first_moment_finset_box_sum E]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hm : (partitionValue E.w.W (residualDigit F j)).mean2 = 0 := (E.w.W.degree_norm_embed (partitionPath_isAdapted (hForallIndices j).1)).1
      rw [Filtration2.degree_smul, hm, mul_zero]
    rw [h0, mul_zero]
  · show norm2 ((E.A)⁻¹ • differencePartitionSum F) ≤ E.Z ^ 8
    rw [normOf_smul]
    have hBetaZPos : 0 < E.g.β * E.Z := mul_pos E.g.betaPos (by linarith)
    have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ hBetaZPos.le
    have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
      have h1 : (1 : ℝ) + Fintype.card E.w.D * 1 ≤ (1 + 1) ^ Fintype.card E.w.D :=
        one_add_mul_le_pow (by norm_num) _
      have hP : (2 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast le_trans (by norm_num) E.primeBound
      have h2 : (2 : ℝ) ^ Fintype.card E.w.D ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D :=
        pow_le_pow_left₀ (by norm_num) hP _
      have h3 := E.pow_le
      norm_num at h1
      linarith
    have hZPowFiveAddOneLeSixth : E.Z ^ 5 + 1 ≤ E.Z ^ 6 := by
      have h5 : 1 ≤ E.Z ^ 5 := one_le_pow₀ hOneLeZ
      have h7 : 100 * E.Z ^ 5 ≤ E.Z * E.Z ^ 5 := mul_le_mul_of_nonneg_right hDataZ (by positivity)
      have e : E.Z ^ 6 = E.Z * E.Z ^ 5 := by ring
      rw [e]; linarith
    have hF : ∀ j : Fin F.S.r, norm2 (partitionValue E.w.W (residualDigit F j)) ≤ E.Z ^ 4 := by
      intro j
      have h1 := norm_partition_sq_eq_log_card E (residualDigit F j) (hForallIndices j)
      have hN1 : 1 ≤ F.S.N j := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
      have hj : (j : ℕ) ≤ F.r := by have h1 : (j : ℕ) < F.S.r := j.2; have h2 := F.r_eq; omega
      have hSide := log_modulus_le_of_height_approx E (F.side j hj) hN1
      have hc : (Fintype.card (ResidueVector E.w.D (F.S.N j)) : ℝ) = (F.S.N j : ℝ) ^ Fintype.card E.w.D := by
        simp [ResidueVector, Fintype.card_pi, ZMod.card]
      have hLogNNonneg : 0 ≤ Real.log (F.S.N j : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
      have h2 : norm2 (partitionValue E.w.W (residualDigit F j)) ^ 2 ≤ (E.Z ^ 4) ^ 2 := by
        rw [h1, hc, Real.log_pow]
        calc ((Fintype.card E.w.D : ℕ) : ℝ) * Real.log (F.S.N j) ≤ E.Z * ((E.Z ^ 5 + 1) * E.Z) :=
              mul_le_mul hd hSide hLogNNonneg (by linarith)
          _ ≤ E.Z * (E.Z ^ 6 * E.Z) := by gcongr
          _ = (E.Z ^ 4) ^ 2 := by ring
      exact (pow_le_pow_iff_left₀ (normOf_nonneg _) (by positivity) (by norm_num)).1 h2
    have hσ : ∀ j : Fin F.S.r, ((F.σ j).toNNReal : ℝ) ≤ E.g.β * E.Z := fun j => by
      rw [Real.coe_toNNReal']; exact max_le (F.sigma_le j) hBetaZPos.le
    have hT : norm2 (differencePartitionSum F) ≤ F.S.r * (E.g.β * E.Z * E.Z ^ 4) := by
      unfold differencePartitionSum
      refine (norm_finset_box_sum_le_sum E _ _).trans ?_
      calc ∑ j : Fin F.S.r, norm2 ((F.σ j).toNNReal • partitionValue E.w.W (residualDigit F j)) ≤
            ∑ _j : Fin F.S.r, E.g.β * E.Z * E.Z ^ 4 := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [normOf_smul]
            exact mul_le_mul (hσ j) (hF j) (normOf_nonneg _) hBetaZPos.le
        _ = F.S.r * (E.g.β * E.Z * E.Z ^ 4) := by simp
    rw [NNReal.coe_inv, hA]
    calc (E.g.β * E.Z)⁻¹ * norm2 (differencePartitionSum F) ≤ (E.g.β * E.Z)⁻¹ * (F.S.r * (E.g.β * E.Z * E.Z ^ 4)) :=
          mul_le_mul_of_nonneg_left hT (inv_nonneg.2 hBetaZPos.le)
      _ = F.S.r * E.Z ^ 4 * ((E.g.β * E.Z)⁻¹ * (E.g.β * E.Z)) := by ring
      _ = F.S.r * E.Z ^ 4 := by rw [inv_mul_cancel₀ hBetaZPos.ne', mul_one]
      _ ≤ E.Z * E.Z ^ 4 := mul_le_mul_of_nonneg_right hrLeZ (by positivity)
      _ = E.Z ^ 5 := by ring
      _ ≤ E.Z ^ 8 := pow_le_pow_right₀ hOneLeZ (by norm_num)

end ZetaTheory.ZeroDensityData2.DiscretizationSteps.ResidualGramBounds

end
