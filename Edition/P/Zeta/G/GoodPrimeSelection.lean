/- Reading edition
Lower bounds sums of log P over primes in [x, 4x] even after excluding few primes, then
averages to select a prime where the local pairing is bounded below.
-/

module
public import P.Zeta.P.ProfileFramesAndLiftedInputs
import P.Zeta.S.SummedLocalPairingLowerBound
import P.ZeroEstimates.P.PrimeLogSumOnFourfoldIntervals
import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

namespace PrimeSelection3

theorem le_sum_log_primes_between {x : ℝ} (hx : 10 ^ 6 ≤ x) : x ≤ ∑ P ∈ primesBetween x (4 * x), Real.log P := by
  classical
  have hmem : ∀ P : Nat.Primes, P ∈ primesBetween x (4 * x) ↔ (P : ℕ) < ⌊4 * x⌋₊ + 1 ∧ x ≤ (P : ℝ) := by
    intro P
    have h1 : P ∈ primesUpTo3 (4 * x) ↔ (P : ℕ) < ⌊4 * x⌋₊ + 1 :=
      (Finset.mem_subtype (p := Nat.Prime) (a := P)).trans Finset.mem_range
    exact (Finset.mem_filter (s := primesUpTo3 (4 * x)) (p := fun P : Nat.Primes => x ≤ (P : ℝ))).trans
      (and_congr_left' h1)
  have heq : ∑ P ∈ primesBetween x (4 * x), Real.log P =
      ∑ p ∈ (Finset.range (⌊4 * x⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)), Real.log p := by
    refine Finset.sum_bij' (fun P _ => (P : ℕ)) (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2.1⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro P hP
      rw [hmem] at hP
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hP.1, P.2, hP.2⟩
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_range] at hp
      exact (hmem _).2 ⟨hp.1, hp.2.2⟩
    · intro P _
      rfl
    · intro p _
      rfl
    · intro P _
      rfl
  rw [heq]
  exact ZeroEstimates.PrimeLogIntervalBounds.self_le_sum_log_primes_four_mul hx

theorem prime_le_upper_of_mem {x y : ℝ} (hy : 0 ≤ y) {P : Nat.Primes} (hP : P ∈ primesBetween x y) : (P : ℝ) ≤ y := by
  have h1 : P ∈ primesUpTo3 y := (Finset.mem_filter.mp hP).1
  have h2 : (P : ℕ) < ⌊y⌋₊ + 1 :=
    Finset.mem_range.mp ((Finset.mem_subtype (p := Nat.Prime) (a := P)).mp h1)
  have h3 : (P : ℕ) ≤ ⌊y⌋₊ := by omega
  have h4 : ((P : ℕ) : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast h3
  exact h4.trans (Nat.floor_le hy)

theorem exists_prime_of_weighted_sum {Ps : Finset Nat.Primes} (f : Nat.Primes → ℝ) (X Y : ℝ)
    (hL : 0 < ∑ P ∈ Ps, Real.log P)
    (h : -X - (∑ P ∈ Ps, Real.log P) * Y ≤ ∑ P ∈ Ps, Real.log P * f P) :
    ∃ P ∈ Ps, -X * (∑ P ∈ Ps, Real.log P)⁻¹ - Y ≤ f P := by
  by_contra hNonzero
  push_neg at hNonzero
  have hne' : Ps.Nonempty := by
    rcases Finset.eq_empty_or_nonempty Ps with h0 | h0
    · rw [h0, Finset.sum_empty] at hL
      exact absurd hL (lt_irrefl 0)
    · exact h0
  have hlt : ∑ P ∈ Ps, Real.log P * f P <
      ∑ P ∈ Ps, Real.log P * (-X * (∑ P ∈ Ps, Real.log P)⁻¹ - Y) :=
    Finset.sum_lt_sum_of_nonempty hne' fun P hP =>
      mul_lt_mul_of_pos_left (hNonzero P hP) (Real.log_pos (by exact_mod_cast P.2.one_lt))
  rw [← Finset.sum_mul] at hlt
  have hinv := mul_inv_cancel₀ hL.ne'
  have e : (∑ P ∈ Ps, Real.log P) * (-X * (∑ P ∈ Ps, Real.log P)⁻¹ - Y) =
      -X - (∑ P ∈ Ps, Real.log P) * Y := by
    linear_combination (-X) * hinv
  linarith

theorem pairing_rename_invariant (w : Setup2) {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0} (N : ℕ) (J : ∀ α, w.VanishingWeights sc (q α) (a α)) (t : ℝ)
    (Ω : σ → ℕ) (P : Nat.Primes) (A : Finset σ) (X : ∀ k : σ × Fin N, SampleDomain → ZMod (q k.1))
    (hX : Uniform2 fun ω k => X k ω) (g : RenamingGroup) :
    w.localPairing2 P (w.stackedOutput N J fun k => rename2 g (X k)) (w.residueQuotientPartitionSum N t Ω P A fun k => rename2 g (X k)) =
      w.localPairing2 P (w.stackedOutput N J X) (w.residueQuotientPartitionSum N t Ω P A X) := by
  have hU : ∀ k, Uniform2 (X k) := ((nondegenerate_family_iff (E := X)).mp hX).1
  have hRenameEquivariant : w.stackedOutput N J (fun k => rename2 g (X k)) = g • w.stackedOutput N J X := by
    unfold Setup2.stackedOutput Setup2.combinedApproximant
    rw [smul_finset_box_sum]
    refine congrArg (coneSum Finset.univ) (funext fun k => ?_)
    exact ((J k.1).eqv g (X k) (hU k)).symm
  have hIndicatorRename : w.residueQuotientPartitionSum N t Ω P A (fun k => rename2 g (X k)) = g • w.residueQuotientPartitionSum N t Ω P A X := by
    unfold Setup2.residueQuotientPartitionSum
    rw [smul_finset_box_sum]
    refine congrArg (coneSum _) (funext fun k => ?_)
    have hl : Loc (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1)) :=
      Loc.comp (hU k).1 (fun v : ZMod (q k.1) => ((v.val : ZMod (P : ℕ)), v.val / Ω k.1))
    rw [smul_comm g t.toNNReal, smul_partitionElement g hl]
    rfl
  have e1 := w.A.placeData_actOn P g (w.residueQuotientPartitionSum N t Ω P A X) (w.stackedOutput N J X) ((w.A.pl P).nu2 (w.residueQuotientPartitionSum N t Ω P A X))
  unfold Setup2.localPairing2
  rw [hRenameEquivariant, hIndicatorRename, EquivariantModel.smul_eq_actOn, EquivariantModel.smul_eq_actOn, e1.1, e1.2]

end PrimeSelection3

theorem sum_log_primes_avoiding_le {T : ℝ} (hT : 4 * 10 ^ 6 ≤ T) (E : Finset Nat.Primes)
    (hE : (E.card : ℝ) * Real.log T ≤ T / 8) :
    T / 8 ≤ ∑ P ∈ primesBetween (T / 4) T \ E, Real.log P := by
  classical
  have hx : (10 : ℝ) ^ 6 ≤ T / 4 := by linarith
  have hLogSum5 := PrimeSelection3.le_sum_log_primes_between hx
  rw [show 4 * (T / 4) = T by ring] at hLogSum5
  have hTNonneg : 0 ≤ T := by linarith
  have hsplit := Finset.sum_filter_add_sum_filter_not (primesBetween (T / 4) T) (fun P => P ∈ E)
    fun P : Nat.Primes => Real.log P
  have hFilteredLogSumLe : ∑ P ∈ (primesBetween (T / 4) T).filter (fun P => P ∈ E), Real.log P ≤ (E.card : ℝ) * Real.log T := by
    calc ∑ P ∈ (primesBetween (T / 4) T).filter (fun P => P ∈ E), Real.log P
        ≤ ∑ P ∈ (primesBetween (T / 4) T).filter (fun P => P ∈ E), Real.log T :=
          Finset.sum_le_sum fun P hP => Real.log_le_log (by exact_mod_cast P.2.pos)
            (PrimeSelection3.prime_le_upper_of_mem hTNonneg (Finset.mem_filter.mp hP).1)
      _ = (((primesBetween (T / 4) T).filter (fun P => P ∈ E)).card : ℝ) * Real.log T := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (E.card : ℝ) * Real.log T := by
          apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by linarith))
          exact_mod_cast Finset.card_le_card fun P hP => (Finset.mem_filter.mp hP).2
  rw [Finset.sdiff_eq_filter]
  linarith

theorem exists_prime_pairing_lower_bound (hH : BandApproximantExists) : ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : Setup2), AdaptedPathDistanceIdentity w.A →
    ∀ (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (S z : ℝ), TowerSandwichBounds c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.VanishingWeights sc (q α) (a α)) (A : Finset σ) (Ps : Finset Nat.Primes),
      Ps ⊆ primesBetween (sc.T / 4) sc.T → sc.T / 8 ≤ ∑ P ∈ Ps, Real.log P →
    ∃ P ∈ Ps, ∀ X : ∀ k : σ × Fin N, SampleDomain → ZMod (q k.1), Uniform2 (fun ω k => X k ω) →
      N * ∑ α ∈ A, totalProfileMass sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 ≤
        w.localPairing2 P (w.stackedOutput N J X) (w.residueQuotientPartitionSum N (heightScale5 sc g) Ω P A X) := by
  obtain ⟨c₂, c₀, hConstantsSpec⟩ := summed_localPairing_lower_bound hH
  refine ⟨max c₀ (c₂ + 3), ?_⟩
  intro c' hc' w hI sc g S z hM σ hσ hSigmaAux N a q Ω hq hF J A Ps hPs hLogSum5
  have hc0 : c₀ ≤ c' := le_trans (le_max_left _ _) hc'
  have hCAddThreeLe : c₂ + 3 ≤ c' := le_trans (le_max_right _ _) hc'
  have hz : (100 : ℝ) ≤ z := hM.logBound2
  have hS : (100 : ℝ) ≤ S := hz.trans hM.valLeOne
  have hS0 : 0 < S := by linarith
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hβ : 0 < g.β := g.betaPos
  have hSPowLeT2 : S ^ c₂ * S ^ 3 ≤ sc.T := by
    rw [← pow_add]
    exact (pow_le_pow_right₀ hS1 hCAddThreeLe).trans hM.hSPowLeT3
  have hMillionLeT : (10 : ℝ) ^ 6 ≤ sc.T := by
    have h3 : S ^ 3 ≤ S ^ c' := pow_le_pow_right₀ hS1 (by omega)
    have hHundredCubeLeSCube : (100 : ℝ) ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ (by norm_num) hS 3
    have e : (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
    linarith [hM.hSPowLeT3]
  have hTPos : 0 < sc.T := by linarith
  have hLogSumPos : 0 < ∑ P ∈ Ps, Real.log P := by linarith
  by_cases hex : ∃ X₀ : ∀ k : σ × Fin N, SampleDomain → ZMod (q k.1), Uniform2 fun ω k => X₀ k ω
  swap
  · push_neg at hex
    obtain ⟨P, hP⟩ : Ps.Nonempty := by
      rcases Finset.eq_empty_or_nonempty Ps with h0 | h0
      · rw [h0, Finset.sum_empty] at hLogSumPos
        exact absurd hLogSumPos (lt_irrefl 0)
      · exact h0
    exact ⟨P, hP, fun X hX => absurd hX (hex X)⟩
  obtain ⟨X₀, hXZeroNondegenerate⟩ := hex
  have hrange : ∀ P ∈ Ps, 3 * Real.exp (g.K * g.η) ≤ (P : ℝ) ∧ (P : ℝ) ≤ sc.T := by
    intro P hP
    have hmem := hPs hP
    have h1 : sc.T / 4 ≤ (P : ℝ) := (Finset.mem_filter.mp hmem).2
    have h2 := PrimeSelection3.prime_le_upper_of_mem hTPos.le hmem
    have h3 := hM.scaled_bound_le
    constructor <;> linarith
  have hl := hConstantsSpec c' hc0 w hI sc g S z hM σ N a q Ω hF J A Ps hrange X₀ hXZeroNondegenerate
  obtain ⟨indexCount, hMr⟩ : ∃ indexCount : ℝ, indexCount = ((Fintype.card σ * N : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hMr] at hl ⊢
  obtain ⟨P, hP, hPrimeEstimate⟩ := PrimeSelection3.exists_prime_of_weighted_sum (Ps := Ps)
    (fun P => w.localPairing2 P (w.stackedOutput N J X₀) (w.residueQuotientPartitionSum N (heightScale5 sc g) Ω P A X₀) -
      N * ∑ α ∈ A, (totalProfileMass sc.n (a α) - g.β / z ^ 2))
    (2 * indexCount * g.β * S ^ c₂) (indexCount * g.β / S ^ 3) hLogSumPos (by refine le_trans (le_of_eq ?_) hl; ring)
  refine ⟨P, hP, fun X hX => ?_⟩
  obtain ⟨gg, hgg⟩ := Uniform2.conj hXZeroNondegenerate hX
  have hXEqRename : X = fun k => rename2 gg (X₀ k) := by
    funext k ω
    exact (congrFun (congrFun hgg ω) k).symm
  subst hXEqRename
  rw [PrimeSelection3.pairing_rename_invariant w N J (heightScale5 sc g) Ω P A X₀ hXZeroNondegenerate gg]
  have hu : 0 ≤ indexCount * g.β := mul_nonneg (by rw [hMr]; positivity) hβ.le
  have hA : S ^ c₂ * (∑ P ∈ Ps, Real.log P)⁻¹ ≤ 8 / S ^ 3 := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ hLogSumPos (by positivity)]
    linarith
  have hDivCubeLeInvSq : 17 / S ^ 3 ≤ 1 / z ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hZSqLeSSq : z ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by linarith) hM.valLeOne 2
    have hS2 : 100 * S ^ 2 ≤ S * S ^ 2 := mul_le_mul_of_nonneg_right hS (sq_nonneg S)
    have e : S * S ^ 2 = S ^ 3 := by ring
    nlinarith [sq_nonneg z]
  have e1 := mul_le_mul_of_nonneg_left hA (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hu)
  have e2 := mul_le_mul_of_nonneg_left hDivCubeLeInvSq hu
  have hneg : 2 * indexCount * g.β * S ^ c₂ * (∑ P ∈ Ps, Real.log P)⁻¹ + indexCount * g.β / S ^ 3 ≤ indexCount * g.β / z ^ 2 := by
    have r1 : 2 * indexCount * g.β * S ^ c₂ * (∑ P ∈ Ps, Real.log P)⁻¹ =
        2 * (indexCount * g.β) * (S ^ c₂ * (∑ P ∈ Ps, Real.log P)⁻¹) := by ring
    have r2 : 2 * (indexCount * g.β) * (8 / S ^ 3) + indexCount * g.β / S ^ 3 = indexCount * g.β * (17 / S ^ 3) := by ring
    have hDivZSqEqMul : indexCount * g.β / z ^ 2 = indexCount * g.β * (1 / z ^ 2) := by ring
    rw [r1, hDivZSqEqMul]
    linarith
  have hsum : (N : ℝ) * ∑ α ∈ A, (totalProfileMass sc.n (a α) - g.β / z ^ 2) =
      N * ∑ α ∈ A, totalProfileMass sc.n (a α) - N * ((A.card : ℝ) * (g.β / z ^ 2)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hcard : (N : ℝ) * ((A.card : ℝ) * (g.β / z ^ 2)) ≤ indexCount * g.β / z ^ 2 := by
    have hc : (A.card : ℝ) ≤ Fintype.card σ := by exact_mod_cast Finset.card_le_univ A
    have hqz : 0 ≤ g.β / z ^ 2 := div_nonneg hβ.le (sq_nonneg z)
    calc (N : ℝ) * ((A.card : ℝ) * (g.β / z ^ 2)) ≤ N * ((Fintype.card σ : ℝ) * (g.β / z ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hqz) (Nat.cast_nonneg N)
      _ = indexCount * g.β / z ^ 2 := by
          rw [hMr]
          push_cast
          ring
  have hDoubleDivZSq : 2 * indexCount * g.β / z ^ 2 = 2 * (indexCount * g.β / z ^ 2) := by ring
  rw [hDoubleDivZSq]
  linarith

end ZetaTheory
