/- Reading edition
Defines level indicators and flattened band profiles of admissible profile splittings,
proves their support separation and Frobenius injectivity, and bounds energy distances and
correlations by flattened sums plus explicit errors.
-/

module

public import P.Zeta.C.ChebotarevStylePrimeSums
public import P.Zeta.F.FrobeniusShiftedPairingSum
public import P.Zeta.S.SummedBlockProfileError
public import P.Zeta.S.SchemeSumLowerBound

@[expose] public section

noncomputable section

open scoped BigOperators NNReal

namespace ZetaTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def levelIndicator2 (a₀ : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ≥0 := fun d μ =>
  if 0 < μ ∧ (d : ℝ) < f (Real.log (a₀ / μ)) then 1 else 0

def indicatorProfile2 (a₀ : ℝ) (f : (L ≃ₐ[ℚ] L) → ℝ → ℝ) : GaloisWeightFamily L := fun τ => levelIndicator2 a₀ (f τ)

namespace ZeroDensityData2

variable (E : ZeroDensityData2 L)

def flat (a₀ : ℝ) (f : (L ≃ₐ[ℚ] L) → ℝ → ℝ) : DepthProfile L := fun τ j =>
  ⌊sInf ((fun μ => f τ (Real.log (a₀ / μ))) '' E.bandSet j)⌋₊


section Block

variable {E} {κ : Type} [Fintype κ] {a₀ : ℝ} {S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}

structure AdmissibleSplitting (E : ZeroDensityData2 L) (a₀ : ℝ) (S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ) (n J : ℕ) : Prop where
  haZeroPos2 : 0 < a₀
  nonneg : ∀ k τ u, 0 ≤ S k τ u
  nat : ∀ k τ u, ∃ m : ℕ, S k τ u = m
  sum_le : ∀ τ u, ∑ k, S k τ u ≤ n
  hDisjoint7 : ∀ k k' τ u, k ≠ k' → S k τ u = 0 ∨ S k' τ u = 0
  joinShiftedUnit : ∀ k, ∃ u₀ : ℝ, ∀ τ u, S k τ u ≠ 0 → u₀ ≤ u ∧ u ≤ u₀ + Real.log 2
  supp : ∀ k τ u, S k τ u ≠ 0 → E.g.β < a₀ * Real.exp (-u) ∧ a₀ * Real.exp (-u) ≤ E.bandScale (E.index7 - E.m₁)
  boundedBreakpoints : ∀ τ, ∃ s : Finset ℝ, s.card ≤ J ∧
    ∀ k u u', (∀ v ∈ s, v < min u u' ∨ max u u' < v) → S k τ u = S k τ u'

theorem flat_le_of_mem_band {f : (L ≃ₐ[ℚ] L) → ℝ → ℝ} (hf : ∀ τ u, 0 ≤ f τ u) (τ : L ≃ₐ[ℚ] L) {j : ℕ}
    {μ : ℝ} (hμ : μ ∈ E.bandSet j) : (E.flat a₀ f τ j : ℝ) ≤ f τ (Real.log (a₀ / μ)) :=
  LogBlockApproximation.blockInfScheme_le_value hf τ hμ

theorem flat_eq_of_const_on_band {f : (L ≃ₐ[ℚ] L) → ℝ → ℝ} (hNatValued : ∀ τ u, ∃ m : ℕ, f τ u = m) {τ : L ≃ₐ[ℚ] L}
    {j : ℕ} {μ : ℝ} (hμ : μ ∈ E.bandSet j)
    (hc : ∀ μ' ∈ E.bandSet j, f τ (Real.log (a₀ / μ')) = f τ (Real.log (a₀ / μ))) :
    (E.flat a₀ f τ j : ℝ) = f τ (Real.log (a₀ / μ)) :=
  LogBlockApproximation.blockInfScheme_eq_of_constant hNatValued hμ hc

theorem comparison_of_pointwise_bound (h : AdmissibleSplitting E a₀ S n J) (k : κ) (τ : L ≃ₐ[ℚ] L) (j : ℕ) : E.flat a₀ (S k) τ j ≤ n := by
  have h1 := flat_le_of_mem_band (a₀ := a₀) (h.nonneg k) τ (LogBlockApproximation.right_endpoint_mem_block E j)
  have h2 : S k τ (Real.log (a₀ / (E.bandScale j * Real.exp E.bandWidth))) ≤ n :=
    le_trans (Finset.single_le_sum (f := fun k => S k τ (Real.log (a₀ / (E.bandScale j * Real.exp E.bandWidth))))
      (fun k _ => h.nonneg k τ _) (Finset.mem_univ k)) (h.sum_le τ _)
  exact_mod_cast h1.trans h2

theorem ne_zero_at_band_point_of_flat (h : AdmissibleSplitting E a₀ S n J) {k : κ} {σ : L ≃ₐ[ℚ] L} {i : ℕ}
    (hNonzero : E.flat a₀ (S k) σ i ≠ 0) :
    S k σ (Real.log a₀ - Real.log E.g.β - i * E.N₁ * E.g.η - E.bandWidth) ≠ 0 := by
  have h1 := flat_le_of_mem_band (a₀ := a₀) (h.nonneg k) σ (LogBlockApproximation.right_endpoint_mem_block E i)
  rw [LogBlockApproximation.log_div_block_right_endpoint E h.haZeroPos2] at h1
  have h2 : (1 : ℝ) ≤ E.flat a₀ (S k) σ i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hNonzero
  intro h0
  rw [h0] at h1
  linarith

theorem false_of_far_apart_flat_supports (h : AdmissibleSplitting E a₀ S n J) (k : κ) {σ σ' : L ≃ₐ[ℚ] L} {i i' : ℕ}
    (hx : E.flat a₀ (S k) σ i ≠ 0) (hx' : E.flat a₀ (S k) σ' i' ≠ 0) (hii : i' + E.m₁ ≤ i) : False := by
  obtain ⟨u₀, hUZero⟩ := h.joinShiftedUnit k
  have A := hUZero σ _ (ne_zero_at_band_point_of_flat h hx)
  have B := hUZero σ' _ (ne_zero_at_band_point_of_flat h hx')
  have hFiveLeP : (5 : ℝ) ≤ E.P := by exact_mod_cast E.primeBound
  have hP : Real.log 2 < Real.log E.P := Real.log_lt_log (by norm_num) (by linarith)
  have hProductEqLogP : ((E.N₁ : ℝ) * E.m₁ * E.g.η) = Real.log E.P := E.clippedFloor
  have hii' : ((i' : ℝ) + E.m₁) ≤ i := by exact_mod_cast hii
  have hN : (0 : ℝ) ≤ E.N₁ * E.g.η := mul_nonneg (Nat.cast_nonneg _) E.g.etaPos.le
  have : ((i' : ℝ) + E.m₁) * (E.N₁ * E.g.η) ≤ i * (E.N₁ * E.g.η) := mul_le_mul_of_nonneg_right hii' hN
  nlinarith

theorem frobenius_normalize_injective_on_support (h : AdmissibleSplitting E a₀ S n J) (k : κ) {x x' : (L ≃ₐ[ℚ] L) × ℕ} (hx : E.flat a₀ (S k) x.1 x.2 ≠ 0)
    (hx' : E.flat a₀ (S k) x'.1 x'.2 ≠ 0) (ht : E.frobeniusNormalize x = E.frobeniusNormalize x') : x = x' := by
  obtain ⟨τ, j⟩ := x
  obtain ⟨τ', j'⟩ := x'
  simp only [frobeniusNormalize, Prod.mk.injEq] at ht
  obtain ⟨h1, h2⟩ := ht
  generalize hq : (E.index7 - 1 - j) / E.m₁ = q at h1 h2
  generalize hq' : (E.index7 - 1 - j') / E.m₁ = q' at h1 h2
  rcases lt_trichotomy q q' with hlt | heq | hgt
  · exfalso
    have := Nat.mul_le_mul_right E.m₁ (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at this
    exact false_of_far_apart_flat_supports h k hx hx' (by omega)
  · subst heq
    have hj : j = j' := by omega
    subst hj
    rw [mul_left_cancel h1]
  · exfalso
    have := Nat.mul_le_mul_right E.m₁ (Nat.succ_le_of_lt hgt)
    rw [Nat.succ_mul] at this
    exact false_of_far_apart_flat_supports h k hx' hx (by omega)

open Classical in
theorem sum_flat_fibre_le (h : AdmissibleSplitting E a₀ S n J) {M : ℝ}
    (hM : ∀ τ u, ∑ i ∈ Finset.range (E.index7 + 1), ∑ k, S k (E.Frame2 ^ i * τ) (u + i * Real.log E.P) ≤ M)
    (t : (L ≃ₐ[ℚ] L) × ℕ) :
    ∑ k, ∑ x ∈ (Finset.univ ×ˢ Finset.range E.index7).filter (fun x => E.frobeniusNormalize x = t),
      (E.flat a₀ (S k) x.1 x.2 : ℝ) ≤ M := by
  set F := (Finset.univ ×ˢ Finset.range E.index7).filter (fun x => E.frobeniusNormalize x = t) with hF
  set u := Real.log a₀ - Real.log E.g.β - t.2 * E.N₁ * E.g.η - E.bandWidth with hu
  let q : (L ≃ₐ[ℚ] L) × ℕ → ℕ := fun x => (E.index7 - 1 - x.2) / E.m₁
  have key : ∀ x ∈ F, x.1 = E.Frame2 ^ q x * t.1 ∧ x.2 + q x * E.m₁ = t.2 := by
    intro x hx
    have ht := (Finset.mem_filter.1 hx).2
    simp only [frobeniusNormalize, Prod.ext_iff] at ht
    refine ⟨?_, ht.2⟩
    rw [← ht.1, ← mul_assoc, inv_pow, mul_inv_cancel, one_mul]
  have hProductEqLogP : Real.log E.P = (E.N₁ : ℝ) * E.m₁ * E.g.η := E.clippedFloor.symm
  have hb : ∀ k, ∀ x ∈ F, (E.flat a₀ (S k) x.1 x.2 : ℝ) ≤
      S k (E.Frame2 ^ q x * t.1) (u + q x * Real.log E.P) := by
    intro k x hx
    obtain ⟨h1, h2⟩ := key x hx
    have hm := flat_le_of_mem_band (a₀ := a₀) (h.nonneg k) x.1 (LogBlockApproximation.right_endpoint_mem_block E x.2)
    rw [LogBlockApproximation.log_div_block_right_endpoint E h.haZeroPos2] at hm
    convert hm using 2
    · exact h1.symm
    · rw [hu, hProductEqLogP, ← h2]; push_cast; ring
  have inj : ∀ x ∈ F, ∀ y ∈ F, q x = q y → x = y := by
    intro x hx y hy hxy
    obtain ⟨hx1, hx2⟩ := key x hx
    obtain ⟨hy1, hy2⟩ := key y hy
    refine Prod.ext ?_ ?_
    · rw [hx1, hy1, hxy]
    · rw [hxy] at hx2; omega
  have sub : F.image q ⊆ Finset.range (E.index7 + 1) := by
    intro i hi
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hi
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _) |>.trans
      (Nat.sub_le _ _)))
  calc ∑ k, ∑ x ∈ F, (E.flat a₀ (S k) x.1 x.2 : ℝ)
      ≤ ∑ k, ∑ x ∈ F, S k (E.Frame2 ^ q x * t.1) (u + q x * Real.log E.P) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun x hx => hb k x hx
    _ = ∑ x ∈ F, ∑ k, S k (E.Frame2 ^ q x * t.1) (u + q x * Real.log E.P) := Finset.sum_comm
    _ = ∑ i ∈ F.image q, ∑ k, S k (E.Frame2 ^ i * t.1) (u + i * Real.log E.P) :=
        (Finset.sum_image (f := fun i : ℕ => ∑ k, S k (E.Frame2 ^ i * t.1) (u + i * Real.log E.P)) inj).symm
    _ ≤ ∑ i ∈ Finset.range (E.index7 + 1), ∑ k, S k (E.Frame2 ^ i * t.1) (u + i * Real.log E.P) :=
        Finset.sum_le_sum_of_subset_of_nonneg sub fun i _ _ => Finset.sum_nonneg fun k _ => h.nonneg _ _ _
    _ ≤ M := hM t.1 u

theorem sum_energy_distance_le (h : AdmissibleSplitting E a₀ S n J) (m : ℕ) :
    ∑ k, energyDistanceSq m (indicatorProfile2 a₀ (S k)) (E.weightLevelSet (E.flat a₀ (S k))) ≤
      Fintype.card (L ≃ₐ[ℚ] L) * n * (E.index7 * E.g.η + J * (E.bandWidth + 2 * E.g.η)) :=
  LogBlockApproximation.sum_level_set_error_le E h.haZeroPos2 h.nonneg h.nat h.sum_le h.supp h.boundedBreakpoints m

theorem correlation_sub_error_le_flattened (h : AdmissibleSplitting E a₀ S n J) (Z U : ℝ) :
    a₀ * singlePrimeCorrelation E.P E.Frame2 Z U (∑ k, S k) -
        8 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 2 * E.bandScale (E.index7 - E.m₁) / E.P *
          ((J + 1) * E.bandWidth + 1 / ((E.N₁ : ℝ) - 1)) ≤
      E.weightedShiftCorrelation (fun τ j => ∑ k, E.flat a₀ (S k) τ j) := by
  classical
  choose s hs hConstAwayBreakpoints using h.boundedBreakpoints
  have hSumFunEq : (∑ k, S k) = fun τ u => ∑ k, S k τ u := by
    funext τ u
    simp only [Finset.sum_apply]
  rw [hSumFunEq]
  refine LogBlockApproximation.scaled_comparison_le E h.haZeroPos2 (s := s) (fun σ u => Finset.sum_nonneg fun k _ => h.nonneg k σ u)
    (fun σ u => h.sum_le σ u) ?_ hs ?_ ?_ Z U
  · intro σ u hNonzero
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hNonzero
    exact h.supp k σ u hk
  · intro σ u u' hWitness
    exact Finset.sum_congr rfl fun k _ => hConstAwayBreakpoints σ k u u' hWitness
  · intro σ j _ hWitness μ hμ
    have hconst : ∀ k, ∀ μ' ∈ E.bandSet j, S k σ (Real.log (a₀ / μ')) = S k σ (Real.log (a₀ / μ)) :=
      fun k => LogBlockApproximation.constant_on_block_of_avoids_breaks E h.haZeroPos2 (hConstAwayBreakpoints σ k) hWitness hμ
    show ∑ k, S k σ (Real.log (a₀ / μ)) = ((∑ k, E.flat a₀ (S k) σ j : ℕ) : ℝ)
    push_cast
    exact Finset.sum_congr rfl fun k _ => (flat_eq_of_const_on_band (h.nat k) hμ (hconst k)).symm

end Block

end ZeroDensityData2

end ZetaTheory
