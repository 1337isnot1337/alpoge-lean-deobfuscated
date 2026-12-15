/- Reading edition
Defines chosen and split residue coordinates with an assembly map, proves fibre balance
and nondegeneracy, bounds weighted logarithms by prime logarithms, and assembles a modulus
reduction estimate.
-/

module
public import P.Zeta.P.ProfileFramesAndLiftedInputs
public import P.Zeta.C.CombinedApproximantPathApproximation
public import P.Zeta.P.PrimeProductModulusCover
public import P.Zeta.L.LiftedInputsLocalPairingBound
public import P.Zeta.P.PolarCombinationPathApproximation
public import P.Zeta.C.CellStableGradedFamily
public import P.Zeta.G.GradedFamilyProjection
public import P.Zeta.D.DigitDecompositionCellDistance
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.Zeta.S.SplitFamilyDistanceEstimate
public import P.Zeta.C.ChannelSplitFinalEstimate

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

namespace ResidueAssembly

section Helpers

variable (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ) (q q' degreeVec : σ → ℕ)
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (degreeVec α)]

theorem balanced_rootSet_map : isBalancedMap (assembleCoordinates N ch q q' degreeVec) := by
  intro c
  let e : {p : SelectedCoordinatePairs N ch q degreeVec × IsFiberStable N ch q q' // assembleCoordinates N ch q q' degreeVec p = c} ≃
      (∀ k : {k : σ × Fin N // k.1 ∈ ch}, ZMod (degreeVec k.1.1)) ×
        (∀ k : {k : σ × Fin N // k.1 ∈ ch}, ZMod (q' k.1.1)) :=
    { toFun := fun p => (fun k => (p.1.1 k).2, p.1.2.1)
      invFun := fun ex => ⟨(fun k => (c k.1 - (((ex.1 k).val : ℕ) : ZMod (q k.1.1)) -
          ((degreeVec k.1.1 * (ex.2 k).val : ℕ) : ZMod (q k.1.1)), ex.1 k), ex.2, fun k => c k.1), by
        funext k
        by_cases h : k.1 ∈ ch
        · simp only [assembleCoordinates, dif_pos h]
          abel
        · simp only [assembleCoordinates, dif_neg h]⟩
      left_inv := by
        rintro ⟨⟨C, X', Z⟩, rfl⟩
        refine Subtype.ext (Prod.ext (funext fun k => Prod.ext ?_ rfl) (Prod.ext rfl (funext fun k => ?_)))
        · simp only [assembleCoordinates, dif_pos k.2]
          abel
        · simp only [assembleCoordinates, dif_neg k.2]
      right_inv := fun ex => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.piEquivPiSubtypeProd (fun k : σ × Fin N => k.1 ∈ ch) fun k => ZMod (q k.1))]
  simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card]
  rw [Finset.prod_mul_distrib]
  ring

theorem balanced_fst {Γ Δ : Type} [Fintype Γ] [Fintype Δ] : isBalancedMap (Prod.fst : Γ × Δ → Γ) := by
  intro c
  let e : {p : Γ × Δ // p.1 = c} ≃ Δ :=
    { toFun := fun p => p.1.2
      invFun := fun d => ⟨(c, d), rfl⟩
      left_inv := by
        rintro ⟨⟨a, d⟩, rfl⟩
        rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem weighted_log_sum_le_prime_logs {σ : Type} [DecidableEq σ] {m : ℕ} (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ)
    (ch : Finset σ) (hA : ∀ j, A j ⊆ ch) (d L : σ → ℝ) (hd : ∀ α, 0 ≤ d α)
    (hL : ∀ α ∈ ch, L α ≤ Real.log (primeProductOf Q A α)) :
    ∑ α ∈ ch, d α * L α ≤ ∑ j, Real.log (Q j) * ∑ α ∈ A j, d α := by
  have hsplit : ∀ α, Real.log (primeProductOf Q A α) =
      ∑ j ∈ Finset.univ.filter (fun j => α ∈ A j), Real.log (Q j) := by
    intro α
    unfold primeProductOf
    rw [Nat.cast_prod, Real.log_prod]
    intro j _
    exact_mod_cast (Q j).2.ne_zero
  calc ∑ α ∈ ch, d α * L α ≤ ∑ α ∈ ch, d α * Real.log (primeProductOf Q A α) :=
        Finset.sum_le_sum fun α hα => mul_le_mul_of_nonneg_left (hL α hα) (hd α)
    _ = ∑ α ∈ ch, ∑ j ∈ Finset.univ.filter (fun j => α ∈ A j), d α * Real.log (Q j) := by
        simp only [hsplit, Finset.mul_sum]
    _ = ∑ j, ∑ α ∈ A j, d α * Real.log (Q j) := by
        rw [Finset.sum_comm' (t' := Finset.univ) (s' := A)]
        intro α j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        exact ⟨fun h => h.2, fun h => ⟨hA j h, h⟩⟩
    _ = ∑ j, Real.log (Q j) * ∑ α ∈ A j, d α := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => mul_comm _ _

end Helpers

end ResidueAssembly

section Construction3

variable (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ) (q q' degreeVec : σ → ℕ)

abbrev ChosenDigits : Type := ∀ k : {k : σ × Fin N // k.1 ∈ ch}, ZMod (q k.1.1) × ZMod (degreeVec k.1.1)

abbrev SplitCoords : Type :=
  (∀ k : {k : σ × Fin N // k.1 ∈ ch}, ZMod (q' k.1.1)) × (∀ k : {k : σ × Fin N // k.1 ∉ ch}, ZMod (q k.1.1))

def assembleResidues (p : ChosenDigits N ch q degreeVec × SplitCoords N ch q q') : ∀ k : σ × Fin N, ZMod (q k.1) := fun k =>
  if h : k.1 ∈ ch then
    (p.1 ⟨k, h⟩).1 + (((p.1 ⟨k, h⟩).2.val : ℕ) : ZMod (q k.1)) + ((degreeVec k.1 * (p.2.1 ⟨k, h⟩).val : ℕ) : ZMod (q k.1))
  else p.2.2 ⟨k, h⟩

variable [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (degreeVec α)]

theorem nondegenerate_assembleResidues (Z : SampleDomain → ChosenDigits N ch q degreeVec × SplitCoords N ch q q') (hDataZ : Uniform2 Z) :
    Uniform2 fun o => assembleResidues N ch q q' degreeVec (Z o) :=
  Uniform2.comp hDataZ (ResidueAssembly.balanced_rootSet_map N ch q q' degreeVec)

theorem nondegenerate_fst (Z : SampleDomain → ChosenDigits N ch q degreeVec × SplitCoords N ch q q') (hDataZ : Uniform2 Z) :
    Uniform2 fun o => (Z o).1 :=
  Uniform2.comp hDataZ ResidueAssembly.balanced_fst

def projectedGradedFamily {w : Setup2} (y : StructuralData w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) : StructuralData w (SplitCoords N ch q q') :=
  StructuralData.proj (StructuralData.addFamily (y.comap2 (assembleResidues N ch q q' degreeVec) (nondegenerate_assembleResidues N ch q q' degreeVec))
    ((StructuralData.scaledPartitionFamily (Γ := ChosenDigits N ch q degreeVec) ρ).comap2 Prod.fst (nondegenerate_fst N ch q q' degreeVec)))

end Construction3

theorem exists_modulus_reduction_bound (hH : BandApproximantExists) : ∃ c : ℕ, ∀ (w : Setup2), AdaptedPathDistanceIdentity w.A →
    ∀ (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (S z : ℝ), TowerSandwichBounds c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω →
    ∀ (J : ∀ α, w.VanishingWeights sc (q α) (a α)) (M : σ → ℕ), (∀ α, (q α : ℝ) * (g.β * sc.T) ^ c ≤ M α) →
      (∀ α, Real.log (M α) + z ≤ sc.T / 2) →
      (∀ α (Q : ℕ) [NeZero Q], M α ≤ Q → Q ≤ M α * q α → Nonempty (w.VanishingWeights sc Q (a α))) →
    ∀ (ch : Finset σ) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
      (∀ α ∈ ch, (5 : ℝ) ^ sc.n * sc.T ^ c ≤ q' α) → (∀ α ∈ ch, (q' α : ℝ) * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (ζ' : ∀ α, α ∈ ch → CellStableFamily w sc (q' α) (a α)),
      (∀ α (h : α ∈ ch) (X : SampleDomain → ZMod (q' α)), Uniform2 X →
        |norm2 ((ζ' α h).Y X) ^ 2 - crossEnergy sc.n (a α) (a α)| ≤ 1 / sc.T) →
    ∀ (y : StructuralData w (∀ k : σ × Fin N, ZMod (q k.1))) (R D o ε : ℝ),
      (∀ X : SampleDomain → ∀ k : σ × Fin N, ZMod (q k.1), Uniform2 X → w.PathApproximation (y.Y X) R D o ∧
        dist (y.Y X) (w.stackedOutput N J fun k ω => X ω k) ≤ ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) →
      1 ≤ R → R ≤ sc.T → 0 ≤ D → D ≤ g.β * sc.T → 0 ≤ o → o ≤ (S ^ 10)⁻¹ → 0 ≤ ε → ε ≤ 1 →
    ∃ (degreeVec : σ → ℕ) (_ : ∀ α, NeZero (degreeVec α)),
      (∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (degreeVec α) P) ∧
      (∀ α ∈ ch, (degreeVec α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) ∧
      (∀ α ∈ ch, Real.log (q α) - Real.log (q' α) - (2 * c + 1) * Real.log (g.β * sc.T) ≤ Real.log (degreeVec α)) ∧
      ∀ Z : SampleDomain → SplitCoords N ch q q', Uniform2 Z →
        dist ((projectedGradedFamily N ch q q' degreeVec y (S ^ 10).toNNReal).Y Z)
            ((StructuralData.box (StructuralData.stack fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toStructuralData)
              (StructuralData.stack fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toStructuralData)).Y Z) ≤
          (ε + S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) ∧
        w.PathApproximation ((projectedGradedFamily N ch q q' degreeVec y (S ^ 10).toNNReal).Y Z)
          (2 * R + S ^ 11 * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.log sc.T)
          (D - N * ∑ α ∈ ch, totalProfileMass sc.n (a α) *
              (Real.log (q α) - Real.log (q' α) - (2 * c + 1) * Real.log (g.β * sc.T)) +
            ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 10 / z))
          (o + 2 / sc.T) := by
  obtain ⟨cP, hP⟩ := exists_prime_product_cover hH
  obtain ⟨cI, hI⟩ := ResidueAssembly.split_family_dist_le hH
  obtain ⟨cH, hcHSpec⟩ := ResidueAssembly.split_family_final_estimate hH
  obtain ⟨c, hcPLeC, hcILeC, hcHLeC, hc1⟩ : ∃ c : ℕ, cP ≤ c ∧ cI ≤ c ∧ cH ≤ c ∧ 1 ≤ c :=
    ⟨max (max cP cI) (max cH 1), by omega, by omega, by omega, by omega⟩
  refine ⟨c, ?_⟩
  intro w hw sc g S z hMid σ _ _ N a q Ω _ hFApplied J M hM hMCond hMAux ch q' _ hqPrimeLower hqPrimeLe ζ' hζ' y R D o ε hy hR1 hRT
    hD0 hDerivBeta hONonneg hOBound4 hε0 hkAux4
  obtain ⟨m, Q, A, hm, hQInjective, hLogQ, hQAux, hA, hb, hHeightProd⟩ :=
    hP c hcPLeC w hw sc g S z hMid σ N a q Ω hFApplied J ch q' (fun α => NeZero.one_le) hqPrimeLe
  have hASubsetCh : ∀ j, A j ⊆ ch := fun j => by rw [hA j]; exact Finset.filter_subset _ _
  let degreeVec : σ → ℕ := fun α => if α ∈ ch then primeProductOf Q A α else 1
  have hSizeNeZero : ∀ α, degreeVec α ≠ 0 := by
    intro α
    by_cases h : α ∈ ch
    · simp only [degreeVec, if_pos h, primeProductOf]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => (Q j).2.ne_zero
    · simp only [degreeVec, if_neg h]
      exact one_ne_zero
  haveI instSizeNeZero : ∀ α, NeZero (degreeVec α) := fun α => ⟨hSizeNeZero α⟩
  have hSizeEq : ∀ α ∈ ch, degreeVec α = primeProductOf Q A α := fun α h => if_pos h
  have hTLtLo : sc.T < sc.lo := by
    obtain ⟨_, _, _, hTPowLeBeta, hBetaLeLo, _⟩ := hMid.width_params_exist
    have hT := sc.hundred_le_T
    have hc0 : c ≠ 0 := by omega
    have h1 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by linarith) hc0
    have hβ : sc.T ≤ g.β := h1.trans hTPowLeBeta
    have h2 : g.β * sc.T ≤ (g.β * sc.T) ^ c := le_self_pow₀ (by nlinarith) hc0
    nlinarith
  have hcop : ∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (degreeVec α) P := by
    intro α hα P hP'
    rw [hSizeEq α hα]
    unfold primeProductOf
    apply Nat.Coprime.prod_left
    intro j _
    rw [Nat.coprime_primes (Q j).2 P.2]
    intro hQCond
    have h1 : ((Q j : ℕ) : ℝ) ≤ sc.T := (hLogQ j).2
    have h2 : sc.lo ≤ ((P : ℕ) : ℝ) := (sc.bounded2 P hP').1
    have h3 : ((Q j : ℕ) : ℝ) = ((P : ℕ) : ℝ) := by exact_mod_cast hQCond
    linarith
  have hb1 : ∀ α ∈ ch, (degreeVec α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α := fun α h => by
    rw [hSizeEq α h]; exact (hHeightProd α h).1
  refine ⟨degreeVec, instSizeNeZero, hcop, hb1, fun α h => by rw [hSizeEq α h]; exact (hHeightProd α h).2, fun Z hDataZ => ?_⟩
  obtain ⟨C, hC, hCRelation⟩ := exists_nondegenerate_indep (ResidueAssembly.SelectedCoordinatePairs N ch q degreeVec) hDataZ.1
  have hPairCZNondegenerate : Uniform2 (pair2 C Z) := nondegenerate_pair_iff.mpr ⟨hC, hDataZ, hCRelation⟩
  have hYZEq : (projectedGradedFamily N ch q q' degreeVec y (S ^ 10).toNNReal).Y Z =
      stabilizerProj Z (ResidueAssembly.pre N ch q q' degreeVec y (S ^ 10).toNNReal C Z) := by
    rw [projectedGradedFamily, StructuralData.proj_Y_eq _ C Z hPairCZNondegenerate]
    rfl
  rw [hYZEq]
  refine ⟨hI c hcILeC w hw sc g S z hMid σ N a q Ω hFApplied J M hM hMCond hMAux ch q' hqPrimeLower hqPrimeLe ζ' hζ' y R D o ε hy hR1
    hRT hD0 hDerivBeta hONonneg hOBound4 hε0 hkAux4 degreeVec hcop hb1 C Z hPairCZNondegenerate, ?_⟩
  refine Setup2.PathApproximation.mono _ (hcHSpec c hcHLeC w hw sc g S z hMid σ N a q Ω hFApplied J M hM hMCond hMAux ch q' hqPrimeLower hqPrimeLe ζ' hζ' y R D o ε hy hR1
    hRT hD0 hDerivBeta hONonneg hOBound4 hε0 hkAux4 m Q A hm hQInjective hLogQ hQAux hASubsetCh hb degreeVec hSizeEq hcop hb1 C Z hPairCZNondegenerate) le_rfl ?_ le_rfl
  have hIntegralSumNonneg : ∀ α, 0 ≤ totalProfileMass sc.n (a α) := fun α =>
    Finset.sum_nonneg fun _ _ => MeasureTheory.integral_nonneg fun _ => NNReal.coe_nonneg _
  have hL := ResidueAssembly.weighted_log_sum_le_prime_logs Q A ch hASubsetCh (fun α => totalProfileMass sc.n (a α))
    (fun α => Real.log (q α) - Real.log (q' α) - (2 * c + 1) * Real.log (g.β * sc.T)) hIntegralSumNonneg
    (fun α h => (hHeightProd α h).2)
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have := mul_le_mul_of_nonneg_left hL hN
  linarith

end ZetaTheory
