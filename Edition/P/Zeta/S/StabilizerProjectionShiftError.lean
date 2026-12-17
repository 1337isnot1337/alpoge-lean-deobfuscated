/- Reading edition
`stabilizer_proj_shift_dist_le` bounds the distance after `(w.core P).shiftIncrement`
between `stabilizerProj X (framedNodeSum P sc.n (scaledTable ρ₀ g) E v ⊞₂
prefixLiftSum P ρ₀ A)` and `framedNodeSum P sc.n (scaledTable ρ₀ g) E v`. The bound is
`PrimePowerApproximation.lowDigitSum sc 3`. The hypotheses include
`IsDecreasingProfile`, pointwise bounds on `g`, `Uniform2 (pair2 X A)`, `Uniform2 E`,
and a mismatch probability bound.
Warnings: `hWitness` binds a bound on representatives of `v`, not a witness.
`Locality.nondegenerate_snd_of_pair` concludes `Uniform2 A`, not nondegeneracy.
`PrimePowerApproximation.lowDigitSum` is a power of `sc.T`, not a digit sum.
-/

module

public import P.Zeta.S.StackedFamilyDefinitions
public import P.Zeta.N.NodeShellAndFramedSumBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFlag.StabilizerProjectionShiftError

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate ZetaTheory.GradedFlag ZetaTheory.GradedFlag.StackedFamilyDefinitions
open AuxiliaryTheory.CoordinateModels CompleteCATZeroSpace ZetaTheory.NodeShellEquivariance

variable {w : ZeroEstimates.Setup2}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

theorem stabilizer_proj_shift_dist_le {sc : InfiniteDepthScaling} (hScAdmissible : PrimePowerApproximation.isAdmissible2 sc) (v : IntegralProjectivePoint) (hWitness : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst : ∀ α, IsDecreasingProfile sc.n (g α)) (hg : ∀ α m μ, g α m μ ≤ 1)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α)
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : SampleDomain → ∀ α, ZMod (Q' α)) (A : SampleDomain → ∀ α, ZMod (Q α)) (hUniformPair : Uniform2 (pair2 X A))
    (P : Nat.Primes) (hPMem : P ∈ sc.ω.S)
    (E : SampleDomain → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n)) (hE : Uniform2 E)
    (hMismatchLe : ∀ α, prob (fun o => E o α ≠ project2 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ sc.τ / sc.T) :
    dist ((w.core P).shiftIncrement (stabilizerProj X (framedNodeSum P sc.n (scaledTable ρ₀ g) E v ⊞₂ prefixLiftSum P ρ₀ A)))
      ((w.core P).shiftIncrement (framedNodeSum P sc.n (scaledTable ρ₀ g) E v)) ≤ PrimePowerApproximation.lowDigitSum sc 3 := by
  have h7 : 7 ≤ (P : ℕ) := sc.ω.primeGe P hPMem
  set t := framedNodeSum (w := w) P sc.n (scaledTable ρ₀ g) E v with ht
  set p := prefixLiftSum (w := w) P ρ₀ A with hp
  set ϱ : ℝ≥0 := (r : ℝ≥0) + ρ₀ with hRhoDef
  have hA : Uniform2 A := Locality.nondegenerate_snd_of_pair hUniformPair
  have hX : Loc X := hUniformPair.1.comp Prod.fst
  have hIndepAX : Indep A X := (Uniform2.linear_independent_of_cover hUniformPair).symm
  have ha : ∀ φ, IsDecreasingTable sc.n (scaledTable ρ₀ g φ) := fun φ i => (hst (φ, i)).smul _
  have hAtZeroLeRho : ∀ φ i, ∀ μ ∈ admissibleWindow (P : ℕ), scaledTable ρ₀ g φ i 0 μ ≤ ϱ := by
    intro φ i μ _
    show (((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) * g (φ, i) 0 μ ≤ ϱ
    have h1 : ((r - (i : ℕ) : ℕ) : ℝ≥0) ≤ (r : ℝ≥0) := by exact_mod_cast Nat.sub_le r i
    calc (((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) * g (φ, i) 0 μ ≤ ((r : ℝ≥0) + ρ₀) * 1 :=
          mul_le_mul (add_le_add h1 le_rfl) (hg _ _ _) (by positivity) (by positivity)
      _ = ϱ := mul_one _
  set η : ℝ := Fintype.card Φ * (4 * ϱ * (2 * sc.e)) with hη
  have hStabilizerDistLe : ∀ g' : RenamingGroup, rename2 g' X = X → dist (g' • t) t ≤ η := by
    intro g' hg'
    rw [ht, smul_framedNodeSum P sc.n h7 _ ha v hE g', dist_comm]
    refine (dist_framedNodeSum_le P sc.n h7 _ ha hAtZeroLeRho v hE (hE.rename2 g')).trans ?_
    have hs := sqrt_entropy_sub_rename_le hScAdmissible P hPMem hnm X hX E hE hMismatchLe g' hg'
    rw [hη]
    gcongr
  obtain ⟨q, hqX, hqt⟩ := exists_fixed_by_stabilizer_dist_le X hStabilizerDistLe
  obtain ⟨hNotDvd, hpAux⟩ := inFixedPolar_prefixLiftSum (w := w) P ρ₀ hA
  have hProjEqQ : stabilizerProj X (q ⊞₂ p) = q := by
    rw [box_comm, proj_box_eq_of_indep hIndepAX (fun _ _ h => h) hNotDvd hpAux hqX, EventMeasure.stabilizer_proj_eq_of_fixed2 hqX]
  have hd : dist (stabilizerProj X (t ⊞₂ p)) t ≤ 2 * η := by
    calc dist (stabilizerProj X (t ⊞₂ p)) t ≤ dist (stabilizerProj X (t ⊞₂ p)) (stabilizerProj X (q ⊞₂ p)) + dist (stabilizerProj X (q ⊞₂ p)) t :=
          dist_triangle _ _ _
      _ ≤ dist (t ⊞₂ p) (q ⊞₂ p) + dist q t := by
          exact add_le_add (EquivariantPartitions.dist_proj_le2 (W := (w.core P).W') X (t ⊞₂ p) (q ⊞₂ p)) (le_of_eq (by rw [hProjEqQ]))
      _ ≤ (dist t q + dist p p) + dist q t := add_le_add (dist_box_eq_of_compatible _ _ _ _) le_rfl
      _ ≤ 2 * η := by rw [dist_self, dist_comm]; linarith
  rw [(w.core P).isometry_pushforward.dist_eq]
  refine hd.trans ?_
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have he := sc.tPowInvPos
  set u := sc.T ^ (1 / 1000 : ℝ) with huDef
  have hu0 : 0 ≤ u := Real.rpow_nonneg (by linarith) _
  have hUSqLeT : u * u ≤ sc.T := by
    rw [huDef, ← Real.rpow_add (by linarith)]
    calc sc.T ^ (1 / 1000 + 1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hΦ : (Fintype.card Φ : ℝ) ≤ u := by
    refine le_trans ?_ hnm
    have : Fintype.card Φ ≤ Fintype.card (Φ × Fin (r + 1)) := by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos r)
    exact_mod_cast this
  have hRhoLeU : (ϱ : ℝ) ≤ u := by rw [hRhoDef]; push_cast; exact hρ
  have h1 := ZetaTheory.PrimePowerApproximation.ScaleConstantBounds.thousand_T_e_le_level_one hScAdmissible
  have h13 : PrimePowerApproximation.lowDigitSum sc 1 ≤ PrimePowerApproximation.lowDigitSum sc 3 := by
    unfold PrimePowerApproximation.lowDigitSum
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hCardMulRhoLeT : (Fintype.card Φ : ℝ) * ϱ ≤ sc.T :=
    (mul_le_mul hΦ hRhoLeU (by positivity) hu0).trans hUSqLeT
  have : 2 * η = 16 * ((Fintype.card Φ : ℝ) * ϱ) * sc.e := by rw [hη]; ring
  rw [this]
  have hScaledCardRhoLe : 16 * ((Fintype.card Φ : ℝ) * ϱ) * sc.e ≤ 16 * (sc.T * sc.e) := by
    rw [mul_assoc]; gcongr
  have hTMulENonneg : 0 ≤ sc.T * sc.e := by positivity
  have hTMulELeDigitSum : 1000 * (sc.T * sc.e) ≤ PrimePowerApproximation.lowDigitSum sc 1 := by rw [← mul_assoc]; exact h1
  linarith


end ZetaTheory.GradedFlag.StabilizerProjectionShiftError
