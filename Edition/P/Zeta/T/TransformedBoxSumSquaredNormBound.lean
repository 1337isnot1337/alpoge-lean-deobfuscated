/- Reading edition
Bounds the squared norm of the box sum of transformed profiles by the sum of the
individual squared norms at the same integer.
-/

module

public import P.Zeta.B.BinomialShellPointDefinitions
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3
public import P.PrimeCoordinates.R.RenamingGroupFixedProjection
public import P.PrimeCoordinates.S.ScaleBudgetsAndStabilizerApproximation
public import P.PrimeCoordinates.W.WeightedSupportSystemOrthogonality
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GridApproximation.FibreInterpolationEstimates

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W}

theorem transformed_box_norm_sq_le_sum (S : Scheme2 D) (hW : ZeroEstimates.StandardWindowConventions) {n r : ℕ} (hn : 1 ≤ n) (hp : 3 < p) (hrp : r < p)
    {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅] {Z : SampleDomain → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z) {a : ℝ≥0}
    (ha : 0 < a) (b c : 𝔅 → ℕ → ℝ → ℝ≥0) (hb : ∀ β, ZeroEstimates.IsDecreasingProfile n (b β)) (hc : ∀ β, ZeroEstimates.IsDecreasingProfile n (c β))
    (hb01 : ∀ β j μ, b β j μ = 0 ∨ b β j μ = 1)
    (hbs : ∀ β j μ, b β j μ ≠ 0 → μ ∈ admissibleWindow p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ β j μ, b β j μ + c β (j + 1) μ ≤ c β j μ) (K weight19 : 𝔅 → ProfileFamily r)
    (hK : ∀ β i j μ, K β i j μ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * b β j μ + c β j μ)
    (hWeightEq10 : ∀ β i j μ, weight19 β i j μ = c β j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * rho2 r i).toNNReal * b β j μ) (s : ℤ) :
    norm2 (coneSum Finset.univ fun β => finiteShellPoint S n ((3 * a) • weight19 β) (fun ω => Z ω β) s) ^ 2 ≤ ∑ β, norm2 (finiteShellPoint S n ((3 * a) • weight19 β) (fun ω => Z ω β) s) ^ 2 := by
  have hT : ∀ β, IsDecreasingTable n ((3 * a) • weight19 β) := by
    intro β i
    have hTermLeR : ∀ j μ, b β j μ ≠ 0 →
        ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * rho2 r i).toNNReal ≤ (r : ℝ≥0) := by
      intro j μ hbj
      obtain ⟨-, h1, h2⟩ := hbs β j μ hbj
      have ha' : (0 : ℝ) < a := ha
      have hCoeffNonneg : 0 ≤ 1 - 2 * μ / (3 * a) := by
        rw [sub_nonneg, div_le_one (by positivity)]
        linarith
      have hOneSubRatioLeOne : 1 - 2 * μ / (3 * a) ≤ 1 := by
        have : 0 ≤ 2 * μ / (3 * a) := div_nonneg (by linarith) (by positivity)
        linarith
      have hρ : rho2 r i ≤ (r : ℝ) / 2 := by
        unfold ZetaTheory.ProjectiveLineShells.rho2
        have : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      have hr : (0 : ℝ) ≤ (r : ℝ) / 2 := by positivity
      rw [Real.toNNReal_le_iff_le_coe]
      push_cast
      nlinarith
    refine ⟨fun j => ?_, ?_, fun j μ => ?_, fun j hj => ?_⟩
    · have hcMeas := (hc β).1 j
      have hbMeas := (hb β).1 j
      have hWeightMeas : Measurable fun μ : ℝ => ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * rho2 r i).toNNReal := by
        fun_prop
      have : (fun μ => ((3 * a) • weight19 β) i j μ) =
          fun μ => (3 * a) * (c β j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * rho2 r i).toNNReal * b β j μ) := by
        funext μ
        simp only [Pi.smul_apply, smul_eq_mul, hWeightEq10]
      show Measurable fun μ => ((3 * a) • weight19 β) i j μ
      rw [this]
      exact measurable_const.mul (hcMeas.add (hWeightMeas.mul hbMeas))
    · obtain ⟨cBound, hBc⟩ := (hc β).2.1
      refine ⟨(3 * a) * (cBound + (r : ℝ≥0)), fun j μ => ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, hWeightEq10]
      gcongr
      · exact hBc j μ
      · rcases hb01 β j μ with h0 | h1
        · simp [h0]
        · rw [h1, mul_one]
          exact hTermLeR j μ (by rw [h1]; exact one_ne_zero)
    · simp only [Pi.smul_apply, smul_eq_mul, hWeightEq10]
      gcongr
      · exact (hc β).2.2.1 j μ
      · exact (hb β).2.2.1 j μ
    · funext μ
      simp only [Pi.smul_apply, smul_eq_mul, hWeightEq10, (hc β).2.2.2 j hj, (hb β).2.2.2 j hj, Pi.zero_apply, mul_zero,
        add_zero]
  have hZNondeg : ∀ β, Uniform2 fun ω => Z ω β := fun β =>
    hDataZ.comp (uniform_fibers_surjective_add_hom (Pi.evalAddMonoidHom (fun _ : 𝔅 => Fin (r + 1) → ZMod (p ^ n)) β)
      (Function.surjective_eval β))
  set t : 𝔅 → W.M.F := fun β => finiteShellPoint S n ((3 * a) • weight19 β) (fun ω => Z ω β) s with ht
  have hfix : ∀ β, Invariant2 (fun ω => Z ω β) (t β) := fun β => nodeShellPoint_fixedByStabilizer S (hT β) (hZNondeg β) (some s)
  have htInPolar : ∀ β, InFixedPolar (t β) := fun β => nodeShellPoint_inFixedPolar S (hT β) (hZNondeg β) (some s)
  have key : ∀ l : List 𝔅, l.Nodup →
      norm2 ((l.map t).foldr (· ⊞₂ ·) 0) ^ 2 = (l.map fun β => norm2 (t β) ^ 2).sum ∧
        ∀ a₀, a₀ ∉ l → Invariant2 (fun ω (γ : {γ : 𝔅 // γ ≠ a₀}) => Z ω γ) ((l.map t).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil =>
      intro _
      refine ⟨by simp, fun a₀ _ => ?_⟩
      exact AuxiliaryTheory.PrimeCoordinates.ImportedChain.fixedByStabilizer_zero _
    | cons β l ih =>
      intro hnd
      obtain ⟨hBetaNotMem, hl⟩ := List.nodup_cons.mp hnd
      obtain ⟨ihn, hIhTail⟩ := ih hl
      have hind : Indep (fun ω => Z ω β) fun ω (γ : {γ : 𝔅 // γ ≠ β}) => Z ω γ :=
        Uniform2.indep_of_avoiding_coordinate (E := fun β ω => Z ω β) hDataZ (i := Subtype.val) fun γ => γ.2
      have hy := hIhTail β hBetaNotMem
      refine ⟨?_, fun a₀ ha₀ => ?_⟩
      · have h := (DigitPartitionGeometry.gram_and_box_add_smul_of_indep hind (htInPolar β) (hfix β) hy hy 1 1).1
        simp only [one_smul, NNReal.coe_one, one_mul] at h
        rw [inner_self, inner_self] at h
        simp only [List.map_cons, List.foldr_cons, List.sum_cons]
        rw [h, ihn]
      · have hBetaNe : β ≠ a₀ := fun h => ha₀ (h ▸ List.mem_cons_self)
        simp only [List.map_cons, List.foldr_cons]
        refine EventMeasure.fixed_box ((hfix β).mono fun ω ω' h => ?_) (hIhTail a₀ fun h => ha₀ (List.mem_cons_of_mem _ h))
        exact congrFun h ⟨β, hBetaNe⟩
  refine le_of_eq ?_
  have := (key Finset.univ.toList (Finset.nodup_toList _)).1
  rw [Finset.sum_map_toList] at this
  exact this

end ZetaTheory.GridApproximation.FibreInterpolationEstimates
