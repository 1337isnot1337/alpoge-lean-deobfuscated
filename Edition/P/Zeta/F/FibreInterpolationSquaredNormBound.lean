/- Reading edition
Bounds the squared norm of an interpolated box sum by the sum of squared norms of the
transformed terms and establishes auxiliary profile closure properties. The imported name
forty_sigma_le_two_hundred_sq is the simp fact that interpolating the zero family gives
zero. It states no bound with forty, sigma, or two hundred.
-/

module

public import P.Zeta.B.BinomialShellPointDefinitions
public import P.Zeta.D.DigitwiseInterpolationEnergy
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.Zeta.T.ThreePointConeEnergyBound
public import P.PrimeCoordinates.W.WeightedSupportSystemOrthogonality
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.T.TransportedProjectiveLinePairs
public import P.PrimeCoordinates.R.RenamingGroupStabilizerProjections

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GridApproximation.FibreInterpolationEstimates

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W}

omit [W.IsDense] in
theorem zero_fixed_by_stabilizer {Γ : Type} (Z : SampleDomain → Γ) : Invariant2 Z (0 : W.M.F) := by
  intro g _
  calc g • (0 : W.M.F) = g • ((0 : ℝ≥0) • (0 : W.M.F)) := by rw [MetricCone.zero_smul2]
    _ = (0 : ℝ≥0) • (g • (0 : W.M.F)) := smul_comm _ _ _
    _ = 0 := by rw [MetricCone.zero_smul2]

omit [Fact p.Prime] [W.IsDense] in
theorem decreasing_profile_smul {n : ℕ} {f : ℕ → ℝ → ℝ≥0} (hf : ZeroEstimates.IsDecreasingProfile n f) (t : ℝ≥0) :
    ZeroEstimates.IsDecreasingProfile n (t • f) := by
  obtain ⟨hm, ⟨B, hB⟩, hmono, hz⟩ := hf
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hmono m μ) (by positivity)
  · rw [Pi.smul_apply, hz m hm', _root_.smul_zero]

omit [Fact p.Prime] [W.IsDense] in
theorem table_of_decreasing_profiles {n r : ℕ} {ω c : ℕ → ℝ → ℝ≥0} (hω : ZeroEstimates.IsDecreasingProfile n ω) (hc : ZeroEstimates.IsDecreasingProfile n c) :
    IsDecreasingTable n (linearRowTable r ω c) := by
  intro i
  obtain ⟨hm, ⟨B, hB⟩, hmono, hz⟩ := hω
  obtain ⟨hm', ⟨B', hB'⟩, hMonoC, hz'⟩ := hc
  refine ⟨fun m => ((hm m).const_smul _).add (hm' m), ⟨((r - (i : ℕ) : ℕ) : ℝ≥0) * B + B', fun m μ => ?_⟩,
    fun m μ => ?_, fun m hMCondition => ?_⟩
  · simp only [linearRowTable, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    exact add_le_add (mul_le_mul_of_nonneg_left (hB m μ) (by positivity)) (hB' m μ)
  · simp only [linearRowTable, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    exact add_le_add (mul_le_mul_of_nonneg_left (hmono m μ) (by positivity)) (hMonoC m μ)
  · funext μ
    simp [linearRowTable, hz m hMCondition, hz' m hMCondition]

open Classical in
theorem fibre_interp_norm_sq_le_sum (S : Scheme2 D) (hW : ZeroEstimates.StandardWindowConventions) {n r : ℕ} (hn : 1 ≤ n) (hp : 3 < p) (hrp : r < p)
    {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅] {Z : SampleDomain → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z) {a : ℝ≥0}
    (ha : 0 < a) (b c : 𝔅 → ℕ → ℝ → ℝ≥0) (hb : ∀ β, ZeroEstimates.IsDecreasingProfile n (b β)) (hc : ∀ β, ZeroEstimates.IsDecreasingProfile n (c β))
    (hb01 : ∀ β j μ, b β j μ = 0 ∨ b β j μ = 1)
    (hbs : ∀ β j μ, b β j μ ≠ 0 → μ ∈ admissibleWindow p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ β j μ, b β j μ + c β (j + 1) μ ≤ c β j μ) (K interpTable : 𝔅 → ProfileFamily r)
    (hK : ∀ β i j μ, K β i j μ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * b β j μ + c β j μ)
    (hTableEq : ∀ β i j μ, interpTable β i j μ = c β j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * rho2 r i).toNNReal * b β j μ)
    (ν : OnePoint (ZMod p) → ℤ) (hNuOne : ν (OnePoint.some 1) = 1) (hNuTwo : ν (OnePoint.some 2) = 2)
    (hNuThree : ν (OnePoint.some 3) = 3) (s : ℤ) :
    norm2 (fibreInterp p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
            (fun v => coneSum Finset.univ fun β => finiteShellPoint S n (a • K β) (fun ω => Z ω β) (ν v)) (OnePoint.some (s : ZMod p))) ^ 2 ≤ ∑ β, norm2 (finiteShellPoint S n ((3 * a) • interpTable β) (fun ω => Z ω β) s) ^ 2 := by
  set N : Finset (OnePoint (ZMod p)) := {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3} with hN
  have hcan : ∀ v : OnePoint (ZMod p), ∃ k : IntegralProjectivePoint, k.weightLevelSet p = v := by
    intro v
    cases v with
    | infty => exact ⟨none, rfl⟩
    | coe x => exact ⟨some (x.val : ℤ), by simp [IntegralProjectivePoint.weightLevelSet]⟩
  choose hPower2 hEllNonneg using hcan
  let ℓ : OnePoint (ZMod p) → IntegralProjectivePoint := fun v => if v ∈ N then some (ν v) else hPower2 v
  have hℓ : ∀ v, (ℓ v).weightLevelSet p = v := by
    intro v
    by_cases hWitness : v ∈ N
    · simp only [ℓ, if_pos hWitness]
      rw [hN] at hWitness
      simp only [Finset.mem_insert, Finset.mem_singleton] at hWitness
      rcases hWitness with rfl | rfl | rfl
      · simp [IntegralProjectivePoint.weightLevelSet, hNuOne]
      · simp [IntegralProjectivePoint.weightLevelSet, hNuTwo]
      · simp [IntegralProjectivePoint.weightLevelSet, hNuThree]
    · simp only [ℓ, if_neg hWitness]
      exact hEllNonneg v
  have hZUniformEach : ∀ β, Uniform2 (fun ω => Z ω β) := ((nondegenerate_family_iff (E := fun β ω => Z ω β)).mp hDataZ).1
  have hSmulK : ∀ β, a • K β = linearRowTable r (a • b β) (a • c β) := by
    intro β
    funext i j μ
    simp only [Pi.smul_apply, linearRowTable, Pi.add_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply,
      Pi.natCast_apply, hK]
    ring
  have hScaledK : ∀ β, IsDecreasingTable n (a • K β) := fun β => by
    rw [hSmulK β]
    exact table_of_decreasing_profiles (decreasing_profile_smul (hb β) a) (decreasing_profile_smul (hc β) a)
  let listEval : List 𝔅 → OnePoint (ZMod p) → W.M.F := fun l v =>
    (l.map fun β => finiteShellPoint S n (a • K β) (fun ω => Z ω β) (ν v)).foldr (· ⊞₂ ·) 0
  have hfix : ∀ (l : List 𝔅) {Y : Type} (Z' : SampleDomain → Y), (∀ β ∈ l, determinedBy (fun ω => Z ω β) Z') →
      ∀ v, Invariant2 Z' (listEval l v) := by
    intro l
    induction l with
    | nil => intro Y Z' _ v; exact zero_fixed_by_stabilizer Z'
    | cons β l ih =>
      intro Y Z' hf v
      show Invariant2 Z' (finiteShellPoint S n (a • K β) (fun ω => Z ω β) (ν v) ⊞₂ listEval l v)
      exact EquivariantPartitions.fixed_box ((nodeShellPoint_fixedByStabilizer S (hScaledK β) (hZUniformEach β) (some (ν v))).mono (hf β (by simp)))
        (ih Z' (fun β' hβ' => hf β' (by simp [hβ'])) v)
  have key : ∀ l : List 𝔅, l.Nodup → norm2 (fibreInterp p N (listEval l) (OnePoint.some (s : ZMod p))) ^ 2 ≤
      (l.map fun β => norm2 (finiteShellPoint S n ((3 * a) • interpTable β) (fun ω => Z ω β) s) ^ 2).sum := by
    intro l hl
    induction l with
    | nil =>
      show norm2 (fibreInterp p N (fun _ => (0 : W.M.F)) (OnePoint.some (s : ZMod p))) ^ 2 ≤ 0
      rw [ImportedGap.forty_sigma_le_two_hundred_sq]
      simp
    | cons β l ih =>
      rw [List.nodup_cons] at hl
      have hNeBeta : ∀ t : {x // x ∈ l}, t.1 ≠ β := fun t ht => hl.1 (ht ▸ t.2)
      have hind := Uniform2.indep_of_avoiding_coordinate (E := fun β ω => Z ω β) hDataZ hNeBeta
      have hy : ∀ v ∈ N, Invariant2 (fun ω (t : {x // x ∈ l}) => Z ω t.1) (listEval l v) :=
        fun v _ => hfix l _ (fun β' hβ' ω ω' h => congrFun h ⟨β', hβ'⟩) v
      have hConsEval : fibreInterp p N (listEval (β :: l)) (OnePoint.some (s : ZMod p)) =
          fibreInterp p N (fun v => nodeShellPoint S n (linearRowTable r (a • b β) (a • c β)) (fun ω => Z ω β) (ℓ v) ⊞₂ listEval l v)
            (OnePoint.some (s : ZMod p)) := by
        apply ImportedGap.projective_op_congr
        intro v hWitness
        simp only [ℓ, if_pos hWitness]
        show finiteShellPoint S n (a • K β) (fun ω => Z ω β) (ν v) ⊞₂ listEval l v =
          finiteShellPoint S n (linearRowTable r (a • b β) (a • c β)) (fun ω => Z ω β) (ν v) ⊞₂ listEval l v
        rw [hSmulK β]
      have h3 := norm_sq_fibreInterp_le_energy S hW hn (hZUniformEach β) hind N (fun _ => a • b β) (fun _ => a • c β)
        (fun _ => decreasing_profile_smul (hb β) a) (fun _ => decreasing_profile_smul (hc β) a) ℓ hℓ hy
        (OnePoint.some (s : ZMod p))
      have h4 := ThreePointConeEnergy.binomial_cone_energy_bound S hp (hZUniformEach β) ha (hb β) (hc β) (hb01 β) (hbs β) (interpTable β)
        (hTableEq β) s
      rw [← hN] at h4
      rw [hConsEval]
      simp only [List.map_cons, List.sum_cons]
      linarith [ih hl.2]
  have hKeyUniv := key Finset.univ.toList (Finset.nodup_toList _)
  rw [Finset.sum_map_toList] at hKeyUniv
  exact hKeyUniv

end ZetaTheory.GridApproximation.FibreInterpolationEstimates
