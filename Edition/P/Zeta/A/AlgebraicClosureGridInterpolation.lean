/- Reading edition
Identifies interpolation at an integer point over the algebraic closure of the residue
field with a cone sum using transformed profiles and binomial coordinates.
-/

module

public import P.Zeta.F.FiniteFibreBoxInterpolation
public import P.ZeroEstimates.P.PrimeWeightedApproximationFramework
public import P.ZeroEstimates.P.PlainLimitApproximationDefinitions
public import P.PrimeCoordinates.S.SteppedTowerConstantsAndGeodesicMixing
public import P.Zeta.D.DecreasingTablesAndConeTransport
public import P.ZeroEstimates.C.CorePushforwardCompatibility
public import P.PrimeCoordinates.P.PrimeShiftInvariantBranchPoints

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GridApproximation

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells

open Classical in
theorem alg_closure_interp_eq_transformed_sum (w : ZeroEstimates.Setup2) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n r : ℕ} (hn : 1 ≤ n)
    (hrp : r < (P : ℕ)) {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅] {Z : SampleDomain → 𝔅 → Fin (r + 1) → ZMod ((P : ℕ) ^ n)}
    (hDataZ : Uniform2 Z) {a : ℝ≥0} (ha : 0 < a) (b c : 𝔅 → ℕ → ℝ → ℝ≥0) (hb : ∀ β, ZeroEstimates.IsDecreasingProfile n (b β))
    (hc : ∀ β, ZeroEstimates.IsDecreasingProfile n (c β)) (hb01 : ∀ β j μ, b β j μ = 0 ∨ b β j μ = 1)
    (hbs : ∀ β j μ, b β j μ ≠ 0 → μ ∈ admissibleWindow (P : ℕ) ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ β j μ, b β j μ + c β (j + 1) μ ≤ c β j μ) (z : OnePoint (algClosureZMod P) → (w.A.res P).M.F)
    (hz : ∀ v : Fin 3, z ((((v.val + 1 : ℕ) : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P)) =
      w.coneSum2 P n (fun x : 𝔅 × Fin (r + 1) => (a • linearStageWeights r (b x.1) (c x.1)) x.2)
        fun x ω => binomialMatrix (((v.val + 1 : ℕ) : ℤ) : ZMod ((P : ℕ) ^ n)) (Z ω x.1) x.2) (s : ℤ) :
    supportFiberLimit (P : ℕ) (Finset.univ.image fun v : Fin 3 => ((((v.val + 1 : ℕ) : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P))) z
        (((s : algClosureZMod P)) : OnePoint (algClosureZMod P)) =
      w.coneSum2 P n (fun x : 𝔅 × Fin (r + 1) => ((3 * a) • tiltedStageWeights r a (b x.1) (c x.1)) x.2)
        fun x ω => binomialMatrix ((s : ℤ) : ZMod ((P : ℕ) ^ n)) (Z ω x.1) x.2 := by
  haveI := (w.core P).dense
  set S := w.sys P h7 with hS
  set cc : Fin 3 → ℤ := fun v => ((v.val + 1 : ℕ) : ℤ) with hcc
  have hPGtThree : 3 < (P : ℕ) := by omega
  have hCcVal : ∀ v : Fin 3, ((cc v : ℤ) : ZMod (P : ℕ)).val = v.val + 1 := fun v => by
    simp only [hcc, Int.cast_natCast]
    exact ZMod.val_natCast_of_lt (by omega)
  have hCcInj : Function.Injective fun v => ((cc v : ℤ) : ZMod (P : ℕ)) := fun i j h => by
    have := congrArg ZMod.val h
    simp only [hCcVal] at this
    exact Fin.ext (by omega)
  have hCcInjClosure : Function.Injective fun v => ((cc v : ℤ) : AlgebraicClosure (ZMod (P : ℕ))) := fun i j h => by
    apply hCcInj
    apply (algebraMap (ZMod (P : ℕ)) (AlgebraicClosure (ZMod (P : ℕ)))).injective
    simpa [map_intCast] using h
  set X : ℤ → (w.core P).W'.M.F := fun t =>
    coneSum Finset.univ fun β => finiteShellPoint S n (a • linearStageWeights r (b β) (c β)) (fun ω => Z ω β) t with hX
  have hZEval : ∀ v : Fin 3, z ((((v.val + 1 : ℕ) : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P)) = (w.core P).shiftIncrement (X (cc v)) := by
    intro v
    rw [hz v]
    exact TableConeTransport.binomial_cone_sum_eq_core_box_sum w P h7 hDataZ _ (fun β => TableConeTransport.scaled_linear_table_decreasing a (hb β) (hc β)) (cc v)
  have h1 : supportFiberLimit (P : ℕ) (Finset.univ.image fun v : Fin 3 => ((((v.val + 1 : ℕ) : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P)))
      z (((s : algClosureZMod P)) : OnePoint (algClosureZMod P)) = AuxiliaryTheory.PrimeCoordinates.hDataZ (P : ℕ) cc (fun v => (w.core P).shiftIncrement (X (cc v))) s := by
    unfold AuxiliaryTheory.PrimeCoordinates.hDataZ
    apply supportFiberLimit_congr
    intro u hu
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
    have hex : ∃ i', ((cc i' : algClosureZMod P) : OnePoint (algClosureZMod P)) = ((((i.val + 1 : ℕ) : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P)) :=
      ⟨i, rfl⟩
    rw [dif_pos hex, hZEval i]
    have hi : hex.choose = i := hCcInjClosure (OnePoint.coe_injective hex.choose_spec)
    rw [hi]
  have h2 := ZeroEstimates.pushforward_integer_family_operation (w.core P) cc hCcInjClosure (fun v => X (cc v)) s
  have hImageEq : AuxiliaryTheory.PrimeCoordinates.WeightedStepFiberCompatibility.threeBranchMatrices (P : ℕ) cc = {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3} := by
    ext u
    simp only [AuxiliaryTheory.PrimeCoordinates.WeightedStepFiberCompatibility.threeBranchMatrices, AuxiliaryTheory.PrimeCoordinates.WeightedStepFiberCompatibility.branchSpace, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Fin.exists_fin_succ, Fin.exists_fin_zero, hcc]
    norm_num
    tauto
  have h3 : AuxiliaryTheory.PrimeCoordinates.hDataZ (P : ℕ) cc (fun v => X (cc v)) s =
      fibreInterp (P : ℕ) {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3} (fun v => X (onePointToInt v))
        (OnePoint.some (s : ZMod (P : ℕ))) := by
    rw [AuxiliaryTheory.PrimeCoordinates.WeightedStepFiberCompatibility.integer_interp_eq_fibre_interp (w := fun v => X (onePointToInt v)) (fun i => ?_) s, hImageEq]
    all_goals first
      | rfl
      | (show X (onePointToInt (((cc i : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) = X (cc i)
         congr 1
         change (((cc i : ℤ) : ZMod (P : ℕ)).val : ℤ) = cc i
         rw [hCcVal i])
  have h4 := fibre_interp_box_sum_eq_transformed S w.uniform_zilber_pink_of_reduction hn hPGtThree hrp hDataZ ha b c hb hc hb01 hbs hcb s
  rw [h1, ← h2, h3, h4]
  exact (TableConeTransport.binomial_cone_sum_eq_core_box_sum w P h7 hDataZ _
    (fun β => TableConeTransport.scaled_transformed_table_decreasing ha (hb β) (hc β) (hb01 β) fun j μ h => ⟨(hbs β j μ h).2.1, (hbs β j μ h).2.2⟩) s).symm

end ZetaTheory.GridApproximation
