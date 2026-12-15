/- Reading edition
Transfers bounds along zero-error approximations, identifies the top path with a unit
reweighting, bounds actions satisfying a cocycle identity, and applies this to the
bijective lower-encoding addition.
-/

module
public import P.Zeta.F.FrameGramDefinitions
public import P.Zeta.A.ActionShiftDistanceBound
public import P.Zeta.F.FloorMismatchCount
public import P.Zeta.R.RowTransformLinearity
public import P.Zeta.C.ChainedFilterApproximation
public import P.Zeta.A.ApproximationErrorSum

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.CocycleTransfer

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate ZetaTheory.BlockIndex3.ChainApproximation

variable {w : ZeroEstimates.Setup2}

theorem le_of_controlled_zero {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ approxXi : StructuralData w Γ}
    {y approxY : StructuralData w Δ} {δ : ℝ} (h : Le act approxXi approxY δ) (h₁ : ControlledApprox ξ approxXi 0) (h₂ : ControlledApprox y approxY 0) : Le act ξ y δ := by
  have h₁' : ControlledApprox approxXi ξ 0 := fun X hX => by rw [dist_comm]; exact h₁ X hX
  have h₂' : ControlledApprox approxY y 0 := fun X hX => by rw [dist_comm]; exact h₂ X hX
  have := le_of_close_right (le_of_close_left h h₁') h₂'
  simpa using this

theorem topPath_controlled_unit {Δ : Type} [Fintype Δ] :
    ControlledApprox (topPath : StructuralData w Δ) (fibreReweight 1 fun _ : Δ => ()) 0 := by
  intro X _
  have e : (topPath : StructuralData w Δ).Y X = 0 := rfl
  rw [e, fibreReweight_Y, one_smul]
  have e' : partitionValue w.A.toEquivariantModel (fun o => (fun _ : Δ => ()) (X o)) = 0 := partitionElement_const ()
  rw [e', dist_self]

theorem le_reweight_of_cocycle {Γ Δ Θ targetType Ω : Type} [Fintype Γ] [Fintype Δ] [AddCommGroup Θ] [DecidableEq Ω]
    {act : Γ → Δ → Γ} (hact : ∀ d, Function.Bijective fun a => act a d) (φ : Γ → Θ) (ψ : Δ → targetType)
    (V : Γ → Δ → Ω) (c : targetType → Θ) (L : Ω → Θ) (hφ : ∀ a d, φ (act a d) = φ a + c (ψ d) - L (V a d))
    (sample : Ω) (t : Finset Ω) (ht : ∀ a d, V a d ∈ t) {τ h : ℝ} (hSmallTermBound : 0 ≤ τ)
    (hτ : ((Finset.univ.filter fun p : Γ × Δ => V p.1 p.2 ≠ sample).card : ℝ) ≤
      τ * (Fintype.card Γ * Fintype.card Δ))
    (hh : Real.log t.card ≤ h) :
    Le act (fibreReweight (w := w) 1 φ) (fibreReweight 1 ψ) (2 * hKBound6 τ h) := by
  refine ⟨hact, fun A X hX2 => ?_⟩
  simp only [fibreReweight_Y, one_smul]
  exact ActionShift.dist_action_shift_le hact φ ψ V (fun e u x => x + c e - L u)
    (fun e u x y hxy => by simpa using hxy) hφ sample t ht hSmallTermBound hτ hh A X hX2

theorem addLowerEncoding_bijective {κ m k N modulus_eq_step_mul_succ2 : ℕ} (𝓔 : Finset (CoordIndex2 κ m → ℤ)) (targetEquations : Finset (CoordIndex2 κ k → ℤ))
    (γ : weightedSimplex targetEquations modulus_eq_step_mul_succ2) : Function.Bijective fun x : weightedSimplex 𝓔 N => addLowerEncoding 𝓔 N targetEquations modulus_eq_step_mul_succ2 x γ := by
  constructor
  · intro x y hxy
    simp only [addLowerEncoding, Prod.mk.injEq] at hxy
    exact Prod.ext hxy.1 (funext fun α => add_right_cancel (congrFun hxy.2 α))
  · intro x
    refine ⟨(x.1, fun α => x.2 α - (extendByZero15 k (gridLiftInt targetEquations modulus_eq_step_mul_succ2 γ) α : ZMod N)), ?_⟩
    simp only [addLowerEncoding, sub_add_cancel]

end ZetaTheory.BlockIndex3.CocycleTransfer

namespace ZetaTheory.BlockIndex3

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate ZetaTheory.BlockIndex3.ChainApproximation

theorem addLowerEncoding_le_filterFamily {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {κ m k N modulus_eq_step_mul_succ2 : ℕ} [NeZero N] [NeZero modulus_eq_step_mul_succ2]
    {𝓔 : Finset (CoordIndex2 κ m → ℤ)} {targetEquations : Finset (CoordIndex2 κ k → ℤ)} {B : ℝ} (hT : PrimePowerApproximation.isAdmissible2 sc) (hkm2 : k < m)
    (hinj : Function.Injective (gridLiftInt 𝓔 N)) (hTargetDist : Function.Injective (gridLiftInt targetEquations modulus_eq_step_mul_succ2))
    (hB : ∀ x α, |(gridLiftInt targetEquations modulus_eq_step_mul_succ2 x α : ℝ)| ≤ B) (hBN : B * sc.T ^ 4 ≤ N)
    (hN : Real.log N ≤ sc.T ^ (1 / 1000 : ℝ)) (hκ : ((κ : ℝ) * (m + 1)) ≤ sc.T ^ (1 / 1000 : ℝ)) (v : IntegralProjectivePoint) :
    Le (addLowerEncoding 𝓔 N targetEquations modulus_eq_step_mul_succ2) (filterFamily (w := w) m v (gridLiftInt 𝓔 N))
      (TransferCertificate.reweight (gapWeight m k v) id (filterFamily (w := w) k v (gridLiftInt targetEquations modulus_eq_step_mul_succ2))) (PrimePowerApproximation.lowDigitSum sc 7) := by
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have hNPos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hT4Ge : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ hOneLeT
  have hTenLeTenPow : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
  have hOneLtT4 : (1 : ℝ) < sc.T ^ 4 := one_lt_pow₀ (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 10) (hTenLeTenPow.trans hT.1)) (by norm_num)
  set B' : ℝ := max B 0 with hBPrimeDef
  have hBNonneg : 0 ≤ B' := le_max_right _ _
  have hBPrimeT4Le : B' * sc.T ^ 4 ≤ N := by
    rcases le_total B 0 with hb | hb
    · rw [hBPrimeDef, max_eq_right hb, zero_mul]
      exact hNPos.le
    · rw [hBPrimeDef, max_eq_left hb]
      exact hBN
  have hBPrimeLeN : B' ≤ N := le_trans (le_mul_of_one_le_right hBNonneg hT4Ge) hBPrimeT4Le
  have hBLtN : B < N := by
    rcases le_or_gt B 0 with hb | hb
    · linarith
    · calc B = B * 1 := (mul_one B).symm
        _ < B * sc.T ^ 4 := mul_lt_mul_of_pos_left hOneLtT4 hb
        _ ≤ N := hBN
  have hCoeffBound : ∀ γ α, |(gridLiftInt targetEquations modulus_eq_step_mul_succ2 γ α : ℝ)| ≤ B' := fun γ α => (hB γ α).trans (le_max_left _ _)
  have hSmallTermBound : 0 ≤ (κ : ℝ) * (m + 1) * B' / N := by positivity
  have ht : ∀ x γ, FloorMismatchCount.carryVector2 𝓔 N targetEquations modulus_eq_step_mul_succ2 x γ ∈
      Fintype.piFinset fun _ : CoordIndex2 κ m => ({-1, 0, 1} : Finset ℤ) :=
    fun x γ => FloorMismatchCount.carry_vector_mem_signed_digits hB hBLtN x γ
  have hh : Real.log (Fintype.piFinset fun _ : CoordIndex2 κ m => ({-1, 0, 1} : Finset ℤ)).card ≤
      (κ : ℝ) * (m + 1) * Real.log 3 := by
    have h3 : ({-1, 0, 1} : Finset ℤ).card = 3 := by decide
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, h3, Nat.cast_pow, Real.log_pow]
    push_cast
    exact le_of_eq (by ring)
  have hτ := FloorMismatchCount.card_floorMismatch_le (𝓔 := 𝓔) (targetEquations := targetEquations) hCoeffBound hBNonneg hBPrimeLeN
  have hact : ∀ γ, Function.Bijective fun x => addLowerEncoding 𝓔 N targetEquations modulus_eq_step_mul_succ2 x γ := fun γ =>
    CocycleTransfer.addLowerEncoding_bijective 𝓔 targetEquations γ
  have hsum := ErrorSums.sum_approximationError_le hT hNPos hBNonneg hBPrimeT4Le hκ
  have hGeneral : ∀ (v : IntegralProjectivePoint) (i : ℕ) {targetType : Type} (ψ : weightedSimplex targetEquations modulus_eq_step_mul_succ2 → targetType)
      (c : targetType → (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i} → ℤ)),
      (∀ γ, prefixRows v i (extendByZero15 (m := m) k (gridLiftInt targetEquations modulus_eq_step_mul_succ2 γ)) = c (ψ γ)) →
      Le (addLowerEncoding 𝓔 N targetEquations modulus_eq_step_mul_succ2) (fibreReweight (w := w) 1 fun a => prefixRows v i (gridLiftInt 𝓔 N a)) (fibreReweight 1 ψ)
        (2 * hKBound6 ((κ : ℝ) * (m + 1) * B' / N) ((κ : ℝ) * (m + 1) * Real.log 3)) := by
    intro v i targetType ψ c hc
    refine CocycleTransfer.le_reweight_of_cocycle hact (fun a => prefixRows v i (gridLiftInt 𝓔 N a)) ψ (FloorMismatchCount.carryVector2 𝓔 N targetEquations modulus_eq_step_mul_succ2) c
      (fun u => prefixRows v i ((N : ℤ) • u)) (fun a d => ?_) 0 _ ht hSmallTermBound hτ hh
    beta_reduce
    rw [FloorMismatchCount.gridLift_addLower_eq, RowTransformLinear.prefixRows_sub, RowTransformLinear.prefixRows_add, hc]
  cases v with
  | none =>
    refine le_mono_error2 (CocycleTransfer.le_of_controlled_zero (le_compose_of_mostly_eq hact m
      (δ := fun _ => 2 * hKBound6 ((κ : ℝ) * (m + 1) * B' / N) ((κ : ℝ) * (m + 1) * Real.log 3)) ?_)
      (filterFamily_controlled_by_chain m none _) (zero_reweight_filter_controlled hkm2.le _)) hsum
    intro i hi
    beta_reduce
    by_cases hik : i + k < m
    · rw [if_pos hik]
      have h0 := hGeneral none i (fun _ => ()) (fun _ => 0)
        (fun γ => RowTransformLinear.prefixRows_none_extend_eq_zero hik _)
      exact CocycleTransfer.le_of_controlled_zero h0 (fun X _ => by simp) CocycleTransfer.topPath_controlled_unit
    · rw [if_neg hik]
      refine hGeneral none i (fun γ => prefixRows none (i + k - m) (gridLiftInt targetEquations modulus_eq_step_mul_succ2 γ))
        (fun e => if hx : ∃ γ, prefixRows none (i + k - m) (gridLiftInt targetEquations modulus_eq_step_mul_succ2 γ) = e then
          prefixRows none i (extendByZero15 (m := m) k (gridLiftInt targetEquations modulus_eq_step_mul_succ2 hx.choose)) else 0) ?_
      intro γ
      have hx : ∃ γ', prefixRows none (i + k - m) (gridLiftInt targetEquations modulus_eq_step_mul_succ2 γ') = prefixRows none (i + k - m) (gridLiftInt targetEquations modulus_eq_step_mul_succ2 γ) :=
        ⟨γ, rfl⟩
      beta_reduce
      rw [dif_pos hx]
      exact RowTransformLinear.prefixRows_none_extend_eq (by omega) hkm2.le hx.choose_spec.symm
  | some s =>
    refine le_mono_error2 (CocycleTransfer.le_of_controlled_zero (le_compose_of_mostly_eq hact m
      (δ := fun _ => 2 * hKBound6 ((κ : ℝ) * (m + 1) * B' / N) ((κ : ℝ) * (m + 1) * Real.log 3)) ?_)
      (filterFamily_controlled_by_chain m (some s) _) (shifted_filter_controlled hkm2.le s _)) hsum
    intro i hi
    beta_reduce
    by_cases hik : i < k
    · rw [if_pos hik]
      refine hGeneral (some s) i (fun γ => prefixRows (some s) i (gridLiftInt targetEquations modulus_eq_step_mul_succ2 γ))
        (fun e => if hx : ∃ γ, prefixRows (some s) i (gridLiftInt targetEquations modulus_eq_step_mul_succ2 γ) = e then
          prefixRows (some s) i (extendByZero15 (m := m) k (gridLiftInt targetEquations modulus_eq_step_mul_succ2 hx.choose)) else 0) ?_
      intro γ
      have hx : ∃ γ', prefixRows (some s) i (gridLiftInt targetEquations modulus_eq_step_mul_succ2 γ') = prefixRows (some s) i (gridLiftInt targetEquations modulus_eq_step_mul_succ2 γ) := ⟨γ, rfl⟩
      beta_reduce
      rw [dif_pos hx]
      exact RowTransformLinear.prefixRows_some_extend_eq s hik.le hkm2.le hx.choose_spec.symm
    · rw [if_neg hik]
      exact hGeneral (some s) i id (fun γ => prefixRows (some s) i (extendByZero15 (m := m) k (gridLiftInt targetEquations modulus_eq_step_mul_succ2 γ)))
        (fun _ => rfl)

end ZetaTheory.BlockIndex3
