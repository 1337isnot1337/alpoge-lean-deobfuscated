/- Reading edition
Reindexes stacked graded families into disjoint copies and establishes a replication
construction whose controlled approximation error grows by a factor of √N.
-/

module

public import P.Zeta.S.ShiftedProfileBlockWeights
public import P.Zeta.R.RepeatedSumConcentration
public import P.Zeta.S.StackCurryingAndReplication
public import P.Zeta.S.StackReindexing
public import P.Zeta.S.StackAsympMonotonicity
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.S.StackedGradedFamilyActionBound
public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.A.AsymptoticModulusStability
public import P.Zeta.P.PathApproximationStability
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

open Classical

variable {w : ZeroEstimates.Setup2}

namespace DisjointCopySystem

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r N : ℕ}

def split (Φ : Type) (r N : ℕ) : Fin N × (Φ × Fin (r + 1)) ≃ (Φ × Fin N) × Fin (r + 1) where
  toFun p := ((p.2.1, p.1), p.2.2)
  invFun β := (β.1.2, (β.1.1, β.2))
  left_inv _ := rfl
  right_inv _ := rfl

def piCopyEquiv {Γ : (Φ × Fin N) × Fin (r + 1) → Type} :
    (∀ β, Γ β) ≃ ∀ (i : Fin N) (α : Φ × Fin (r + 1)), Γ ((α.1, i), α.2) where
  toFun X i α := X ((α.1, i), α.2)
  invFun Y β := Y β.1.2 (β.1.1, β.2)
  left_inv _ := rfl
  right_inv _ := rfl

def splitIndexEquiv2 {Γ : (Φ × Fin N) × Fin (r + 1) → Type} :
    (∀ β, Γ β) ≃ ∀ p : Fin N × (Φ × Fin (r + 1)), Γ (split Φ r N p) where
  toFun X p := X (split Φ r N p)
  invFun Y β := Y ((split Φ r N).symm β)
  left_inv _ := rfl
  right_inv _ := rfl

theorem stack_eval_eq_stack_copies {Γ : (Φ × Fin N) × Fin (r + 1) → Type} [∀ β, Fintype (Γ β)] (G : ∀ β, StructuralData w (Γ β))
    (X : SampleDomain → ∀ β, Γ β) (hX : Uniform2 X) :
    (StructuralData.stack G).Y X = (StructuralData.stack fun i : Fin N => StructuralData.stack fun α : Φ × Fin (r + 1) => G ((α.1, i), α.2)).Y
      fun o => piCopyEquiv (X o) := by
  rw [ZetaTheory.SieveParams.towerOutputBound.stack_eval_reindex (split Φ r N) G X hX]
  exact ZetaTheory.SieveParams.towerOutputBound.stack_eval_curry (fun p => G (split Φ r N p)) _
    (nondegenerate_comp_balanced (TransferCertificate.uniform_fibers_equiv splitIndexEquiv2) X hX)

theorem is_balanced_map_of_bijective2 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    (hb : ∀ d, Function.Bijective fun a => act a d) : isBalancedMap fun p : Γ × Δ => act p.1 p.2 := by
  intro c
  let e : {p : Γ × Δ // act p.1 p.2 = c} ≃ Δ :=
    { toFun := fun p => p.1.2
      invFun := fun d => ⟨((Equiv.ofBijective _ (hb d)).symm c, d),
        (Equiv.ofBijective _ (hb d)).apply_symm_apply c⟩
      left_inv := by
        rintro ⟨⟨a, d⟩, hp⟩
        refine Subtype.ext (Prod.ext ?_ rfl)
        exact (Equiv.symm_apply_eq _).2 hp.symm
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem le_congr_nondegenerate {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ compositeMap : StructuralData w Γ}
    {y y' : StructuralData w Δ} {δ : ℝ} (h : Le act ξ y δ) (hξ : ∀ X, Uniform2 X → compositeMap.Y X = ξ.Y X)
    (hy : ∀ X, Uniform2 X → y'.Y X = y.Y X) : Le act compositeMap y' δ := by
  refine ⟨h.1, fun A X hX2 => ?_⟩
  have hA : Uniform2 A := nondegenerate_comp_balanced fst_isBalanced _ hX2
  have hX : Uniform2 X := nondegenerate_comp_balanced snd_isBalanced _ hX2
  have hB : Uniform2 fun o => act (A o) (X o) := nondegenerate_comp_balanced (is_balanced_map_of_bijective2 h.1) _ hX2
  rw [hξ A hA, hξ _ hB, hy X hX]
  exact h.2 A X hX2

theorem unselected_factor_nonneg {Γ : Type} [Fintype Γ] (y : StructuralData w Γ) : 0 ≤ familyNorm y := by
  unfold familyNorm
  split_ifs
  · exact dist_nonneg
  · exact le_rfl

theorem sqrt_sum_const_sq4 (N : ℕ) {e : ℝ} (he : 0 ≤ e) : Real.sqrt (∑ _i : Fin N, e ^ 2) = Real.sqrt N * e := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq he]

theorem mul_card_eq_card_copies (Φ : Type) [Fintype Φ] (r N : ℕ) :
    ((N * Fintype.card (Φ × Fin (r + 1)) : ℕ) : ℝ) = Fintype.card ((Φ × Fin N) × Fin (r + 1)) := by
  push_cast [Fintype.card_prod, Fintype.card_fin]
  ring

end DisjointCopySystem

open DisjointCopySystem in
theorem BlockApproximationData.replicate2 {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ : ℕ} [NeZero q] [NeZero q₁] {stepFamily : Φ × Fin (r + 1) → WeightSystem} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ Condition const2 em : ℝ} {S S₁ sAux : ℝ} (hr : ApproxRegime S S₁ sAux) (N : ℕ) (hN1 : 1 ≤ N)
    (hR : R ≤ S₁) (hN₁ : (N : ℝ) ≤ S₁) (hD : N * D ≤ S / 10 ^ 9) (hN : R ^ 2 ≤ N) (h1 : 1 ≤ ν + o) (hδ : 0 ≤ δ) (hδ₁ : 0 ≤ δ₁)
    (I : BlockApproximationData w sc h η β r Φ q q₁ stepFamily k₀ D R o ν lo U δ δ₁ Condition const2 em) :
    ∃ I' : BlockApproximationData w sc h η β r (Φ × Fin N) q q₁ (fun α => stepFamily (α.1.1, α.2)) k₀
        (N * D + S₁ ^ 5 * Real.log S) (10 * Real.sqrt N * (ν + o + 1) * Real.log S₁)
        (Real.sqrt N * o + 1 / S₁) (Real.sqrt N * ν) lo U δ δ₁ Condition (N * const2)
        (N * em),
      ∀ (ζ : ∀ α : Φ × Fin (r + 1), CellStableFamily w sc q ((stepFamily α).toBoundedStep h η)) (e' : ℝ), 0 ≤ e' →
        ControlledApprox I.y (StructuralData.stack fun α => (ζ α).toStructuralData) e' →
          ControlledApprox I'.y (StructuralData.stack fun α : (Φ × Fin N) × Fin (r + 1) => (ζ (α.1.1, α.2)).toStructuralData)
            (Real.sqrt N * e') := by
  have hbx := TransferCertificate.uniform_fibers_equiv (piCopyEquiv (Φ := Φ) (r := r) (N := N) (Γ := fun _ => ZMod q))
  set y' : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : (Φ × Fin N) × Fin (r + 1) => q) :=
    comap2 (piCopyEquiv (Φ := Φ) (r := r) (N := N) (Γ := fun _ => ZMod q)) hbx (StructuralData.stack fun _ : Fin N => I.y)
    with hy'
  have hM : ∀ c : ℝ, 0 ≤ c → Real.sqrt (∑ _i : Fin N, (c * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) ^ 2) =
      c * Real.sqrt (Fintype.card ((Φ × Fin N) × Fin (r + 1))) := by
    intro c hc
    rw [ZetaTheory.SieveParams.towerOutputBound.sqrt_sum_const_sq3 N _ (mul_nonneg hc (Real.sqrt_nonneg _)), mul_card_eq_card_copies]
  refine ⟨{
    scaleBound2 := fun α j k => I.scaleBound2 (α.1.1, α.2) j k
    depthBound := fun α j k => I.depthBound (α.1.1, α.2) j k
    componentBound := fun α j k hk => I.componentBound (α.1.1, α.2) j k hk
    joinBound := fun α j k hk => I.joinBound (α.1.1, α.2) j k hk
    y := y'
    rat := pathApprox_comap hbx (TransferCertificate.approx_inputs_of_repeated_sum hr hR hN₁ hD I.rat I.norm_le_of_boundedBy hN h1)
    norm_le_of_boundedBy := ?_
    abv := ?_
    upper := ?_
    mod := asympMonotone_comap hbx (ZetaTheory.SieveParams.WideScaleTransfer.asymp_monotone_stack fun _ => I.mod)
    qBound2 := I.qBound2 }, ?_⟩
  ·
    by_cases hX : ∃ X : SampleDomain → WeightedStepFiberCompatibility.Box (fun _ : (Φ × Fin N) × Fin (r + 1) => q), Uniform2 X
    · obtain ⟨X, hX⟩ := hX
      rw [unselectedFactor_eq_normFromZero _ X hX]
      have hNondegenerateFamily : Uniform2 fun o => piCopyEquiv (Γ := fun _ => ZMod q) (X o) := nondegenerate_comp_balanced hbx X hX
      have h0 : ControlledApprox I.y (TransferCertificate.topPath : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : Φ × Fin (r + 1) => q)) (familyNorm I.y) := by
        intro Z hZ'
        rw [unselectedFactor_eq_normFromZero I.y Z hZ']
        exact le_of_eq rfl
      have h2 := ControlledApprox.stack (F := fun _ : Fin N => I.y) (F' := fun _ => TransferCertificate.topPath) (e := fun _ => familyNorm I.y)
        (fun _ => h0) _ hNondegenerateFamily
      have hz : (StructuralData.stack fun _ : Fin N => (TransferCertificate.topPath : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : Φ × Fin (r + 1) => q))).Y
          (fun o => piCopyEquiv (Γ := fun _ => ZMod q) (X o)) = 0 :=
        AuxiliaryTheory.PrimeCoordinates.DigitPartitions.finsetBoxSum_eq_zero fun _ _ => rfl
      rw [hz, sqrt_sum_const_sq4 N (unselected_factor_nonneg I.y)] at h2
      calc norm2 (y'.Y X) = dist ((StructuralData.stack fun _ : Fin N => I.y).Y fun o => piCopyEquiv (Γ := fun _ => ZMod q) (X o)) 0 :=
            rfl
        _ ≤ Real.sqrt N * familyNorm I.y := h2
        _ ≤ Real.sqrt N * ν := mul_le_mul_of_nonneg_left I.norm_le_of_boundedBy (Real.sqrt_nonneg _)
    · rw [familyNorm, dif_neg hX]
      exact mul_nonneg (Real.sqrt_nonneg _) (le_trans (unselected_factor_nonneg I.y) I.norm_le_of_boundedBy)
  ·
    intro Q _ hQ hlo J
    have hi : ∀ i : Fin N, Le liftAdd (StructuralData.stack fun α : Φ × Fin (r + 1) => (J ((α.1, i), α.2)).toRationalApproximantFamily.toStructuralData) I.y
        (δ * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) := fun i =>
      I.abv (fun α => Q ((α.1, i), α.2)) (fun α => hQ _) (fun α => hlo _) (fun α => J ((α.1, i), α.2))
    have h2 := le_comap_right (le_stack (act := fun _ => liftAdd) hi) hbx
    have h3 := le_comap_equiv_left h2 (piCopyEquiv (Φ := Φ) (r := r) (N := N) (Γ := fun β => ZMod (Q β)))
    have h4 := le_congr_nondegenerate (act := liftAdd) (compositeMap := StructuralData.stack fun β => (J β).toRationalApproximantFamily.toStructuralData) (y' := y') h3
      (fun X hX => stack_eval_eq_stack_copies _ X hX) (fun _ _ => rfl)
    rw [hM δ hδ] at h4
    exact h4
  ·
    intro ζ₁ hG
    have hi : ∀ i : Fin N, Le liftAdd I.y (StructuralData.stack fun α : Φ × Fin (r + 1) => (ζ₁ ((α.1, i), α.2)).toStructuralData)
        (δ₁ * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) := fun i =>
      I.upper (fun α => ζ₁ ((α.1, i), α.2)) fun α => hG _
    have h2 := le_comap_equiv_left (le_stack (act := fun _ => liftAdd) hi) (piCopyEquiv (Φ := Φ) (r := r) (N := N)
      (Γ := fun _ => ZMod q))
    have h3 := le_comap_right h2 (TransferCertificate.uniform_fibers_equiv (piCopyEquiv (Φ := Φ) (r := r) (N := N) (Γ := fun _ => ZMod q₁)))
    have h4 := le_congr_nondegenerate (act := liftAdd) (compositeMap := y') (y' := StructuralData.stack fun β => (ζ₁ β).toStructuralData) h3
      (fun _ _ => rfl) (fun X hX => stack_eval_eq_stack_copies _ X hX)
    rw [hM δ₁ hδ₁] at h4
    exact h4
  ·
    intro ζ e' he hZetaCondition X hX
    have h2 := ControlledApprox.stack (F := fun _ : Fin N => I.y) (F' := fun _ => StructuralData.stack fun α => (ζ α).toStructuralData) (e := fun _ => e')
      (fun _ => hZetaCondition)
    have h3 := ControlledApprox.comap2 hbx h2 X hX
    rw [sqrt_sum_const_sq4 N he] at h3
    rw [stack_eval_eq_stack_copies _ X hX]
    exact h3

end ZetaTheory.DefectVanishesOn
