/- Reading edition
Provides reindexing equivalences for product indices and boxes, and shows partition
elements, comparison relations, goodness of families and profile comparison data are
invariant under such equivalences and type casts.
Warning: `le_congr_right_of_nondegenerate` assumes Uniform2 uniformity of X, not a
nondegeneracy condition.
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.G.GradedStackReindexing
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.A.AsymptoticModulusStability
public import P.Zeta.C.ComapMostlyEquivariant

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.EquivalenceReindexing

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.Filter ZetaTheory.GradedFlag ZetaTheory.DefectVanishesOn

variable {w : ZeroEstimates.Setup2}

def prodFinReassocEquiv (σ₀ : Type) (N r : ℕ) : (σ₀ × Fin N) × Fin (r + 1) ≃ (σ₀ × Fin (r + 1)) × Fin N where
  toFun x := ((x.1.1, x.2), x.1.2)
  invFun y := ((y.1.1, y.2), y.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def boxCongrLeft {σ σ' : Type} (d : σ' ≃ σ) (q : ℕ) : (Box fun _ : σ' => q) ≃ (Box fun _ : σ => q) :=
  Equiv.piCongrLeft' (fun _ : σ' => ZMod q) d

theorem partitionElement_comp_equiv {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] (f : Γ' ≃ Γ) (X : SampleDomain → Γ') :
    partitionValue w.A.toEquivariantModel (fun o => f (X o)) = partitionValue w.A.toEquivariantModel X := by
  have hk : Setoid.ker (fun o => f (X o)) = Setoid.ker X :=
    Setoid.ext fun a b => by
      show f (X a) = f (X b) ↔ X a = X b
      exact f.injective.eq_iff
  unfold partitionValue
  rw [hk]

theorem le_comap_of_equiv {Γ Δ Γ' Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
    {act : Γ → Δ → Γ} {act' : Γ' → Δ' → Γ'} (f : Γ' ≃ Γ) (g : Δ' ≃ Δ)
    (hc : ∀ a d, f (act' a d) = act (f a) (g d)) {ξ : StructuralData w Γ} {y : StructuralData w Δ} {δ : ℝ}
    (h : Le act ξ y δ) :
    Le act' (comap2 f (TransferCertificate.uniform_fibers_equiv f) ξ) (comap2 g (TransferCertificate.uniform_fibers_equiv g) y) δ := by
  refine ⟨fun d => ?_, fun A X hPairUniform => ?_⟩
  · have hb := h.1 (g d)
    have heq : (fun a => act' a d) = f.symm ∘ (fun b => act b (g d)) ∘ f := by
      funext a
      simp only [Function.comp_apply, ← hc, Equiv.symm_apply_apply]
    rw [heq]
    exact f.symm.bijective.comp (hb.comp f.bijective)
  · have hU : Uniform2 (fun o => (f (A o), g (X o))) := by
      have := nondegenerate_comp_balanced (TransferCertificate.uniform_fibers_equiv (f.prodCongr g)) _ hPairUniform
      simpa using this
    have h2 := h.2 (fun o => f (A o)) (fun o => g (X o)) hU
    show dist (ξ.Y (fun o => f (A o)) ⊞₂ y.Y (fun o => g (X o)))
      (ξ.Y (fun o => f (act' (A o) (X o))) ⊞₂ y.Y (fun o => g (X o))) ≤ δ
    simp only [hc]
    exact h2

theorem le_congr_left {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ xiAlt : StructuralData w Γ}
    {y : StructuralData w Δ} {δ : ℝ} (hξ : ∀ A : SampleDomain → Γ, Uniform2 A → ξ.Y A = xiAlt.Y A) (h : Le act ξ y δ) :
    Le act xiAlt y δ := by
  refine ⟨h.1, fun A X hPairUniform => ?_⟩
  have hA : Uniform2 A := nondegenerate_comp_balanced fst_isBalanced _ hPairUniform
  have hA' : Uniform2 (fun o => act (A o) (X o)) := nondegenerate_comp_balanced (GradedFlag.OffsetEmbeddingComparison.is_balanced_map_of_bijective_left h.1) _ hPairUniform
  rw [← hξ A hA, ← hξ _ hA']
  exact h.2 A X hPairUniform

theorem le_congr_right_of_nondegenerate {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ : StructuralData w Γ}
    {y y' : StructuralData w Δ} {δ : ℝ} (hy : ∀ X : SampleDomain → Δ, Uniform2 X → y.Y X = y'.Y X) (h : Le act ξ y δ) :
    Le act ξ y' δ := by
  refine ⟨h.1, fun A X hPairUniform => ?_⟩
  have hX : Uniform2 X := nondegenerate_comp_balanced snd_isBalanced _ hPairUniform
  rw [← hy X hX]
  exact h.2 A X hPairUniform

theorem to_graded_family_cast_index {σ : Type} {sc : InfiniteDepthScaling} {h η : ℝ} {a : σ → WeightSystem} {Q : ℕ} [NeZero Q] {t t' : σ}
    (ht : t' = t) (J : w.VanishingWeights sc Q ((a t').toBoundedStep h η)) :
    (cast (congrArg (fun u => w.VanishingWeights sc Q ((a u).toBoundedStep h η)) ht) J).toRationalApproximantFamily.toStructuralData = J.toRationalApproximantFamily.toStructuralData := by
  subst ht
  rfl

theorem cast_toGraded_eq {σ : Type} {sc : InfiniteDepthScaling} {h η : ℝ} {a : σ → WeightSystem} {Q : ℕ} [NeZero Q] {t t' : σ}
    (ht : t' = t) (ζ : CellStableFamily w sc Q ((a t').toBoundedStep h η)) :
    (cast (congrArg (fun u => CellStableFamily w sc Q ((a u).toBoundedStep h η)) ht) ζ).toStructuralData = ζ.toStructuralData := by
  subst ht
  rfl

theorem isGood_cast {σ : Type} {sc : InfiniteDepthScaling} {h η : ℝ} {a : σ → WeightSystem} {Q : ℕ} [NeZero Q] {t t' : σ}
    (ht : t' = t) (ζ : CellStableFamily w sc Q ((a t').toBoundedStep h η)) (hζ : PrimePowerApproximation.CellApproximationBounds ζ) :
    PrimePowerApproximation.CellApproximationBounds (cast (congrArg (fun u => CellStableFamily w sc Q ((a u).toBoundedStep h η)) ht) ζ) := by
  subst ht
  exact hζ

theorem profileComparisonData_reindex {sc : InfiniteDepthScaling} {h η : ℝ} {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ']
    [DecidableEq σ'] {q q₁ : ℕ} [NeZero q] [NeZero q₁] {a b : σ → WeightSystem} {θ c : ℝ≥0}
    {D R o ν e lo U δ δ₁ Condition const2 em : ℝ} (d : σ' ≃ σ)
    (s : ProfileComparisonData w sc h η σ q q₁ a b θ c D R o ν e lo U δ δ₁ Condition const2 em) :
    Nonempty (ProfileComparisonData w sc h η σ' q q₁ (fun α => a (d α)) (fun α => b (d α)) θ c D R o ν e lo U δ δ₁ Condition const2
      em) := by
  have hcard : Real.sqrt (Fintype.card σ') = Real.sqrt (Fintype.card σ) := by
    rw [Fintype.card_congr d]
  have hb : isBalancedMap (boxCongrLeft d q) := TransferCertificate.uniform_fibers_equiv _
  refine ⟨⟨comap2 (boxCongrLeft d q) hb s.y, pathApprox_comap hb s.rat, ?_, ?_, ?_, ?_, asympMonotone_comap hb s.mod⟩⟩
  · have h0 : 0 ≤ familyNorm s.y := by
      unfold familyNorm
      split_ifs
      · exact dist_nonneg
      · exact le_rfl
    unfold familyNorm
    split_ifs with hx
    · exact (unselectedFactor_eq_normFromZero s.y _ (nondegenerate_comp_balanced hb _ hx.choose_spec)).symm.le.trans s.norm_le_of_boundedBy
    · exact h0.trans s.norm_le_of_boundedBy
  · obtain ⟨ζ, hG, hN⟩ := s.controlled_approx_of_same_point
    refine ⟨fun α => ζ (d α), fun α => hG (d α), fun X hX => ?_⟩
    have hReindexEq2 : (fun k : σ => (ζ (d (d.symm k))).toStructuralData) = fun k => (ζ k).toStructuralData := by
      funext k
      rw [d.apply_symm_apply]
    have h2 : (StructuralData.stack fun k : σ => (ζ (d (d.symm k))).toStructuralData).Y (fun o => boxCongrLeft d q (X o)) =
        (StructuralData.stack fun i : σ' => (ζ (d i)).toStructuralData).Y X :=
      StackReindexing.stack_eval_reindex d (fun i => (ζ (d i)).toStructuralData) X hX
    rw [hReindexEq2] at h2
    have h1 := hN (fun o => boxCongrLeft d q (X o)) (nondegenerate_comp_balanced hb _ hX)
    rw [hcard]
    calc _ = dist (s.y.Y fun o => boxCongrLeft d q (X o))
          ((StructuralData.stack fun k : σ => (ζ k).toStructuralData).Y fun o => boxCongrLeft d q (X o)) := by
          rw [h2]
          try rfl
      _ ≤ _ := h1
  · intro Q' _ hQ hQAux J'
    let J : ∀ k : σ, w.VanishingWeights sc (Q' (d.symm k)) ((a k).toBoundedStep h η) := fun k =>
      cast (congrArg (fun u => w.VanishingWeights sc (Q' (d.symm k)) ((a u).toBoundedStep h η)) (d.apply_symm_apply k))
        (J' (d.symm k))
    have hL := s.abv (fun k => Q' (d.symm k)) (fun k => hQ (d.symm k)) (fun k => hQAux (d.symm k)) J
    have hL2 := le_comap_of_equiv (Equiv.piCongrLeft' (fun α => ZMod (Q' α)) d) (boxCongrLeft d q)
      (act' := liftAdd) (fun _ _ => rfl) hL
    rw [hcard]
    refine le_congr_left (fun A hA => ?_) hL2
    have hReindexEq2 : (fun k : σ => (J k).toRationalApproximantFamily.toStructuralData) = fun k => (J' (d.symm k)).toRationalApproximantFamily.toStructuralData := by
      funext k
      exact to_graded_family_cast_index (a := a) (d.apply_symm_apply k) (J' (d.symm k))
    show (StructuralData.stack fun k : σ => (J k).toRationalApproximantFamily.toStructuralData).Y
      (fun o => Equiv.piCongrLeft' (fun α => ZMod (Q' α)) d (A o)) = _
    rw [hReindexEq2]
    exact StackReindexing.stack_eval_reindex d (fun i => (J' i).toRationalApproximantFamily.toStructuralData) A hA
  · intro zetaSource hG'
    let ζ₁ : ∀ k : σ, CellStableFamily w sc q₁ ((b k).toBoundedStep h η) := fun k =>
      cast (congrArg (fun u => CellStableFamily w sc q₁ ((b u).toBoundedStep h η)) (d.apply_symm_apply k)) (zetaSource (d.symm k))
    have hG : ∀ k, PrimePowerApproximation.CellApproximationBounds (ζ₁ k) := fun k =>
      isGood_cast (a := b) (d.apply_symm_apply k) (zetaSource (d.symm k)) (hG' (d.symm k))
    have hU := s.upper ζ₁ hG
    have hLeReindexed := le_comap_of_equiv (boxCongrLeft d q) (boxCongrLeft d q₁) (act' := liftAdd) (fun _ _ => rfl) hU
    rw [hcard]
    refine le_congr_right_of_nondegenerate (fun X hX => ?_) hLeReindexed
    have hReindexEq2 : (fun k : σ => (ζ₁ k).toStructuralData) = fun k => (zetaSource (d.symm k)).toStructuralData := by
      funext k
      exact cast_toGraded_eq (a := b) (d.apply_symm_apply k) (zetaSource (d.symm k))
    have h2 : (StructuralData.stack fun k : σ => (zetaSource (d.symm k)).toStructuralData).Y (fun o => boxCongrLeft d q₁ (X o)) =
        (StructuralData.stack fun i : σ' => (zetaSource i).toStructuralData).Y X :=
      StackReindexing.stack_eval_reindex d (fun i => (zetaSource i).toStructuralData) X hX
    show θ • partitionValue w.A.toEquivariantModel (fun o => boxCongrLeft d q₁ (X o)) ⊞₂
        c • (StructuralData.stack fun k : σ => (ζ₁ k).toStructuralData).Y (fun o => boxCongrLeft d q₁ (X o)) =
      θ • partitionValue w.A.toEquivariantModel X ⊞₂ c • (StructuralData.stack fun α : σ' => (zetaSource α).toStructuralData).Y X
    rw [hReindexEq2, h2, partitionElement_comp_equiv]

end ZetaTheory.DefectVanishesOn.EquivalenceReindexing
