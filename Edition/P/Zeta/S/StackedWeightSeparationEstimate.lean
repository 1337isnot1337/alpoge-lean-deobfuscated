/- Reading edition
Shows how reweighting interacts with independent coordinate stacks and combines individual
approximation errors into a root sum of squares bound for the full stack.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.G.GradedFamilyChartAveraging
import P.Zeta.C.ControlledApproximationStability
import P.Zeta.C.CutOutCompatibilityLemmas
import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
import P.PrimeCoordinates.R.RationalFiniteDegreeElements
import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities
import P.ZeroEstimates.I.IndependentBoxSumIdentities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFamilyTransfer

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2}

theorem is_balanced_map_fst_add_cast_snd (q q' : ℕ) [NeZero q] [NeZero q'] :
    isBalancedMap fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q) := by
  intro c
  have e : {v : ZMod q × ZMod q' // v.1 + ((v.2.val : ℕ) : ZMod q) = c} ≃ ZMod q' :=
    { toFun := fun v => v.1.2
      invFun := fun d => ⟨(c - ((d.val : ℕ) : ZMod q), d), by simp⟩
      left_inv := fun v => by
        obtain ⟨⟨x, d⟩, h⟩ := v
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        rw [← h]
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem boxSum_box_eq_boxSum_pointwise {σ : Type} [Fintype σ] {Γ : σ → Type} {W : ∀ α, SampleDomain → Γ α} (hW : mutuallyIndep W)
    (hL : Loc fun ω α => W α ω) {u v : σ → w.A.M.F}
    (hu : ∀ α, Invariant2 (W α) (u α) ∧ (u α).mean2 = 0) (hWitness : ∀ α, Invariant2 (W α) (v α) ∧ (v α).mean2 = 0) :
    coneSum Finset.univ u ⊞₂ coneSum Finset.univ v = coneSum Finset.univ fun α => u α ⊞₂ v α := by
  have hK : ∀ α, IsBoxCone {y : w.A.M.F | Invariant2 (W α) y ∧ y.mean2 = 0} := fun α =>
    { zero := ⟨(stabilizer_fixed_closed_subcone (W α)).1.zero, Filtration2.first_moment_eq_zero2⟩
      smul := fun c x hx => ⟨(stabilizer_fixed_closed_subcone (W α)).1.smul c x hx.1, by rw [Filtration2.degree_smul, hx.2, mul_zero]⟩
      box := fun x hx y hy => ⟨(stabilizer_fixed_closed_subcone (W α)).1.box x hx.1 y hy.1, by rw [Filtration2.degree_box, hx.2, hy.2, add_zero]⟩ }
  have hI : Indep (fun ω α => W α ω) (fun _ : SampleDomain => ()) := by
    refine ⟨hL, ⟨∅, fun _ _ _ => rfl⟩, fun c z => ?_⟩
    have h1 : (prob fun ω => (fun α => W α ω) = c ∧ (fun _ : SampleDomain => ()) ω = z) = prob fun ω => (fun α => W α ω) = c :=
      Locality.prob_congr (fun ω => by simp)
    have h2 : (prob fun ω : SampleDomain => (fun _ : SampleDomain => ()) ω = z) = 1 :=
      Locality.prob_eq_one (fun ω => Subsingleton.elim _ _)
    rw [h1, h2, mul_one]
  have h := indep_sum_with_extra_factor (W := w.A.toEquivariantModel) (Z' := fun _ : SampleDomain => ()) hW hI hK
    (fun α x hx => ⟨polar_of_firstMoment_eq_zero hx.2, hx.1⟩) (x := u) (x' := v) hu hWitness (y := 0) (y' := 0)
    ((stabilizer_fixed_closed_subcone _).1.zero) ((stabilizer_fixed_closed_subcone _).1.zero)
  exact h.2.2.2

section Pi

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem stack_reweight_eval {Γ Θ : σ → Type} [∀ α, Fintype (Γ α)] [∀ α, Fintype (Θ α)] (K : ∀ α, StructuralData w (Γ α))
    (φ : ∀ α, Γ α → Θ α) (ρ : ℝ≥0) (V : SampleDomain → ∀ α, Γ α) (hV : Uniform2 V)
    (hφ : mutuallyIndep fun α o => φ α (V o α)) :
    (StructuralData.stack fun α => reweight ρ (φ α) (K α)).Y V =
      (StructuralData.stack K).Y V ⊞₂ ρ • partitionValue w.A.toEquivariantModel (fun o α => φ α (V o α)) := by
  obtain ⟨hVCoordNondeg, hVFamilyIndep⟩ := (nondegenerate_family_iff (E := fun α o => V o α)).1 hV
  have hLocPhi : ∀ α, Loc fun o => φ α (V o α) := hφ.1
  rw [← ZeroEstimates.finset_box_sum_partition_eq_joint w.A hφ hLocPhi, PrimeCoordinates.smul_box_sum]
  show coneSum Finset.univ (fun α => (K α).Y (fun o => V o α) ⊞₂ ρ • partitionValue w.A.toEquivariantModel fun o => φ α (V o α)) = _
  rw [← boxSum_box_eq_boxSum_pointwise (W := fun α o => V o α) hVFamilyIndep hV.1]
  · rfl
  · exact fun α => ⟨(K α).fix _ (hVCoordNondeg α), (K α).mean _ (hVCoordNondeg α)⟩
  · intro α
    refine ⟨(stabilizer_fixed_closed_subcone _).1.smul ρ _ (Invariant2.mono (partitionElement_fixedByStabilizer (hLocPhi α)) (Locality.determined_comp _ _)), ?_⟩
    rw [Filtration2.degree_smul, partitionElement_firstMoment_zero _ (hLocPhi α), mul_zero]

end Pi

section Split

def shiftAndReweight {q q' : ℕ} [NeZero q] [NeZero q'] (θ : ℝ≥0) (F : StructuralData w (ZMod q)) : StructuralData w (ZMod q × ZMod q') :=
  reweight θ Prod.snd (comap2 (fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q)) (is_balanced_map_fst_add_cast_snd q q') F)

def reweightedProductFamily {q q' : ℕ} [NeZero q] [NeZero q'] (θ : ℝ≥0) (F : StructuralData w (ZMod q)) : StructuralData w (ZMod q × ZMod q') :=
  cutOutInWeight θ (reweight θ Prod.fst (doubleReweightAndCut 2 Prod.fst Prod.snd (shiftAndReweight (q' := q') θ F)))

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem controlled_stack_split_of_coord (θ : ℝ≥0) {F G : ∀ α, StructuralData w (ZMod (q α))} {H : ∀ α, StructuralData w (ZMod (q' α))}
    {e : σ → ℝ} (he : ∀ α, 0 ≤ e α)
    (h : ∀ α (Z : SampleDomain → ZMod (q α)) (X' : SampleDomain → ZMod (q' α)), Uniform2 (fun o => (Z o, X' o)) →
      dist (cut2 w.A.toEquivariantModel θ (cut2 w.A.toEquivariantModel 2
        ((F α).Y (fun o => Z o + ((X' o).val : ZMod (q α))) ⊞₂ θ • partitionValue w.A.toEquivariantModel X' ⊞₂
          (2 : ℝ≥0) • partitionValue w.A.toEquivariantModel Z ⊞₂ (2 : ℝ≥0) • partitionValue w.A.toEquivariantModel X') ⊞₂
          θ • partitionValue w.A.toEquivariantModel Z)) ((G α).Y Z ⊞₂ (H α).Y X') ≤ e α) :
    ControlledApprox (cutOutInWeight θ (reweight θ Prod.fst (doubleReweightAndCut 2 Prod.fst Prod.snd (liftModulusFamily θ q' (StructuralData.stack F)))))
      (StructuralData.box (StructuralData.stack G) (StructuralData.stack H)) (√(∑ α, e α ^ 2)) := by
  have hN : ControlledApprox (StructuralData.stack fun α => reweightedProductFamily (q' := q' α) θ (F α)) (StructuralData.stack fun α => StructuralData.box (G α) (H α))
      (√(∑ α, e α ^ 2)) :=
    ControlledApprox.stack fun α U hU => h α (fun o => (U o).1) (fun o => (U o).2) hU
  intro V hV
  have hMappedVNondeg : Uniform2 fun o => piProdEquiv (V o) := nondegenerate_comp_balanced (TransferCertificate.uniform_fibers_equiv piProdEquiv) V hV
  obtain ⟨hMappedVCoordNondeg, hMappedVFamilyIndep⟩ := (nondegenerate_family_iff (E := fun α o => piProdEquiv (V o) α)).1 hMappedVNondeg
  have hFstVNondeg : Uniform2 fun o => (V o).1 := nondegenerate_comp_balanced TransferCertificate.fst_isBalanced V hV
  have hX : Uniform2 fun o => (V o).2 := nondegenerate_comp_balanced TransferCertificate.snd_isBalanced V hV
  obtain ⟨hFstVCoordNondeg, hFstVFamilyIndep⟩ := (nondegenerate_family_iff (E := fun α o => (V o).1 α)).1 hFstVNondeg
  obtain ⟨hSndVCoordNondeg, hSndVFamilyIndep⟩ := (nondegenerate_family_iff (E := fun α o => (V o).2 α)).1 hX
  have hBoxStackYEq : (StructuralData.box (StructuralData.stack G) (StructuralData.stack H)).Y V =
      (StructuralData.stack fun α => StructuralData.box (G α) (H α)).Y (fun o => piProdEquiv (V o)) := by
    show coneSum Finset.univ (fun α => (G α).Y fun o => (V o).1 α) ⊞₂
      coneSum Finset.univ (fun α => (H α).Y fun o => (V o).2 α) = _
    rw [boxSum_box_eq_boxSum_pointwise (W := fun α o => piProdEquiv (V o) α) hMappedVFamilyIndep hMappedVNondeg.1]
    · rfl
    · exact fun α => ⟨Invariant2.mono ((G α).fix _ (hFstVCoordNondeg α))
        (Locality.determined_comp (fun o => piProdEquiv (V o) α) Prod.fst), (G α).mean _ (hFstVCoordNondeg α)⟩
    · exact fun α => ⟨Invariant2.mono ((H α).fix _ (hSndVCoordNondeg α))
        (Locality.determined_comp (fun o => piProdEquiv (V o) α) Prod.snd), (H α).mean _ (hSndVCoordNondeg α)⟩
  have hMappedStackYEq : (cutOutInWeight θ (reweight θ Prod.fst (doubleReweightAndCut 2 Prod.fst Prod.snd (liftModulusFamily θ q' (StructuralData.stack F))))).Y V =
      (StructuralData.stack fun α => reweightedProductFamily (q' := q' α) θ (F α)).Y (fun o => piProdEquiv (V o)) := by
    rw [show (StructuralData.stack fun α => reweightedProductFamily (q' := q' α) θ (F α)) =
      StructuralData.stack fun α => cutOutInWeight θ (reweight θ Prod.fst (doubleReweightAndCut 2 Prod.fst Prod.snd (shiftAndReweight (q' := q' α) θ (F α)))) from rfl,
      ← zeroSet_stack_comm θ _ _ hMappedVNondeg]
    show cut2 w.A.toEquivariantModel θ _ = cut2 w.A.toEquivariantModel θ _
    congr 1
    rw [stack_reweight_eval _ (fun α => Prod.fst) θ _ hMappedVNondeg hFstVFamilyIndep]
    show (doubleReweightAndCut 2 Prod.fst Prod.snd (liftModulusFamily θ q' (StructuralData.stack F))).Y V ⊞₂ θ • partitionValue w.A.toEquivariantModel (fun o => (V o).1) = _
    congr 1
    rw [show (StructuralData.stack fun α => doubleReweightAndCut 2 Prod.fst Prod.snd (shiftAndReweight (q' := q' α) θ (F α))) =
      StructuralData.stack fun α => cutOutInWeight 2 (reweight 2 Prod.snd (reweight 2 Prod.fst (shiftAndReweight (q' := q' α) θ (F α)))) from rfl,
      ← zeroSet_stack_comm 2 _ _ hMappedVNondeg]
    show cut2 w.A.toEquivariantModel 2 _ = cut2 w.A.toEquivariantModel 2 _
    congr 1
    rw [stack_reweight_eval _ (fun α => Prod.snd) 2 _ hMappedVNondeg hSndVFamilyIndep, stack_reweight_eval _ (fun α => Prod.fst) 2 _ hMappedVNondeg hFstVFamilyIndep,
      show (StructuralData.stack fun α => shiftAndReweight (q' := q' α) θ (F α)) = StructuralData.stack fun α => reweight θ Prod.snd
        (comap2 (fun v : ZMod (q α) × ZMod (q' α) => v.1 + ((v.2.val : ℕ) : ZMod (q α)))
          (is_balanced_map_fst_add_cast_snd (q α) (q' α)) (F α)) from rfl,
      stack_reweight_eval _ (fun α => Prod.snd) θ _ hMappedVNondeg hSndVFamilyIndep]
    rfl
  rw [hMappedStackYEq, hBoxStackYEq]
  exact hN _ hMappedVNondeg

end Split

end ZetaTheory.GradedFamilyTransfer
