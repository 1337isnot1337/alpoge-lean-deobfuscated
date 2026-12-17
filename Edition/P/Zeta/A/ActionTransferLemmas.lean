/- Reading edition
Proves fixedness transfers to finer variables, bijective actions preserve uniformity of
pairs, sparse events have small probability, centred independent box sums commute, and
closeness under one action transfers to another with explicit error. Warning:
`nondegenerate_pair_of_bijective_action` and the `ZeroDensityData2` namespace state
uniformity, not nondegeneracy or zero density, and `splitPowerCoordinates` commutes box
sums, with no power coordinates.
-/

module

public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.C.CutOutCompatibilityLemmas
public import P.Zeta.N.NondegenerateFiniteExtension

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2}

namespace TransferCertificate

namespace TransferStep

theorem fixed_of_coarser {indexTypeA indexTypeB : Type} {Z : SampleDomain → indexTypeA} {Z' : SampleDomain → indexTypeB}
    (h : ∀ ω ω', Z' ω = Z' ω' → Z ω = Z ω') {u : w.A.M.F} (hu : PrimeCoordinates.Invariant2 Z u) : PrimeCoordinates.Invariant2 Z' u := by
  intro g hg
  apply hu g
  funext ω
  exact h _ _ (congrFun hg ω)

theorem nondegenerate_pair_of_bijective_action {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    (hb : ∀ d, Function.Bijective fun a => act a d) {A : SampleDomain → Γ} {X : SampleDomain → Δ}
    (h : Uniform2 fun o => (A o, X o)) : Uniform2 fun o => (act (A o) (X o), X o) := by
  have hg : Function.Bijective fun p : Γ × Δ => (act p.1 p.2, p.2) := by
    constructor
    · rintro ⟨a, d⟩ ⟨a', d'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨h1, rfl⟩ := he
      simp only [Prod.mk.injEq, and_true]
      exact (hb d).1 h1
    · rintro ⟨c, d⟩
      obtain ⟨a, ha⟩ := (hb d).2 c
      exact ⟨(a, d), by simp only at ha ⊢; rw [ha]⟩
  exact Uniform2.comp h (uniform_fibers_equiv (Equiv.ofBijective _ hg))

theorem prob_le_of_card_filter_le2 {Θ : Type} [Fintype Θ] {T : SampleDomain → Θ} (hT : Uniform2 T) (P : Θ → Prop)
    [DecidablePred P] {τ : ℝ} (hTauNonneg : 0 ≤ τ)
    (h : ((Finset.univ.filter P).card : ℝ) ≤ τ * Fintype.card Θ) : prob (fun o => P (T o)) ≤ τ := by
  classical
  rw [Locality.prob_uniform_pred hT P, FiniteEntropy.prob]
  rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h0 | h0
  · rw [h0, Nat.cast_zero, div_zero]
    exact hTauNonneg
  · rw [div_le_iff₀ (by exact_mod_cast h0)]
    convert h using 3
    ext x
    simp only [Finset.mem_filter]

theorem splitPowerCoordinates {indexTypeA indexTypeB : Type} {Z₁ : SampleDomain → indexTypeA} {Z₂ : SampleDomain → indexTypeB} (hi : PrimeCoordinates.Indep Z₁ Z₂) {a p v : w.A.M.F}
    (ha : PrimeCoordinates.Invariant2 Z₁ a) (hp : PrimeCoordinates.Invariant2 Z₁ p) (hWitness : PrimeCoordinates.Invariant2 Z₂ v) (ha0 : a.mean2 = 0) (hp0 : p.mean2 = 0) :
    (a ⊞₂ v) ⊞₂ p = (a ⊞₂ p) ⊞₂ v := by
  have hap : (a ⊞₂ p).mean2 = 0 := by rw [Filtration2.degree_box, ha0, hp0, add_zero]
  have h := (indep_product_formulas hi (polar_of_mean_zero_of_dimensionProduct w.A.prod ha0) (polar_of_mean_zero_of_dimensionProduct w.A.prod hp0)
    (polar_of_mean_zero_of_dimensionProduct w.A.prod hap) ha hp hWitness (fun g _ => action_zero g)).2.2
  rwa [box_zero, box_zero] at h

end TransferStep

variable {carrier2 Γ Γ' Δ : Type} [Fintype carrier2] [Fintype Γ] [Fintype Γ'] [Fintype Δ] [Nonempty carrier2]

open Classical in
theorem transfer_le {act : Γ → Δ → Γ} {act' : Γ' → Δ → Γ'} (hActPrimeBijective : ∀ d, Function.Bijective fun b => act' b d)
    {j : carrier2 × Γ' → Γ} (hj : isBalancedMap j) (ρ : ℝ≥0) {ξ : StructuralData w Γ} {compositeMap : StructuralData w Γ'} {y : StructuralData w Δ}
    {δ e e' S Λ τ : ℝ}
    (hn : ControlledApprox (reweight ρ Prod.fst (comap2 j hj ξ)) (reweight ρ Prod.fst (comap2 Prod.snd snd_isBalanced compositeMap)) e)
    (hM : AsympMonotone ξ S Λ e') (hTauNonneg : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : carrier2 × Γ' × Δ =>
        act (j (p.1, p.2.1)) p.2.2 ≠ j (p.1, act' p.2.1 p.2.2)).card : ℝ) ≤
      τ * (Fintype.card carrier2 * Fintype.card Γ' * Fintype.card Δ))
    (h : Le act ξ y δ) : Le act' compositeMap y (δ + 2 * e + e' + Λ * hKBound6 τ S) := by
  refine ⟨hActPrimeBijective, fun B X hBX => ?_⟩
  obtain ⟨U, hT⟩ := ZetaTheory.ZeroDensityData2.ProfileTranslationEstimates.exists_nondegenerate_pair_extension (Θ := carrier2) (fun o => (B o, X o)) hBX
  have hT₂ : Uniform2 fun o => ((U o, B o), X o) := by
    let eq : (Γ' × Δ) × carrier2 ≃ (carrier2 × Γ') × Δ :=
      { toFun := fun p => ((p.2, p.1.1), p.1.2), invFun := fun q => ((q.1.2, q.2), q.1.1),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact Uniform2.comp hT (uniform_fibers_equiv eq)
  have hT₃ : Uniform2 fun o => (U o, B o, X o) := Uniform2.comp hT₂ (uniform_fibers_equiv (Equiv.prodAssoc _ _ _))
  have hT₄ : Uniform2 fun o => ((U o, act' (B o) (X o)), X o) := by
    have hg : Function.Bijective fun p : (carrier2 × Γ') × Δ => ((p.1.1, act' p.1.2 p.2), p.2) := by
      constructor
      · rintro ⟨⟨a, b⟩, d⟩ ⟨⟨a', b'⟩, d'⟩ he
        simp only [Prod.mk.injEq] at he
        obtain ⟨⟨rfl, h1⟩, rfl⟩ := he
        rw [(hActPrimeBijective d).1 h1]
      · rintro ⟨⟨a, c⟩, d⟩
        obtain ⟨b, hb⟩ := (hActPrimeBijective d).2 c
        exact ⟨((a, b), d), by simp only at hb ⊢; rw [hb]⟩
    exact Uniform2.comp hT₂ (uniform_fibers_equiv (Equiv.ofBijective _ hg))
  obtain ⟨hUBUniform, hX, hSplitFirst⟩ := nondegenerate_pair_iff.1 hT₂
  obtain ⟨hFirstNondeg, -, hSplitSecond⟩ := nondegenerate_pair_iff.1 hT₄
  obtain ⟨-, hU, hiV⟩ := nondegenerate_pair_iff.1 hT
  obtain ⟨hB, -, -⟩ := nondegenerate_pair_iff.1 hBX
  obtain ⟨-, hB₂, -⟩ := nondegenerate_pair_iff.1 hFirstNondeg
  have hV₂ : Uniform2 fun o => (act' (B o) (X o), X o) := TransferStep.nondegenerate_pair_of_bijective_action hActPrimeBijective hBX
  have hA : Uniform2 fun o => j (U o, B o) := Uniform2.comp hUBUniform hj
  have hA₂ : Uniform2 fun o => j (U o, act' (B o) (X o)) := Uniform2.comp hFirstNondeg hj
  have hJPairUniform : Uniform2 fun o => (j (U o, B o), X o) :=
    nondegenerate_pair_iff.2 ⟨hA, hX, hSplitFirst.mono (fun _ _ h => congrArg j h) (fun _ _ h => h)⟩
  have hA₁ : Uniform2 fun o => act (j (U o, B o)) (X o) := (nondegenerate_pair_iff.1 (TransferStep.nondegenerate_pair_of_bijective_action h.1 hJPairUniform)).1
  have hδ : dist (ξ.Y (fun o => j (U o, B o)) ⊞₂ y.Y X)
      (ξ.Y (fun o => act (j (U o, B o)) (X o)) ⊞₂ y.Y X) ≤ δ := h.2 _ X hJPairUniform
  have hpr : prob (fun o => act (j (U o, B o)) (X o) ≠ j (U o, act' (B o) (X o))) ≤ τ :=
    TransferStep.prob_le_of_card_filter_le2 hT₃
      (fun p : carrier2 × Γ' × Δ => act (j (p.1, p.2.1)) p.2.2 ≠ j (p.1, act' p.2.1 p.2.2)) hTauNonneg
      (by rw [Fintype.card_prod, Fintype.card_prod]; push_cast; convert hτ using 1; ring)
  have hActionDistBound : dist (ξ.Y fun o => act (j (U o, B o)) (X o)) (ξ.Y fun o => j (U o, act' (B o) (X o))) ≤
      e' + Λ * hKBound6 τ S := hM _ _ hA₁ hA₂ τ hTauNonneg hτ₁ hpr
  have hn₁ : dist (ξ.Y (fun o => j (U o, B o)) ⊞₂ ρ • partitionValue w.A.toEquivariantModel U)
      (compositeMap.Y B ⊞₂ ρ • partitionValue w.A.toEquivariantModel U) ≤ e := hn _ hUBUniform
  have hn₂ : dist (ξ.Y (fun o => j (U o, act' (B o) (X o))) ⊞₂ ρ • partitionValue w.A.toEquivariantModel U)
      (compositeMap.Y (fun o => act' (B o) (X o)) ⊞₂ ρ • partitionValue w.A.toEquivariantModel U) ≤ e := hn _ hFirstNondeg
  have hF₁ : PrimeCoordinates.Invariant2 (fun o => (U o, B o)) (ρ • partitionValue w.A.toEquivariantModel U) ∧
      (ρ • partitionValue w.A.toEquivariantModel U).mean2 = 0 := by
    have hf := reweight_fix ρ Prod.fst (topPath : StructuralData w (carrier2 × Γ')) _ hUBUniform
    have hm := reweight_mean ρ Prod.fst (topPath : StructuralData w (carrier2 × Γ')) _ hUBUniform
    simp only [topPath, zero_box] at hf hm
    exact ⟨hf, hm⟩
  have hF₂ : PrimeCoordinates.Invariant2 (fun o => (U o, act' (B o) (X o))) (ρ • partitionValue w.A.toEquivariantModel U) := by
    have hf := reweight_fix ρ Prod.fst (topPath : StructuralData w (carrier2 × Γ')) _ hFirstNondeg
    simp only [topPath, zero_box] at hf
    exact hf
  have hScaledPartitionFixed : PrimeCoordinates.Invariant2 U (ρ • partitionValue w.A.toEquivariantModel U) := fun g hg => by
    rw [smul_comm, partitionElement_fixedByStabilizer (W := w.A.toEquivariantModel) (nondegenerate_pair_iff.1 hUBUniform).1.1 g hg]
  have hWitness := y.fix X hX
  have r₀ := TransferStep.splitPowerCoordinates hSplitFirst (TransferStep.fixed_of_coarser (fun _ _ h => congrArg Prod.snd h) (compositeMap.fix B hB))
    hF₁.1 hWitness (compositeMap.mean B hB) hF₁.2
  have r₁ := TransferStep.splitPowerCoordinates hSplitFirst (TransferStep.fixed_of_coarser (fun _ _ h => congrArg j h) (ξ.fix _ hA))
    hF₁.1 hWitness (ξ.mean _ hA) hF₁.2
  have r₂ := TransferStep.splitPowerCoordinates hSplitSecond (TransferStep.fixed_of_coarser (fun _ _ h => congrArg j h) (ξ.fix _ hA₂))
    hF₂ hWitness (ξ.mean _ hA₂) hF₁.2
  have r₃ := TransferStep.splitPowerCoordinates hSplitSecond
    (TransferStep.fixed_of_coarser (fun _ _ h => congrArg Prod.snd h) (compositeMap.fix _ hB₂)) hF₂ hWitness (compositeMap.mean _ hB₂) hF₁.2
  have hBoxFixed := (StructuralData.box compositeMap y).fix _ hBX
  have hActPairFixed := TransferStep.fixed_of_coarser (Z := fun o => (act' (B o) (X o), X o)) (Z' := fun o => (B o, X o))
    (fun _ _ h => by simp only [Prod.mk.injEq] at h ⊢; rw [h.1, h.2]; exact ⟨rfl, rfl⟩) ((StructuralData.box compositeMap y).fix _ hV₂)
  have iso := dist_add_independent_cancel hBX.1 hU.1 hiV hBoxFixed hActPairFixed hScaledPartitionFixed ((StructuralData.box compositeMap y).mean _ hBX)
    ((StructuralData.box compositeMap y).mean _ hV₂) hF₁.2
  simp only [StructuralData.box, StructuralData.pairValue3] at iso
  rw [← iso]
  have t₁ := dist_box_eq_of_compatible (compositeMap.Y B ⊞₂ ρ • partitionValue w.A.toEquivariantModel U) (y.Y X)
    (ξ.Y (fun o => j (U o, B o)) ⊞₂ ρ • partitionValue w.A.toEquivariantModel U) (y.Y X)
  have t₂ := dist_box_eq_of_compatible (ξ.Y (fun o => j (U o, B o)) ⊞₂ y.Y X) (ρ • partitionValue w.A.toEquivariantModel U)
    (ξ.Y (fun o => act (j (U o, B o)) (X o)) ⊞₂ y.Y X) (ρ • partitionValue w.A.toEquivariantModel U)
  have t₃ := dist_box_eq_of_compatible (ξ.Y (fun o => act (j (U o, B o)) (X o)) ⊞₂ y.Y X) (ρ • partitionValue w.A.toEquivariantModel U)
    (ξ.Y (fun o => j (U o, act' (B o) (X o))) ⊞₂ y.Y X) (ρ • partitionValue w.A.toEquivariantModel U)
  have hActionDistEq := dist_box_eq_of_compatible (ξ.Y (fun o => act (j (U o, B o)) (X o))) (y.Y X)
    (ξ.Y (fun o => j (U o, act' (B o) (X o)))) (y.Y X)
  have t₄ := dist_box_eq_of_compatible (ξ.Y (fun o => j (U o, act' (B o) (X o))) ⊞₂ ρ • partitionValue w.A.toEquivariantModel U) (y.Y X)
    (compositeMap.Y (fun o => act' (B o) (X o)) ⊞₂ ρ • partitionValue w.A.toEquivariantModel U) (y.Y X)
  rw [dist_self, add_zero] at t₁ t₂ t₃ hActionDistEq t₄
  rw [dist_comm] at hn₁
  calc _ ≤ dist ((compositeMap.Y B ⊞₂ y.Y X) ⊞₂ ρ • partitionValue w.A.toEquivariantModel U)
          ((ξ.Y (fun o => j (U o, B o)) ⊞₂ y.Y X) ⊞₂ ρ • partitionValue w.A.toEquivariantModel U) +
        dist ((ξ.Y (fun o => j (U o, B o)) ⊞₂ y.Y X) ⊞₂ ρ • partitionValue w.A.toEquivariantModel U)
          ((ξ.Y (fun o => act (j (U o, B o)) (X o)) ⊞₂ y.Y X) ⊞₂ ρ • partitionValue w.A.toEquivariantModel U) +
        dist ((ξ.Y (fun o => act (j (U o, B o)) (X o)) ⊞₂ y.Y X) ⊞₂ ρ • partitionValue w.A.toEquivariantModel U)
          ((ξ.Y (fun o => j (U o, act' (B o) (X o))) ⊞₂ y.Y X) ⊞₂ ρ • partitionValue w.A.toEquivariantModel U) +
        dist ((ξ.Y (fun o => j (U o, act' (B o) (X o))) ⊞₂ y.Y X) ⊞₂ ρ • partitionValue w.A.toEquivariantModel U)
          ((compositeMap.Y (fun o => act' (B o) (X o)) ⊞₂ y.Y X) ⊞₂ ρ • partitionValue w.A.toEquivariantModel U) :=
        (dist_triangle _ _ _).trans (add_le_add (dist_triangle4 _ _ _ _) le_rfl)
    _ ≤ e + δ + (e' + Λ * hKBound6 τ S) + e := by
        rw [← r₀, ← r₁] at t₁
        rw [← r₂, ← r₃] at t₄
        linarith
    _ = δ + 2 * e + e' + Λ * hKBound6 τ S := by ring

end TransferCertificate

end ZetaTheory
