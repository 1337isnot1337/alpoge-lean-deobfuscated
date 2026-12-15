/- Reading edition
Proves probability and bijectivity lemmas for nondegenerate variables, then shows
approximate action relations survive replacing the action on a small-density set and
composing two actions.
-/

module

public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.C.CutOutCompatibilityLemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2}

namespace TransferCertificate

namespace ActionPerturbation

open Classical in
theorem prob_le_of_card_filter_le {Ω : Type} [Fintype Ω] {E : SampleDomain → Ω} (hE : Uniform2 E) (P : Ω → Prop) {τ : ℝ} (hSmallTermBound : 0 ≤ τ)
    (h : ((Finset.univ.filter P).card : ℝ) ≤ τ * Fintype.card Ω) : prob (fun o => P (E o)) ≤ τ := by
  classical
  rw [Locality.prob_uniform_pred hE P, FiniteEntropy.prob]
  by_cases hc : (Fintype.card Ω : ℝ) = 0
  · rw [hc, div_zero]
    exact hSmallTermBound
  · rw [div_le_iff₀ (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hc))]
    convert h using 3

theorem nondegenerate_of_bijective {Ω T : Type} [Fintype Ω] [Fintype T] {E : SampleDomain → Ω} (hE : Uniform2 E) {f : Ω → T}
    (hf : Function.Bijective f) : Uniform2 fun o => f (E o) :=
  Uniform2.comp hE (uniform_fibers_equiv (Equiv.ofBijective f hf))

theorem fixed_box {Ω : Type} {Z : SampleDomain → Ω} {x y : w.A.M.F} (hx : Invariant2 Z x) (hy : Invariant2 Z y) : Invariant2 Z (x ⊞₂ y) := by
  intro g hg
  rw [smul_box2, hx g hg, hy g hg]

theorem box_add_assoc {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] {Z : SampleDomain → Ω} {Z' : SampleDomain → Ω'} (hIndep54 : Indep Z Z') {x y y' : w.A.M.F}
    (hx0 : x.mean2 = 0) (hx : Invariant2 Z x) (hy : Invariant2 Z' y) (hy' : Invariant2 Z' y') :
    x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y' := by
  have hN := polar_of_mean_zero_of_dimensionProduct w.A.prod hx0
  have h0 : InFixedPolar (0 : w.A.M.F) := polar_of_mean_zero_of_dimensionProduct w.A.prod Filtration2.first_moment_eq_zero2
  have hN' : InFixedPolar (x ⊞₂ 0) := by rw [box_zero]; exact hN
  have h := (indep_product_formulas hIndep54 hN h0 hN' hx (zero_fixedByStabilizer2 Z) hy hy').2.2
  rw [zero_box, box_zero] at h
  exact h.symm

theorem bijective_of_injective_card_eq {Ω T : Type} [Fintype Ω] [Fintype T] {f : Ω → T} (hf : Function.Injective f)
    (hc : Fintype.card Ω = Fintype.card T) : Function.Bijective f :=
  (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hc⟩

theorem nondegenerate_fst_of_pair {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {A : SampleDomain → Γ} {X : SampleDomain → Δ}
    (h : Uniform2 fun o => (A o, X o)) : Uniform2 A :=
  (nondegenerate_pair_iff.1 h).1

theorem nondegenerate_act {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    (hb : ∀ d, Function.Bijective fun a => act a d) {A : SampleDomain → Γ} {X : SampleDomain → Δ}
    (h : Uniform2 fun o => (A o, X o)) : Uniform2 fun o => act (A o) (X o) := by
  have hu := nondegenerate_of_bijective (f := fun p : Γ × Δ => (act p.1 p.2, p.2)) h (bijective_of_injective_card_eq (by
    rintro ⟨a, d⟩ ⟨a', d'⟩ hh
    simp only [Prod.mk.injEq] at hh ⊢
    obtain ⟨h1, rfl⟩ := hh
    exact ⟨(hb d).1 h1, rfl⟩) rfl)
  exact nondegenerate_fst_of_pair hu

end ActionPerturbation

variable {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ]

open Classical in
theorem le_of_action_mostly_eq {act act' : Γ → Δ → Γ} {ξ : StructuralData w Γ} {y : StructuralData w Δ} {δ S Λ e τ : ℝ} (h : Le act ξ y δ)
    (hBijective2 : ∀ d, Function.Bijective fun a => act' a d) (hSmallTermBound : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : Γ × Δ => act' p.1 p.2 ≠ act p.1 p.2).card : ℝ) ≤
      τ * (Fintype.card Γ * Fintype.card Δ))
    (hM : AsympMonotone ξ S Λ e) : Le act' ξ y (δ + e + Λ * hKBound6 τ S) := by
  refine ⟨hBijective2, fun A X hAIdentity => ?_⟩
  have hU := ActionPerturbation.nondegenerate_act h.1 hAIdentity
  have hU' := ActionPerturbation.nondegenerate_act hBijective2 hAIdentity
  have hpr : prob (fun o => act (A o) (X o) ≠ act' (A o) (X o)) ≤ τ := by
    have hc : ((Finset.univ.filter fun p : Γ × Δ => act' p.1 p.2 ≠ act p.1 p.2).card : ℝ) ≤
        τ * Fintype.card (Γ × Δ) := by
      rw [Fintype.card_prod, Nat.cast_mul]
      exact hτ
    have hp : prob (fun o => act' (A o) (X o) ≠ act (A o) (X o)) ≤ τ :=
      ActionPerturbation.prob_le_of_card_filter_le hAIdentity (fun p : Γ × Δ => act' p.1 p.2 ≠ act p.1 p.2) hSmallTermBound (by convert hc)
    exact le_trans (le_of_eq (Locality.prob_congr fun o => ne_comm)) hp
  have hm := hM _ _ hU hU' τ hSmallTermBound hτ₁ hpr
  have h1 := h.2 A X hAIdentity
  have h2 := dist_box_eq_of_compatible (ξ.Y fun o => act (A o) (X o)) (y.Y X) (ξ.Y fun o => act' (A o) (X o)) (y.Y X)
  rw [dist_self, add_zero] at h2
  calc _ ≤ dist (ξ.Y A ⊞₂ y.Y X) (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) +
        dist (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) (ξ.Y (fun o => act' (A o) (X o)) ⊞₂ y.Y X) :=
        dist_triangle _ _ _
    _ ≤ δ + e + Λ * hKBound6 τ S := by linarith

open Classical in
theorem le_compose_of_mostly_eq [Nonempty Δ] {act : Γ → Δ → Γ} {mapFn : Δ → Θ → Δ} {combine3 : Γ → Θ → Γ} {ξ : StructuralData w Γ}
    {η : StructuralData w Δ} {y : StructuralData w Θ} {α β S Λ e τ : ℝ} (h₁ : Le act ξ η α) (h₂ : Le mapFn η y β)
    (hBijective : ∀ c, Function.Bijective fun a => combine3 a c) (hSmallTermBound : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : Γ × Δ × Θ =>
        act (combine3 p.1 p.2.2) p.2.1 ≠ act p.1 (mapFn p.2.1 p.2.2)).card : ℝ) ≤
      τ * (Fintype.card Γ * Fintype.card Δ * Fintype.card Θ))
    (hM : AsympMonotone ξ S Λ e) : Le combine3 ξ y (2 * α + 2 * β + e + Λ * hKBound6 τ S) := by
  refine ⟨hBijective, fun A X hAIdentity => ?_⟩
  obtain ⟨D, hD, hDIndepAX⟩ := exists_nondegenerate_indep Δ hAIdentity.1
  have hB0 : Uniform2 fun o => (D o, (A o, X o)) := nondegenerate_pair_iff.2 ⟨hD, hAIdentity, hDIndepAX⟩
  have hcard : Fintype.card (Δ × Γ × Θ) = Fintype.card (Γ × Δ × Θ) := by
    simp only [Fintype.card_prod]; ring
  have hCardProdEq : Fintype.card (Δ × Γ × Θ) = Fintype.card ((Γ × Δ) × Θ) := by
    simp only [Fintype.card_prod]; ring
  have i₁ := fun d => (h₁.1 d).1
  have i₂ := fun c => (h₂.1 c).1
  have i₃ := fun c => (hBijective c).1
  have u₀ : Uniform2 fun o => (A o, (D o, X o)) :=
    ActionPerturbation.nondegenerate_of_bijective (f := fun p : Δ × Γ × Θ => (p.2.1, (p.1, p.2.2))) hB0
      (ActionPerturbation.bijective_of_injective_card_eq (by
        rintro ⟨d, a, c⟩ ⟨d', a', c'⟩ hh
        simp only [Prod.mk.injEq] at hh ⊢
        exact ⟨hh.2.1, hh.1, hh.2.2⟩) hcard)
  have u₁ : Uniform2 fun o => ((A o, mapFn (D o) (X o)), X o) :=
    ActionPerturbation.nondegenerate_of_bijective (f := fun p : Δ × Γ × Θ => ((p.2.1, mapFn p.1 p.2.2), p.2.2)) hB0
      (ActionPerturbation.bijective_of_injective_card_eq (by
        rintro ⟨d, a, c⟩ ⟨d', a', c'⟩ hh
        simp only [Prod.mk.injEq] at hh ⊢
        obtain ⟨⟨ha, hd⟩, hc⟩ := hh
        subst hc
        exact ⟨i₂ c hd, ha, rfl⟩) hCardProdEq)
  have hActNestedPairNondeg : Uniform2 fun o => (act (A o) (mapFn (D o) (X o)), (mapFn (D o) (X o), X o)) :=
    ActionPerturbation.nondegenerate_of_bijective (f := fun p : Δ × Γ × Θ => (act p.2.1 (mapFn p.1 p.2.2), (mapFn p.1 p.2.2, p.2.2))) hB0
      (ActionPerturbation.bijective_of_injective_card_eq (by
        rintro ⟨d, a, c⟩ ⟨d', a', c'⟩ hh
        simp only [Prod.mk.injEq] at hh ⊢
        obtain ⟨hb, hd, hc⟩ := hh
        subst hc
        rw [hd] at hb
        exact ⟨i₂ c hd, i₁ _ hb, rfl⟩) hcard)
  have u₃ : Uniform2 fun o => (act (combine3 (A o) (X o)) (D o), (D o, X o)) :=
    ActionPerturbation.nondegenerate_of_bijective (f := fun p : Δ × Γ × Θ => (act (combine3 p.2.1 p.2.2) p.1, (p.1, p.2.2))) hB0
      (ActionPerturbation.bijective_of_injective_card_eq (by
        rintro ⟨d, a, c⟩ ⟨d', a', c'⟩ hh
        simp only [Prod.mk.injEq] at hh ⊢
        obtain ⟨hb, hd, hc⟩ := hh
        subst hc hd
        exact ⟨rfl, i₃ c (i₁ d hb), rfl⟩) hcard)
  have u₄ : Uniform2 fun o => (combine3 (A o) (X o), (D o, X o)) :=
    ActionPerturbation.nondegenerate_of_bijective (f := fun p : Δ × Γ × Θ => (combine3 p.2.1 p.2.2, (p.1, p.2.2))) hB0
      (ActionPerturbation.bijective_of_injective_card_eq (by
        rintro ⟨d, a, c⟩ ⟨d', a', c'⟩ hh
        simp only [Prod.mk.injEq] at hh ⊢
        obtain ⟨hb, hd, hc⟩ := hh
        subst hc hd
        exact ⟨rfl, i₃ c hb, rfl⟩) hcard)
  have u₅ : Uniform2 fun o => ((combine3 (A o) (X o), D o), X o) :=
    ActionPerturbation.nondegenerate_of_bijective (f := fun p : Δ × Γ × Θ => ((combine3 p.2.1 p.2.2, p.1), p.2.2)) hB0
      (ActionPerturbation.bijective_of_injective_card_eq (by
        rintro ⟨d, a, c⟩ ⟨d', a', c'⟩ hh
        simp only [Prod.mk.injEq] at hh ⊢
        obtain ⟨⟨hb, hd⟩, hc⟩ := hh
        subst hc hd
        exact ⟨rfl, i₃ c hb, rfl⟩) hCardProdEq)
  obtain ⟨hA, hX, -⟩ := nondegenerate_pair_iff.1 hAIdentity
  obtain ⟨-, hDX, iA⟩ := nondegenerate_pair_iff.1 u₀
  have hANondeg := (nondegenerate_pair_iff.1 u₁).1
  obtain ⟨hBNondeg, hDiffNondeg, hBIndepPair⟩ := nondegenerate_pair_iff.1 hActNestedPairNondeg
  have hDiffFstNondeg := (nondegenerate_pair_iff.1 hDiffNondeg).1
  obtain ⟨hCNondeg, -, iC⟩ := nondegenerate_pair_iff.1 u₃
  obtain ⟨hPairFstNondeg, -, hPairSnd⟩ := nondegenerate_pair_iff.1 u₄
  have hPairFst := (nondegenerate_pair_iff.1 u₅).1
  have hAFixed := ξ.fix A hA
  have hBFixed := ξ.fix _ hBNondeg
  have hCFixed := ξ.fix _ hCNondeg
  have hFixA := ξ.fix _ hPairFstNondeg
  have hFixD : Invariant2 (fun o => (D o, X o)) (η.Y D) := (η.fix D hD).mono fun ω ω' h => congrArg Prod.fst h
  have hFixX2 : Invariant2 (fun o => (D o, X o)) (y.Y X) := (y.fix X hX).mono fun ω ω' h => congrArg Prod.snd h
  have hFixDCombined : Invariant2 (fun o => (D o, X o)) (η.Y fun o => mapFn (D o) (X o)) :=
    (η.fix _ hDiffFstNondeg).mono fun ω ω' h => by
      simp only [Prod.mk.injEq] at h
      simp only [h.1, h.2]
  have hFixPairCombined : Invariant2 (fun o => (mapFn (D o) (X o), X o)) (η.Y fun o => mapFn (D o) (X o)) :=
    (η.fix _ hDiffFstNondeg).mono fun ω ω' h => congrArg Prod.fst h
  have hFixPairX : Invariant2 (fun o => (mapFn (D o) (X o), X o)) (y.Y X) :=
    (y.fix X hX).mono fun ω ω' h => congrArg Prod.snd h
  have e0 : (ξ.Y A ⊞₂ y.Y X) ⊞₂ η.Y D = ξ.Y A ⊞₂ (η.Y D ⊞₂ y.Y X) := by
    rw [← ActionPerturbation.box_add_assoc iA (ξ.mean A hA) hAFixed hFixX2 hFixD, box_comm (y.Y X)]
  have e1 : ξ.Y A ⊞₂ ((η.Y fun o => mapFn (D o) (X o)) ⊞₂ y.Y X) =
      (ξ.Y A ⊞₂ η.Y fun o => mapFn (D o) (X o)) ⊞₂ y.Y X :=
    ActionPerturbation.box_add_assoc iA (ξ.mean A hA) hAFixed hFixDCombined hFixX2
  have e2 := ActionPerturbation.box_add_assoc hBIndepPair (ξ.mean _ hBNondeg) hBFixed hFixPairCombined hFixPairX
  have hCIndepEstimate := ActionPerturbation.box_add_assoc iC (ξ.mean _ hCNondeg) hCFixed hFixD hFixX2
  have hCombineBoxEq : (ξ.Y (fun o => combine3 (A o) (X o)) ⊞₂ η.Y D) ⊞₂ y.Y X =
      (ξ.Y (fun o => combine3 (A o) (X o)) ⊞₂ y.Y X) ⊞₂ η.Y D := by
    rw [← ActionPerturbation.box_add_assoc hPairSnd (ξ.mean _ hPairFstNondeg) hFixA hFixD hFixX2, box_comm (η.Y D),
      ActionPerturbation.box_add_assoc hPairSnd (ξ.mean _ hPairFstNondeg) hFixA hFixX2 hFixD]
  have hDXAction := h₂.2 D X hDX
  have dα := h₁.2 A _ hANondeg
  have dα' := h₁.2 _ D hPairFst
  have hpr : prob (fun o => act (A o) (mapFn (D o) (X o)) ≠ act (combine3 (A o) (X o)) (D o)) ≤ τ := by
    have hc : ((Finset.univ.filter fun p : Γ × Δ × Θ =>
        act (combine3 p.1 p.2.2) p.2.1 ≠ act p.1 (mapFn p.2.1 p.2.2)).card : ℝ) ≤
        τ * Fintype.card (Γ × Δ × Θ) := by
      rw [Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]
      exact hτ.trans_eq (by ring)
    have hp : prob (fun o => act (combine3 (A o) (X o)) (D o) ≠ act (A o) (mapFn (D o) (X o))) ≤ τ :=
      ActionPerturbation.prob_le_of_card_filter_le u₀ (fun p : Γ × Δ × Θ => act (combine3 p.1 p.2.2) p.2.1 ≠ act p.1 (mapFn p.2.1 p.2.2))
        hSmallTermBound (by convert hc)
    exact le_trans (le_of_eq (Locality.prob_congr fun o => ne_comm)) hp
  have hMEstimate := hM _ _ hBNondeg hCNondeg τ hSmallTermBound hτ₁ hpr
  have m1 := dist_box_eq_of_compatible (ξ.Y A) (η.Y D ⊞₂ y.Y X) (ξ.Y A) ((η.Y fun o => mapFn (D o) (X o)) ⊞₂ y.Y X)
  have hDistBoxWithX := dist_box_eq_of_compatible (ξ.Y A ⊞₂ η.Y fun o => mapFn (D o) (X o)) (y.Y X)
    (ξ.Y (fun o => act (A o) (mapFn (D o) (X o))) ⊞₂ η.Y fun o => mapFn (D o) (X o)) (y.Y X)
  have hDistActBoxEq := dist_box_eq_of_compatible (ξ.Y fun o => act (A o) (mapFn (D o) (X o))) ((η.Y fun o => mapFn (D o) (X o)) ⊞₂ y.Y X)
    (ξ.Y fun o => act (combine3 (A o) (X o)) (D o)) ((η.Y fun o => mapFn (D o) (X o)) ⊞₂ y.Y X)
  have hDistCombineActBoxEq := dist_box_eq_of_compatible (ξ.Y fun o => act (combine3 (A o) (X o)) (D o)) ((η.Y fun o => mapFn (D o) (X o)) ⊞₂ y.Y X)
    (ξ.Y fun o => act (combine3 (A o) (X o)) (D o)) (η.Y D ⊞₂ y.Y X)
  have hDistActDBoxWithX := dist_box_eq_of_compatible (ξ.Y (fun o => act (combine3 (A o) (X o)) (D o)) ⊞₂ η.Y D) (y.Y X)
    (ξ.Y (fun o => combine3 (A o) (X o)) ⊞₂ η.Y D) (y.Y X)
  rw [dist_self, zero_add] at m1 hDistCombineActBoxEq
  rw [dist_self, add_zero] at hDistBoxWithX hDistActBoxEq hDistActDBoxWithX
  rw [dist_comm] at dα'
  have hDistBound15 : dist ((η.Y fun o => mapFn (D o) (X o)) ⊞₂ y.Y X) (η.Y D ⊞₂ y.Y X) ≤ β := by
    rw [dist_comm]; exact hDXAction
  have hcan : dist (ξ.Y A ⊞₂ y.Y X) (ξ.Y (fun o => combine3 (A o) (X o)) ⊞₂ y.Y X) =
      dist ((ξ.Y A ⊞₂ y.Y X) ⊞₂ η.Y D) ((ξ.Y (fun o => combine3 (A o) (X o)) ⊞₂ y.Y X) ⊞₂ η.Y D) := by
    refine (dist_add_independent_cancel hAIdentity.1 hD.1 hDIndepAX.symm ?_ ?_ (η.fix D hD) ?_ ?_ (η.mean D hD)).symm
    · exact ActionPerturbation.fixed_box (hAFixed.mono fun ω ω' h => congrArg Prod.fst h)
        ((y.fix X hX).mono fun ω ω' h => congrArg Prod.snd h)
    · refine ActionPerturbation.fixed_box (hFixA.mono fun ω ω' h => ?_) ((y.fix X hX).mono fun ω ω' h => congrArg Prod.snd h)
      simp only [Prod.mk.injEq] at h
      simp only [h.1, h.2]
    · rw [Filtration2.degree_box, ξ.mean A hA, y.mean X hX, add_zero]
    · rw [Filtration2.degree_box, ξ.mean _ hPairFstNondeg, y.mean X hX, add_zero]
  rw [hcan, e0, ← hCombineBoxEq]
  calc _ ≤ dist (ξ.Y A ⊞₂ (η.Y D ⊞₂ y.Y X)) (ξ.Y A ⊞₂ ((η.Y fun o => mapFn (D o) (X o)) ⊞₂ y.Y X)) +
        dist (ξ.Y A ⊞₂ ((η.Y fun o => mapFn (D o) (X o)) ⊞₂ y.Y X))
          ((ξ.Y (fun o => combine3 (A o) (X o)) ⊞₂ η.Y D) ⊞₂ y.Y X) := dist_triangle _ _ _
    _ ≤ β + (dist ((ξ.Y A ⊞₂ η.Y fun o => mapFn (D o) (X o)) ⊞₂ y.Y X)
          ((ξ.Y (fun o => act (A o) (mapFn (D o) (X o))) ⊞₂ η.Y fun o => mapFn (D o) (X o)) ⊞₂ y.Y X) +
        dist (ξ.Y (fun o => act (A o) (mapFn (D o) (X o))) ⊞₂ ((η.Y fun o => mapFn (D o) (X o)) ⊞₂ y.Y X))
          ((ξ.Y (fun o => combine3 (A o) (X o)) ⊞₂ η.Y D) ⊞₂ y.Y X)) := by
        refine add_le_add (by linarith) ?_
        rw [e1, ← e2]
        exact dist_triangle _ _ _
    _ ≤ β + (α + (e + Λ * hKBound6 τ S + (β + α))) := by
        refine add_le_add le_rfl (add_le_add (by linarith) ?_)
        refine (dist_triangle _
          (ξ.Y (fun o => act (combine3 (A o) (X o)) (D o)) ⊞₂ ((η.Y fun o => mapFn (D o) (X o)) ⊞₂ y.Y X)) _).trans ?_
        refine add_le_add (by linarith) ?_
        refine (dist_triangle _ (ξ.Y (fun o => act (combine3 (A o) (X o)) (D o)) ⊞₂ (η.Y D ⊞₂ y.Y X)) _).trans ?_
        refine add_le_add (by linarith) ?_
        rw [hCIndepEstimate]
        linarith
    _ = 2 * α + 2 * β + e + Λ * hKBound6 τ S := by ring

end TransferCertificate

end ZetaTheory
