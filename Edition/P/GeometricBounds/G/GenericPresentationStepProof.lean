/- Reading edition
Shows curve relations give roots at points, that injective large fibers force
separability, and that nonvanishing evaluations give nonzero polynomials, combining them
into the generic presentation step.
-/

import P.GeometricBounds.P.PresentationStepStatements

noncomputable section

open Set Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.StepBounds.AuxiliaryEstimates6
open Genus2 (IsMonicPole)
open LaurentBasics (residualTerm HasGapCount IsPlaneModel2 periodPoints2 shift)

private lemma isRoot_eval_of_relation {A : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ} {φ f : A} {u : WeightedPlaneAndMonicCoefficients k d}
    (h : residualTerm u.1 φ f = 0) (x : A →ₐ[ℂ] ℂ) : (u.F (x φ)).IsRoot (x f) := by
  have hx := congrArg x h
  simp only [residualTerm, map_add, map_sub, map_pow, map_sum, map_smul, map_mul, map_zero, smul_eq_mul] at hx
  simpa [WeightedPlaneAndMonicCoefficients.F, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_finsetSum, eval_mul, mul_assoc] using hx

private lemma separable_of_fiber_injective {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {u : WeightedPlaneAndMonicCoefficients k d} {T : ℂ}
    (additionLawsExistIff : LaurentBasics.PlaneEquationFacts) (hA : HasGapCount A γ) (hk : 0 < k) (hu : IsPlaneModel2 φ f u)
    (hcard : k ≤ (periodPoints2 φ T).ncard) (hinj : InjOn (fun x => x f) (periodPoints2 φ T)) : (u.F T).Separable := by
  classical
  obtain ⟨-, -, hfin, hF⟩ := additionLawsExistIff A γ k φ f hA hk hu.1 hu.2.1
  obtain ⟨hMonic, hHomogRel, -⟩ := (hF d u hu.2.2.1).2 T
  have hFNeZero : u.F T ≠ 0 := hMonic.ne_zero
  have hs : ((hfin T).toFinset.image fun x => x f).card = (periodPoints2 φ T).ncard := by
    rw [Finset.card_image_of_injOn (by rw [Set.Finite.coe_toFinset]; exact hinj),
      Set.ncard_eq_toFinset_card _ (hfin T)]
  have hsub : ((hfin T).toFinset.image fun x => x f) ⊆ (u.F T).roots.toFinset := by
    intro y hy
    simp only [Finset.mem_image, Set.Finite.mem_toFinset] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [Multiset.mem_toFinset, mem_roots hFNeZero]
    have := isRoot_eval_of_relation hu.2.2.1 x
    rwa [show x φ = T from hx] at this
  have h1 := Finset.card_le_card hsub
  have h2 := Multiset.toFinset_card_le (u.F T).roots
  have h3 := Polynomial.card_roots' (u.F T)
  have hnd : (u.F T).roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega)
  exact (nodup_roots_iff_of_splits hFNeZero (IsAlgClosed.splits _)).mp hnd

private lemma aeval_coord_eq_eval {k : ℕ} (Q : MvPolynomial (Fin k) ℂ) (p : Fin k → ℂ) :
    MvPolynomial.aeval (fun j (q : Fin k → ℂ) => q j) Q p = MvPolynomial.eval p Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P j hP => simp [hP]

private lemma ne_zero_of_eval_ne_zero2 {k : ℕ} {Q : MvPolynomial (Fin k) ℂ} {p : Fin k → ℂ}
    (h : MvPolynomial.eval p Q ≠ 0) : Q ≠ 0 := by
  rintro rfl
  simp at h

theorem generic_presentation_step_holds : GenericPresentationStep := by
  intro e hFamilyExists hSecondInput hsep g n k d M a' hM hk hd
  obtain ⟨hC, hValMem⟩ := hM
  have hKPos : 0 < k := by omega
  have coordData := e.coordinateData3 g ℂ M.toSaturatedFiltration hC
  have hA : HasGapCount M.ring g := e.coordinates3.1 g M.toSaturatedFiltration hC
  have hmono : ∀ (j : ℕ) (b : Fin j → ℂ), 2 * g ≤ j →
      shift M.toSaturatedFiltration j b ∈ M.ring ∧ IsMonicPole j (shift M.toSaturatedFiltration j b) :=
    fun j b hj => (coordData.2.2.2.1 j hj _).2 ⟨b, rfl⟩
  let f : M.ring := ⟨_, (hmono (k + 1) a' (by omega)).1⟩
  let φ : (Fin k → ℂ) → M.ring := fun a => ⟨_, (hmono k a (by omega)).1⟩
  have hPoints := e.points ℂ g M.toSaturatedFiltration hC
  choose x hx using fun i => (hPoints.2 (M.val i) (hValMem i)).1
  have hVCoords : ∀ a (v : MarkedPlanePresentation k d n), IsShiftPresentation M a a' v → ∀ i, v.2 i = (x i (φ a), x i f) := by
    intro a v hWitness i
    rw [hWitness.2 i, hx, hx]
  have hInjX : Function.Injective M.val → Function.Injective x := by
    intro hinj i j hij
    apply hinj
    funext l
    have hl := congrArg (fun χ : M.ring →ₐ[ℂ] ℂ => χ ⟨M.f l, Algebra.subset_adjoin ⟨l, rfl⟩⟩) hij
    simp only [hx] at hl
    rwa [(hPoints.2 _ (hValMem i)).2.1 l, (hPoints.2 _ (hValMem j)).2.1 l] at hl
  let S : Subalgebra ℂ ((Fin k → ℂ) → ℂ) := (MvPolynomial.aeval fun j (q : Fin k → ℂ) => q j).range
  have hconst : ∀ c : ℂ, (fun _ : Fin k → ℂ => c) ∈ S := fun c =>
    (AlgHom.mem_range _).2 ⟨MvPolynomial.C c, by ext p; rw [aeval_coord_eq_eval]; simp⟩
  have hProjMem : ∀ j, (fun p : Fin k → ℂ => p j) ∈ S := fun j =>
    (AlgHom.mem_range _).2 ⟨MvPolynomial.X j, by ext p; rw [aeval_coord_eq_eval]; simp⟩
  have hPolyRep : ∀ h ∈ S, ∃ Q : MvPolynomial (Fin k) ℂ, ∀ p, h p = MvPolynomial.eval p Q := by
    rintro h ⟨Q, rfl⟩
    exact ⟨Q, fun p => aeval_coord_eq_eval Q p⟩
  obtain ⟨u, coordSum, τ, -, -, -, hu⟩ := hFamilyExists g n k d (Fin k → ℂ) S M.order_nonpos_and_gap_encard_eq (fun _ => M) id (fun _ => a') hKPos
    (by omega) hd (fun _ => ⟨⟨hC, hValMem⟩, rfl⟩) (fun _ => hconst _) hProjMem (fun _ => hconst _)
  let M₀ : PointedFiltration ℂ g 0 := ⟨M.toSaturatedFiltration, Fin.elim0⟩
  obtain ⟨u₀, hU0Spec, tau3, -, -, -, hU0Prop⟩ := hFamilyExists g 0 k d (Fin k → ℂ) S M.order_nonpos_and_gap_encard_eq (fun _ => M₀) id (fun _ => a') hKPos
    (by omega) hd (fun _ => ⟨⟨hC, fun i => i.elim0⟩, rfl⟩) (fun _ => hconst _) hProjMem (fun _ => hconst _)
  choose family7 hQMap using fun i => hPolyRep _ (τ i).2
  obtain ⟨Θ, hΘ⟩ := hPolyRep _ hU0Spec.2
  by_cases hic : IsIntegrallyClosed M.ring
  swap
  · refine ⟨1, one_ne_zero, fun a v _ hWitness => ?_⟩
    have hN := (e.coordinateRelations M.ring g k d (φ a) f v.1 hA hKPos (hWitness.1 (φ a) f rfl rfl)).1
    exact ⟨fun h => absurd (hN.1 h) hic, ⟨fun h => absurd (hN.1 h.1) hic, fun h => absurd h.1 hic⟩,
      fun h => absurd h.1 hic⟩
  obtain ⟨φ₁, hφ₁, hPhi1Spec⟩ := e.nondegeneracy g k M.toSaturatedFiltration hC hic hk
  obtain ⟨a₁, ha₁⟩ := (coordData.2.2.2.1 k (by omega) φ₁.1).1 ⟨φ₁.2, hφ₁⟩
  have hThetaNe : Θ ≠ 0 := by
    apply ne_zero_of_eval_ne_zero2 (p := a₁)
    rw [← hΘ]
    apply (hU0Prop a₁).2.1.2
    have hWitness := ((hU0Prop a₁).1 (u₀ a₁)).2 rfl
    exact ⟨(e.coordinateRelations M.ring g k d φ₁ f (u₀ a₁).1 hA hKPos (hWitness.1 φ₁ f ha₁ rfl)).2.2 hic hPhi1Spec,
      fun i => i.elim0, fun i => i.elim0⟩
  have hGrowthOffTheta : ∀ a, MvPolynomial.eval a Θ ≠ 0 → (u a).1.Good := by
    intro a h
    have hWitness := ((hu a).1 (u a)).2 rfl
    have h0 : ((u a).1, (Fin.elim0 : Fin 0 → ℂ × ℂ)) = u₀ a := ((hU0Prop a).1 _).1 ⟨hWitness.1, fun i => i.elim0⟩
    have h1 := (hU0Prop a).2.1.1 (by rw [hΘ]; exact h)
    rw [← h0] at h1
    exact h1.1
  have hFamilyNeZero : ∀ i, family7 i ≠ 0 := by
    intro i
    obtain ⟨φ₂, hφ₂, hcard, hinj⟩ := hSecondInput g k M.toSaturatedFiltration (x i) f hC hic hk (hmono (k + 1) a' (by omega)).2
    obtain ⟨a₂, ha₂⟩ := (coordData.2.2.2.1 k (by omega) φ₂.1).1 ⟨φ₂.2, hφ₂⟩
    apply ne_zero_of_eval_ne_zero2 (p := a₂)
    rw [← hQMap]
    apply ((hu a₂).2.2 i).2.2
    have hWitness := ((hu a₂).1 (u a₂)).2 rfl
    have hφ : φ₂ = φ a₂ := Subtype.ext ha₂
    rw [hVCoords a₂ _ hWitness i, ← hφ]
    exact separable_of_fiber_injective e.equationData hA hKPos (hWitness.1 φ₂ f ha₂ rfl) hcard hinj
  obtain ⟨B, -, hB, -⟩ := (e.coordinates3.2 M.ring g hA).2.2.2
  obtain ⟨Qs, hQsSpec, hQs⟩ := (hsep g k M.toSaturatedFiltration hC (by omega)).2 B (range x) hB (finite_range x)
  refine ⟨Θ * Qs * ∏ i, family7 i,
    mul_ne_zero (mul_ne_zero hThetaNe hQsSpec) (Finset.prod_ne_zero_iff.2 fun i _ => hFamilyNeZero i), ?_⟩
  intro a v hQ hWitness
  simp only [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hQ
  obtain ⟨⟨hQMem, hQSecond⟩, hQP⟩ := hQ
  obtain rfl := ((hu a).1 v).1 hWitness
  have hN := (e.coordinateRelations M.ring g k d (φ a) f (u a).1 hA hKPos (hWitness.1 (φ a) f rfl rfl)).1
  have hSeparable4 : ∀ i, ((u a).1.F ((u a).2 i).1).Separable := fun i =>
    ((hu a).2.2 i).2.1 (by rw [hQMap]; exact hQP i (Finset.mem_univ i))
  have hfst : Function.Injective M.val → Function.Injective fun i => ((u a).2 i).1 := by
    intro hinj i j hij
    simp only [hVCoords a _ hWitness] at hij
    exact hInjX hinj (hQs a (φ a) hQSecond rfl (Or.inr ⟨i, rfl⟩) (Or.inr ⟨j, rfl⟩) hij)
  refine ⟨fun _ => hSeparable4, ⟨fun h => ⟨hic, ?_⟩, fun h => ⟨hN.2 hic, ?_⟩⟩,
    fun h => ⟨hGrowthOffTheta a hQMem, fun i => ⟨mem_univ _, hSeparable4 i, ((hu a).2.2 i).1⟩, hfst h.2⟩⟩
  · intro i j hij
    apply h.2
    rw [hWitness.2 i, hWitness.2 j, hij]
  · intro i j hij
    exact hfst h.2 (congrArg Prod.fst hij)

end ArithmeticCore.MilnorWood2.StepBounds.AuxiliaryEstimates6
