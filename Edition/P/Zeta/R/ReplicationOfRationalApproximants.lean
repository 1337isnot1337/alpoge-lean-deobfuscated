/- Reading edition
Constructs replicated rational approximants with disjoint coordinate supports and combines
their bounds, zero first moments, approximation errors and factored exponential moments.
-/

module

public import P.Zeta.P.PathApproximationStability
public import P.Zeta.S.SquaredDistanceOfDisjointBoxSums
public import P.Zeta.T.TransportOfGeneratedStepsBySwaps
public import P.Zeta.E.ExponentialMomentsOfDisjointBoxSums
public import P.PrimeCoordinates.R.RenamingSupportsAndConjugationPart2
public import P.PrimeCoordinates.D.DisjointSwapsAndOutputIndependence
public import P.ZeroEstimates.I.IndependentFiltrationBoxSums

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.RationalReplication

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone
open TransferCertificate

variable {w : ZeroEstimates.Setup2}

theorem dist_rename_eq (g : RenamingGroup) (a b : w.A.M.F) : dist (g • a) (g • b) = dist a b := by
  rw [AuxiliaryTheory.EquivariantModel.smul_eq_actOn, AuxiliaryTheory.EquivariantModel.smul_eq_actOn]
  exact (w.A.toEquivariantModel.isometry_actOn g).dist_eq a b

theorem depends_on_rename2 {Δ : Type} {g : RenamingGroup} {I I' : Finset CoordSlot} (hg : isInvolutiveSwap g I I') {Z : SampleDomain → Δ}
    (hDataZ : DependsOn Z (I : Set CoordSlot)) : DependsOn (rename2 g Z) (I' : Set CoordSlot) := by
  obtain ⟨τ, hτ, -, hTauAux, -⟩ := hg
  intro ω ω' hω
  show Z (g.1.symm ω) = Z (g.1.symm ω')
  rw [hτ]
  apply hDataZ
  intro n hn
  rw [Locality.permute_sample_symm_apply, Locality.permute_sample_symm_apply]
  apply hω
  rw [← hTauAux, Finset.coe_image]
  exact Set.mem_image_of_mem _ hn

theorem bounded_foldr_box {σ : Type} (u : σ → w.A.M.F) {R : ℝ} (h : ∀ i, IsBoundedBy (u i) R) :
    ∀ l : List σ, IsBoundedBy ((l.map u).foldr (· ⊞₂ ·) 0) (l.length * R)
  | [] => by simpa using (IsRat.topPath w.additionLawsExistIff).range
  | a :: l => by
    have := IsBoundedBy.box (h a) (bounded_foldr_box u h l)
    simp only [List.map_cons, List.foldr_cons, List.length_cons]
    convert this using 1
    push_cast
    ring

theorem first_moment_foldr_box_add_eq_zero {σ : Type} (u : σ → w.A.M.F) (h : ∀ i, (u i).mean2 = 0) :
    ∀ l : List σ, ((l.map u).foldr (· ⊞₂ ·) 0).mean2 = 0
  | [] => by
    simp only [List.map_nil, List.foldr_nil]
    exact Filtration2.first_moment_eq_zero2
  | a :: l => by
    simp only [List.map_cons, List.foldr_cons]
    rw [Filtration2.degree_box, h a, first_moment_foldr_box_add_eq_zero u h l, add_zero]

theorem box_sum_replication_estimates {Γ : Type} [Fintype Γ] {y : StructuralData w Γ} {R D o : ℝ} {N : ℕ} {X : SampleDomain → (Fin N → Γ)}
    (hX : Uniform2 X) {J : Fin N → Finset CoordSlot} (hIndexJ : Pairwise fun i j => Disjoint (J i) (J j))
    (hDepends8 : ∀ i, DependsOn (fun ω => X ω i) (J i : Set CoordSlot)) {u : Fin N → w.A.M.F}
    (hu : ∀ i, IsRat w.d (u i) R D)
    (hw : ∀ i a, SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted w.A.F (J i)) Unit ((u i).step a))
    (hd : ∀ i, dist (u i) (y.Y fun ω => X ω i) ≤ o) :
    IsBoundedBy (coneSum Finset.univ u) (N * R) ∧ (coneSum Finset.univ u).mean2 = 0 ∧
      dist (coneSum Finset.univ u) ((StructuralData.stack fun _ : Fin N => y).Y X) ≤ Real.sqrt N * o ∧
      ∀ s : ℝ, ∫ t, Real.exp (s * t) ∂(coneSum Finset.univ u).extendedGroupLaw = ∏ i, ∫ t, Real.exp (s * t) ∂(u i).extendedGroupLaw := by
  have hU := (nondegenerate_family_iff (E := fun i ω => X ω i)).1 hX
  refine ⟨?_, first_moment_foldr_box_add_eq_zero u (fun i => (hu i).mean) _, ?_,
    DisjointSupport2.exp_moment_box_sum_eq_prod hIndexJ (fun i => (hu i).fin) (fun i => (hu i).range) hw⟩
  · have := bounded_foldr_box u (fun i => (hu i).range) (Finset.univ : Finset (Fin N)).toList
    rw [Finset.length_toList, Finset.card_univ, Fintype.card_fin] at this
    exact this
  · have hx : ∀ i, SupportedOn (J i) (u i) ∧ (u i).mean2 = 0 :=
      fun i => ⟨supported_of_steps_in_approx_closure fun a => FiniteRankModel.generated_mem_approxClosure (hw i a), (hu i).mean⟩
    have hx' : ∀ i, SupportedOn (J i) (y.Y fun ω => X ω i) ∧ (y.Y fun ω => X ω i).mean2 = 0 := fun i =>
      ⟨Invariant2.supported_on_of_depends_on (fun g hg => y.fix _ (hU.1 i) g hg) (hDepends8 i), y.mean _ (hU.1 i)⟩
    have hb := DisjointSupport2.dist_sq_box_sum_eq_sum_dist_sq hIndexJ hx hx'
    change dist (coneSum Finset.univ u) (coneSum Finset.univ fun α => y.Y fun ω => X ω α) ≤ _
    have hsum : ∑ i, dist (u i) (y.Y fun ω => X ω i) ^ 2 ≤ N * o ^ 2 := by
      calc ∑ i, dist (u i) (y.Y fun ω => X ω i) ^ 2 ≤ ∑ _i : Fin N, o ^ 2 :=
            Finset.sum_le_sum fun i _ => by gcongr; exact hd i
        _ = N * o ^ 2 := by simp
    have hle : dist (coneSum Finset.univ u) (coneSum Finset.univ fun α => y.Y fun ω => X ω α) ≤
        Real.sqrt N * |o| := by
      calc _ ≤ |dist (coneSum Finset.univ u) (coneSum Finset.univ fun α => y.Y fun ω => X ω α)| := le_abs_self _
        _ ≤ Real.sqrt (N * o ^ 2) := Real.abs_le_sqrt (hb.trans_le hsum)
        _ = Real.sqrt N * |o| := by rw [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq_eq_abs]
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simpa using hle
    · rwa [abs_of_nonneg (dist_nonneg.trans (hd ⟨0, hN⟩))] at hle

theorem replicate2 {Γ : Type} [Fintype Γ] {y : StructuralData w Γ} {R D o : ℝ} (h : HasUniformPathApproximation y R D o) (N : ℕ)
    (X₀ : SampleDomain → (Fin N → Γ)) (hNondegX6 : Uniform2 X₀) :
    ∃ X : SampleDomain → (Fin N → Γ), Uniform2 X ∧ ∃ u : Fin N → w.A.M.F,
      (∀ i, IsRat w.d (u i) R D) ∧ (∀ i, dist (u i) (y.Y fun ω => X ω i) ≤ o) ∧
      (∀ i, norm2 (u i) ≤ familyNorm y + o) ∧ IsBoundedBy (coneSum Finset.univ u) (N * R) ∧
      (coneSum Finset.univ u).mean2 = 0 ∧
      dist (coneSum Finset.univ u) ((StructuralData.stack fun _ : Fin N => y).Y X) ≤ Real.sqrt N * o ∧
      ∀ s : ℝ, ∫ t, Real.exp (s * t) ∂(coneSum Finset.univ u).extendedGroupLaw = ∏ i, ∫ t, Real.exp (s * t) ∂(u i).extendedGroupLaw := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain ⟨hR, hm, hd, hShift5⟩ := box_sum_replication_estimates (y := y) (R := R) (D := D) (o := o) hNondegX6
      (J := fun i => i.elim0) (by intro i; exact i.elim0) (fun i => i.elim0) (u := fun i => i.elim0)
      (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    exact ⟨X₀, hNondegX6, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, hR, hm, hd, hShift5⟩
  · have hU := (nondegenerate_family_iff (E := fun i ω => X₀ ω i)).1 hNondegX6
    have hX₁ : Uniform2 fun ω => X₀ ω ⟨0, hN⟩ := hU.1 ⟨0, hN⟩
    obtain ⟨u₀, huZero, hd₀⟩ := h _ hX₁
    obtain ⟨I, hI⟩ := huZero.fin.exists_on
    obtain ⟨I₂, hI₂⟩ := hX₁.1
    obtain ⟨σ, J, hσ, -, hIndexJ⟩ := RenamingInvariance.exists_pairwise_disjoint_swaps (I ∪ I₂) ∅
    have hw₀ := hI (I ∪ I₂) Finset.subset_union_left
    have hDataZ : DependsOn (fun ω => X₀ ω ⟨0, hN⟩) ((I ∪ I₂ : Finset CoordSlot) : Set CoordSlot) := fun ω ω' h' =>
      hI₂ fun n hn => h' n (by rw [Finset.coe_union]; exact Or.inr hn)
    have hDepends8 : ∀ i : Fin N, DependsOn (rename2 (σ i) fun ω => X₀ ω ⟨0, hN⟩) (J i : Set CoordSlot) :=
      fun i => depends_on_rename2 (hσ i) hDataZ
    have hJ' : Pairwise fun i j : Fin N => Disjoint (J i) (J j) := fun i j hij => hIndexJ (Fin.val_injective.ne hij)
    have hX : Uniform2 fun ω (i : Fin N) => rename2 (σ i) (fun ω => X₀ ω ⟨0, hN⟩) ω :=
      (nondegenerate_family_iff (E := fun (i : Fin N) => rename2 (σ i) fun ω => X₀ ω ⟨0, hN⟩)).2
        ⟨fun i => hX₁.rename2 (σ i), Locality.joint_indep_of_disjoint_supports hDepends8 hJ'⟩
    have hdist : ∀ i : Fin N, dist (σ i • u₀) (y.Y (rename2 (σ i) fun ω => X₀ ω ⟨0, hN⟩)) ≤ o := fun i => by
      rw [← y.eqv (σ i) _ hX₁, dist_rename_eq]
      exact hd₀
    obtain ⟨hR, hm, hd, hShift5⟩ := box_sum_replication_estimates hX hJ' hDepends8 (u := fun i => σ i • u₀)
      (fun i => IsRat.g w.additionLawsExistIff huZero (σ i)) (fun i => DisjointSupport2.generated_steps_smul_of_swap (hσ i) hw₀) hdist
    refine ⟨_, hX, fun i => σ i • u₀, fun i => IsRat.g w.additionLawsExistIff huZero (σ i), hdist, fun i => ?_, hR, hm, hd, hShift5⟩
    have h0 : norm2 (σ i • u₀) = norm2 u₀ := by
      have e := dist_rename_eq (w := w) (σ i) u₀ 0
      rw [AuxiliaryTheory.PrimeCoordinates.action_zero] at e
      simpa only [norm2] using e
    rw [h0, TransferCertificate.unselectedFactor_eq_normFromZero y _ hX₁]
    simp only [norm2]
    linarith [dist_triangle u₀ (y.Y fun ω => X₀ ω ⟨0, hN⟩) 0]

end ZetaTheory.RationalReplication
