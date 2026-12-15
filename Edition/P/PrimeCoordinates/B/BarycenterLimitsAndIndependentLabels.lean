/- Reading edition
Derives a norm and asymptotic distance inequality for barycenter limits and establishes
identities for finite cone sums, nondegenerate labels, and independent coordinates.
-/

module

public import P.PrimeCoordinates.D.DigitSumInvarianceAndShiftBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.WeightedDigitApproximation
open MetricCone CompleteCATZeroSpace

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {σ : Type}

theorem finsetBoxSum_empty (u : σ → X) : coneSum ∅ u = 0 := by simp [coneSum]
theorem finsetBoxSum_congr {s : Finset σ} {u v : σ → X} (h : ∀ i ∈ s, u i = v i) : coneSum s u = coneSum s v := by
  rw [coneSum, coneSum, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem subcone_of_flatSubcone {𝒦 : Set X} (h : FlatSubcone 𝒦) : IsBoxCone 𝒦 := ⟨h.zero, h.smul, h.box⟩
theorem box_box_comm2 {𝒦 : Set X} (h : FlatSubcone 𝒦) {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦) (hc : c ∈ 𝒦)
    (hd : d ∈ 𝒦) : (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  rw [h.box_assoc2 ha hb (h.box _ hc _ hd), h.box_assoc2 ha hc (h.box _ hb _ hd), ← h.box_assoc2 hb hc hd, ← h.box_assoc2 hc hb hd,
    box_comm b c]
theorem finsetBoxSum_box {𝒦 : Set X} (h : FlatSubcone 𝒦) {s : Finset σ} {u v : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (hWitness : ∀ i ∈ s, v i ∈ 𝒦) : coneSum s u ⊞₂ coneSum s v = coneSum s fun i => u i ⊞₂ v i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [finsetBoxSum_empty]
  | insert a s ha ih =>
    have hu' : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hv' : ∀ i ∈ s, v i ∈ 𝒦 := fun i hi => hWitness i (Finset.mem_insert_of_mem hi)
    rw [finset_box_sum_insert_of_flat h ha hu, finset_box_sum_insert_of_flat h ha hWitness, finset_box_sum_insert_of_flat h ha fun i hi => h.box _ (hu i hi) _ (hWitness i hi),
      ← ih hu' hv']
    exact box_box_comm2 h (hu a (Finset.mem_insert_self a s)) ((subcone_of_flatSubcone h).coneSum hu')
      (hWitness a (Finset.mem_insert_self a s)) ((subcone_of_flatSubcone h).coneSum hv')
theorem uniformBarycenter_congr {u v : ℕ → X} {N : ℕ} (h : ∀ i ≤ N, u i = v i) : prefixBarycenter u N = prefixBarycenter v N := by
  refine dist_le_zero.1 (((uniform_barycenter_properties u N).2.2.1 v).trans_eq ?_)
  rw [Finset.sum_eq_zero fun i hi => by rw [h i (Finset.mem_range_succ_iff.1 hi), dist_self], zero_div]
theorem eq_of_norm_le_and_sq_le_gram {x y : X} (h : norm2 x ≤ norm2 y) (h' : norm2 y ^ 2 ≤ pairing2 x y) : x = y := by
  simpa using eq_add_of_norm_le (w := x) (x := y) (y := 0) (by simpa using h) (by simpa using h')
end Cone

section Filtration2
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}
theorem finsetBoxSum_pair {σ : Type} [DecidableEq σ] {a b : σ} (h : a ≠ b) (u : σ → M.F) :
    coneSum {a, b} u = u a ⊞₂ u b := by
  have flat := flat_subcone_two_generators (u a) (u b)
  have ha : u a ∈ {y | ∃ s t : ℝ≥0, y = s • u a ⊞₂ t • u b} := ⟨1, 0, by simp⟩
  have hb : u b ∈ {y | ∃ s t : ℝ≥0, y = s • u a ⊞₂ t • u b} := ⟨0, 1, by simp⟩
  rw [finset_box_sum_insert_of_flat flat (by simpa using h) (by simpa only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    using ⟨ha, hb⟩)]
  simp [coneSum]
theorem finsetBoxSum_split_pair (u : Fin 2 → M.F) : coneSum Finset.univ u = u 0 ⊞₂ u 1 :=
  finsetBoxSum_pair (a := 0) (b := 1) (by decide) u
theorem gram_smul_self_box_add (x y : M.F) (c : ℝ≥0) : pairing2 x (c • x ⊞₂ y) = c * norm2 x ^ 2 + pairing2 x y := by
  rw [(flat_subcone_two_generators x y).add _ ⟨c, 0, by simp⟩ _ ⟨0, 1, by simp⟩ _ ⟨1, 0, by simp⟩, inner_smul_right2, inner_self]

theorem norm_sq_add_asymptoticDist_sq_le {Ξ : M.F} {x y : ℕ → M.F} {x₀ y₀ : M.F} (hx : Tendsto (prefixBarycenter x) atTop (𝓝 x₀))
    (hy : Tendsto (prefixBarycenter y) atTop (𝓝 y₀))
    (h : ∀ N, ∃ filtration5 oppositeFiltration, Filtration2.IsOpposite filtration5 oppositeFiltration ∧ (∀ i ≤ N, Filtration2.CancelsOnSteps filtration5 oppositeFiltration (y i) ∧ ControlledApprox filtration5 (x i) (y i)) ∧
      asymptoticDist Ξ x₀ y₀ ≤ asymptoticDist filtration5 x₀ y₀) : norm2 x₀ ^ 2 + asymptoticDist Ξ x₀ y₀ ^ 2 ≤ norm2 y₀ ^ 2 := by
  have hNormContinuous : Continuous (norm2 : M.F → ℝ) := by unfold norm2; fun_prop
  have step : ∀ N, norm2 (prefixBarycenter x N) ^ 2 + (max (asymptoticDist Ξ x₀ y₀ - dist x₀ (prefixBarycenter x N) - dist (prefixBarycenter y N) y₀) 0) ^ 2 ≤
      norm2 (prefixBarycenter y N) ^ 2 := fun N => by
    obtain ⟨filtration5, oppositeFiltration, hThird, hControlled, le⟩ := h N
    have d3 := norm_sq_add_asymptotic_dist_sq_le hThird (x := fun i => x (min i N)) (y := fun i => y (min i N))
      (fun i => (hControlled _ (min_le_right i N)).1) (fun i => (hControlled _ (min_le_right i N)).2) N
    have cut : ∀ z : ℕ → M.F, prefixBarycenter (fun i => z (min i N)) N = prefixBarycenter z N := fun z =>
      uniformBarycenter_congr fun i hi => by rw [min_eq_left hi]
    rw [cut, cut] at d3
    have t₁ := asymptotic_dist_triangle filtration5 x₀ (prefixBarycenter x N) y₀
    have t₂ := asymptotic_dist_triangle filtration5 (prefixBarycenter x N) (prefixBarycenter y N) y₀
    have l₁ := asymptotic_dist_le_dist filtration5 x₀ (prefixBarycenter x N)
    have l₂ := asymptotic_dist_le_dist filtration5 (prefixBarycenter y N) y₀
    refine le_trans (add_le_add le_rfl (pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ ?_) 2)) d3
    · linarith
    · exact asymptotic_dist_nonneg _ _ _
  have lim := le_of_tendsto_of_tendsto' ((((hNormContinuous.tendsto _).comp hx).pow 2).add
    ((((tendsto_const_nhds.sub (tendsto_const_nhds.dist hx)).sub (hy.dist tendsto_const_nhds)).max
      tendsto_const_nhds).pow 2)) (((hNormContinuous.tendsto _).comp hy).pow 2) step
  rwa [dist_self, dist_self, sub_zero, sub_zero, max_eq_left (asymptotic_dist_nonneg _ _ _)] at lim
end Filtration2

section Vars
variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
theorem exists_renaming_of_fiberCount_eq {E E' : SampleDomain → Γ} (h : Uniform2 E) (h' : Uniform2 E') : ∃ g : RenamingGroup, rename2 g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
theorem nondegenerate_comp_equiv {E : SampleDomain → Γ} (h : Uniform2 E) (e : Γ ≃ Δ) : Uniform2 (e ∘ E) := h.comp (uniform_fibers_equiv e)
theorem indep_of_nondegenerate_pair {E : SampleDomain → Γ} {E' : SampleDomain → Δ} (h : Uniform2 (pair2 E E')) : Indep E E' := (nondegenerate_pair_iff.1 h).2.2
theorem nondegenerate_fst_of_pair {E : SampleDomain → Γ} {E' : SampleDomain → Δ} (h : Uniform2 (pair2 E E')) : Uniform2 E := (nondegenerate_pair_iff.1 h).1
theorem nondegenerate_snd_of_pair {E : SampleDomain → Γ} {E' : SampleDomain → Δ} (h : Uniform2 (pair2 E E')) : Uniform2 E' := (nondegenerate_pair_iff.1 h).2.1
theorem nondegenerate_pair_swap {E : SampleDomain → Γ} {E' : SampleDomain → Δ} (h : Uniform2 (pair2 E E')) : Uniform2 (pair2 E' E) :=
  nondegenerate_comp_equiv h (Equiv.prodComm _ _)
theorem nondegenerate_pair_add_left [AddCommGroup Γ] {E E' : SampleDomain → Γ} (h : Uniform2 (pair2 E E')) :
    Uniform2 (pair2 E fun ω => E ω + E' ω) := nondegenerate_comp_equiv h (Equiv.prodShear (Equiv.refl Γ) Equiv.addLeft)
theorem nondegenerate_pair_snd_add [AddCommGroup Γ] {E E' : SampleDomain → Γ} (h : Uniform2 (pair2 E E')) :
    Uniform2 (pair2 E' fun ω => E ω + E' ω) := by
  simpa only [add_comm] using nondegenerate_pair_add_left (nondegenerate_pair_swap h)
theorem indep_pair_of_pair_indep {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → SampleDomain → Γ} (h : Uniform2 fun ω α => E α ω) (a : σ) :
    Indep (E a) fun ω (β : {β // β ≠ a}) => E β ω :=
  indep_of_nondegenerate_pair (nondegenerate_comp_equiv h (Equiv.funSplitAt a Γ))
end Vars

section Model
variable {K : Type} [Field K] {W : EquivariantModel K}
theorem asymptoticDist_rename (g : RenamingGroup) (Ξ x y : W.M.F) : asymptoticDist (g • Ξ) (g • x) (g • y) = asymptoticDist Ξ x y := by
  simp only [asymptoticDist, ← smul_comm g, ← smul_box2, _root_.dist_smul]
variable [W.IsDense] {Γ Δ : Type}
theorem gram_box_add_left_eq_of_indep {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Indep Z Z') {x y u : W.M.F} (hN : InFixedPolar x) (hx : Invariant2 Z x)
    (hy : Invariant2 Z' y) (hu : Invariant2 Z' u) : pairing2 (x ⊞₂ y) u = pairing2 y u := by
  simpa using (indep_product_formulas h hN (x' := 0) (fun p _ => (inner_zero_left2 p).le) (by simpa using hN) hx
    (stabilizer_fixed_closed_subcone Z).1.zero hy hu).2.1
theorem controlled_dist_add_independent {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Indep Z' Z) {Ξ targetFiltration x y : W.M.F} (hN : InFixedPolar targetFiltration) (hFixed30 : Invariant2 Z' targetFiltration)
    (hFiltrationRelation : Invariant2 Z Ξ) (hx : Invariant2 Z x) (hy : Invariant2 Z y) : asymptoticDist (Ξ ⊞₂ targetFiltration) x y = asymptoticDist Ξ x y := by
  refine iInf_congr fun t => ?_
  have cone := (stabilizer_fixed_closed_subcone (X := W.M.F) Z).1
  have hN' := hN.smul t
  have fix' := (stabilizer_fixed_closed_subcone (X := W.M.F) Z').1.smul t _ hFixed30
  have assoc : ∀ z, Invariant2 Z z → z ⊞₂ t • (Ξ ⊞₂ targetFiltration) = t • targetFiltration ⊞₂ (z ⊞₂ t • Ξ) := fun z hz => by
    rw [smul_box, box_comm z (t • Ξ), (dist_box_and_assoc_of_indep h hN' fix' (cone.smul t _ hFiltrationRelation) hz).2, box_comm z,
      box_comm (t • Ξ)]
  rw [assoc x hx, assoc y hy]
  exact (dist_box_and_assoc_of_indep h hN' fix' (cone.box _ hx _ (cone.smul t _ hFiltrationRelation)) (cone.box _ hy _ (cone.smul t _ hFiltrationRelation))).1
end Model

end AuxiliaryTheory.PrimeCoordinates.WeightedDigitApproximation
