/- Reading edition
Proves orthogonality for independently supported elements under fixed polar hypotheses and
derives additive formulas for squared distances and Gram pairings of finite box sums.
-/

module

public import P.PrimeCoordinates.S.SignedDigitExpansionPartitions

public import P.PrimeCoordinates.A.AsymptoticDistanceUnderShifts

import P.PrimeCoordinates.G.GaussianIndependenceCenteredIndicators

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {W : EquivariantModel K} {Γ Δ Θ : Type}

theorem InFixedPolar.mean2 {x : W.M.F} (h : InFixedPolar x) : x.mean2 = 0 := first_moment_eq_zero_of_fixed_polar h

theorem polar_of_adapted_path {x : PartitionPath CoordSlot} (h : x.IsFinitelyAdapted) : InFixedPolar (W.F x) := inFixedPolar_of_adapted h

theorem polar_partitionElement {Z : SampleDomain → Γ} (h : Loc Z) : InFixedPolar (partitionValue W Z) := inFixedPolar_of_adapted (partitionPath_isAdapted h)

theorem SignedDigitExpansion.outputNode (B : SignedDigitExpansion) : InFixedPolar (B.top W) ∧ InFixedPolar (B.neg2 W) := by
  have hloc := Locality.loc_restrict B.I
  have hWitness2 : (PartitionPath.negStep ⊤ B.I).IsFinitelyAdapted := ⟨B.I, PartitionPath.supported_negative_step le_top⟩
  refine ⟨?_, show InFixedPolar (B.g • indexElement _ B.I) from ?_⟩
  · rw [SignedDigitExpansion.decomposition_eq, smul_partitionElement _ hloc]; exact polar_partitionElement (Loc.rename2 hloc _)
  · rw [indexElement, smul_F_of_adapted _ hWitness2]
    exact polar_of_adapted_path (chainClosure_reachable.move hWitness2 B.g.property)


set_option linter.unusedVariables false in
theorem polar_weighted_box {x x' : W.M.F} (h : InFixedPolar x) (h' : InFixedPolar x') (h'' : InFixedPolar (x ⊞₂ x'))
    (h0 : ∀ p : W.M.F, GloballyFixed p → pairing2 x p = 0 ∧ pairing2 x' p = 0) (a b : ℝ≥0) :
    InFixedPolar (a • x ⊞₂ b • x') := fun p hp => by
  rw [MetricCone.inner_comm]
  refine (gram_combination_eq_zero ?_ ?_ ?_ a b).le <;> rw [MetricCone.inner_comm]
  exacts [(h0 p hp).1, (h0 p hp).2, h'' p hp]

private theorem gram_box_smul_of_cancels_on_steps {n n' x z : W.M.F} (h : Filtration2.IsOpposite n n') (hx : Filtration2.CancelsOnSteps n n' x)
    (hz : Filtration2.CancelsOnSteps n n' z)
    (t : ℝ≥0) : pairing2 z (x ⊞₂ t • n) = pairing2 z x + t * pairing2 z n := by
  have ht : Filtration2.IsOpposite (t • n) (t • n') := by
    show t • n ⊞₂ t • n' = 0
    rw [← MetricCone.smul_box, show n ⊞₂ n' = 0 from h, MetricCone.smul_zero2]
  have k : ∀ y, Filtration2.CancelsOnSteps n n' y → Filtration2.CancelsOnSteps (t • n) (t • n') y := fun y hy => by
    rw [Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero ht, MetricCone.inner_smul_right2, MetricCone.inner_smul_right2, ← mul_add,
      (Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero h y).1 hy, mul_zero]
  rw [Filtration2.IsOpposite.inner_box_left_of_compatible ht (k x hx) (k z hz), MetricCone.inner_smul_right2]

theorem ControlledApprox.outputNode {Ξ targetElement x y : W.M.F} (hOpposite6 : Filtration2.IsOpposite Ξ targetElement) (hy : Filtration2.CancelsOnSteps Ξ targetElement y) (h : ControlledApprox Ξ x y)
    (hN : InFixedPolar y) (hk : ∀ p : W.M.F, GloballyFixed p → Filtration2.CancelsOnSteps Ξ targetElement p ∧ pairing2 Ξ p = 0) (t : ℝ≥0) :
    InFixedPolar (x ⊞₂ t • Ξ) := fun p hp => by
  have hlim := tendsto_dist_translates Ξ (MetricCone.box x (t • Ξ)) (MetricCone.box y (t • Ξ))
  simp only [box_smul_assoc] at hlim
  have hle := gram_le_add_asymptotic_dist_mul_norm hOpposite6 (x := MetricCone.box x (t • Ξ))
    ((Filtration2.IsOpposite.compatible_box hOpposite6) hy ((Filtration2.IsOpposite.compatible_smul hOpposite6) (Filtration2.IsOpposite.compatible_left hOpposite6) t)) (hk p hp).1
  rw [tendsto_nhds_unique hlim (h ▸ (tendsto_dist_translates Ξ x y).comp
      (Filter.tendsto_atTop_mono (fun _ => le_add_self) Filter.tendsto_id)), zero_mul, add_zero,
    MetricCone.inner_comm (MetricCone.box y _), gram_box_smul_of_cancels_on_steps hOpposite6 hy (hk p hp).1 t, MetricCone.inner_comm p Ξ,
    (hk p hp).2, mul_zero, add_zero] at hle
  linarith [hN p hp, MetricCone.inner_comm p y]


variable [W.IsDense]

theorem indicator2 {I : Finset CoordSlot} {U : W.M.Sub Unit} (hU : U ∈ supportedSteps PartitionPath.IsFinitelyAdapted W.F I) {ι : Type}
    [Fintype ι] {S : W.M.Sub ι} (hS : IsDisjointGenerated W I S) :
    FiniteRankModel.size2 (M := W.M) (S ⊓ SubmoduleModel.Sub.pow ι U) = FiniteRankModel.size2 S * FiniteRankModel.size2 U :=
  dim_inf_eq_mul_of_supported hU hS

theorem gram_eq_zero_of_on_adapted {B : SignedDigitExpansion} {x y : W.M.F} (hN : InFixedPolar x) (hx : B.On2 x) (hy : B.IsAdapted W y) : pairing2 x y = 0 :=
  inner_smul_smul2 B.g⁻¹ x y ▸ gram_eq_zero_of_polar_supported (InFixedPolar.g hN _) hx hy

theorem gram_eq_zero_of_disjoint_support {I I' : Finset CoordSlot} (hd : Disjoint I I') {x y : W.M.F} (hN : InFixedPolar x)
    (hx : SupportedOn I x) (hy : SupportedOn I' y) : pairing2 x y = 0 :=
  gram_eq_zero_of_polar_supported hN hx (SupportedOn.agreeOff hy hd)

private theorem on_of_fixed_by_stabilizer_of_refines {Γ : Type} {Z : SampleDomain → Γ} {x : W.M.F} (hx : Invariant2 Z x) {B : SignedDigitExpansion}
    (hB : B.refinesBlock Z) : B.On2 x := by
  have hLocInv := Locality.depends_on_block_move hB B.g⁻¹
  rw [Locality.move_inv_eq_copySupport] at hLocInv
  have hDependsOn : DependsOn (rename2 B.g⁻¹ Z) ↑B.I := dependsOn_iff_kerOn.2 (by
    simpa [SignedDigitExpansion.refinesBlock, SignedDigitExpansion.coord3, SignedDigitExpansion.copySupport, ConfigPartition.move_one, ConfigPartition.DependsOnlyOn] using hLocInv)
  have hc := fixed_set_closed_subcone (X := W.M.F) {g | rename2 g (rename2 B.g⁻¹ Z) = rename2 B.g⁻¹ Z}
  have h : stabilizerProj (rename2 B.g⁻¹ Z) (B.g⁻¹ • x) = B.g⁻¹ • x := CompleteCATZeroSpace.proj_eq_self
    (IsBoxCone.closed_convex_nonempty hc.1 hc.2) (fun g hg => Invariant2.smul hx B.g⁻¹ g hg)
  exact (h ▸ stabilizer_proj_supported_on hDependsOn (B.g⁻¹ • x) : SupportedOn B.I (B.g⁻¹ • x))

theorem gram_eq_zero_of_indep {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Indep Z Z') {x y : W.M.F} (hN : InFixedPolar x) (hx : Invariant2 Z x)
    (hy : Invariant2 Z' y) : pairing2 x y = 0 :=
  let ⟨_, hProfile2, incidentLineFiber⟩ := Indep.exists_representative_of_blocks h
  gram_eq_zero_of_on_adapted hN (on_of_fixed_by_stabilizer_of_refines hx hProfile2) (Invariant2.agreeOff hy incidentLineFiber)

private theorem agree_off_of_globally_fixed {p : W.M.F} (hp : GloballyFixed p) (I : Finset CoordSlot) : StepsDisjointGenerated W I p :=
  SupportedOn.agreeOff (I := ∅) (fun g _ _ _ => hp g) (Finset.disjoint_empty_right I)

theorem InFixedPolar.gram_eq_zero_of_finite_support {x p : W.M.F} (hN : InFixedPolar x) (hx : FinitelySupported x) (hp : GloballyFixed p) : pairing2 x p = 0 :=
  gram_eq_zero_of_polar_supported hN hx.choose_spec (agree_off_of_globally_fixed hp _)

private theorem box_decomposition_of_eq_or_zero {B : SignedDigitExpansion} {x x' y y' : W.M.F} (hx : InFixedPolar x) (hxB : B.On2 x)
    (hx' : x' = x ∨ x' = 0) (hy : SignedDigitExpansion.IsAdapted W B y) (hy' : SignedDigitExpansion.IsAdapted W B y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
      pairing2 (x ⊞₂ y) (x' ⊞₂ y') = pairing2 x x' + pairing2 y y' ∧
      (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  have hcone : IsBoxCone {z : W.M.F | ∃ a : NNReal, z = a • x} :=
    { zero := ⟨0, (MetricCone.zero_smul' x).symm⟩
      smul := fun c _ ⟨a, ha⟩ => ⟨c * a, by rw [ha, mul_smul]⟩
      box := fun _ ⟨a, ha⟩ _ ⟨b, hb⟩ => ⟨a + b, by
        simpa only [ha, hb, zero_box] using box_smul_assoc 0 x a b⟩ }
  refine orthogonal_subcones_box_identities hcone (SignedDigitExpansion.isCone_and_isClosed_adapted B).1 ?_ ⟨1, (one_smul _ x).symm⟩
    (by rcases hx' with rfl | rfl; exacts [⟨1, (one_smul _ _).symm⟩, hcone.zero]) hy hy'
  rintro _ ⟨a, rfl⟩ z hz
  rw [inner_smul_left2, gram_eq_zero_of_on_adapted hx hxB hz, mul_zero]

theorem dist_box_and_assoc_of_adapted {B : SignedDigitExpansion} {x y y' : W.M.F} (hN : InFixedPolar x) (hx : B.On2 x) (hy : B.IsAdapted W y)
    (hy' : B.IsAdapted W y') :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' ∧ x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y' := by
  refine ⟨(pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_, ?_⟩
  · simpa using (box_decomposition_of_eq_or_zero hN hx (Or.inl rfl) hy hy').1
  · simpa only [zero_box, box_zero] using (box_decomposition_of_eq_or_zero hN hx (Or.inr rfl) hy hy').2.2.symm

theorem dist_box_and_assoc_of_indep {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Indep Z Z') {x y y' : W.M.F} (hN : InFixedPolar x)
    (hx : Invariant2 Z x) (hy : Invariant2 Z' y) (hy' : Invariant2 Z' y') :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' ∧ x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y' :=
  let ⟨_, hProfile2, incidentLineFiber⟩ := Indep.exists_representative_of_blocks h
  dist_box_and_assoc_of_adapted hN (on_of_fixed_by_stabilizer_of_refines hx hProfile2) (Invariant2.agreeOff hy incidentLineFiber) (Invariant2.agreeOff hy' incidentLineFiber)

theorem polar_box_of_adapted {B : SignedDigitExpansion} {x y : W.M.F} (hN : InFixedPolar x) (hx : B.On2 x) (hy : B.IsAdapted W y) (hN' : InFixedPolar y) :
    InFixedPolar (x ⊞₂ y) := fun p hp => by
  have e := (box_decomposition_of_eq_or_zero hN hx (Or.inr rfl) hy (y' := p) <| by
    show StepsDisjointGenerated W B.I (B.g⁻¹ • p); rw [hp]; exact agree_off_of_globally_fixed hp _).2.1
  rw [zero_box, inner_zero_right2, zero_add] at e
  exact e ▸ hN' p hp

theorem subcone_adapted_product_formulas {B : SignedDigitExpansion} {𝒦 : Set W.M.F} (hCone5 : IsBoxCone 𝒦) (hN : ∀ x ∈ 𝒦, InFixedPolar x ∧ B.On2 x)
    {x x' y y' : W.M.F} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : B.IsAdapted W y) (hy' : B.IsAdapted W y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    pairing2 (x ⊞₂ y) (x' ⊞₂ y') = pairing2 x x' + pairing2 y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  orthogonal_subcones_box_identities hCone5 (SignedDigitExpansion.isCone_and_isClosed_adapted B).1 (fun u hu _ hHyp => gram_eq_zero_of_on_adapted (hN u hu).1 (hN u hu).2 hHyp)
    hx hx' hy hy'

theorem indep_product_formulas {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Indep Z Z') {x x' y y' : W.M.F} (hN : InFixedPolar x)
    (hN' : InFixedPolar x') (hSumPolar3 : InFixedPolar (x ⊞₂ x')) (hx : Invariant2 Z x) (hx' : Invariant2 Z x') (hy : Invariant2 Z' y)
    (hy' : Invariant2 Z' y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    pairing2 (x ⊞₂ y) (x' ⊞₂ y') = pairing2 x x' + pairing2 y y' ∧
    (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  have hPairAux := flat_subcone_two_generators x x'
  have hMeasurable2 : Invariant2 Z (x ⊞₂ x') := (stabilizer_fixed_closed_subcone Z).1.box _ hx _ hx'
  refine orthogonal_subcones_box_identities ⟨hPairAux.zero, hPairAux.smul, hPairAux.box⟩ (stabilizer_fixed_closed_subcone Z').1 ?_
    ⟨1, 0, by rw [one_smul, MetricCone.zero_smul2, MetricCone.box_zero]⟩
    ⟨0, 1, by rw [one_smul, MetricCone.zero_smul2, MetricCone.zero_box]⟩ hy hy'
  rintro _ ⟨a, b, rfl⟩ u hu
  rw [MetricCone.inner_comm]
  refine gram_combination_eq_zero ?_ ?_ ?_ a b <;> rw [MetricCone.inner_comm]
  exacts [gram_eq_zero_of_indep h hN hx hu, gram_eq_zero_of_indep h hN' hx' hu, (gram_eq_zero_of_indep h hSumPolar3 hMeasurable2 hu).le]

theorem invariantPart_and_polar_box_of_indep {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Indep Z Z') {x y : W.M.F} (hN : InFixedPolar x)
    (hx : Invariant2 Z x) (hy : Invariant2 Z' y) : fixedProj (x ⊞₂ y) = fixedProj y ∧ (InFixedPolar y → InFixedPolar (x ⊞₂ y)) := by
  have hip : ∀ p, GloballyFixed p → pairing2 (x ⊞₂ y) p = pairing2 y p := fun p hp => by
    have e := (indep_product_formulas h hN (fun q _ => (MetricCone.gram_zero_left4 q).le)
      (by rwa [MetricCone.box_zero]) hx (stabilizer_fixed_closed_subcone Z).1.zero hy (GloballyFixed.perm_apply_eq_of_fixes_torsion hp Z')).2.1
    rwa [MetricCone.zero_box, MetricCone.inner_zero_right2, zero_add] at e
  have hinv := fixed_set_closed_subcone (X := W.M.F) Set.univ
  exact ⟨proj_eq_of_inner_eq_on_subcone (𝒦 := {p | GloballyFixed p}) (by simpa [GloballyFixed] using hinv.1)
    (by simpa [GloballyFixed] using hinv.2) hip, fun hLe p hp => (hip p hp).trans_le (hLe p hp)⟩

section
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {σ : Type} {Γ : σ → Type}
  {Z : ∀ α, SampleDomain → Γ α}
private noncomputable def listBoxSum2 (l : List σ) (u : σ → X) : X := (l.map u).foldr box 0

private theorem list_box_sum_mem {K : Set X} (hK : IsBoxCone K) {u : σ → X} :
    ∀ {l : List σ}, (∀ i ∈ l, u i ∈ K) → listBoxSum2 l u ∈ K
  | [], _ => hK.zero
  | a :: l, h => hK.box _ (h a (by simp)) _ (list_box_sum_mem hK fun i hi => h i (by simp [hi]))

private theorem list_box_sum_fixed_by_stabilizer {u : σ → W.M.F} (hu : ∀ α, Invariant2 (Z α) (u α)) (l : List σ) :
    Invariant2 (fun ω (β : {β // β ∈ l}) => Z β ω) (listBoxSum2 l u) :=
  list_box_sum_mem (fixed_set_closed_subcone _).1 fun β hβ =>
    Invariant2.mono (hu β) fun _ _ e => congrFun e ⟨β, hβ⟩

private theorem indep_stack_of_not_mem [Fintype σ] (h : mutuallyIndep Z) {a : σ} {l : List σ} (ha : a ∉ l) :
    Indep (Z a) (fun ω (β : {β // β ∈ l}) => Z β ω) := by
  classical
  obtain ⟨g, I, hCond, dep⟩ := mutuallyIndep.exists_injective_variable_code h
  have key : Indep (rename2 g (Z a)) (rename2 g fun ω (β : {β // β ∈ l}) => Z β ω) :=
    indep_of_disjoint_supports (dep a) (I' := l.toFinset.biUnion I) (fun x y hxy => funext fun β =>
      dep β fun i hi => hxy i (Finset.mem_biUnion.2 ⟨β, List.mem_toFinset.2 β.2, hi⟩))
      ((Finset.disjoint_biUnion_right _ _ _).2 fun β hβ =>
        hCond fun e => ha (e ▸ List.mem_toFinset.1 hβ))
  simpa [rename2, Function.comp_def, Equiv.Perm.inv_def] using Indep.rename2 key g⁻¹

private theorem list_box_sum_polar_and_box_of_nodup [W.IsDense] [Fintype σ] (h : mutuallyIndep Z) {𝒦 : σ → Set W.M.F}
    (cone : ∀ α, IsBoxCone (𝒦 α)) (hN : ∀ α, ∀ x ∈ 𝒦 α, InFixedPolar x ∧ Invariant2 (Z α) x) {x x' : σ → W.M.F}
    (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) :
    ∀ {l : List σ}, l.Nodup →
      InFixedPolar (listBoxSum2 l x) ∧ InFixedPolar (listBoxSum2 l x') ∧
      dist (listBoxSum2 l x) (listBoxSum2 l x') ^ 2 = (l.map fun α => dist (x α) (x' α) ^ 2).sum ∧
      pairing2 (listBoxSum2 l x) (listBoxSum2 l x') = (l.map fun α => pairing2 (x α) (x' α)).sum ∧
      box (listBoxSum2 l x) (listBoxSum2 l x') = listBoxSum2 l (fun α => box (x α) (x' α))
  | [], _ => by simp [listBoxSum2, box_zero, InFixedPolar, gram_zero_left4]
  | a :: l, hl => by
    obtain ⟨n, n', d, i, b⟩ := list_box_sum_polar_and_box_of_nodup h cone hN hx hx' (List.nodup_cons.1 hl).2
    have ind := indep_stack_of_not_mem h (List.nodup_cons.1 hl).1
    have f := list_box_sum_fixed_by_stabilizer (fun α => (hN α _ (hx α)).2) l
    have f' := list_box_sum_fixed_by_stabilizer (fun α => (hN α _ (hx' α)).2) l
    obtain ⟨⟨na2, ha⟩, ⟨na', ha'⟩⟩ := And.intro (hN a _ (hx a)) (hN a _ (hx' a))
    obtain ⟨d₂, i₂, b₂⟩ := indep_product_formulas ind na2 na'
      (hN a _ ((cone a).box _ (hx a) _ (hx' a))).1 ha ha' f f'
    refine ⟨(invariantPart_and_polar_box_of_indep ind na2 ha f).2 n, (invariantPart_and_polar_box_of_indep ind na' ha' f').2 n',
      ?_, ?_, ?_⟩ <;> simp only [listBoxSum2, List.map_cons, List.foldr_cons, List.sum_cons] at * <;>
      simp only [d₂, d, i₂, i, b₂, b]

end

theorem indep_sum_with_extra_factor {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, SampleDomain → Γ α} {Z' : SampleDomain → Δ}
    (h : mutuallyIndep Z)
    (h' : Indep (fun ω α => Z α ω) Z') {𝒦 : σ → Set W.M.F} (hCone5 : ∀ α, IsBoxCone (𝒦 α))
    (hN : ∀ α, ∀ x ∈ 𝒦 α, InFixedPolar x ∧ Invariant2 (Z α) x) {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α)
    (hx' : ∀ α, x' α ∈ 𝒦 α)
    {y y' : W.M.F} (hy : Invariant2 Z' y) (hy' : Invariant2 Z' y') :
    InFixedPolar (coneSum Finset.univ x) ∧
    dist (coneSum Finset.univ x ⊞₂ y) (coneSum Finset.univ x' ⊞₂ y') ^ 2 =
      ∑ α, dist (x α) (x' α) ^ 2 + dist y y' ^ 2 ∧
    pairing2 (coneSum Finset.univ x ⊞₂ y) (coneSum Finset.univ x' ⊞₂ y') = ∑ α, pairing2 (x α) (x' α) + pairing2 y y' ∧
    coneSum Finset.univ x ⊞₂ coneSum Finset.univ x' = coneSum Finset.univ fun α => x α ⊞₂ x' α := by
  have hl := Finset.nodup_toList (Finset.univ : Finset σ)
  obtain ⟨n, n', d, i, b⟩ := list_box_sum_polar_and_box_of_nodup h hCone5 hN hx hx' hl
  have fix : ∀ u : σ → W.M.F, (∀ α, u α ∈ 𝒦 α) → Invariant2 (fun ω α => Z α ω) (coneSum .univ u) :=
    fun u hu => Invariant2.mono (list_box_sum_fixed_by_stabilizer (fun α => (hN α _ (hu α)).2) _)
      fun _ _ e => funext fun β => congrFun e β
  have hb α : box (x α) (x' α) ∈ 𝒦 α := (hCone5 α).box _ (hx α) _ (hx' α)
  obtain ⟨d₂, i₂, -⟩ := indep_product_formulas h' n n' (b ▸ (list_box_sum_polar_and_box_of_nodup h hCone5 hN hb hb hl).1)
    (fix x hx) (fix x' hx') hy hy'
  exact ⟨n, d₂.trans (by rw [d, Finset.sum_map_toList]),
    i₂.trans (by rw [i, Finset.sum_map_toList]), b⟩

section
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {σ : Type}
private theorem smul_list_box_sum (c : ℝ≥0) (u : σ → X) :
    ∀ l : List σ, c • listBoxSum2 l u = listBoxSum2 l (fun i => c • u i)
  | [] => MetricCone.smul_zero2 c
  | _ :: l => (MetricCone.smul_box ..).trans (congrArg _ (smul_list_box_sum c u l))

private theorem list_box_sum_single_support [DecidableEq σ] {u : σ → X} {a : σ} (hu : ∀ i, i ≠ a → u i = 0) :
    ∀ {l : List σ}, l.Nodup → listBoxSum2 l u = if a ∈ l then u a else 0
  | [], _ => rfl
  | b :: l, hl => by
    rw [listBoxSum2, List.map_cons, List.foldr_cons, ← listBoxSum2,
      list_box_sum_single_support hu (List.nodup_cons.1 hl).2]
    by_cases hb : a = b <;> simp_all [box_zero, box_comm (0 : X), eq_comm]

end

theorem exists_flatSubcone_of_indep {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, SampleDomain → Γ α} (h : mutuallyIndep Z)
    {x : σ → W.M.F} (hx : ∀ α, InFixedPolar (x α) ∧ Invariant2 (Z α) (x α)) :
    ∃ 𝒦 : Set W.M.F, FlatSubcone 𝒦 ∧ (∀ α, x α ∈ 𝒦) ∧ ∀ y ∈ 𝒦, InFixedPolar y := by
  classical
  obtain ⟨l, hl, hσ⟩ : ∃ l : List σ, l.Nodup ∧ ∀ α, α ∈ l :=
    ⟨Finset.univ.toList, Finset.nodup_toList _, by simp⟩
  have P (c d : σ → ℝ≥0) := list_box_sum_polar_and_box_of_nodup h (𝒦 := fun α => {y | ∃ c : ℝ≥0, y = c • x α})
    (fun α => ⟨⟨0, (zero_smul' _).symm⟩, fun c _ ⟨d, e⟩ => ⟨c * d, e ▸ (mul_smul c d _).symm⟩,
      fun _ ⟨a, e⟩ _ ⟨b, e'⟩ => ⟨a + b, e ▸ e' ▸ smul_box_smul_same a b _⟩⟩)
    (fun α _ ⟨c, e⟩ => e ▸ ⟨fun p hp => (MetricCone.inner_smul_left2 ..).trans_le
      (mul_nonpos_of_nonneg_of_nonpos c.2 ((hx α).1 p hp)), fun g hg => by
        rw [smul_comm, (hx α).2 g hg]⟩) (x := fun α => c α • x α) (x' := fun α => d α • x α)
    (fun α => ⟨c α, rfl⟩) (fun α => ⟨d α, rfl⟩) hl
  have hMeasurable2 (c d : σ → ℝ≥0) : box (listBoxSum2 l fun α => c α • x α) (listBoxSum2 l fun α => d α • x α) =
      listBoxSum2 l fun α => (c + d) α • x α := by
    simp only [(P c d).2.2.2.2, smul_box_smul_same, Pi.add_apply]
  refine ⟨{y | ∃ c : σ → ℝ≥0, y = listBoxSum2 l fun α => c α • x α},
    ⟨⟨0, ((smul_list_box_sum 0 x _).symm.trans (zero_smul' _)).symm⟩, ?_, ?_, ?_⟩, fun α => ?_, ?_⟩
  · exact fun a _ ⟨c, e⟩ => ⟨fun α => a * c α, e ▸ (smul_list_box_sum a _ _).trans (by simp [mul_smul])⟩
  · exact fun _ ⟨c, e⟩ _ ⟨d, e'⟩ => ⟨c + d, e ▸ e' ▸ hMeasurable2 c d⟩
  · rintro _ ⟨c, rfl⟩ _ ⟨d, rfl⟩ _ ⟨e, rfl⟩
    rw [hMeasurable2, (P e (c + d)).2.2.2.1, (P e c).2.2.2.1, (P e d).2.2.2.1, ← List.sum_map_add]
    refine congrArg _ (List.map_congr_left fun α _ => ?_)
    simp only [Pi.add_apply, MetricCone.inner_smul_left2, MetricCone.inner_smul_right2, NNReal.coe_add]
    ring
  · refine ⟨fun β => if β = α then 1 else 0, ?_⟩
    rw [list_box_sum_single_support (a := α) (fun i hi => by simp [hi]) hl]
    simp [hσ]
  · exact fun _ ⟨c, e⟩ => e ▸ (P c c).1


private theorem cancels_on_steps_of_gram_eq_zero {a a' y : W.M.F} (h : Filtration2.IsOpposite a a') (hy : pairing2 a y = 0)
    (hy' : pairing2 a' y = 0) :
    Filtration2.CancelsOnSteps a a' y ∧ pairing2 a y = 0 ∧ pairing2 a' y = 0 :=
  ⟨(Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero h y).2 (by rw [MetricCone.inner_comm y a, MetricCone.inner_comm y a', hy, hy', add_zero]),
    hy, hy'⟩

theorem cancellation_and_gram_of_adapted {B : SignedDigitExpansion} {a a' y : W.M.F} (h : Filtration2.IsOpposite a a') (ha : InFixedPolar a ∧ B.On2 a)
    (ha' : InFixedPolar a' ∧ B.On2 a') (hy : B.IsAdapted W y) : Filtration2.CancelsOnSteps a a' y ∧ pairing2 a y = 0 ∧ pairing2 a' y = 0 :=
  cancels_on_steps_of_gram_eq_zero h (gram_eq_zero_of_on_adapted ha.1 ha.2 hy) (gram_eq_zero_of_on_adapted ha'.1 ha'.2 hy)

theorem cancellation_and_gram_of_invariant {a a' p : W.M.F} (h : Filtration2.IsOpposite a a') (ha : InFixedPolar a ∧ FinitelySupported a) (ha' : InFixedPolar a' ∧ FinitelySupported a')
    (hp : GloballyFixed p) : Filtration2.CancelsOnSteps a a' p ∧ pairing2 a p = 0 ∧ pairing2 a' p = 0 :=
  cancels_on_steps_of_gram_eq_zero h (InFixedPolar.gram_eq_zero_of_finite_support ha.1 ha.2 hp) (InFixedPolar.gram_eq_zero_of_finite_support ha'.1 ha'.2 hp)

private theorem in_fixed_polar_box_smul_of_cancels [W.IsDense] {a a' x : W.M.F} (h : Filtration2.IsOpposite a a') (ha : InFixedPolar a ∧ FinitelySupported a)
    (ha' : InFixedPolar a' ∧ FinitelySupported a') (hx : InFixedPolar x) (hk : Filtration2.CancelsOnSteps a a' x) (c : ℝ≥0) :
    InFixedPolar (x ⊞₂ c • a) := fun p hp => by
  obtain ⟨hRel, hap, -⟩ := cancellation_and_gram_of_invariant h ha ha' hp
  rw [MetricCone.inner_comm, gram_box_smul_of_cancels_on_steps h hk hRel c, MetricCone.inner_comm p x, MetricCone.inner_comm p a, hap, mul_zero,
    add_zero]
  exact hx p hp

theorem polar_box_smul_opposites {a a' x : W.M.F} (h : Filtration2.IsOpposite a a') (ha : InFixedPolar a ∧ FinitelySupported a)
    (ha' : InFixedPolar a' ∧ FinitelySupported a')
    (hx : InFixedPolar x) (hk : Filtration2.CancelsOnSteps a a' x) (c : ℝ≥0) : InFixedPolar (x ⊞₂ c • a) ∧ InFixedPolar (x ⊞₂ c • a') :=
  ⟨in_fixed_polar_box_smul_of_cancels h ha ha' hx hk c, in_fixed_polar_box_smul_of_cancels (Filtration2.IsOpposite.symm h) ha' ha hx hk.symm c⟩

theorem composeLeft {B : SignedDigitExpansion} {x indexedWittVariables : W.M.F} (hx : InFixedPolar x ∧ B.On2 x) (hxc : InFixedPolar indexedWittVariables ∧ B.On2 indexedWittVariables)
    (h : x ⊞₂ indexedWittVariables = B.top W) :
    Filtration2.IsOpposite x (indexedWittVariables ⊞₂ B.neg2 W) ∧ InFixedPolar (indexedWittVariables ⊞₂ B.neg2 W) ∧ B.On2 (indexedWittVariables ⊞₂ B.neg2 W) ∧
    ∀ u, B.On2 u → (Filtration2.CancelsOnSteps x (indexedWittVariables ⊞₂ B.neg2 W) u ↔ pairing2 u (B.top W) ≤ pairing2 u x + pairing2 u indexedWittVariables) := by
  have hBSymm := (SignedDigitExpansion.of_equiv2 (W := W) B).symm
  have hStepSymm := (SignedDigitExpansion.cancelsOnSteps_of_on hxc.2).symm
  have of_equiv2 : Filtration2.IsOpposite x (box indexedWittVariables (SignedDigitExpansion.neg2 W B)) := by
    unfold Filtration2.IsOpposite
    rw [← Filtration2.IsOpposite.box_add_assoc hBSymm (SignedDigitExpansion.cancelsOnSteps_of_on hx.2).symm hStepSymm, h]
    exact SignedDigitExpansion.of_equiv2 B
  have hExpansionBound4 := (SignedDigitExpansion.on_top (W := W) B).2
  refine ⟨of_equiv2, fun p hp => ?_, (on_closed_subcone (X := W.M.F) B).1.box _ hxc.2 _ hExpansionBound4,
    fun u hu => ?_⟩
  · have hoff : SignedDigitExpansion.IsAdapted W B p := Invariant2.agreeOff (GloballyFixed.perm_apply_eq_of_fixes_torsion hp fun _ => ())
      ⟨⟨∅, fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩
    rw [inner_comm, Filtration2.IsOpposite.inner_box_left_of_compatible hBSymm hStepSymm (SignedDigitExpansion.cancelsOnSteps_of_adapted hoff).symm, inner_comm p, inner_comm p]
    linarith [gram_eq_zero_of_on_adapted hxc.1 hxc.2 hoff, gram_eq_zero_of_on_adapted (SignedDigitExpansion.outputNode B).2 hExpansionBound4 hoff]
  · have e := (Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero (SignedDigitExpansion.of_equiv2 B) u).1 (SignedDigitExpansion.cancelsOnSteps_of_on hu)
    have le := Filtration2.IsOpposite.inner_add_inner_nonpos of_equiv2 u
    rw [Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero of_equiv2]
    rw [Filtration2.IsOpposite.inner_box_left_of_compatible hBSymm hStepSymm (SignedDigitExpansion.cancelsOnSteps_of_on hu).symm] at le ⊢
    constructor <;> intro h <;> linarith


theorem polar_of_mean_zero_of_dimensionProduct (h : DisjointDimensionProduct PartitionPath.IsFinitelyAdapted W.F) {x : W.M.F} (hx : x.mean2 = 0) : InFixedPolar x := by
  intro p hp
  have dense : ∀ S : W.M.Sub Unit, ∀ ε > 0, ∃ S', W.Generated S' ∧ ValuedLattice.dist2 S S' < ε := fun S =>
    (by rw [EquivariantModel.IsDense.dense]; trivial : S ∈ W.M.approxClosure W.basicSubs Unit)
  have e : p.center2.translate2 p.mean2 = p := by
    simp only [Filtration2.center2, Filtration2.translate2_translate2, neg_add_cancel, Filtration2.translate_zero]
  rw [← e, Filtration2.inner_translate_right, W.truncation_eq_zero_of_invariant h dense p fun g => hp g, inner_zero_right2, hx,
    mul_zero, add_zero]


end AuxiliaryTheory.PrimeCoordinates
