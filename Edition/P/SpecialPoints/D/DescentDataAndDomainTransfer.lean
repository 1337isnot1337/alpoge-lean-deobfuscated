/- Reading edition
Proves transfer of model properties across related domains, a shifting lemma for
compatible descent data under subgroup inclusion, and assembles inputs into a closure
statement.
-/

import P.SpecialPoints.L.LocalEquivalenceHeightBoundStatements
import P.SpecialPoints.C.CommensurableComponentTransfer
import P.SpecialPoints.H.HermitianDomainBasepointInvariance

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.FinitenessProof.ProjectiveModelDescent
open PureShimura2 U.CoordPolynomial B.LayeredIndex Pointwise

theorem sigma_equivariant : transferAcrossDomain := fun n L J _ J' m M R r θ ζ a => by
  have h := hermitian_domain_eq_of_mem L m
  have h2 := complex_dimension_eq_of_mem L m
  obtain ⟨θ', p, q⟩ : ∃ θ', ThetaModelOnDomain L (hermitianDomain2 L J') (complexDimension2 L J') (level2 L J') θ' M R ζ ∧
      scaledThetaImage L (hermitianDomain2 L J') (complexDimension2 L J') θ' = scaledThetaImage L (hermitianDomain2 L J) (complexDimension2 L J) θ := by
    rw [h, h2, congruence_subgroup_eq_of_domain_eq h]
    exact ⟨θ, (model_iff_model_on_domain L).1 a, rfl⟩
  replace q : cone2 L J' θ' = cone2 L J θ := q
  refine ⟨θ', (model_iff_model_on_domain L).2 p, fun C k c ⟨b, e⟩ => ⟨fun Γ i V v r' Θ δ D e K e0 f z ⟨⟨w, l, o⟩, s, t⟩ u => ?_, ?_⟩⟩
  · obtain ⟨coeffFun, p', q'⟩ : ∃ coeffFun : Fin r' → (Fin n → Fin (complexDimension2 L J') → ℂ) → ℂ,
        (∀ i, IsFormOnDomain L (hermitianDomain2 L J') (complexDimension2 L J') (Γ ⊓ level2 L J' M) w (coeffFun i)) ∧
          scaledThetaImage L (hermitianDomain2 L J') (complexDimension2 L J') coeffFun = scaledThetaImage L (hermitianDomain2 L J) (complexDimension2 L J) Θ := by
      rw [h, h2, congruence_subgroup_eq_of_domain_eq h]
      exact ⟨Θ, fun i => (is_form_iff_on_domain L).1 (o i), rfl⟩
    replace q' : cone2 L J' coeffFun = cone2 L J Θ := q'
    have := b Γ (by unfold Index2; rwa [is_aut_eq_of_domain_eq h]) V (by rwa [closed_eq_of_domain_eq h h2]) r' coeffFun δ D e K e0 f z
      ⟨⟨w, l, fun i => (is_form_iff_on_domain L).2 (p' i)⟩, by rwa [q', h, congruence_subgroup_eq_of_domain_eq h], by rwa [q, q', h]⟩ (by unfold CutOutOverField2; rwa [q', h])
    unfold FewOptimal2 CutOutOverField2 at this ⊢
    rwa [q, h, optimal_eq_of_domain_eq h h2, component_eq_of_domain_eq h h2, special_set_eq_of_domain_eq h, complexity_eq_of_domain_eq h] at this
  · unfold orbitClosureBounds CutOutOverIntegers2 IsArithmeticSubgroup at e ⊢
    rwa [q, h, congruence_subgroup_eq_of_domain_eq h, is_aut_eq_of_domain_eq h, optimal_eq_of_domain_eq h h2, component_eq_of_domain_eq h h2, special_set_eq_of_domain_eq h, complexity_eq_of_domain_eq h] at e

theorem shift {G A : Type} [Group G] [MulAction G A] {Γ Λ : Subgroup G} {T T' : Finset G} {j j' : ℕ} {C C' C'' S S' S'' : Set A → Prop}
    {K K' K'' : ℕ → Set A → Prop} (p : DescentData Γ T j C C' S S' K K') (q : DescentData Λ T' j' C C'' S S'' K K'') (l : Γ ≤ Λ) {Y Z : Set A}
    (y : B.LayeredIndex.ShiftedBaseIndex C' Y) (z : S' Z) (h : Y ⊆ hbMem Λ Z) : ∃ Z', S' Z' ∧ Y ⊆ Z' ∧ selectCoordinateBlock C' Z' = selectCoordinateBlock C' Z := by
  obtain ⟨Z, s, rfl⟩ := (p.sp _).1 z
  obtain ⟨Y, y', rfl⟩ := p.composeLeft y
  obtain ⟨t, m, e⟩ := q.selectionMatrix y' (q.stable_spec s).1 ((subset_gamma_orbit.trans h).trans (by
    rintro _ ⟨μ, a, _, ⟨γ, b, x, c, rfl⟩, rfl⟩
    exact ⟨μ * γ, mul_mem a (l b), x, c, (mul_smul _ _ _).symm⟩))
  have s' := (q.stable_spec s).2 t (q.t t m)
  exact ⟨_, (p.sp _).2 ⟨_, s', rfl⟩, gammaOrbit_mono e, by
    rw [p.chainLengths_gammaOrbit (q.stable_spec s').1, p.chainLengths_gammaOrbit (q.stable_spec s).1, ← q.chainLengths_gammaOrbit (q.stable_spec s').1, ← q.chainLengths_gammaOrbit (q.stable_spec s).1, gammaOrbit_smul (q.t t m)]⟩

theorem composeLeft (lv : PureShimura2.F.CanonicalHeights2) (coordForm : HasLocalProductExpansion.AnalyticFrameCoordinates) (exists_bezout_on_zero_locus : B.HasBoundedEqualityExpansion) (hProd5 : B.CutOutOrbitTransfer) (n1 : Siegel2.F.hNPos4) : HolomorphicCoordinateHeightComparison := fun D M Γ _ ar S V W o l => by
  let := arithmeticMulAction D.n
  obtain ⟨n, -⟩ := exists_bezout_on_zero_locus D Γ ar
  obtain ⟨-, -, -, hAuxBound, hAuxStep⟩ := n1 _ _ _ n
  obtain ⟨T, t1, t2⟩ := ar.2
  have v : Γ ≤ D.level2 1 := fun γ g => HasLocalProductExpansion.mem_level_one_of_isAut lv (ar.1 γ g)
  have hCosetRep : ∀ γ, IsAut2 D.L D.y₀ γ → ∃ t ∈ t1.toFinset, t⁻¹ * γ ∈ Γ := fun γ g => (t2 γ g).imp fun _ k => ⟨t1.mem_toFinset.2 k.1, k.2⟩
  obtain ⟨N, U, m1, -, hBound, -, hStep⟩ := exists_subgroup_normalized_le_inf_coset_reps (H := D.level2 1) (fun γ g => hCosetRep γ (HasLocalProductExpansion.isAut_unipotent_real lv g)) fun γ g => hCosetRep γ (HasLocalProductExpansion.isAut_unipotent_real lv g)
  have i : Index2 D.L D.y₀ N U.card := ⟨fun γ g => ar.1 γ (m1 g), U, le_rfl, fun γ g => hStep γ (HasLocalProductExpansion.mem_level_one_of_isAut lv g)⟩
  obtain ⟨P, -, p⟩ := exists_descent_data_of_normal_subgroup lv coordForm exists_bezout_on_zero_locus hProd5 i ⟨ar.1, _, le_rfl, hCosetRep⟩ m1 hBound
  obtain ⟨Q, -, q⟩ := exists_descent_data_of_normal_subgroup lv coordForm exists_bezout_on_zero_locus hProd5 i (Γ := D.level2 1) ⟨fun γ g => HasLocalProductExpansion.isAut_unipotent_real lv g, U, le_rfl, fun γ g =>
    (hStep γ (HasLocalProductExpansion.mem_level_one_of_isAut lv g)).imp fun _ k => ⟨k.1, v (m1 k.2)⟩⟩ (m1.trans v) hBound
  refine ⟨⟨o.1, Set.subset_inter o.2.1 (l.1.2.trans subset_gamma_orbit)⟩, fun Y ⟨a, b⟩ c => by_contra fun d => ?_⟩
  have := o.2.2 Y a ⟨c, d⟩ (b.trans Set.inter_subset_left)
  obtain ⟨Z, hTraceBounds, hTopGram, hZSpec⟩ := shift p q v a l.1.1 ((b.trans Set.inter_subset_right).trans fun _ ⟨γ, g, k⟩ =>
    ⟨γ, HasLocalProductExpansion.mem_level_one_of_isAut lv (((lv D M).1 γ).1 g).1, k⟩)
  have e : Subvariety2 D.L D.y₀ Γ = Siegel2.F.Subvariety2 D.X (HasLocalProductExpansion.adjugateTracePairing D Γ) := by
    unfold Subvariety2; rw [show Closed2 D.L D.y₀ Γ = _ from funext fun W => propext (coordForm D Γ v W)]; rfl
  have e' : dim D.L D.y₀ Γ = Siegel2.F.dim D.X (HasLocalProductExpansion.adjugateTracePairing D Γ) := by unfold dim chains2; rw [e]; rfl
  have p := (hAuxStep W (e ▸ o.1)).2 Y (e ▸ a) ⟨c, d⟩
  have q := Nat.sInf_le (s := {m | ∃ S, IsSpecialSet D.L D.y₀ Γ S ∧ Y ⊆ S ∧ dim D.L D.y₀ Γ S = m}) (m := dim D.L D.y₀ Γ S)
    ⟨Z, hTraceBounds, hTopGram, congrArg sSup hZSpec⟩
  obtain ⟨S', r1, r2, r⟩ := Nat.sInf_mem (s := {m | ∃ S, IsSpecialSet D.L D.y₀ Γ S ∧ W ⊆ S ∧ dim D.L D.y₀ Γ S = m}) ⟨_, S, l.1.1, l.1.2, rfl⟩
  have := hAuxBound _ _ (l.2 ⟨r1, r2⟩)
  rw [← e'] at p this
  unfold sectionMassDefect at *
  omega
end PureShimuraBounds2.FinitenessProof.ProjectiveModelDescent
