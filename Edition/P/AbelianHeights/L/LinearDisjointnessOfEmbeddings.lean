/- Reading edition
Characterizes linear disjointness of embeddings by vanishing sums, shows stability under
composition, derives it from independence, and uses a shear homeomorphism in an assembly
proof.
-/

module
public import P.AbelianHeights.R.ReductionStepStatementsPart2

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2
open Filter Dual

variable {F E Ω Ω' : Type} [Field F] [Field E] [Field Ω] [Field Ω'] [Algebra AlgebraicNumbers3 F] [Algebra AlgebraicNumbers3 E]
  [Algebra AlgebraicNumbers3 Ω] [Algebra AlgebraicNumbers3 Ω']

private theorem linDisjoint_iff_sum_eq_zero {a : F →ₐ[AlgebraicNumbers3] Ω} {b : E →ₐ[AlgebraicNumbers3] Ω} : isLinearlyDisjoint a b ↔ ∀ (n : ℕ) (x : Fin n → F),
    LinearIndependent AlgebraicNumbers3 x → ∀ y : Fin n → E, ∑ i, b (y i) * a (x i) = 0 → ∀ i, y i = 0 :=
  forall₃_congr fun _ _ _ => letI := (b : E →+* Ω).toAlgebra; Fintype.linearIndependent_iff

private theorem linDisjoint_comp {F' E' : Type} [Field F'] [Field E'] [Algebra AlgebraicNumbers3 F'] [Algebra AlgebraicNumbers3 E']
    {a : F →ₐ[AlgebraicNumbers3] Ω} {b : E →ₐ[AlgebraicNumbers3] Ω} (h : isLinearlyDisjoint a b) (k : F' →ₐ[AlgebraicNumbers3] F) (k' : E' →ₐ[AlgebraicNumbers3] E) :
    isLinearlyDisjoint (a.comp k) (b.comp k') := by
  refine linDisjoint_iff_sum_eq_zero.2 fun n x hx y e i => ?_
  have := linDisjoint_iff_sum_eq_zero.1 h n (k ∘ x) (hx.map' k.toLinearMap (LinearMap.ker_eq_bot.2 k.injective)) (k' ∘ y)
    (by simpa using e) i
  simpa using this

private theorem linDisjoint_of_comp {a : F →ₐ[AlgebraicNumbers3] Ω} {b : E →ₐ[AlgebraicNumbers3] Ω} (l : Ω →ₐ[AlgebraicNumbers3] Ω')
    (h : isLinearlyDisjoint (l.comp a) (l.comp b)) : isLinearlyDisjoint a b :=
  linDisjoint_iff_sum_eq_zero.2 fun n x hx y e => linDisjoint_iff_sum_eq_zero.1 h n x hx y (by simpa using congrArg l e)

private theorem linDisjoint_of_independence [Algebra AlgebraicNumbers3 ℂ] {ev : Bool → E →ₐ[AlgebraicNumbers3] ℂ}
    (h : AreLinearlyDisjointEmbeddings (E := fun _ => E) ev) : isLinearlyDisjoint (ev false) (ev true) := by
  refine linDisjoint_iff_sum_eq_zero.2 fun n x hx y e i => ?_
  have mem : ∀ c, ev true c ∈ IntermediateField.adjoin AlgebraicNumbers3 (⋃ (j' : Bool) (_ : j' ≠ false), Set.range (ev j')) :=
    fun c => IntermediateField.subset_adjoin _ _ (Set.mem_iUnion₂.2 ⟨true, by decide, c, rfl⟩)
  have h0 := Fintype.linearIndependent_iff.1 (h false n x hx) (fun i => ⟨ev true (y i), mem _⟩)
    (by simpa [Algebra.smul_def] using e) i
  have h1 : ev true (y i) = 0 := congrArg Subtype.val h0
  simpa using h1

private theorem algHom_eq_of_comp_eq {K L : Type} [Field K] [Field L] [Algebra K L] {a : K →+* AlgebraicNumbers3} {ψ : L →+* F}
    (h : IsScalarExtensionCompositum a ψ) {b c : F →ₐ[AlgebraicNumbers3] Ω} (e : (b : F →+* Ω).comp ψ = (c : F →+* Ω).comp ψ) : b = c := by
  refine AlgHom.coe_ringHom_injective (RingHom.eq_of_eqOn_of_field_closure_eq_top h.2.2 ?_)
  rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
  · exact (b.commutes x).trans (c.commutes x).symm
  · exact RingHom.congr_fun e x

private theorem adjoin_preimage_eq_top2 [Algebra AlgebraicNumbers3 ℂ] (S : Set ℂ) :
    IntermediateField.adjoin AlgebraicNumbers3 (((↑) : IntermediateField.adjoin AlgebraicNumbers3 S → ℂ) ⁻¹' S) = ⊤ := by
  apply IntermediateField.lift_injective (IntermediateField.adjoin AlgebraicNumbers3 S)
  have hImageEq : ((↑) : IntermediateField.adjoin AlgebraicNumbers3 S → ℂ) '' (((↑) : IntermediateField.adjoin AlgebraicNumbers3 S → ℂ) ⁻¹' S) =
      S := by
    ext c
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      exact hφ
    · intro hc
      exact ⟨⟨c, IntermediateField.subset_adjoin _ _ hc⟩, hc, rfl⟩
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, hImageEq]

private def shearHomeomorph (g : ℕ) : (Bool → Fin g → ℂ) ≃ₜ (Bool → Fin g → ℂ) where
  toFun v b := bif b then v true else v false + v true
  invFun v b := bif b then v true else v false - v true
  left_inv v := funext fun b => by cases b <;> simp
  right_inv v := funext fun b => by cases b <;> simp
  continuous_toFun := continuous_pi fun b => by
    cases b
    · exact (continuous_apply false).add (continuous_apply true)
    · exact continuous_apply true
  continuous_invFun := continuous_pi fun b => by
    cases b
    · exact (continuous_apply false).sub (continuous_apply true)
    · exact continuous_apply true

attribute [local irreducible] RepresentsGenericPoint AbelianVariety2.pointsMap2 in
public theorem linear_disjointness_holds : ProductFormPointsStep := by
  intro hF hPBound hPL hFieldAux _ g M hM τ hEven hAlg E _ _ x hx K F _ _ _ _ A a u ψ j hg hB
  have hFProp := hF.dual_height_base
  obtain ⟨hGeneric, hGDivE⟩ := hF.generic2 g M hM τ hEven hAlg E x hx
  haveI : Countable E := hGeneric
  haveI : Countable F := Function.Injective.countable (j : F →+* E).injective
  have hClosure := hB.closure
  have up : ∀ {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers3 Ω] (b : F →ₐ[AlgebraicNumbers3] Ω),
      ((b : F →+* Ω).comp ψ).comp (algebraMap K _) = (algebraMap AlgebraicNumbers3 Ω).comp a := fun b => by
    rw [RingHom.comp_assoc, hClosure.1, ← RingHom.comp_assoc, b.comp_algebraMap]
  have base : ∀ {Ω Ω' : Type} [Field Ω] [Algebra AlgebraicNumbers3 Ω] [Field Ω'] [Algebra AlgebraicNumbers3 Ω'] (l : Ω →ₐ[AlgebraicNumbers3] Ω'),
      (l : Ω →+* Ω').comp ((algebraMap AlgebraicNumbers3 Ω).comp a) = (algebraMap AlgebraicNumbers3 Ω').comp a := fun l => by
    rw [← RingHom.comp_assoc, l.comp_algebraMap]
  choose pt hMem134 uniq using fun (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers3 Ω] (b : F →ₐ[AlgebraicNumbers3] Ω) => (hPL K Ω A _).1 _ (up b)
  have map : ∀ {Ω Ω' : Type} [Field Ω] [Algebra AlgebraicNumbers3 Ω] [Field Ω'] [Algebra AlgebraicNumbers3 Ω'] (l : Ω →ₐ[AlgebraicNumbers3] Ω')
      (b : F →ₐ[AlgebraicNumbers3] Ω), A.pointsMap2 (l : Ω →+* Ω') (base l) (pt Ω b) = pt Ω' (l.comp b) := fun l b =>
    uniq _ _ _ (((hPL K _ A _).2.2.2 _ _ _ (base l)).2 _ _ (hMem134 _ b))
  have inj : ∀ {Ω Ω' : Type} [Field Ω] [Algebra AlgebraicNumbers3 Ω] [Field Ω'] [Algebra AlgebraicNumbers3 Ω'] (l : Ω →ₐ[AlgebraicNumbers3] Ω'),
      Function.Injective (A.pointsMap2 (l : Ω →+* Ω') (base l)) := fun l => ((hPL K _ A _).2.2.2 _ _ _ (base l)).1
  have hPointInjective2 : ∀ {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers3 Ω] (b c : F →ₐ[AlgebraicNumbers3] Ω), pt Ω b = pt Ω c → b = c :=
    fun b c e => algHom_eq_of_comp_eq hClosure (((hPL K _ A _).2.1 _ _ (hMem134 _ c)).2 _ (by have := hMem134 _ b; rwa [e] at this))
  have val : ∀ z (ev : E →ₐ[AlgebraicNumbers3] ℂ), IsScaledThetaEvaluation τ x z ev → u z = pt ℂ (ev.comp j) := fun z ev hWitness =>
    uniq _ _ _ (hB.point z ev hWitness)
  have hFixed : ∀ (σ : ℂ ≃ₐ[AlgebraicNumbers3] ℂ) (b : F →ₐ[AlgebraicNumbers3] ℂ), (∀ y, σ (b y) = b y) →
      A.pointsMap2 ((σ : ℂ →ₐ[AlgebraicNumbers3] ℂ) : ℂ →+* ℂ) (base (σ : ℂ →ₐ[AlgebraicNumbers3] ℂ)) (pt ℂ b) = pt ℂ b := fun σ b h => by
    rw [map, show (σ : ℂ →ₐ[AlgebraicNumbers3] ℂ).comp b = b from AlgHom.ext h]
  have hSigmaAction5 : ∀ (σ : ℂ ≃ₐ[AlgebraicNumbers3] ℂ) (b : F →ₐ[AlgebraicNumbers3] ℂ),
      A.pointsMap2 ((σ : ℂ →ₐ[AlgebraicNumbers3] ℂ) : ℂ →+* ℂ) (base (σ : ℂ →ₐ[AlgebraicNumbers3] ℂ)) (pt ℂ b) = pt ℂ b →
        ∀ y, σ (b y) = b y := fun σ b h y => by
    rw [map] at h
    exact DFunLike.congr_fun (hPointInjective2 _ _ h) y
  have hEventuallyEv : ∀ᶠ z in residual (Fin g → ℂ), ∃ ev : E →ₐ[AlgebraicNumbers3] ℂ, IsScaledThetaEvaluation τ x z ev := by
    rw [← (Homeomorph.funUnique Unit (Fin g → ℂ)).residual_map_eq]
    exact Filter.eventually_map.2 ((hGDivE Unit).mono fun z ⟨ev, hWitness, _⟩ => ⟨ev (), hWitness ()⟩)
  refine ⟨?_, ?_⟩
  ·
    have hEventuallyPair : ∀ᶠ z in residual (Bool → Fin g → ℂ), ∃ ev : Bool → E →ₐ[AlgebraicNumbers3] ℂ,
        (∀ b, IsScaledThetaEvaluation τ x (shearHomeomorph g z b) (ev b)) ∧ AreLinearlyDisjointEmbeddings (E := fun _ => E) ev := by
      have h := hGDivE Bool
      rw [← (shearHomeomorph g).residual_map_eq] at h
      exact Filter.eventually_map.1 h
    obtain ⟨z, ⟨ev, hWitness, hi⟩, ⟨hvFalse, hv', hi'⟩⟩ := (dense_of_mem_residual ((hGDivE Bool).and hEventuallyPair)).nonempty
    have hEvTrue : hvFalse true = ev true :=
      (hF.dual_joint_package g M hM τ hEven hAlg E x hx (z true) (ev true) (hWitness true)).1 _ (hv' true)
    set e₁ : F →ₐ[AlgebraicNumbers3] ℂ := (ev false).comp j
    set e₂ : F →ₐ[AlgebraicNumbers3] ℂ := (ev true).comp j
    set e₃ : F →ₐ[AlgebraicNumbers3] ℂ := (hvFalse false).comp j
    have d₁₂ : isLinearlyDisjoint e₁ e₂ := linDisjoint_comp (linDisjoint_of_independence hi) j j
    have d₃₂ : isLinearlyDisjoint e₃ e₂ := by
      have := linDisjoint_comp (linDisjoint_of_independence hi') j j
      rwa [hEvTrue] at this
    have u₁ : u (z false) = pt ℂ e₁ := val _ _ (hWitness false)
    have hUPoint : u (z true) = pt ℂ e₂ := val _ _ (hWitness true)
    have u₃ : u (z false + z true) = pt ℂ e₃ := val _ _ (hv' false)
    set S : Set ℂ := Set.range e₁ ∪ Set.range e₂
    set Φ : IntermediateField AlgebraicNumbers3 ℂ := IntermediateField.adjoin AlgebraicNumbers3 S
    have m₁ : ∀ y, e₁ y ∈ Φ := fun y => IntermediateField.subset_adjoin _ _ (Or.inl ⟨y, rfl⟩)
    have m₂ : ∀ y, e₂ y ∈ Φ := fun y => IntermediateField.subset_adjoin _ _ (Or.inr ⟨y, rfl⟩)
    haveI : Countable Φ := by
      haveI : Countable AlgebraicNumbers3 := Cardinal.mk_le_aleph0_iff.1
        ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ AlgebraicNumbers3).trans (sup_le Cardinal.mk_le_aleph0 le_rfl))
      haveI : Countable S := ((Set.countable_range e₁).union (Set.countable_range e₂)).to_subtype
      exact Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le AlgebraicNumbers3 S).trans
        (sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
    have m₃ : ∀ y, e₃ y ∈ Φ := fun y => by
      obtain ⟨φ, hφ⟩ := (hFProp Φ Φ.val).1 (e₃ y) fun σ hσ => by
        have f₁ := hFixed σ e₁ fun y => hσ ⟨_, m₁ y⟩
        have f₂ := hFixed σ e₂ fun y => hσ ⟨_, m₂ y⟩
        rw [← u₁] at f₁
        rw [← hUPoint] at f₂
        have f₃ : A.pointsMap2 ((σ : ℂ →ₐ[AlgebraicNumbers3] ℂ) : ℂ →+* ℂ) (base (σ : ℂ →ₐ[AlgebraicNumbers3] ℂ)) (pt ℂ e₃) = pt ℂ e₃ := by
          rw [← u₃, map_add, map_add, f₁, f₂]
        exact hSigmaAction5 σ e₃ f₃ y
      rw [← hφ]
      exact φ.2
    let i₁ : F →ₐ[AlgebraicNumbers3] Φ := e₁.codRestrict Φ.toSubalgebra m₁
    let i₂ : F →ₐ[AlgebraicNumbers3] Φ := e₂.codRestrict Φ.toSubalgebra m₂
    let μ : F →ₐ[AlgebraicNumbers3] Φ := e₃.codRestrict Φ.toSubalgebra m₃
    have c₁ : Φ.val.comp i₁ = e₁ := AlgHom.ext fun _ => rfl
    have c₂ : Φ.val.comp i₂ = e₂ := AlgHom.ext fun _ => rfl
    have c₃ : Φ.val.comp μ = e₃ := AlgHom.ext fun _ => rfl
    have top : IntermediateField.adjoin AlgebraicNumbers3 (Set.range i₁ ∪ Set.range i₂) = ⊤ := by
      refine eq_top_iff.2 ((adjoin_preimage_eq_top2 S).symm.le.trans (IntermediateField.adjoin.mono _ _ _ ?_))
      rintro φ (⟨y, hy⟩ | ⟨y, hy⟩)
      · exact Or.inl ⟨y, Subtype.ext hy⟩
      · exact Or.inr ⟨y, Subtype.ext hy⟩
    have hDisjoint12 : isLinearlyDisjoint i₁ i₂ := linDisjoint_of_comp Φ.val (by rw [c₁, c₂]; exact d₁₂)
    have hRel12 : isCompositumPair i₁ i₂ := (((hPBound F F).2 Φ i₁ i₂).2.1).2 ⟨hDisjoint12, top⟩
    have hDisjointMu : isLinearlyDisjoint μ i₂ := linDisjoint_of_comp Φ.val (by rw [c₃, c₂]; exact d₃₂)
    have hsum : pt Φ i₁ + pt Φ i₂ = pt Φ μ := inj Φ.val (by
      rw [map_add, map, map, map, c₁, c₂, c₃, ← u₁, ← hUPoint, ← u₃, map_add])
    obtain ⟨Ψ, _, _, k₁, k₂, φ', x', hk, hsr⟩ := hFieldAux g M hM τ hEven hAlg E x hx hg
    obtain ⟨b⟩ := hB.back
    have hDisjointK : isLinearlyDisjoint k₁ k₂ := ((((hPBound E E).2 Ψ k₁ k₂).2.1).1 hk).1
    obtain ⟨l, -, -⟩ := ((hPBound E E).2 Φ (i₁.comp b) (i₂.comp b)).2.2 Ψ k₁ k₂ hk (linDisjoint_comp hDisjoint12 b b)
    obtain ⟨l', -, -⟩ := ((hPBound F F).2 Ψ (k₁.comp j) (k₂.comp j)).2.2 Φ i₁ i₂ hRel12 (linDisjoint_comp hDisjointK j j)
    refine ⟨Φ, inferInstance, inferInstance, i₁, i₂, μ, pt Φ i₁, pt Φ i₂, l φ', l ∘ x', hRel12, hDisjointMu, hMem134 Φ i₁,
      hMem134 Φ i₂, ?_, hF.dual_points_triple Ψ Φ l l' (g + g) φ' x' hsr⟩
    rw [hsum]
    exact hMem134 Φ μ
  ·
    have hResidualEval : ∀ᶠ z in residual (Fin g → ℂ), ∃ ev : E →ₐ[AlgebraicNumbers3] ℂ, IsScaledThetaEvaluation τ x (-z) ev := by
      have h := hEventuallyEv
      rw [← (Homeomorph.neg (Fin g → ℂ)).residual_map_eq] at h
      exact (Filter.eventually_map.1 h).mono fun z hz => hz
    obtain ⟨z, ⟨hEval1, hv₁⟩, ⟨hEval2, hv₂⟩⟩ := (dense_of_mem_residual (hEventuallyEv.and hResidualEval)).nonempty
    set e : F →ₐ[AlgebraicNumbers3] ℂ := hEval1.comp j
    set e' : F →ₐ[AlgebraicNumbers3] ℂ := hEval2.comp j
    have hu₁ : u z = pt ℂ e := val _ _ hv₁
    have hu₂ : u (-z) = pt ℂ e' := val _ _ hv₂
    have hinj : Function.Injective e := (e : F →+* ℂ).injective
    have hrange : ∀ y, e' y ∈ e.range := fun y => (AlgHom.mem_range e).2 ((hFProp F e).1 (e' y) fun σ hσ => by
      have h1 := hFixed σ e hσ
      rw [← hu₁] at h1
      have h2 : A.pointsMap2 ((σ : ℂ →ₐ[AlgebraicNumbers3] ℂ) : ℂ →+* ℂ) (base (σ : ℂ →ₐ[AlgebraicNumbers3] ℂ)) (pt ℂ e') = pt ℂ e' := by
        rw [← hu₂, map_neg, map_neg, h1]
      exact hSigmaAction5 σ e' h2 y)
    let ι : F →ₐ[AlgebraicNumbers3] F := (AlgEquiv.ofInjective e hinj).symm.toAlgHom.comp (e'.codRestrict e.range hrange)
    have hι : e.comp ι = e' := AlgHom.ext fun y => by
      rw [AlgHom.comp_apply, ← AlgEquiv.ofInjective_apply e hinj (ι y)]
      show ((AlgEquiv.ofInjective e hinj) ((AlgEquiv.ofInjective e hinj).symm ⟨e' y, hrange y⟩) : ℂ) = e' y
      rw [AlgEquiv.apply_symm_apply]
    have hneg : pt F ι = -pt F (AlgHom.id AlgebraicNumbers3 F) := inj e (by
      rw [map, map_neg, map, hι, AlgHom.comp_id, ← hu₁, ← hu₂, map_neg])
    refine ⟨ι, pt F (AlgHom.id AlgebraicNumbers3 F), hMem134 F (AlgHom.id AlgebraicNumbers3 F), ?_⟩
    rw [← hneg]
    exact hMem134 F ι

end ArithmeticCore.AbelianHeights2.Semistable2
