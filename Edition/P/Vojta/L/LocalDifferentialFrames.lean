/- Reading edition
Shows that differentials lying in the stalk span of chosen forms are closed under algebra
operations and, given normal crossing data, finds local functions whose differentials span
all stalk differentials near a closed point.
-/

module
public import P.Vojta.E.EffectiveSchemeHeightStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.V.SchemeSetting2

open AlgebraicGeometry SmoothProjModel

private theorem algebra_map_germ_eq_of_mem {X : Scheme.{0}} [IsIntegral X] {U : X.Opens} {x z : X}
    (hx : x ∈ U) (hz : z ∈ U) (s : Γ(X, U)) :
    algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ U x hx s) =
      algebraMap (X.presheaf.stalk z) X.functionField (X.presheaf.germ U z hz s) := by
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField,
    Scheme.algebraMap_germ_eq_germToFunctionField]

variable {k : Type} [Field k] {V : SmoothProjModel k}

private def inStalkSpan (x : V.X) {n : ℕ} (w : Fin n → Ω[V.K⁄k]) (ω : Ω[V.K⁄k]) : Prop :=
  ∃ c : Fin n → V.X.presheaf.stalk x, ω = ∑ i, algebraMap _ V.K (c i) • w i

private theorem inStalkSpan.zero14 {x : V.X} {n : ℕ} {w : Fin n → Ω[V.K⁄k]} :
    inStalkSpan x w 0 :=
  ⟨0, by simp⟩

private theorem inStalkSpan.add {x : V.X} {n : ℕ} {w : Fin n → Ω[V.K⁄k]} {ω₁ ω₂ : Ω[V.K⁄k]}
    (h₁ : inStalkSpan x w ω₁) (h₂ : inStalkSpan x w ω₂) : inStalkSpan x w (ω₁ + ω₂) := by
  obtain ⟨c₁, rfl⟩ := h₁
  obtain ⟨c₂, rfl⟩ := h₂
  exact ⟨c₁ + c₂, by simp [add_smul, Finset.sum_add_distrib]⟩

private theorem inStalkSpan.sub2 {x : V.X} {n : ℕ} {w : Fin n → Ω[V.K⁄k]} {ω₁ ω₂ : Ω[V.K⁄k]}
    (h₁ : inStalkSpan x w ω₁) (h₂ : inStalkSpan x w ω₂) : inStalkSpan x w (ω₁ - ω₂) := by
  obtain ⟨c₁, rfl⟩ := h₁
  obtain ⟨c₂, rfl⟩ := h₂
  exact ⟨c₁ - c₂, by simp [sub_smul, Finset.sum_sub_distrib]⟩

private theorem inStalkSpan.smul {x : V.X} {n : ℕ} {w : Fin n → Ω[V.K⁄k]} {ω : Ω[V.K⁄k]}
    (a : V.X.presheaf.stalk x) (h : inStalkSpan x w ω) :
    inStalkSpan x w (algebraMap _ V.K a • ω) := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨fun i => a * c i, by simp [Finset.smul_sum, mul_smul]⟩

private theorem inStalkSpan_D_of_adjoin {x : V.X} {n : ℕ} {w : Fin n → Ω[V.K⁄k]} {ι : Type}
    {g : ι → V.K} (hg : ∀ i, inStalkSpan x w (KaehlerDifferential.D k V.K (g i)))
    (hreg : ∀ p ∈ Algebra.adjoin k (Set.range g), IsRegularAt2 x p) {p : V.K}
    (hp : p ∈ Algebra.adjoin k (Set.range g)) :
    inStalkSpan x w (KaehlerDifferential.D k V.K p) := by
  induction hp using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact hg i
  | algebraMap r =>
    rw [Derivation.map_algebraMap]
    exact inStalkSpan.zero14
  | add y z _ _ ihy ihz =>
    rw [map_add]
    exact ihy.add ihz
  | mul y z hy hz ihy ihz =>
    obtain ⟨a, ha⟩ := hreg y hy
    obtain ⟨b, hb⟩ := hreg z hz
    have h := (ihz.smul a).add (ihy.smul b)
    rwa [ha, hb, ← Derivation.leibniz] at h

private theorem inStalkSpan_D_stalk {x : V.X} {b : Fin (V.M + 1)} (hxb : x ∈ (V.chart2 b).1)
    {n : ℕ} {w : Fin n → Ω[V.K⁄k]}
    (hg : ∀ i, inStalkSpan x w (KaehlerDifferential.D k V.K (V.coord i / V.coord b)))
    (a : V.X.presheaf.stalk x) :
    inStalkSpan x w (KaehlerDifferential.D k V.K (algebraMap _ V.K a)) := by
  have hU : IsAffineOpen (V.chart2 b).1 := (V.chart2 b).2
  have hadj : ∀ p ∈ Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b),
      IsRegularAt2 x p := fun p hp => (V.regularIff b p).2 hp x hxb
  have hDiffSection : ∀ r : Γ(V.X, (V.chart2 b).1), inStalkSpan x w (KaehlerDifferential.D k V.K
      (algebraMap _ V.K (V.X.presheaf.germ _ x hxb r))) := by
    intro r
    refine inStalkSpan_D_of_adjoin hg hadj ((V.regularIff b _).1 fun z hz => ?_)
    exact ⟨V.X.presheaf.germ _ z hz r, algebra_map_germ_eq_of_mem hz hxb r⟩
  let : Algebra Γ(V.X, (V.chart2 b).1) (V.X.presheaf.stalk x) :=
    (V.X.presheaf.germ _ x hxb).hom.toAlgebra
  have : IsLocalization.AtPrime (V.X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hxb⟩).asIdeal :=
    hU.isLocalization_stalk ⟨x, hxb⟩
  obtain ⟨⟨r, s⟩, hrs⟩ :=
    IsLocalization.mk'_surjective (hU.primeIdealOf ⟨x, hxb⟩).asIdeal.primeCompl a
  dsimp only at hrs
  have hspec := IsLocalization.mk'_spec (V.X.presheaf.stalk x) r s
  rw [hrs, RingHom.algebraMap_toAlgebra] at hspec
  obtain ⟨v, hvInv⟩ := (IsLocalization.map_units (V.X.presheaf.stalk x) s).exists_left_inv
  rw [RingHom.algebraMap_toAlgebra] at hvInv
  have hSpecImage := congrArg (algebraMap (V.X.presheaf.stalk x) V.K) hspec
  have hv' := congrArg (algebraMap (V.X.presheaf.stalk x) V.K) hvInv
  rw [map_mul] at hSpecImage hv'
  rw [map_one] at hv'
  have key : KaehlerDifferential.D k V.K (algebraMap _ V.K a) = algebraMap _ V.K v •
      (KaehlerDifferential.D k V.K (algebraMap _ V.K (V.X.presheaf.germ _ x hxb r)) -
        algebraMap _ V.K a • KaehlerDifferential.D k V.K
          (algebraMap _ V.K (V.X.presheaf.germ _ x hxb s))) := by
    rw [← hSpecImage, Derivation.leibniz, add_sub_cancel_left, smul_smul, hv', one_smul]
  rw [key]
  exact ((hDiffSection r).sub2 ((hDiffSection s).smul a)).smul v

private theorem exists_local_differential_frame [NumberField k] (regularParams : RegularParamsSpanDifferentials)
    (V : SmoothProjModel k) (D : V.X.IdealSheafData) (hD : IsStrictNormalCrossingsDivisor D) (x' : V.X)
    (hClosed4 : IsClosed ({x'} : Set V.X)) :
    ∃ (U : V.X.affineOpens) (f : Fin V.dim → Γ(V.X, U.1)) (J : Finset (Fin V.dim))
      (W : Set V.X), IsOpen W ∧ x' ∈ W ∧ W ⊆ U.1 ∧ D.ideal U = Ideal.span {∏ i ∈ J, f i} ∧
      ∀ (x : V.X) (hx : x ∈ U.1), x ∈ W → ∀ a : V.X.presheaf.stalk x,
        inStalkSpan x (fun i => KaehlerDifferential.D k V.K
          (algebraMap _ V.K (V.X.presheaf.germ U.1 x hx (f i))))
          (KaehlerDifferential.D k V.K (algebraMap _ V.K a)) := by
  obtain ⟨-, U, hy, n, f, J, hJSpec, hSmooth42⟩ := hD x'
  obtain ⟨rfl, hdiff⟩ := regularParams k V x' hClosed4 n _ hJSpec
  simp only [Fin.cast_eq_self] at hdiff
  obtain ⟨b, hb⟩ := V.covers2 x'
  have hreg : ∀ i, ∃ a : V.X.presheaf.stalk x', algebraMap _ V.K a = V.coord i / V.coord b :=
    fun i => (V.mem_chart_iff2 b x').1 hb i
  choose a ha using hreg
  choose e he using fun i => hdiff (a i)
  choose O hO s hs using fun i j => V.X.presheaf.exists_germ_eq (e i j)
  refine ⟨U, f, J, U.1 ∩ (V.chart2 b).1 ∩ ⋂ i, ⋂ j, (O i j : Set V.X), ?_,
    ⟨⟨hy, hb⟩, Set.mem_iInter₂.2 hO⟩, fun z hz => hz.1.1, hSmooth42, ?_⟩
  · exact (U.1.isOpen.inter (V.chart2 b).1.isOpen).inter
      (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => (O i j).isOpen)
  · intro x hxU hx a'
    have hxMemO : ∀ i j, x ∈ O i j := Set.mem_iInter₂.1 hx.2
    refine inStalkSpan_D_stalk hx.1.2 (fun i => ⟨fun j => V.X.presheaf.germ (O i j) x (hxMemO i j)
      (s i j), ?_⟩) a'
    rw [← ha i, he i]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hs i j, algebra_map_germ_eq_of_mem (hO i j) (hxMemO i j), algebra_map_germ_eq_of_mem hy hxU]

theorem exists_divisor_coordinates (hClosedPoint : ClosedPointSpecialization)
    (regularParams : RegularParamsSpanDifferentials) {k : Type} [Field k] [NumberField k]
    (V : SmoothProjModel k) (D : V.X.IdealSheafData) (hD : IsStrictNormalCrossingsDivisor D) :
    ∃ (t : ℕ) (u : Fin t → V.K), AdaptedDifferentialGenerators D u := by
  choose U f J W hOpen44 hxW hWU hSmooth42 hdiff using
    fun p : {x' : V.X // IsClosed ({x'} : Set V.X)} => exists_local_differential_frame regularParams V D hD p.1 p.2
  have hcomp : IsCompact (Set.univ : Set V.X) := by
    have : (Set.univ : Set V.X) = ⋃ b, ((V.chart2 b).1 : Set V.X) := by
      ext x
      simpa using V.covers2 x
    rw [this]
    exact isCompact_iUnion fun b => (V.chart2 b).2.isCompact
  have hcov : (Set.univ : Set V.X) ⊆ ⋃ p, W p := by
    intro x _
    obtain ⟨x', -, hxx', hClosed4⟩ := hClosedPoint k V x ⊤ (by simp)
    exact Set.mem_iUnion.2 ⟨⟨x', hClosed4⟩, hxx'.mem_open (hOpen44 _) (hxW _)⟩
  obtain ⟨T, hT⟩ := hcomp.elim_finite_subcover W hOpen44 hcov
  let F : T × Fin V.dim → V.K := fun q =>
    algebraMap _ V.K (V.X.presheaf.germ (U q.1.1).1 q.1.1.1 (hWU _ (hxW _)) (f q.1.1 q.2))
  refine ⟨Fintype.card (T × Fin V.dim), F ∘ (Fintype.equivFin _).symm, fun x => ?_⟩
  obtain ⟨p, hpT, hxp⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_univ x))
  refine ⟨fun i => V.X.presheaf.germ (U p).1 x (hWU p hxp) (f p i), J p, U p, hWU p hxp,
    ∏ i ∈ J p, f p i, hdiff p x (hWU p hxp) hxp, hSmooth42 p, ⟨1, by simp [map_prod]⟩,
    fun i _ => ⟨Fintype.equivFin _ (⟨p, hpT⟩, i), ?_⟩⟩
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  exact algebra_map_germ_eq_of_mem (X := V.X) _ _ _

end ArithmeticCore.V.SchemeSetting2
