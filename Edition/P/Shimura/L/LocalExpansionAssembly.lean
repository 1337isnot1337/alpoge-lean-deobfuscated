/- Reading edition
Combines finiteness, tensor and multiplicity hypotheses from the main bundle to establish
the packaged local product expansion statement.
-/

import P.Shimura.A.ArithmeticActionOnHermitianDomain
import P.Shimura.M.ModularActionOrbitBasics
import P.MixedShimura.P.ProjectiveClosedSetTransfer

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.HasLocalProductExpansion
open Matrix PureShimura2 Set MixedShimura2.ProjectiveTransfer
open MixedDatum hiding up
open Siegel2.F (coordForm)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem level2 {P Q : ℕ → Prop} (h : Siegel2.FrobeniusData P) (k : Siegel2.FrobeniusData Q) : Siegel2.FrobeniusData fun M => P M ∧ Q M :=
  let ⟨a, a0, h⟩ := h; let ⟨b, exists_injective_family_of_distinct_fibers, k⟩ := k
  ⟨a * b, mul_pos a0 exists_injective_family_of_distinct_fibers, fun M m d => ⟨h M m (dvd_of_mul_right_dvd d), k M m (dvd_of_mul_left_dvd d)⟩⟩
theorem intStep (n1 : Siegel2.F.hNPos4) (hNormBound35 : Siegel2.F.ApproximateQuadraticFormPrinciple) (hTransfer50 : Siegel2.F.QuotientByGroupTransfer) (tensor2 : Siegel2.F.ModelDimensionFormula) (tr : MixedShimura2.ProjectedTransportBound) (mu : MixedShimura2.ThetaModelExistence) : mixedShimuraReduction := by
  rintro - - l1 w0 emb hDecomp aut hPermExpansion grp coordinate_closed_implies_growth_closed hPrimeCase hSizeZero hModular5 mod alg ⟨S, zp⟩ n D μ₀ Γ p a
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := emb n D μ₀ p
  obtain ⟨M, M0, h⟩ := level2 (level2 (level2 (w0 g) (grp n D μ₀ p g r B 𝔲 e)) (level2 (coordinate_closed_implies_growth_closed g) (hPrimeCase g)))
    (level2 (level2 (level2 (hModular5 S g) (mod g)) (level2 (alg g) (zp g))) (mu g))
  have hThreeDvd := dvd_mul_right 3 M
  obtain ⟨⟨⟨w0, Γ₀, gp⟩, coordinate_closed_implies_growth_closed, hPrimeCase⟩, ⟨⟨hModular5, mod⟩, alg, zp⟩, mu⟩ := h _ (mul_pos three_pos M0) (dvd_mul_left M 3)
  obtain ⟨𝒟⟩ := mu r 𝔲 e.hyPolar.1
  have bs := ((S.C B.D).base _ (mul_pos three_pos M0) hThreeDvd).1
  have gen := (w0 r 𝔲 𝒟 hThreeDvd B _ _ _ bs).2
  replace coordinate_closed_implies_growth_closed := coordinate_closed_implies_growth_closed r 𝔲 𝒟 hThreeDvd B _ _ _ bs n D μ₀ e Γ₀ p gp
  replace hPrimeCase := hPrimeCase r 𝔲 𝒟 hThreeDvd B _ _ _ bs n D μ₀ e Γ₀ p gp
  obtain ⟨_, -, hModular5⟩ := hModular5 r 𝔲 𝒟 hThreeDvd B
  obtain ⟨⟨𝒯, hFamilySpec⟩, par⟩ := mod r 𝔲 𝒟 hThreeDvd B _ _ _ bs
  replace alg := alg r 𝔲 𝒟 hThreeDvd B _ _ _ bs
  replace zp := zp r 𝔲 𝒟 hThreeDvd B
  beta_reduce at coordinate_closed_implies_growth_closed hPrimeCase alg zp
  generalize stateAt 𝒟.θ ((S.C B.D).θ (3 * M)) = θ at gen coordinate_closed_implies_growth_closed hPrimeCase hModular5 hFamilySpec par alg zp
  clear w0 mod mu bs h
  obtain ⟨l1, hLocalAux⟩ := l1 g r B
  replace l1 := l1 𝔲 e.hyPolar.1
  obtain ⟨d1, d2, d3, hDecompRest⟩ := hDecomp n D μ₀ p g r B 𝔲 e
  have no := (tensor2 _ _ _ _ _ hFamilySpec).1
  have m : ∀ μ ∈ hermitianDomain2 D μ₀, e.σ μ ∈ B.X r := fun μ u => ((e.pt μ _).1 ⟨u, rfl⟩).1
  have hThetaEqvIff : ∀ μ ∈ hermitianDomain2 D μ₀, ∀ μ' ∈ hermitianDomain2 D μ₀, Siegel2.Orthogonal2 (θ (e.σ μ)) (θ (e.σ μ')) ↔ Eqv D Γ₀ μ μ' := fun μ u μ' v =>
    (par _ (m μ u) _ (m μ' v)).trans (gp.2.2 μ u μ' v).2
  have hDomainSpec : ∀ 𝓕, Siegel2.F.Closed2 (hermitianDomain2 D μ₀) 𝓕 (hermitianDomain2 D μ₀) := fun _ => ⟨∅, empty_subset _, by simp⟩
  have hl := fun W h => (((hPermExpansion _ D μ₀ p Γ₀ gp.1).1 W).1 h).2
  have cl : ∀ W, Siegel2.F.Closed2 (hermitianDomain2 D μ₀) (coordForm fun μ => θ (e.σ μ)) W → Siegel2.F.Closed2 (hermitianDomain2 D μ₀) (forms2 D μ₀ Γ₀) W := fun W c =>
    ((hPermExpansion _ D μ₀ p Γ₀ gp.1).1 W).2 ⟨coordinate_closed_implies_growth_closed W c, Subset.antisymm (fun y ⟨x, u, q⟩ =>
      have v := (hl _ (hDomainSpec _)).le ⟨x, closed_subset_ambient c u, q⟩
      (mem_closed_of_proportional c (closed_subset_ambient c u) v ((hThetaEqvIff _ (closed_subset_ambient c u) _ v).2 q)).2 u) fun x u => ⟨x, u, equiv_refl x⟩⟩
  have ul : ∀ {W Z}, W ⊆ hermitianDomain2 D μ₀ → Siegel2.F.Closed2 (B.X r) (coordForm θ) Z → (∀ x ∈ W, e.σ x ∈ Z) → up (B.X r) θ e.σ W ⊆ Z :=
    fun s c h T ⟨t, x, u, q⟩ => (mem_closed_of_proportional c (m x (s u)) t q).2 (h x u)
  have hUpMono : ∀ {W W'}, W ⊆ W' → up (B.X r) θ e.σ W ⊆ up (B.X r) θ e.σ W' := fun s T ⟨t, x, u, q⟩ => ⟨t, x, s u, q⟩
  have hUpEq : ∀ U, IsLieStableSubspace D U → ∀ μ ∈ domain2 D μ₀ U, up (B.X r) θ e.σ (domain2 D μ₀ U) = relfinrank_bounds_of_orbit_card (3 * M) (scheme_bound_of_auxiliary_inputs (e.hLabelCoord U) (e.σ μ)) := fun U u μ v => by
    obtain ⟨hPairs, hkAddTwo, hEqRest⟩ := d3 U u.1 μ v
    have c := (hModular5.sub _ ⟨_, _, hPairs, hkAddTwo u.2, rfl⟩).1.1
    refine Subset.antisymm (ul (fun _ x => x.1) c fun x t => mem_orbit_hull (hEqRest.ge ⟨x, t, rfl⟩)) fun T t => ?_
    obtain ⟨γ, b, δ, b', _, z, q⟩ := id t
    obtain ⟨x, y, rfl⟩ := hEqRest.le z
    exact ⟨closed_subset_ambient c t, x, y, (par _ (m x y.1) _ (closed_subset_ambient c t)).2 ⟨γ, b, δ, b', _, ((hLocalAux _ _).2 (l1 _ (m x y.1)).2.1).1, q⟩⟩
  have sU : ∀ U, IsLieStableSubspace D U → (domain2 D μ₀ U).Nonempty → SpecialSet2 (3 * M) 𝔲 (up (B.X r) θ e.σ (domain2 D μ₀ U)) := fun U u ⟨μ, v⟩ =>
    ⟨_, _, (d3 U u.1 μ v).1, (d3 U u.1 μ v).2.1 u.2, hUpEq U u μ v⟩
  have hTopLocusEqDomain : domain2 D μ₀ ⊤ = hermitianDomain2 D μ₀ := sep_eq_self_iff_mem_true.2 fun _ _ => PureShimura2.L.mem_span_iff_functionals.2 fun _ => trivial
  have hTop : IsLieStableSubspace D ⊤ := ⟨fun _ _ _ _ => trivial, le_top⟩
  have m0 : μ₀ ∈ domain2 D μ₀ ⊤ := hTopLocusEqDomain.ge (mem_connectedComponentIn p)
  have sY := hTopLocusEqDomain ▸ sU ⊤ hTop ⟨_, m0⟩
  have hSubSize := fun {W} c => closed_up_of_closed_image (hModular5.sub _ sY).1.1 (hPrimeCase W c)
  have mu := fun {W} c {x} => mem_up_iff m (hPrimeCase W c) (p := x)
  have hPreimageUpEq : ∀ W, Siegel2.F.Closed2 (hermitianDomain2 D μ₀) (forms2 D μ₀ Γ₀) W → {x ∈ hermitianDomain2 D μ₀ | e.σ x ∈ up (B.X r) θ e.σ W} = W := fun W c =>
    Set.ext fun x => ⟨fun h => (mu c h.1).1 h.2, fun h => ⟨closed_subset_ambient c h, (mu c (closed_subset_ambient c h)).2 h⟩⟩
  have := @left_independent_input_proof
  have : Countable (Siegel2.MatrixFamily (g + r) ℚ) := inferInstanceAs (Countable (_ → _ → ℚ))
  have : Countable (Siegel2.Lie (g + r)) := (Function.Surjective.countable (f := fun s : Finset (Siegel2.MatrixFamily (g + r) ℚ) =>
    LieSubalgebra.lieSpan ℚ _ (Submodule.span ℚ (s : Set (Siegel2.MatrixFamily (g + r) ℚ)))) fun U => (IsNoetherian.noetherian U.toSubmodule).imp
      fun s h => by simp only [h]; exact U.lieSpan_eq)
  obtain ⟨hBoundedPreds, -, hTrAux, hFourCoord⟩ := tr _ _ _ (forms2 D μ₀ Γ₀) (IsSpecialSet D μ₀ Γ₀) _ _ _ (up (B.X r) θ e.σ) no
    (Siegel4.FiniteIndexZilberPink.exists_local_minimal_denominator (SpecialSet2 := SpecialSet2 (3 * M) 𝔲) (fun V v 𝒵 => gen V 𝒵 v) ((countable_range fun l : B.L r => relfinrank_bounds_of_orbit_card (3 * M) {z | IsAdmissibleExtension l z}).mono (by
      rintro _ ⟨l, x, h, -, rfl⟩; exact ⟨l, congrArg _ (Set.ext ((hLocalAux l x).1 h).2).symm⟩)) (fun S h => (hModular5.sub S h).1) fun x u => ⟨_, hModular5.least x u⟩)
    ⟨⊤, hTop.1, le_top, ⟨_, m0⟩, by rw [hTopLocusEqDomain, hl _ (hDomainSpec _)]⟩
    (fun W W₁ => by ext T; simp only [MixedShimura2.ProjectiveTransfer.up, mem_union, mem_ofPred_eq, or_and_right, exists_or, and_or_left])
    (by simp [MixedShimura2.ProjectiveTransfer.up]) ⟨fun W c => ⟨hSubSize c, hUpMono (closed_subset_ambient c)⟩, fun W c W₁ c₁ e => by rw [← hPreimageUpEq W c, e, hPreimageUpEq W₁ c₁],
      fun W' c => ⟨_, cl _ (dropUnit m c.1), up_preimage_eq_of_subset m c.1 c.2⟩⟩
    (fun W W₁ c c₁ => by
      have := cl _ (dropUnit m (no.union _ _ (hSubSize c) (hSubSize c₁)))
      simp only [mem_union, and_or_left, ofPred_or] at this
      rwa [hPreimageUpEq W c, hPreimageUpEq W₁ c₁] at this)
    (by simpa using cl _ (dropUnit m no.empty)) fun Z => ⟨fun h => ⟨(hSizeZero _ D μ₀ p Γ₀ Z gp.1 h).1, by
      have c := closed_subset_ambient (hSizeZero _ D μ₀ p Γ₀ Z gp.1 h).1
      obtain ⟨U, u, u', t, rfl⟩ := h
      have s := sU U ⟨u, u'⟩ t
      rwa [Subset.antisymm (ul c (hModular5.sub _ s).1.1 fun x v => v.elim fun y q => ⟨m x (c v), y, q.1, (hThetaEqvIff _ q.1.1 _ (c v)).2 q.2⟩)
        (hUpMono fun x v => ⟨x, v, equiv_refl x⟩)]⟩, fun ⟨c, s⟩ => by
      obtain ⟨_, ⟨U, ⟨u, t, l⟩, rfl⟩, q⟩ := gen _ ((fun U => up (B.X r) θ e.σ (domain2 D μ₀ U)) ''
        {U | IsLieStableSubspace D U ∧ (domain2 D μ₀ U).Nonempty ∧ domain2 D μ₀ U ⊆ Z}) (hModular5.sub _ s).1 ((to_countable _).image _)
        (forall_mem_image.2 fun U u => (hModular5.sub _ (sU U u.1 u.2.1)).1.1) fun T ⟨t, x, v, q⟩ => by
          have w := l1 _ (m x (closed_subset_ambient c v))
          obtain ⟨U, u, u', k⟩ := hDecompRest _ x (closed_subset_ambient c v) w.1 le_sup_right
          have i := k.ge ⟨closed_subset_ambient c v, (((hLocalAux _ _).1 w.1).2 _).2 w.1⟩
          exact ⟨_, ⟨U, ⟨⟨u, u'⟩, ⟨x, i⟩, fun y z => (mu c z.1).1 ((hModular5.least _ (m x (closed_subset_ambient c v))).2 ⟨s, (mu c (closed_subset_ambient c v)).2 v⟩
            (mem_orbit_hull (k.le z).2))⟩, rfl⟩, t, x, i, q⟩
      exact ⟨U, u.1, u.2, t, Subset.antisymm (fun x v => (q ((mu c (closed_subset_ambient c v)).2 v)).2.imp fun y z => ⟨z.1, (hThetaEqvIff _ z.1.1 _ (closed_subset_ambient c v)).1 z.2⟩)
        fun x ⟨y, z, w⟩ => (hl _ c).le ⟨y, l z, w⟩⟩⟩
  refine fin aut hPermExpansion p n1 hNormBound35 hTransfer50 hSizeZero gp.1 a hBoundedPreds (fun V v 𝒵 hZSpec hZBound u => ?_) (hFourCoord fun V v _ => zp V v) ?_
  · obtain ⟨_, ⟨Z, z, rfl⟩, q⟩ := gen _ (up (B.X r) θ e.σ '' 𝒵) ⟨hSubSize v.1, v.2.1.elim fun x t => ⟨_, (mu v.1 (closed_subset_ambient v.1 t)).2 t⟩,
      fun Y Y' y y' s => (v.2.2 _ _ (cl _ (dropUnit m y)) (cl _ (dropUnit m y')) fun x t => (s ((mu v.1 (closed_subset_ambient v.1 t)).2 t)).imp
        (And.intro (closed_subset_ambient v.1 t)) (And.intro (closed_subset_ambient v.1 t))).imp (fun h => ul (closed_subset_ambient v.1) y fun x t => (h t).2)
        fun h => ul (closed_subset_ambient v.1) y' fun x t => (h t).2⟩ (hZSpec.image _) (forall_mem_image.2 fun Z z => hSubSize (hZBound Z z))
      fun T ⟨t, x, w, q⟩ => let ⟨Z, z, i⟩ := u w; ⟨_, ⟨Z, z, rfl⟩, t, x, i, q⟩
    exact ⟨Z, z, fun x t => (mu (hZBound Z z) (closed_subset_ambient v.1 t)).1 (q ((mu v.1 (closed_subset_ambient v.1 t)).2 t))⟩
  · have := (alg _ _ ((hLocalAux _ _).1 (d3 ⊤ hTop.1 _ m0).1).1 ((d3 ⊤ hTop.1 _ m0).2.1 le_top)).2
    rw [← hUpEq ⊤ hTop _ m0, hTopLocusEqDomain, d1, d2] at this
    rw [hTrAux, ← this, Nat.add_sub_cancel]
    exact ((n1 _ _ _ no).2.2.2.2 _ (hModular5.sub _ sY).1).1
theorem local_expansion_holds (a : OptimalSubvarietyInputs) : mixedShimuraReduction := intStep a.G.f.hNSucc a.G.f.hApproxQuadForm a.G.f.hFieldStep2 a.G.f.hFieldInput a.k.projTransport a.b.stabilizer2

end MixedShimura3.HasLocalProductExpansion
