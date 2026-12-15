/- Reading edition
Derives from the base projective geometry inputs that each parameter point has an open
neighborhood with homeomorphisms to the reference fiber, the identity at the base point,
carrying compatible local chart data.
-/

import P.Varieties.C.CyclicCoverAndDeformationFramework
import P.Varieties.P.ProjectorEmbeddingStability
set_option autoImplicit false
noncomputable section
open MvPolynomial Filter Topology Set
open Matrix hiding vec
open scoped ContDiff ComplexOrder
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel
namespace ProjectiveVarieties2.OperatorModel

open FamilyProjectorStability in
theorem local_fiber_trivialization_of_inputs : CoreAnalyticInputs → localFamilyTrivializationExists := by
  intro o n N k d a b J _ U G Z ε hEps pj s hs
  have fl := o.twistOp
  have ge := o.modelExists2
  have gc := o.commutatorTerm
  have hFact := o.HolomorphicImplicitFunction
  have nb := o.localMatchingHolds
  classical
  have key := family_local_lift_data fl ge gc hFact hEps pj hs
  have hNhds := hEps.isOpen.mem_nhds hs
  obtain ⟨δ, δ0, ev⟩ := nb (Fin N → Fin N → ℂ) (E k) (fun t => range (ε t)) (TangentOrthogonalCondition (G s)) s
    (isCompact_range (pj s hs).lines.1.continuous) (fun A hA h => by
      filter_upwards [hNhds, closed2 hEps hs A hA fun x m => h ((pj s hs).lines.2.ge ⟨x, m, rfl⟩)] with t hMem129 ht z m
      obtain ⟨x, m', rfl⟩ := (pj t hMem129).lines.2.le m
      exact ht x m') (by rintro _ ⟨x, rfl⟩; exact (key x).1)
  choose D O c₀ c φ P h1 h2 h3 h4 h5 hFormBound5 h7 using fun x => (key x).2 δ δ0
  have hChartMem : ∀ x₀ x t, x ∈ (c₀ x₀).source → (c₀ x₀ x, t) ∈ D x₀ →
      ∀ᶠ q : E k × (Z s).M in 𝓝 (t, x), q.2 ∈ (c₀ x₀).source ∧ (c₀ x₀ q.2, q.1) ∈ D x₀ := fun x₀ x t m m' =>
    (continuousAt_snd.eventually ((c₀ x₀).open_source.eventually_mem m)).and
      (((((c₀ x₀).continuousAt m).comp_of_eq (continuousAt_snd (p := (t, x))) rfl).prodMk continuousAt_fst).eventually
        ((h1 x₀).eventually_mem m'))
  obtain ⟨W, hW, hWOpen, hsMem⟩ := mem_nhds_iff.1 (ev.and (((isCompact_univ (X := (Z s).M)).eventually_forall_of_forall_eventually
    (P := fun t x => ∃ x₀, x ∈ (c₀ x₀).source ∧ (c₀ x₀ x, t) ∈ D x₀)
      fun x _ => (hChartMem x x s (h2 x) (h3 x)).mono fun _ m => ⟨x, m⟩).and hNhds))
  choose e he using fun t : W => FamilyProjectorStability.exists_equiv_of_bijective_rel _ (FamilyProjectorStability.pull (pj t (hW t.2).2.2).lines.1.injective (hW t.2).1.1)
    (FamilyProjectorStability.pull (ρ := fun z x => dist (α := Fin N → Fin N → ℂ) x z < δ ∧ TangentOrthogonalCondition (G s) x z) (pj s hs).lines.1.injective (hW t.2).1.2)
  have heCont : ∀ t, Continuous (e t) := fun t => continuous_iff_continuousAt.2 fun x => by
    obtain ⟨x₀, m, m'⟩ := (hW t.2).2.1 x trivial
    obtain ⟨ht, q, -⟩ := h7 x₀ _ _ m'
    have c1 : ContinuousAt (fun x => φ x₀ (c₀ x₀ x, t.1)) x := ((hFormBound5 x₀).continuousOn.continuousAt ((h1 x₀).mem_nhds m')).comp
      (f := fun x => (c₀ x₀ x, t.1)) (((c₀ x₀).continuousAt m).prodMk continuousAt_const)
    refine (((c x₀ t ht).continuousAt_symm q.2.1).comp (f := fun x => φ x₀ (c₀ x₀ x, t.1)) c1).congr
      (((Continuous.prodMk_right t.1).continuousAt.eventually (hChartMem x₀ x t m m')).mono fun x' r => ?_)
    obtain ⟨_, -, q, -⟩ := h7 x₀ _ _ r.2
    exact (he t _ _ q).symm.trans (congrArg (e t) ((c₀ x₀).left_inv r.1))
  have hHomeoRefl : (heCont ⟨s, hsMem⟩).homeoOfEquivCompactToT2 = Homeomorph.refl _ := by
    refine Homeomorph.ext fun x => he ⟨s, hsMem⟩ x x ⟨(dist_self (α := Fin N → Fin N → ℂ) (ε s x)).trans_lt δ0, ?_⟩
    obtain ⟨z, m, r⟩ := (pj s hs).lines.2.le ⟨x, rfl⟩
    show TangentOrthogonalCondition (G s) (ε s x) (ε s x)
    rw [← r]
    refine (tangentOrth_iff (pj s hs).form m.1 m.1).2 fun w _ => ?_
    have := gram_self_ne_zero4 m.1
    rw [fubiniStudyForm]
    field_simp
    ring
  refine ⟨W, hsMem, hWOpen, fun t m => (hW m).2.2, fun t => (heCont t).homeoOfEquivCompactToT2, hHomeoRefl, fun x t hx => ?_⟩
  obtain ⟨x₀, m, m'⟩ := (hW hx).2.1 x trivial
  refine ⟨D x₀ ∩ univ ×ˢ W, c₀ x₀, fun t => if h : t.1 ∈ O x₀ then c x₀ t h else chartAt (E n) (e t x), φ x₀, P x₀,
    ⟨(h1 x₀).inter (isOpen_univ.prod hWOpen), fun q r => (h7 x₀ _ _ r.1).elim fun _ v => ⟨v.1.1, r.2.2⟩, h4 x₀, fun t => ?_,
      (hFormBound5 x₀).mono inter_subset_left, fun q r => (h7 x₀ _ _ r.1).elim fun _ v => v.1.2.2.1,
      fun q r => (h7 x₀ _ _ r.1).elim fun _ v => v.1.2.2.2, fun t y r => ?_⟩, m, m', trivial, hx⟩
  · split_ifs with h
    exacts [h5 x₀ t h, (Z t).holomorphic _]
  · obtain ⟨ht, hMemSource, hEqOn, hBound⟩ := h7 x₀ _ _ r.1
    have q : (heCont t).homeoOfEquivCompactToT2 ((c₀ x₀).symm y) = _ := he t _ _ hEqOn
    simp only [dif_pos ht, q]
    exact ⟨(c x₀ t ht).right_inv hMemSource.2.1, hBound⟩

end ProjectiveVarieties2.OperatorModel
