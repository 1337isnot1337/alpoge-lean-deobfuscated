/- Reading edition
Shows that along a family trivialization the point lands in the cone with matching
projective class, and that the trace pairing between frames at the base and nearby
parameters stays nonzero.
-/

import P.Varieties.P.ProjectiveVarietyDeformationFramework
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter Topology SmoothHypersurfaces2
open Matrix hiding vec
namespace ProjectiveVarieties2.OperatorModel.TraceNonvanishingFamily
variable {n N N' k r : ℕ} {J : Type}

theorem point2 {G : E k → J → ComplexPolynomial N'} {O : Set (E k)} {Z : E k → KahlerManifold n} {ε : ∀ t, (Z t).M → SquareMatrix N'} {s : E k}
    {Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M} {A c₀ c φ Q} (m : FamilyTrivialization G O Z ε s Φ A c₀ c φ Q) (t : O) {x : (Z s).M}
    (hx : x ∈ c₀.source) (h : (c₀ x, t.1) ∈ A) :
    Q (φ (c₀ x, t), t) ∈ vanishingLocus2 (G t) ∧ ε t (Φ t x) = projectorMatrix (Q (φ (c₀ x, t), t)) := by
  obtain ⟨e, p, -⟩ := m.eq t _ h
  rw [c₀.left_inv hx] at e p
  obtain ⟨-, a, b, -⟩ := p.2.self_of_nhds
  rw [(c t).left_inv p.1, e] at b
  rw [e] at a
  exact ⟨a, b.symm⟩

theorem eventually_trace_ne_zero {G : E k → J → ComplexPolynomial N'} {O : Set (E k)} {Z : E k → KahlerManifold n} {ε : ∀ t, (Z t).M → SquareMatrix N'} {s : E k}
    {Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M} (hs : s ∈ O) (hΦ : Φ ⟨s, hs⟩ = Homeomorph.refl _)
    (mv : ∀ x, ∃ A c₀ c φ Q, FamilyTrivialization G O Z ε s Φ A c₀ c φ Q ∧ x ∈ c₀.source ∧ (c₀ x, s) ∈ A)
    (e : ∀ t, Fin r → (Z t).M → SquareMatrix N) (tr : ∀ a b : E N, pairing2 a b ≠ 0 → trace (projectorMatrix a * projectorMatrix b) ≠ 0)
    (H : ∀ x ∈ vanishingLocus2 (G s), ∃ T : Fin r → E N' × E k → E N,
      (∀ i, ContinuousAt (T i) (x, s) ∧ pairing2 (T i (x, s)) (T i (x, s)) ≠ 0) ∧ ∀ᶠ q in 𝓝 (x, s), q.2 ∈ O →
        q.1 ∈ vanishingLocus2 (G q.2) → ∀ z i, ε q.2 z = projectorMatrix q.1 → e q.2 i z = projectorMatrix (T i q)) :
    ∀ᶠ t in 𝓝 s, ∀ (ht : t ∈ O) i x, trace (e s i x * e t i (Φ ⟨t, ht⟩ x)) ≠ 0 := by
  refine ((isCompact_univ (X := (Z s).M)).eventually_forall_of_forall_eventually (x₀ := s)
    (P := fun t x => ∀ (ht : t ∈ O) i, trace (e s i x * e t i (Φ ⟨t, ht⟩ x)) ≠ 0) fun x _ => ?_).mono
      fun t h ht i x => h x trivial ht i
  obtain ⟨A, c₀, c, φ, Q, m, hx, hA⟩ := mv x
  obtain ⟨T, hT, ev⟩ := H _ (point2 m ⟨s, hs⟩ hx hA).1
  have hPhiCont : ContinuousAt φ (c₀ x, s) := m.smooth.continuousOn.continuousAt (m.isOpen.mem_nhds hA)
  have hQCont : ContinuousAt Q (φ (c₀ x, s), s) := (m.eq ⟨s, hs⟩ _ hA).2.2.2.1.continuousAt
  have hTendstoQ : Tendsto (fun q : E n × E k => (Q (φ q, q.2), q.2)) (𝓝 (c₀ x, s)) (𝓝 (Q (φ (c₀ x, s), s), s)) :=
    (hQCont.tendsto.comp (hPhiCont.tendsto.prodMk_nhds continuousAt_snd.tendsto)).prodMk_nhds continuousAt_snd.tendsto
  have hTendstoC0 : Tendsto (fun z : E k × (Z s).M => c₀ z.2) (𝓝 (s, x)) (𝓝 (c₀ x)) :=
    (c₀.continuousAt hx).tendsto.comp continuousAt_snd.tendsto
  have hTendstoPair : Tendsto (fun z : E k × (Z s).M => (c₀ z.2, z.1)) (𝓝 (s, x)) (𝓝 (c₀ x, s)) :=
    hTendstoC0.prodMk_nhds continuousAt_fst.tendsto
  have hTendstoPairS : Tendsto (fun z : E k × (Z s).M => (c₀ z.2, s)) (𝓝 (s, x)) (𝓝 (c₀ x, s)) :=
    hTendstoC0.prodMk_nhds tendsto_const_nhds
  have ci : Continuous fun q : E N × E N => pairing2 q.1 q.2 := by
    unfold pairing2
    fun_prop
  have hEventuallyAll : ∀ᶠ z : E k × (Z s).M in 𝓝 (s, x), ∀ i,
      pairing2 (T i (Q (φ (c₀ z.2, s), s), s)) (T i (Q (φ (c₀ z.2, z.1), z.1), z.1)) ≠ 0 :=
    eventually_all.2 fun i => ((ci.tendsto _).comp (((hT i).1.tendsto.comp (hTendstoQ.comp hTendstoPairS)).prodMk_nhds
      ((hT i).1.tendsto.comp (hTendstoQ.comp hTendstoPair)))).eventually_ne (hT i).2
  filter_upwards [hEventuallyAll, (hTendstoQ.comp hTendstoPair).eventually ev, (hTendstoQ.comp hTendstoPairS).eventually ev, hTendstoPair.eventually (m.isOpen.mem_nhds hA),
    hTendstoPairS.eventually (m.isOpen.mem_nhds hA), continuousAt_snd.tendsto.eventually (c₀.open_source.mem_nhds hx)]
    with z a hEvalFst2 hEvalSnd2 d1 d2 hz ht i
  obtain ⟨p1, hp1Spec⟩ := point2 m ⟨z.1, ht⟩ hz d1
  obtain ⟨p2, hp2Spec⟩ := point2 m ⟨s, hs⟩ hz d2
  rw [hΦ] at hp2Spec
  have f1 : e z.1 i (Φ ⟨z.1, ht⟩ z.2) = _ := hEvalFst2 ht p1 _ i hp1Spec
  have f2 : e s i z.2 = _ := hEvalSnd2 hs p2 _ i hp2Spec
  rw [f1, f2]
  exact tr _ _ (a i)

end ProjectiveVarieties2.OperatorModel.TraceNonvanishingFamily
