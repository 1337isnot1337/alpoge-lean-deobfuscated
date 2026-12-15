/- Reading edition
Proves continuity of evaluating analytic polynomial families along continuous paths and of
first jet coordinates, then assembles several geometric inputs into a local Hessian bound
along complex lines.
-/

import P.Varieties.C.CyclicCoverAndDeformationFramework

set_option autoImplicit false
noncomputable section
open MvPolynomial Filter Topology
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel
namespace ProjectiveVarieties2.OperatorModel
namespace combinedBound5
variable {n N k d : ℕ} {X : Type} [TopologicalSpace X] {D : Set X} {τ : X → E k}

theorem continuousOn_eval_family {U : Set (E k)} {F : E k → ComplexPolynomial N} (h : IsHolomorphicFamily U F) (g : ∀ t ∈ U, (F t).IsHomogeneous d) {p : X → E N}
    (hp : ContinuousOn p D) (hτ : ContinuousOn τ D) (m : ∀ q ∈ D, τ q ∈ U) : ContinuousOn (fun q => eval (p q) (F (τ q))) D := by
  have f := Finsupp.finite_of_degree_le (σ := Fin N) d
  have c : ContinuousOn (fun q => ∑ α ∈ f.toFinset, (F (τ q)).coeff α * ∏ i, p q i ^ α i) D :=
    continuousOn_finset_sum _ fun α _ => ((h α).continuousOn.comp hτ m).mul
      (continuousOn_finset_prod _ fun i _ => ((continuous_apply i).comp_continuousOn hp).pow (α i))
  refine c.congr fun q hq => (eval_eq' _ _).trans (Finset.sum_subset (fun α a => f.mem_toFinset.2 (le_of_eq (by_contra fun e =>
    mem_support_iff.1 a ((g _ (m q hq)).coeff_eq_zero e)))) fun α _ e => ?_)
  rw [notMem_support_iff.1 e, zero_mul]

theorem continuousOn_cons_fderiv {P : E n × E k → E N} {φ : X → E n} (hφ : ContinuousOn φ D) (hτ : ContinuousOn τ D) (a : ∀ q ∈ D, AnalyticAt ℂ P (φ q, τ q)) (i : Fin (n + 1)) :
    ContinuousOn (fun q => (Fin.cons (P (φ q, τ q)) (partialDeriv3 (fun y => P (y, τ q)) (φ q)) : Fin (n + 1) → E N) i) D := by
  refine i.cases (fun q m => (a q m).continuousAt.comp_continuousWithinAt (f := fun q => (φ q, τ q)) (hφ.prodMk hτ q m)) fun j => ?_
  have c : ContinuousOn (fun q => fderiv ℂ P (φ q, τ q) (Pi.single j 1, 0)) D := fun q m =>
    ((a q m).fderiv.continuousAt.comp_continuousWithinAt (f := fun q => (φ q, τ q)) (hφ.prodMk hτ q m)).clm_apply continuousWithinAt_const
  refine c.congr fun q m => ?_
  have : HasFDerivAt (fun y => P (y, τ q)) _ (φ q) := (a q m).differentiableAt.hasFDerivAt.comp (φ q) (hasFDerivAt_prodMk_left (𝕜 := ℂ) (φ q) (τ q))
  exact DFunLike.congr_fun this.fderiv (Pi.single j 1)
end combinedBound5

theorem complex_line_hessian_bound_of_inputs : CoreAnalyticInputs → canonicalTwistedFormExists → localFamilyTrivializationExists → familyDeformationFieldExists → twistedCompatibilityTransfers → CoverFamilyLocallyConstant → familyLiftsToCovers → localDeformationCompatible := by
  intro _ hAux hLocalData hMuExists hHelper hStep hRestrict n N k d a b J _ U G Z ε data pj hpj Γ hΓ s hs
  subst hpj
  obtain ⟨e, γ, ho, hCanon⟩ := data.canonical
  have : ∀ t, ∃ Γ' : (Z t).M → ℂ, t ∈ U → IsCoverDatum a (Z t) Γ' ∧ twistedFormMatchesMinors a e (G t) (γ t) (ε t) Γ' := fun t => by
    by_cases h : t ∈ U
    · exact (hAux n N d a e J _ _ _ _ (hΓ s hs).1 (pj t h) (hCanon t h)).imp fun _ x _ => x
    · exact ⟨0, fun x => (h x).elim⟩
  choose Γ' h' using this
  obtain ⟨O, hsO, hO, hOSubU, Φ, hPhi, mv⟩ := hLocalData n N k d a 0 J U G Z ε data pj s hs
  obtain ⟨μ, mt, hMu⟩ := hMuExists n N k d a 0 J U G Z ε data pj s O Φ hO hsO hOSubU mv
  have hStepRes := hStep n a (E k) O Z ⟨s, hsO⟩ Φ Γ' hPhi (fun t h => (h' t (hOSubU h)).1) fun x => by
    obtain ⟨D, c₀, c, φ, P, m, xs, hMv⟩ := mv x s hsO
    have q := fun (t : O) y (h : (y, t.1) ∈ D) => (h' t (hOSubU t.2)).2 (c t) _ _ (m.holomorphic t) (m.eq t y h).2.1
    obtain ⟨l, S, ne⟩ := (q ⟨s, hsO⟩ _ hMv).1
    rw [(m.eq ⟨s, hsO⟩ _ hMv).1] at ne
    have cd := combinedBound5.continuousOn_cons_fderiv m.smooth.continuousOn continuousOn_snd fun r h => (m.eq ⟨r.2, (m.sub h).2⟩ r.1 h).2.2.2.1
    have ce := combinedBound5.continuousOn_eval_family (ho l S) (fun t h => (hCanon t h).1 l S) (p := fun r => P (φ r, r.2)) (cd 0) continuousOn_snd fun r h => hOSubU (m.sub h).2
    refine ⟨_, c₀, c, φ, fun r => P (φ r, r.2) l ^ e * (∏ t, (Matrix.of fun i j =>
        (Fin.cons (P (φ r, r.2)) (partialDeriv3 (fun y => P (y, r.2)) (φ r)) : Fin (n + 1) → E N) i (S t j)).det) / eval (P (φ r, r.2)) (γ r.2 l S),
      ce.isOpen_inter_preimage m.isOpen (isOpen_compl_singleton (x := 0)), Set.inter_subset_left.trans m.sub, m.baseHolomorphic, m.holomorphic, m.smooth.mono Set.inter_subset_left,
      ((ContinuousOn.mul (((continuous_apply l).comp_continuousOn (cd 0)).pow e) (continuousOn_finset_prod _ fun t _ => ?_)).mono Set.inter_subset_left).div
        (ce.mono Set.inter_subset_left) fun r h => h.2, xs, ⟨hMv, ne⟩, fun t y h => ⟨(m.eq t y h.1).2.1.1, (m.eq t y h.1).1, ?_⟩⟩
    · exact (Continuous.matrix_det continuous_id).comp_continuousOn (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => (continuous_apply (S t j)).comp_continuousOn (cd i))
    · have := (q t y h.1).2 l S
      rw [(m.eq t y h.1).1] at this
      exact eq_div_of_mul_eq h.2 this
  obtain ⟨O', le, o', s'⟩ := eventually_nhds_iff.1 (hStepRes.and (hO.mem_nhds hsO))
  have hSubO : O' ⊆ O := fun t h => (le t h).2
  exact ⟨O', s', hSubO.trans hOSubU, _, μ, (hRestrict n _ (E k) O Z Φ μ mt).1 O' hSubO o', fun t h => hMu t (hSubO h), fun t =>
    (hHelper n a _ _ _ _ _ (hΓ s hs) (hΓ t (hOSubU (hSubO t.2)))).2 _ _ (h' s hs).1 (h' t (hOSubU (hSubO t.2))).1 ((le t t.2).1 _)⟩

end ProjectiveVarieties2.OperatorModel
