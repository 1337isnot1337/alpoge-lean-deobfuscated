/- Reading edition
Lifts polynomials, tuples, and invariant nonzero zero loci between an ultraproduct and
algebraic numbers, constructing a zero where a scale-invariant function eventually
dominates a given point and its own image.
-/

import P.AdditionalResults.H.HomogeneousMapsAndNullstellensatz
set_option autoImplicit false

namespace DerivationHeights.Homogeneous3
open MvPolynomial IntermediateField Filter BoundContext ArithmeticBackground ENNReal
noncomputable section
variable {σ : InfiniteDepthScaling} {ι : Type}

theorem rep_aeval_eventually_eq (g : MvPolynomial ι σ.Q) (p : σ.I → MvPolynomial ι Qbar) (S : Finset (ι →₀ ℕ)) (hS : ∀ i, ∀ α ∉ S, (p i).coeff α = 0)
    (h : ∀ α, ∀ᶠ i in σ.U, σ.rep (g.coeff α) i = (p i).coeff α) (z : ι → σ.Q) :
    ∀ᶠ i in σ.U, σ.rep (aeval z g) i = aeval (fun j => σ.rep (z j) i) (p i) := by
  obtain ⟨G, hG⟩ := exists_mvPolynomial_of_finite_coeff (R := σ.I → Qbar) S (fun α i => (p i).coeff α) fun α a => funext fun i => hS i α a
  have e1 : MvPolynomial.map (Germ.coeRingHom (σ.U : Filter σ.I)) G = g := MvPolynomial.ext _ _ fun α => by
    rw [coeff_map, hG]; exact ((σ.coe_rep _).symm.trans (Germ.coe_eq.2 (h α))).symm
  have e2 : ∀ i, MvPolynomial.map (Pi.evalRingHom (fun _ => Qbar) i) G = p i := fun i => MvPolynomial.ext _ _ fun α => by
    rw [coeff_map, hG]; rfl
  refine (σ.eventually_rep_eq_of_eq_coe (f := eval (fun j => σ.rep (z j)) G) ?_).mono fun i e => e.trans ?_
  · refine ((map_eval (Germ.coeRingHom (σ.U : Filter σ.I)) _ G).trans ?_).symm
    rw [e1]
    exact congrArg (eval · g) (funext fun j => σ.coe_rep (z j))
  · refine (map_eval (Pi.evalRingHom (fun _ => Qbar) i) _ G).trans ?_
    rw [e2]; rfl
theorem exists_mvPolynomial_rep_eval (g : MvPolynomial ι σ.Q) : ∃ p : σ.I → MvPolynomial ι Qbar, ∀ z : ι → σ.Q,
    ∀ᶠ i in σ.U, σ.rep (aeval z g) i = aeval (fun j => σ.rep (z j) i) (p i) := by
  classical
  choose p hp using fun i => exists_mvPolynomial_of_finite_coeff g.support (fun α => if α ∈ g.support then σ.rep (g.coeff α) i else 0) fun α a => if_neg a
  refine ⟨p, rep_aeval_eventually_eq g p g.support (fun i α a => (hp i α).trans (if_neg a)) fun α => ?_⟩
  by_cases a : α ∈ g.support
  · exact .of_forall fun i => ((hp i α).trans (if_pos a)).symm
  · rw [notMem_support_iff.1 a]
    exact σ.zero_represents_zero.mono fun i e => e.trans ((hp i α).trans (if_neg a)).symm
theorem eventually_rep_map_eq (D : FrameReduction σ) (z : Fin (D.M + 1) → σ.Q) :
    ∀ᶠ i in σ.U, (fun j => σ.rep (map_mem2 D.F z j) i) = map_mem2 (D.f i) fun j => σ.rep (z j) i :=
  (eventually_all.2 fun j => rep_aeval_eventually_eq (D.F j) (D.f · j) (Finsupp.finite_of_degree_le D.δ).toFinset
    (fun i α a => (D.fHomogeneous i j).coeff_eq_zero fun e => a ((Set.Finite.mem_toFinset _).2 e.le)) (D.lim j) z).mono fun _ => funext
theorem exists_ultraproduct_tuple_lift [Finite ι] (z : σ.I → ι → Qbar) : ∃ w : ι → σ.Q, ∀ᶠ i in σ.U, (fun j => σ.rep (w j) i) = z i :=
  ⟨fun j => ((fun i => z i j : σ.I → Qbar) : σ.Q), (eventually_all.2 fun j => σ.rep_coe fun i => z i j).mono fun _ => funext⟩
theorem exists_nonzero_zero_locus_family [Fintype ι] (I : Ideal (MvPolynomial ι σ.Q)) : ∃ V : σ.I → Set (ι → Qbar), (∀ i, 0 ∉ V i) ∧
    ∀ z : ι → σ.Q, z ≠ 0 ∧ I ≤ defectIdeal σ.Q z ↔ ∀ᶠ i in σ.U, (fun j => σ.rep (z j) i) ∈ V i := by
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
  choose p hp using fun g : MvPolynomial ι σ.Q => exists_mvPolynomial_rep_eval g
  refine ⟨fun i => {z | z ≠ 0 ∧ ∀ g ∈ s, aeval z (p g i) = 0}, fun i h => h.1 rfl, fun z => ⟨fun h => (σ.eventually_rep_ne_zero_of_ne_zero h.1).and
    ((eventually_all_finset s).2 fun g a => ((hp g z).and (σ.eventually_rep_eq_zero_iff (aeval z g))).mono fun i e =>
      e.1.symm.trans (e.2.2 (h.2 (hs.le (Submodule.subset_span a))))), fun h => ⟨?_, hs.ge.trans (Submodule.span_le.2 fun g a => ?_)⟩⟩⟩
  · rintro rfl
    obtain ⟨i, a, b⟩ := (h.and σ.zero_represents_zero).exists
    exact a.1 (funext fun _ => b)
  · obtain ⟨i, u, v, w⟩ := (h.and ((hp g z).and (σ.eventually_rep_eq_zero_iff (aeval z g)))).exists
    exact w.1 (v.trans (u.2 g a))
theorem exists_invariant_zero_locus_family (D : FrameReduction σ) : ∃ V : σ.I → Set (Fin (D.M + 1) → Qbar), (∀ i, 0 ∉ V i) ∧
    (∀ z, z ≠ 0 ∧ D.I ≤ defectIdeal σ.Q z ↔ ∀ᶠ i in σ.U, (fun j => σ.rep (z j) i) ∈ V i) ∧ ∀ᶠ i in σ.U, ∀ z ∈ V i, map_mem2 (D.f i) z ∈ V i := by
  obtain ⟨V, v0, a⟩ := exists_nonzero_zero_locus_family D.I
  refine ⟨V, v0, a, by_contra fun n => ?_⟩
  obtain ⟨z, hz⟩ := ((Ultrafilter.eventually_not.2 n).mono fun i => not_forall.1).choice
  obtain ⟨w, e⟩ := exists_ultraproduct_tuple_lift z
  have v := (a w).2 ((hz.and e).mono fun i q => q.2 ▸ (Classical.not_imp.1 q.1).1)
  obtain ⟨i, quotOfSize_one, hDvd28, hUpper39, hIndexProp⟩ := (hz.and (e.and (((a _).1 ⟨mt (D.nd w v.2) v.1, defectIdeal_map_eq_push D.maps v.2⟩).and (eventually_rep_map_eq D w)))).exists
  rw [hIndexProp, hDvd28] at hUpper39
  exact quotOfSize_one fun _ => hUpper39
theorem exists_zero_maximizing_scale_invariant (D : FrameReduction σ) {x} (hx : x ∈ D.P) (h : σ.I → (Fin (D.M + 1) → Qbar) → ℝ)
    (hs : ∀ i (c : Qbar) z, c ≠ 0 → h i (c • z) = h i z) : ∃ z : Fin (D.M + 1) → σ.Q, z ≠ 0 ∧ D.I ≤ defectIdeal σ.Q z ∧ ∀ᶠ i in σ.U,
      h i (fun j => σ.rep (x j) i) ≤ h i (fun j => σ.rep (z j) i) ∧
        h i (fun j => σ.rep (map_mem2 D.F z j) i) ≤ h i (fun j => σ.rep (z j) i) := by
  obtain ⟨V, v0, a, b⟩ := exists_invariant_zero_locus_family D
  have k : ∀ᶠ i in σ.U, ∃ z, z ∈ V i ∧ h i (fun j => σ.rep (x j) i) ≤ h i z ∧ h i (map_mem2 (D.f i) z) ≤ h i z := by
    filter_upwards [b, (a x).1 ⟨hx.1, hx.2.1⟩, hx.2.2.2] with i b v ⟨m, n, c, l, e⟩
    have o : ∀ k, (map_mem2 (D.f i))^[k] (fun j => σ.rep (x j) i) ∈ V i := fun k => Set.MapsTo.iterate b k v
    obtain ⟨k, hkMem, hkMax⟩ := (Finset.range n).exists_max_image (fun k => h i ((map_mem2 (D.f i))^[k] fun j => σ.rep (x j) i))
      ⟨m, Finset.mem_range.2 l⟩
    refine ⟨_, o k, hkMax 0 (Finset.mem_range.2 (Nat.zero_lt_of_lt l)), ?_⟩
    rw [← Function.iterate_succ_apply' (map_mem2 (D.f i))]
    rcases (Nat.succ_le_of_lt (Finset.mem_range.1 hkMem)).eq_or_lt with r | r
    · rw [r, e, hs _ _ _ fun c0 => v0 i (by simpa only [e, c0, zero_smul] using o n)]
      exact hkMax m (Finset.mem_range.2 l)
    · exact hkMax _ (Finset.mem_range.2 r)
  obtain ⟨z, hz⟩ := k.choice
  obtain ⟨w, e⟩ := exists_ultraproduct_tuple_lift z
  have v := (a w).2 ((hz.and e).mono fun i q => q.2 ▸ q.1.1)
  refine ⟨w, v.1, v.2, ?_⟩
  filter_upwards [hz, e, eventually_rep_map_eq D w] with i quotOfSize_one hDvd28 hUpper39
  rw [hUpper39, hDvd28]
  exact quotOfSize_one.2

end
end DerivationHeights.Homogeneous3
