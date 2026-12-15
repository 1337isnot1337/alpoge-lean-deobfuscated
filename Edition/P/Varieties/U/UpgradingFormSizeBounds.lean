/- Reading edition
Shows that the model condition forces n+1 ≤ N and that a form size bound under any
monotone admissibility predicate upgrades, via global minimal models, to the stronger
bound family.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Hypersurfaces.H.HeightBoundsFromGoodReduction
import P.Hypersurfaces.E.EliminationBoundsForScaledForms
import P.Hypersurfaces.V.ValuationUnitsAndLogarithmicBounds

set_option autoImplicit false
namespace ProjectiveVarieties2.E
open MvPolynomial NumberField SmoothHypersurfaces2 SmoothHypersurfaces2.Vojta

theorem IsModel2.dim {N n d a b : ℕ} {K : Type} [Field K] {I : Ideal (MvPolynomial (Fin N) K)} (h : importedIsModel n d a b I) : n + 1 ≤ N := by
  obtain ⟨P, pp, hP, lin⟩ := h.integral K (RingHom.id K)
  obtain ⟨e, γ, -, c⟩ := h.canonical
  let ψ : MvPolynomial (Fin N) K →+* P.ResidueField := algebraMap _ _
  have ker : ∀ f, ψ f = 0 ↔ f ∈ P := fun f => Ideal.algebraMap_residueField_eq_zero
  obtain ⟨w, -, li, -⟩ := c P.ResidueField (ψ.comp C) (fun i => ψ (X i))
    (fun z => pp.ne_top ((Ideal.eq_top_iff_one _).2 ((hP 1).2 fun l => (X_ne_zero l (lin _ ((ker _).1 (congrFun z l)) (isHomogeneous_X K l))).elim))) fun f m => by
      have := Ideal.mem_map_of_mem (map (RingHom.id K)) m
      rw [map_id] at this
      rw [← map_mvPolynomial_eq_eval₂]
      exact (ker f).2 ((hP f).2 fun l => ⟨0, by rwa [pow_zero, one_mul]⟩)
  simpa using li.fintype_card_le_finrank

theorem upgrade_form_size_bound_of_monotone : DirectionsIncluded → ArithmeticToolkit → GoodModelOutsideSet → ∀ ok, (∀ b r, Monotone (ok b r)) → FormSizeBoundOverBase ok → BoundedHeightGenerators ok := by
  intro o optionElimMap ⟨cg, hcgComp, h₁⟩ ok weightedMonomial ⟨cm, km, h₂⟩
  have B := o.toFormLaws
  have hAux := o.combineInputs
  have ad := fun {f g : ℕ → ℕ} (h : Computable f) (h' : Computable g) => ((optionElimMap.addClosure f g).2 h h').1
  obtain ⟨τ, idx3, hτ⟩ : ∃ τ : ℕ → ℕ, Computable τ ∧ ∀ σ, τ σ = (σ + 1) ^ σ + (σ + σ) :=
    ⟨_, ad ((optionElimMap.addClosure _ _).2 Computable.succ Computable.id).2.2.1 (ad Computable.id Computable.id), fun _ => rfl⟩
  refine ⟨fun σ => cm (τ σ) + cm (τ σ) + (cg (τ σ) + cg (τ σ)) + 4, ad (ad (ad (km.comp idx3) (km.comp idx3)) (ad (hcgComp.comp idx3) (hcgComp.comp idx3))) (.const 4),
    fun σ N n d a b K _ _ S I hσ a0 k h ln hBounded => ?_⟩
  obtain ⟨P0, D1, hLogPos⟩ := LocalEquivalenceHeightBounds.norm2 S
  have hLogNonneg := add_nonneg (add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.2 P0))) (Real.log_nonneg D1)
  rw [SmoothHypersurfaces2.EffectiveCase2.discriminantBound5, ← hLogPos]
  rcases o.stabilizerProperty N n d a b K I a0 h ln with z | ⟨s, hs, F, hFamily33, rfl⟩
  · refine ⟨1, {g | g ∈ I ∧ g.IsHomogeneous d}, by rw [(B.move N K I 1).1]; exact h.cut, fun f hf => ⟨hf.2, fun α => ?_⟩⟩
    obtain rfl : f = 0 := z.le hf.1
    exact Height.logHeight₁_zero.trans_le (mul_nonneg (by positivity) hLogNonneg)
  have s1 : _ ≤ (σ + 1) ^ σ := (ScaledFormElimination.card_degree_monomials_le N d).trans ((Nat.pow_le_pow_left (show d + 1 ≤ σ + 1 by omega) N).trans (Nat.pow_le_pow_right σ.succ_pos (show N ≤ σ by omega)))
  have s2 := IsModel2.dim h
  have hTau := hτ σ
  have le : s + N + n + d + a + b ≤ τ σ := by omega
  obtain ⟨u, g, t, t0, ht, fl⟩ := h₁ _ s N n d a b K F le a0 hFamily33 S h hBounded
  obtain ⟨g1, e1⟩ := ((hAux s N n d a b K F).1 hFamily33).1 g
  obtain ⟨g2, e2⟩ := ((hAux s N n d a b K _).1 g1).2.1 u
  obtain ⟨g', hg⟩ := h₂ _ s N n d a b K _ le a0 g2 (weightedMonomial _ _ (show σ ≤ τ σ by omega) k) _ (mul_pos t0 P0) fl
  obtain ⟨hgLeft, hgRight⟩ := ((hAux s N n d a b K _).1 g2).1 g'
  rw [e2, e1, (B.move N K _ g).2.2.1] at hgRight
  obtain ⟨e, -, he⟩ := (B.components3 s N d).1
  refine ⟨g * g', Set.range (components3 d (linearSubst4 g'.val (C (u : K) * linearSubst4 g.val F))), fun f => by rw [← hgRight]; exact Iff.rfl, ?_⟩
  rintro _ ⟨β, rfl⟩
  refine ⟨hgLeft.nice.1.1 β, fun α => ?_⟩
  have r1 : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  obtain ⟨H, H1, nb, H2⟩ := hUPowFifteen.discriminant_estimates_le_bound optionElimMap.heightBound19 (cm (τ σ)) r1 D1 t0 one_pos P0 ht (Nat.cast_one.trans_le (D1.trans (optionElimMap.heightBound19 _ 0 _ 0 0 _ 0 r1 D1).1))
  rw [mul_one] at nb
  have := ((o.sizeHeightComparison K _).2.1 _ H1 ⟨(hg (e β α)).1, fun ι => ((hg (e β α)).2 ι).trans nb⟩).trans H2
  rwa [← he] at this
end ProjectiveVarieties2.E
