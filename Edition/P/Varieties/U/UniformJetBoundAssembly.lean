/- Reading edition
Combines numerous jet, patch, nonvanishing, and integrality ingredients with derivative
growth bounds to obtain a uniform bound on spread-out jet norms weighted by 1 + ∑‖τᵢ‖².
-/

import P.Varieties.R.ReductionAndImportedFoundations
import P.Varieties.C.CoefficientDescentToSubalgebras

set_option autoImplicit false
noncomputable section

open MvPolynomial Set

namespace ProjectiveVarieties2.B
open SubalgebraDescentLemmas

theorem DiagonalAbsoluteValueEstimates.parameterValue_map2 {N : ℕ} {A E J : Type} [CommRing A] [CommRing E] (f : A →+* E) (G : J → Poly2 N A) (q : MvPolynomial (J × (Fin N →₀ ℕ)) ℤ) : coeffEval2 (quarterMin f G) q = f (coeffEval2 G q) :=
  RingHom.congr_fun (show coeffEval2 (quarterMin f G) = f.comp (coeffEval2 G) from MvPolynomial.ringHom_ext (fun c => by simp) fun u => by simp [coeffEval2, quarterMin, coeff_map]) q

theorem uniform_jet_bound_of_ingredients : ImportedFoundations → UniformLogChartBounds → frameExistsForModels → reembeddingExists → reembeddingSmoothLog → reembeddingTripleNonvanishing → reembeddingRegularPowers → reembeddingSphereBound → IntegralityCertificatesExist → JetDerivativeGrowthBound → UniformSpreadJetBound := by
  intro o hWitness gaussValuation pa hCompat62 dominanceBound pm pu el interleave2 N n d p E R J H _ _ _ _ _ _ τ δ G x₀ base dim interp gt va weightedMonomial _
  obtain ⟨u, u', hWitness⟩ := hWitness N n d
  obtain ⟨el⟩ := el N (N - (n + 1)) d J
  obtain ⟨u₁, interleave2⟩ := interleave2 N n d u u' J el
  choose T₀ f₀ sp using fun h => o.hLocalModel N n d 0 0 E _ _ (weightedMonomial h).1
  obtain ⟨t, ht⟩ := ((el.good E ⊤ _ (weightedMonomial none).1.1).1 (by
    have s : Function.Surjective (⊤ : ValuationSubring E).subtype := fun a => ⟨⟨a, ValuationSubring.mem_top a⟩, rfl⟩
    choose G₀ e using fun j => map_surjective _ s (G none j)
    refine ⟨G₀, funext e, fun K _ φ x h => ?_⟩
    obtain ⟨ι, κ, g, -, w⟩ := (sp none _ _ G₀ Subtype.val_injective (fun a _ => s a) (funext e)).2.1 K φ x h
    exact ⟨ι, κ, right_ne_zero_of_mul (eval₂_mul φ x ▸ w)⟩)).2
  have hEvalNe : coeffEval2 (G none) (el.φ t) ≠ 0 := fun q => zero_ne_one (((congrArg _ q).trans (map_zero _)).symm.trans ht)
  obtain ⟨⟨m, y, A₀, r₀, hy⟩, -⟩ := o.rings AlgNumbers E p τ δ (insert (coeffEval2 (G none) (el.φ t))⁻¹ ((⋃ h, T₀ h) ∪ ((⋃ h, ⋃ j, range (G h j).coeff) ∪ ⋃ i, ⋃ j, δ i '' range (G none j).coeff))) base
    (((finite_iUnion f₀).union ((finite_iUnion fun _ => finite_iUnion fun _ => fin _).union (finite_iUnion fun i => finite_iUnion fun _ => (fin _).image _))).insert _)
  simp only [insert_subset_iff, union_subset_iff, iUnion_subset_iff] at hy
  obtain ⟨firstGen, y2, hGenMem, hGenRest⟩ := hy
  have hRangeSub : range y ⊆ A₀ := r₀.gen ▸ Algebra.subset_adjoin
  have weightedColumnBlocks : ∀ A : Subalgebra AlgNumbers E, A₀ ≤ A → ∀ h, ∃ F₁ : J → Poly2 N A, quarterMin (A.val : A →+* E) F₁ = G h ∧ IsSmoothCanonical n d 0 0 F₁ := fun A l h => by
    choose F₁ e using fun j => lift A (G h j) fun x m => l (hRangeSub (hGenMem h j m))
    exact ⟨F₁, funext e, sp h A _ _ Subtype.val_injective (fun x m => ⟨⟨x, l (hRangeSub (y2 h m))⟩, rfl⟩) (funext e)⟩
  choose δ₀ hδ₀ using fun i => exists_restrict_derivation A₀ (δ i) (r₀.keep i)
  let τ₀ : Fin p → A₀ := fun i => ⟨τ i, hRangeSub (r₀.mem ⟨i, rfl⟩)⟩
  let y₀ : Fin m → A₀ := fun i => ⟨y i, hRangeSub ⟨i, rfl⟩⟩
  obtain ⟨κ, hKappa⟩ := o.bounded AlgNumbers E p m A₀ τ₀ δ δ₀ y₀ base r₀ hδ₀ (u₁ + u' + 1)
  obtain ⟨r, L, _, _, _, _, η, D, ω, x, hFiniteOrder, hValuationCond, int⟩ := gaussValuation N n d p E R J H τ δ G x₀ base dim interp gt va weightedMonomial m κ y A₀ r₀ fun j α => hRangeSub (hGenMem none j ⟨α, rfl⟩)
  obtain ⟨N', d', q, e, q', l, S, G', P, z, hDescent⟩ := pa AlgNumbers E L J n r m p κ τ δ y A₀ η D ω base r₀ hFiniteOrder N d (Option H) G x hValuationCond
  choose T₁ f₁ hCompat62 using fun h h' => hCompat62 AlgNumbers E L J n r m p κ τ δ y A₀ η D ω base r₀ hFiniteOrder N d N' d' q e q' l S (G h) (x h) (x h') G' (P h) (P h') z (hValuationCond h) (hDescent h) (hDescent h')
  choose T₂ f₂ dominanceBound using fun h => dominanceBound AlgNumbers E L J n r m p κ τ δ y A₀ η D ω base r₀ hFiniteOrder N d N' d' q e q' l S (G h) (x h) (x h) G' (P h) (P h) z (hValuationCond h) (hDescent h) (hDescent h)
  obtain ⟨T₃, f₃, pu⟩ := pu AlgNumbers E L J n r m p κ τ δ y A₀ η D ω base r₀ hFiniteOrder N d N' d' q e q' l S _ _ _ G' _ _ z (hValuationCond none) (hDescent none) (hDescent none)
  obtain ⟨mapData, f₄, pm⟩ := pm AlgNumbers E L J n r m p κ τ δ y A₀ η D ω base r₀ hFiniteOrder N d N' d' q e q' l S _ _ _ G' _ _ z (hValuationCond none) (hDescent none) (hDescent none)
  obtain ⟨c, θ, ϑ, ν, hCertificate, iter, hIterBound⟩ := hWitness ⟨N, n, d, N', d', r, q, e, l, S⟩ J (Fin q') rfl rfl rfl
  refine ⟨N', d', r, q, e, q', u, u', l, S, c, θ, ϑ, ν, G', hCertificate, (hDescent none).weightedColumnBlocks, hIterBound, fun T hT2 => ?_⟩
  obtain ⟨Δ, A, hA, r₁, hT⟩ := (o.rings AlgNumbers E p τ δ ((T ∪ (((⋃ h, ⋃ h', T₁ h h') ∪ ⋃ h, T₂ h) ∪ (T₃ ∪ mapData))) ∪ (((⋃ j, range (G' j).coeff) ∪ ⋃ h, ⋃ β, range ((P h).h β).coeff) ∪
    ((⋃ h, ⋃ β, range ((P h).u β).coeff) ∪ ⋃ h, ⋃ β, ⋃ i, ⋃ j, range ((P h).ψ β i j).coeff))) base ((hT2.union (((finite_iUnion fun h => finite_iUnion (f₁ h)).union (finite_iUnion f₂)).union
      (f₃.union f₄))).union (((finite_iUnion fun _ => fin _).union (finite_iUnion fun _ => finite_iUnion fun _ => fin _)).union ((finite_iUnion fun _ => finite_iUnion fun _ => fin _).union
        (finite_iUnion fun _ => finite_iUnion fun _ => finite_iUnion fun _ => finite_iUnion fun _ => fin _))))).2 m y A₀ r₀
  simp only [union_subset_iff, iUnion_subset_iff] at hT
  obtain ⟨⟨t0, ⟨t1, t2⟩, adSumTriple, zilberPink⟩, ⟨c1, c2⟩, finitenessBranch, slotLabels⟩ := hT
  have eA : A = Algebra.adjoin AlgNumbers (insert (aeval τ Δ)⁻¹ (A₀ : Set E)) := by
    rw [r₁.gen, Fin.range_cons, r₀.gen, Algebra.adjoin_insert_adjoin]
  have h : A₀ ≤ A := fun w m => eA ▸ Algebra.subset_adjoin (.inr m)
  have fg : A.FG := Subalgebra.fg_def.2 ⟨_, finite_range _, r₁.gen.symm⟩
  choose F₁ g₁ hIterSpec using weightedColumnBlocks A h
  choose δ₁ hδ₁ using fun i => exists_restrict_derivation A (δ i) (r₁.keep i)
  choose G₁ hGEq using fun j => lift A _ (c1 j)
  choose liftBase hLiftBase5 using fun g β => lift A _ (c2 g β)
  choose liftAux2 hLiftAux28 using fun g β => lift A _ (finitenessBranch g β)
  choose pointData hLiftPair2 using fun g β i j => lift A _ (slotLabels g β i j)
  let P₁ : Option H → PatchPolynomials ⟨N, n, d, N', d', r, q, e, l, S⟩ A := fun g => ⟨liftBase g, liftAux2 g, pointData g⟩
  have hMapEq : ∀ g, (P₁ g).quarterMin (A.val : A →+* E) = P g := fun g => by simp only [PatchPolynomials.quarterMin, P₁, hLiftBase5, hLiftAux28, hLiftPair2]
  have hGMap : quarterMin (A.val : A →+* E) G₁ = G' := funext hGEq
  let τ₁ : Fin p → A := fun i => Subalgebra.inclusion h (τ₀ i)
  let y₁ : Fin m → A := fun i => Subalgebra.inclusion h (y₀ i)
  let y₂ : Fin (m + 1) → A := fun i => ⟨(Fin.cons (aeval τ Δ)⁻¹ y : Fin (m + 1) → E) i, r₁.gen.ge (Algebra.subset_adjoin ⟨i, rfl⟩)⟩
  have hCompat62 := fun g g' => hCompat62 g g' A τ₁ y₁ _ G₁ _ _ fg (t1 g g') (fun _ => rfl) (fun _ => rfl) (g₁ g) hGMap (hMapEq g) (hMapEq g')
  have hStructure : ∀ g, IteratedMapData AlgNumbers u u' θ ϑ ν (F₁ g) G₁ (P₁ g) := fun g =>
    ⟨iter, hIterSpec g, (hCompat62 g g).1, (hCompat62 g g).2.1, dominanceBound g A τ₁ y₁ _ G₁ _ _ fg (t2 g) (fun _ => rfl) (fun _ => rfl) (g₁ g) hGMap (hMapEq g) (hMapEq g)⟩
  obtain ⟨B₁, interleave2⟩ := interleave2 AlgNumbers E p (m + 1) A τ₁ δ δ₁ y₂ base r₁ hδ₁ N' d' r q e l S (Fin q') θ ϑ ν _ G₁ _ (hStructure none)
  obtain ⟨B, hB⟩ := hKappa Δ A h δ₁ _ _ _ u u' θ ϑ ν _ G₁ _ (B₁ * p) hA eA (fun U Φ sh => (o.directionsCover AlgNumbers E p (m + 1) A τ₁ δ δ₁ y₂ base r₁ hδ₁ U Φ sh).1) (hStructure none)
    (pu A τ₁ y₁ _ G₁ _ _ fg adSumTriple (fun _ => rfl) (fun _ => rfl) (g₁ none) hGMap (hMapEq none) (hMapEq none) ⟨weightedColumnBlocks A₀ le_rfl none, int⟩)
    (pm A τ₁ y₁ _ G₁ _ _ fg zilberPink (fun _ => rfl) (fun _ => rfl) (g₁ none) hGMap (hMapEq none) (hMapEq none)) fun φ R v hv hR => by
      have le : ∀ w : A, (w : E) ∈ range y → ‖φ w‖ ≤ R := fun w ⟨i, e⟩ => (show y₁ i = w from Subtype.ext e) ▸ hR i
      have cf : ∀ j α, ((F₁ none j).coeff α : E) = (G none j).coeff α := fun j α => g₁ none ▸ (coeff_map (A.val : A →+* E) (F₁ none j) α).symm
      rcases eq_or_ne v 0 with rfl | v0
      · rw [iteratedDerivativeVector, MultilinearMap.map_coord_zero _ 0 (by simp [derivationDirectional])]
        simp
      have p0 : 0 < p := Nat.pos_of_ne_zero fun e => v0 (funext fun i => (e ▸ i : Fin 0).elim0)
      have w : coeffEval2 (F₁ none) (el.φ t) * ⟨(coeffEval2 (G none) (el.φ t))⁻¹, h (hRangeSub firstGen)⟩ = 1 := Subtype.ext (by
        have := DiagonalAbsoluteValueEstimates.parameterValue_map2 (A.val : A →+* E) (F₁ none) (el.φ t)
        rw [g₁] at this
        exact (congrArg (· * _) this.symm).trans (mul_inv_cancel₀ hEvalNe))
      refine discriminant_estimates_le_bound (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (by rw [← norm_mul, ← map_mul, w, map_one, norm_one]) (le _ firstGen)
        (interleave2 φ t 1 ![v] R (p * ‖v‖ * R) hv (by have := norm_pos_iff.2 v0; positivity) fun g α => ⟨le _ (hGenMem none g ⟨α, (cf g α).symm⟩), fun i => ?_⟩)
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (‖v‖ * R) fun j _ => ?_).trans_eq (by simp [mul_assoc]))
      rw [norm_mul, Subsingleton.elim i 0]
      exact mul_le_mul (norm_le_pi_norm v j) (le _ (hGenRest j g ⟨_, ⟨α, rfl⟩, by rw [hδ₁, cf]⟩)) (norm_nonneg _) (norm_nonneg _)
  exact ⟨m + 1, A, τ₁, y₂, δ₁, F₁, G₁, P₁, B, rfl, r₁, t0, hδ₁, hGMap, fun g => ⟨g₁ g, hStructure g, (hCompat62 none g).2.2⟩, hB⟩

end ProjectiveVarieties2.B
