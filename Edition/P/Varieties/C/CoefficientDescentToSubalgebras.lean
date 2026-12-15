/- Reading edition
Lifts polynomials and stable derivations to subalgebras containing their coefficients,
records compatibility of coefficient extraction with ring maps, and assembles component
hypotheses into a bounded iterated model.
-/

import P.Varieties.D.DirectionsIncludedBundle

set_option autoImplicit false
noncomputable section

open MvPolynomial Set

namespace ProjectiveVarieties2.SubalgebraDescentLemmas
variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem fin {σ : Type} (f : MvPolynomial σ E) : (range f.coeff).Finite :=
  ((f.support.finite_toSet.image f.coeff).insert 0).subset (range_subset_iff.2 fun m =>
    (eq_or_ne (f.coeff m) 0).imp id fun h => ⟨m, mem_support_iff.2 h, rfl⟩)

theorem lift {σ : Type} (A : Subalgebra k E) (f : MvPolynomial σ E) (h : range f.coeff ⊆ A) : ∃ g : MvPolynomial σ A, map (A.val : A →+* E) g = f :=
  ⟨∑ m ∈ f.support, monomial m ⟨f.coeff m, h ⟨m, rfl⟩⟩, by
    rw [map_sum]
    exact (Finset.sum_congr rfl fun m _ => map_monomial _ _ _).trans f.as_sum.symm⟩

theorem exists_restrict_derivation (A : Subalgebra k E) (δ : Derivation k E E) (h : ∀ x ∈ A, δ x ∈ A) : ∃ δ' : Derivation k A A, ∀ x : A, (δ' x : E) = δ x :=
  ⟨Derivation.mk' { toFun := fun x => ⟨δ x, h x x.2⟩, map_add' := fun a b => Subtype.ext (map_add δ (a : E) b), map_smul' := fun c a => Subtype.ext (δ.map_smul c (a : E)) }
    fun a b => Subtype.ext (δ.leibniz (a : E) b), fun _ => rfl⟩

theorem isSmoothCanonical_zero {N n d a b : ℕ} {A J : Type} [CommRing A] {G : J → Poly2 N A} (h : IsSmoothCanonical n d a b G) : IsSmoothCanonical n d 0 0 G := by
  obtain ⟨h1, h2, e, γ, -, h3⟩ := h
  refine ⟨h1, h2, 0, fun _ _ => 1, fun _ _ => by simpa using isHomogeneous_one (Fin N) A, fun K _ φ x x0 hx => ?_⟩
  obtain ⟨w, -, li, sp, -⟩ := h3 K φ x x0 hx
  exact ⟨w, 1, li, sp, one_ne_zero, fun _ _ => by simp⟩

theorem map_coeffExtraction_comm (tb : SlicePolynomialLaws) {s N d : ℕ} {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (F : MultiForm s N A) : quarterMin φ (components3 d F) = components3 d (map φ F) := by
  obtain ⟨⟨ε, -, hε⟩, -⟩ := tb s N d
  funext β
  ext α
  rw [quarterMin, hε, coeff_map, coeff_map, hε]

theorem discriminant_estimates_le_bound {x z ψ w B R v : ℝ} {u u₁ p : ℕ} (hx : 0 ≤ x) (hψ : 0 ≤ ψ) (hw : 0 ≤ w) (h1 : ψ * w = 1) (h2 : w ≤ R)
    (h : x * ψ ^ (u * 1) ≤ (B * R ^ u₁ * (p * v * R)) ^ 1 * z) : x ≤ B * p * R ^ (u₁ + u + 1) * v * z := by
  rw [mul_one, pow_one] at h
  calc x = x * ψ ^ u * w ^ u := by rw [mul_assoc, ← mul_pow, h1, one_pow, mul_one]
    _ ≤ B * R ^ u₁ * (p * v * R) * z * R ^ u :=
      mul_le_mul h (pow_le_pow_left₀ hw h2 u) (pow_nonneg hw u) ((mul_nonneg hx (pow_nonneg hψ u)).trans h)
    _ = _ := by ring
end ProjectiveVarieties2.SubalgebraDescentLemmas

namespace ProjectiveVarieties2
open SubalgebraDescentLemmas
attribute [local irreducible] multiDegreeSupport linearSubst4 ofCoeffs2 components3

theorem bounded_iterated_model_of_components : DirectionsIncluded → ExistsIteratedDerivativeModel → ChartDataExists → StableAlgebraLocalization → LogChartPatchExists → ModelIsLogChart → ModelTripleFormNonvanishing → ModelSpherePointwiseBound → ModelIntegralBound → chartDerivativeAndLocalization → eliminationWeightedIterateBound → Bounded2 → existsBoundedIteratedMapModel := by
  intro o hWitness gaussValuation mulEqZeroOfRange pa hCompat62 hStep66 pu pm sl interleave2 hChoose3 s N n d a b p E _ _ τ δ F ha hb base interp inj _
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap AlgNumbers E).injective
  obtain ⟨u, u', hWitness⟩ := hWitness N n d
  obtain ⟨el⟩ := o.elimination2 s N (N - (n + 1)) d
  obtain ⟨u₁, interleave2⟩ := interleave2 s N n d u u' el
  obtain ⟨t, ht⟩ := ((el.good E ⊤ F interp.isMultihomogeneous_action).1 ((o.combineInputs s N n d a b E F).1 interp).2.2).2
  have hNe : coeffEval F (el.φ t) ≠ 0 := fun q => zero_ne_one (((congrArg _ q).trans (map_zero _)).symm.trans ht)
  obtain ⟨T₀, f₀, sp⟩ := o.hLocalModel N n d a b E _ _ interp.nice.1
  obtain ⟨⟨m, y, A₀, r₀, hy⟩, -⟩ := mulEqZeroOfRange AlgNumbers E p τ δ (insert (coeffEval F (el.φ t))⁻¹ (T₀ ∪ (range F.coeff ∪ ⋃ i, δ i '' range F.coeff))) base
    ((f₀.union ((fin F).union (finite_iUnion fun i => (fin F).image _))).insert _)
  have hRangeSub : range y ⊆ A₀ := r₀.gen ▸ Algebra.subset_adjoin
  have weightedColumnBlocks : ∀ A : Subalgebra AlgNumbers E, A₀ ≤ A → ∃ F₁ : MultiForm s N A, map (A.val : A →+* E) F₁ = F ∧ quarterMin (A.val : A →+* E) (components3 d F₁) = components3 d F ∧ IsSmoothCanonical n d a b (components3 d F₁) := fun A h => by
    obtain ⟨F₁, e⟩ := lift A F fun x m => h (hRangeSub (hy (.inr (.inr (.inl m)))))
    have e' := (map_coeffExtraction_comm o.components3 (d := d) _ F₁).trans (congrArg _ e)
    exact ⟨F₁, e, e', sp A _ _ Subtype.val_injective (fun x m => ⟨⟨x, h (hRangeSub (hy (.inr (.inl m))))⟩, rfl⟩) e'⟩
  obtain ⟨F₀, -, g₀, -, -, e₀, γ₀, can⟩ := weightedColumnBlocks A₀ le_rfl
  choose δ₀ hδ₀ using fun i => exists_restrict_derivation A₀ (δ i) (r₀.keep i)
  let τ₀ : Fin p → A₀ := fun i => ⟨τ i, hRangeSub (r₀.mem ⟨i, rfl⟩)⟩
  let y₀ : Fin m → A₀ := fun i => ⟨y i, hRangeSub ⟨i, rfl⟩⟩
  obtain ⟨κ, hChoose3⟩ := hChoose3 AlgNumbers E p m A₀ τ₀ δ δ₀ y₀ base r₀ hδ₀ (u₁ + u' + 1)
  obtain ⟨r, L, _, _, _, _, l₀, S₀, x, D, ω, hSpec⟩ := gaussValuation s N n d a b p E τ δ F ha hb base interp inj m e₀ κ y A₀ _ γ₀ r₀ g₀ can
  obtain ⟨N', d', q, e, q', l, S, G', P, z, hPSpec⟩ := pa AlgNumbers E L _ N n d a b e₀ r m p κ τ δ y A₀ _ _ _ γ₀ l₀ S₀ x D ω ha base r₀ g₀ (fun _ _ => rfl) interp.nice.1.1 can hSpec
  obtain ⟨T₁, f₁, hCompat62⟩ := hCompat62 AlgNumbers E L _ N n d a b e₀ r m p κ τ δ y A₀ _ _ _ γ₀ l₀ S₀ x D ω ha base r₀ g₀ (fun _ _ => rfl) interp.nice.1.1 can hSpec N' d' q e q' l S G' P z hPSpec
  obtain ⟨T₂, f₂, hStep66⟩ := hStep66 AlgNumbers E L _ N n d a b e₀ r m p κ τ δ y A₀ _ _ _ γ₀ l₀ S₀ x D ω ha base r₀ g₀ (fun _ _ => rfl) interp.nice.1.1 can hSpec N' d' q e q' l S G' P z hPSpec
  obtain ⟨T₃, f₃, pu⟩ := pu AlgNumbers E L _ N n d a b e₀ r m p κ τ δ y A₀ _ _ _ γ₀ l₀ S₀ x D ω ha base r₀ g₀ (fun _ _ => rfl) interp.nice.1.1 can hSpec N' d' q e q' l S G' P z hPSpec
  obtain ⟨pmWitness, f₄, pm⟩ := pm AlgNumbers E L _ N n d a b e₀ r m p κ τ δ y A₀ _ _ _ γ₀ l₀ S₀ x D ω ha base r₀ g₀ (fun _ _ => rfl) interp.nice.1.1 can hSpec N' d' q e q' l S G' P z hPSpec
  obtain ⟨c, θ, ϑ, ν, hNu, iter⟩ := hWitness ⟨N, n, d, N', d', r, q, e, l, S⟩ (multiDegreeIndex s N d) (Fin q') rfl rfl rfl
  refine ⟨N', d', r, q, e, q', u, u', l, S, c, θ, ϑ, ν, G', hNu, hPSpec.weightedColumnBlocks, fun T hT2 => ?_⟩
  obtain ⟨Δ, A, hAMem, r₁, hT⟩ := (mulEqZeroOfRange AlgNumbers E p τ δ ((T ∪ (T₁ ∪ T₂ ∪ (T₃ ∪ pmWitness))) ∪ (((⋃ j, range (G' j).coeff) ∪ ⋃ β, range (P.h β).coeff) ∪
    ((⋃ β, range (P.u β).coeff) ∪ ⋃ β, ⋃ i, ⋃ j, range (P.ψ β i j).coeff))) base ((hT2.union ((f₁.union f₂).union (f₃.union f₄))).union
      (((finite_iUnion fun _ => fin _).union (finite_iUnion fun _ => fin _)).union ((finite_iUnion fun _ => fin _).union
        (finite_iUnion fun _ => finite_iUnion fun _ => finite_iUnion fun _ => fin _))))).2 m y A₀ r₀
  simp only [union_subset_iff, iUnion_subset_iff] at hT
  obtain ⟨⟨t0, ⟨t1, t2⟩, adSumTriple, zilberPink⟩, ⟨c1, c2⟩, finitenessBranch, slotLabels⟩ := hT
  have eA : A = Algebra.adjoin AlgNumbers (insert (aeval τ Δ)⁻¹ (A₀ : Set E)) := by
    rw [r₁.gen, Fin.range_cons, r₀.gen, Algebra.adjoin_insert_adjoin]
  have h : A₀ ≤ A := fun w m => eA ▸ Algebra.subset_adjoin (.inr m)
  have fg : A.FG := Subalgebra.fg_def.2 ⟨_, finite_range _, r₁.gen.symm⟩
  obtain ⟨F₁, hF1, g₁, hIterSpec⟩ := weightedColumnBlocks A h
  choose δ₁ hδ₁ using fun i => exists_restrict_derivation A (δ i) (r₁.keep i)
  choose G₁ hGEq using fun j => lift A _ (c1 j)
  choose liftBase hLiftBase5 using fun β => lift A _ (c2 β)
  choose liftAux2 hLiftAux28 using fun β => lift A _ (finitenessBranch β)
  choose pointData hLiftPair2 using fun β i j => lift A _ (slotLabels β i j)
  let P₁ : PatchPolynomials ⟨N, n, d, N', d', r, q, e, l, S⟩ A := ⟨liftBase, liftAux2, pointData⟩
  have hPMap : P₁.quarterMin (A.val : A →+* E) = P := by simp only [PatchPolynomials.quarterMin, P₁, hLiftBase5, hLiftAux28, hLiftPair2]
  have hGMap : quarterMin (A.val : A →+* E) G₁ = G' := funext hGEq
  let τ₁ : Fin p → A := fun i => Subalgebra.inclusion h (τ₀ i)
  let y₁ : Fin m → A := fun i => Subalgebra.inclusion h (y₀ i)
  let y₂ : Fin (m + 1) → A := fun i => ⟨(Fin.cons (aeval τ Δ)⁻¹ y : Fin (m + 1) → E) i, r₁.gen.ge (Algebra.subset_adjoin ⟨i, rfl⟩)⟩
  have hCompat62 := hCompat62 A τ₁ y₁ _ G₁ P₁ fg t1 (fun _ => rfl) (fun _ => rfl) g₁ hGMap hPMap
  have hStruct : IteratedMapData AlgNumbers u u' θ ϑ ν (components3 d F₁) G₁ P₁ := ⟨iter, isSmoothCanonical_zero hIterSpec, hCompat62.1, hCompat62.2, hStep66 A τ₁ y₁ _ G₁ P₁ fg t2 (fun _ => rfl) (fun _ => rfl) g₁ hGMap hPMap⟩
  have m1 : linearSubst4 (1 : GL (Fin N) A).val F₁ = F₁ := (o.linearSubst4 s N A F₁).1
  obtain ⟨B₁, interleave2⟩ := interleave2 AlgNumbers E p (m + 1) A τ₁ δ δ₁ y₂ base r₁ hδ₁ N' d' r q e l S (Fin q') θ ϑ ν F₁ G₁ P₁ 1 hStruct
    ((support_map_of_injective F₁ (f := (A.val : A →+* E)) Subtype.val_injective).ge.trans (hF1.symm ▸ interp.isMultihomogeneous_action)) (m1.symm ▸ isSmoothCanonical_zero hIterSpec)
  rw [m1] at interleave2
  obtain ⟨B, hB⟩ := hChoose3 Δ A h δ₁ _ _ _ u u' θ ϑ ν _ G₁ P₁ (B₁ * p) hAMem eA (fun U Φ sh => (sl AlgNumbers E p (m + 1) A τ₁ δ δ₁ y₂ base r₁ hδ₁ U Φ sh).1) hStruct
    (pu A τ₁ y₁ _ G₁ P₁ fg adSumTriple (fun _ => rfl) (fun _ => rfl) g₁ hGMap hPMap) (pm A τ₁ y₁ _ G₁ P₁ fg zilberPink (fun _ => rfl) (fun _ => rfl) g₁ hGMap hPMap) fun φ R v hSizeBound8 hR => by
      have le : ∀ w : A, (w : E) ∈ range y → ‖φ w‖ ≤ R := fun w ⟨i, e⟩ => (show y₁ i = w from Subtype.ext e) ▸ hR i
      have cf : ∀ α, (F₁.coeff α : E) = F.coeff α := fun α => hF1 ▸ (coeff_map (A.val : A →+* E) F₁ α).symm
      rcases eq_or_ne v 0 with rfl | v0
      · rw [iteratedDerivativeVector, MultilinearMap.map_coord_zero _ 0 (by simp [derivationDirectional])]
        simp
      have p0 : 0 < p := Nat.pos_of_ne_zero fun e => v0 (funext fun i => (e ▸ i : Fin 0).elim0)
      have w : coeffEval F₁ (el.φ t) * ⟨(coeffEval F (el.φ t))⁻¹, h (hRangeSub (hy (.inl rfl)))⟩ = 1 := Subtype.ext (by
        have := ((o.linearSubst4 s N A F₁).2.2.2.2.2.1 E (A.val : A →+* E)).2.2.2.1 (el.φ t)
        rw [hF1] at this
        exact (congrArg (· * _) this.symm).trans (mul_inv_cancel₀ hNe))
      refine discriminant_estimates_le_bound (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (by rw [← norm_mul, ← map_mul, w, map_one, norm_one]) (le _ (hy (.inl rfl)))
        (interleave2 φ t 1 ![v] R (p * ‖v‖ * R) hSizeBound8 (by have := norm_pos_iff.2 v0; positivity) fun α => ⟨le _ (hy (.inr (.inr (.inl ⟨α, (cf α).symm⟩)))), fun i => ?_⟩)
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (‖v‖ * R) fun j _ => ?_).trans_eq (by simp [mul_assoc]))
      rw [norm_mul, Subsingleton.elim i 0]
      exact mul_le_mul (norm_le_pi_norm v j) (le _ (hy (.inr (.inr (.inr (mem_iUnion.2 ⟨j, _, ⟨α, rfl⟩, by rw [hδ₁, cf]⟩)))))) (norm_nonneg _) (norm_nonneg _)
  exact ⟨m + 1, A, τ₁, y₂, δ₁, F₁, G₁, P₁, B, rfl, r₁, t0, hδ₁, hF1, hGMap, hStruct, hB⟩

end ProjectiveVarieties2
