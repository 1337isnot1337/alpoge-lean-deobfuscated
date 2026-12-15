/- Reading edition
Shows points at bounded rational distance from two distinct centers are finite and that a
rational-distance set meeting a line or circle infinitely has at most four points off it.
-/

module
public import P.Consequences.Q.QualitativeConsequencesOfExplicitBounds
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Geometry.Euclidean.Basic

@[expose] public section

noncomputable section

namespace ArithmeticResults.HomogeneousMap

open AuxiliaryLemmas Filter

private def boundedNatRatios (b : ℕ) : Finset ℝ :=
  (Finset.range (b + 1) ×ˢ Finset.range (b + 1)).image fun nd ↦ (nd.1 : ℝ) / nd.2

private theorem rat_mem_boundedRatioSet {b : ℕ} {t : ℚ} (ht : RatHeightBound b t) (h₀ : 0 ≤ t) :
    (t : ℝ) ∈ boundedNatRatios b := by
  refine Finset.mem_image.mpr ⟨(t.num.natAbs, t.den), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ht.1), Finset.mem_range.mpr (Nat.lt_succ_of_le ht.2)⟩,
    ?_⟩
  have hnum : ((t.num.natAbs : ℤ) : ℝ) = t.num := by
    rw [Int.natAbs_of_nonneg (Rat.num_nonneg.mpr h₀)]
  simpa [Rat.cast_def] using congrArg (· / (t.den : ℝ)) hnum

private theorem two_circles_inter_encard_le_two {c₁ c₂ : EuclideanSpace ℝ (Fin 2)} (hc : c₁ ≠ c₂) (r₁ r₂ : ℝ) :
    {z | dist z c₁ = r₁ ∧ dist z c₂ = r₂}.encard ≤ 2 := by
  by_cases h : ∃ x ∈ {z | dist z c₁ = r₁ ∧ dist z c₂ = r₂},
      ∃ y ∈ {z | dist z c₁ = r₁ ∧ dist z c₂ = r₂}, x ≠ y
  · obtain ⟨x, hx, y, hy, hxy⟩ := h
    refine (Set.encard_le_encard fun z hz ↦ ?_).trans (Set.encard_pair hxy).le
    exact EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two finrank_euclideanSpace_fin
      hc hxy hx.1 hy.1 hz.1 hx.2 hy.2 hz.2
  · push Not at h
    exact (Set.encard_le_one_iff.mpr fun x y hx hy ↦ h x hx y hy).trans one_le_two

private theorem finite_of_rational_dist_two_centers {T : Set (EuclideanSpace ℝ (Fin 2))}
    {c₁ c₂ : EuclideanSpace ℝ (Fin 2)} (hc : c₁ ≠ c₂) {b : ℕ}
    (hT : ∀ z ∈ T, BoundedRationalDistance b z c₁ ∧ BoundedRationalDistance b z c₂) : T.Finite := by
  set D := boundedNatRatios b
  have hsub : T ⊆ ⋃ r ∈ D ×ˢ D, {z | dist z c₁ = r.1 ∧ dist z c₂ = r.2} := by
    intro z hz
    obtain ⟨⟨t₁, ht₁, h₁⟩, ⟨t₂, ht₂, h₂⟩⟩ := hT z hz
    have hmem : ((t₁ : ℝ), (t₂ : ℝ)) ∈ D ×ˢ D := Finset.mem_product.mpr
      ⟨rat_mem_boundedRatioSet ht₁ (Rat.cast_nonneg.mp (h₁ ▸ dist_nonneg)),
        rat_mem_boundedRatioSet ht₂ (Rat.cast_nonneg.mp (h₂ ▸ dist_nonneg))⟩
    exact Set.mem_iUnion₂.mpr ⟨_, hmem, h₁, h₂⟩
  have hCount : T.encard ≤ (((D ×ˢ D).card * 2 : ℕ) : ℕ∞) := by
    refine (Set.encard_le_encard hsub).trans ((Finset.set_encard_biUnion_le _ _).trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ 2 fun r _ ↦ two_circles_inter_encard_le_two hc _ _).trans ?_
    simp
  exact Set.finite_of_encard_le_coe hCount

private theorem exists_uniform_rational_dist_bound {ι : Type} [Finite ι] {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsRationalDistanceSet S) {v : ι → EuclideanSpace ℝ (Fin 2)} (hWitness : ∀ i, v i ∈ S) :
    ∃ g, ∀ i j, BoundedRationalDistance g (v i) (v j) := by
  have h : ∀ᶠ g in atTop, ∀ i j, BoundedRationalDistance g (v i) (v j) := by
    refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
    obtain ⟨t, ht⟩ := hS _ (hWitness i) _ (hWitness j)
    exact eventually_atTop.2 ⟨max t.num.natAbs t.den, fun g hg ↦
      ⟨t, ⟨(le_max_left _ _).trans hg, (le_max_right _ _).trans hg⟩, ht⟩⟩
  exact h.exists

private theorem encard_off_curve_le_four {n : ℕ} (hn : 2 ≤ n) {B : ℕ → ℕ}
    {S Γ : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsRationalDistanceSet S)
    (hB : ∀ g, FivePointDistancePropagation n g (B g) S Γ) (hinf : (S ∩ Γ).Infinite) : (S \ Γ).encard ≤ 4 := by
  by_contra! h
  obtain ⟨W, hScale, hW⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt h)
  have hWAux8 : W.Finite := Set.finite_of_encard_eq_coe hW
  have hcard : hWAux8.toFinset.card = 5 := by
    exact_mod_cast hWAux8.encard_eq_coe_toFinset_card.symm.trans hW
  let e := hWAux8.toFinset.equivFinOfCardEq hcard
  let w : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun j ↦ e.symm j
  have hw : Function.Injective w := Subtype.val_injective.comp e.symm.injective
  have hwAux4 (j : Fin 5) : w j ∈ S \ Γ := hScale (hWAux8.mem_toFinset.1 (e.symm j).2)
  let f := hinf.natEmbedding
  let u : Fin n → EuclideanSpace ℝ (Fin 2) := fun i ↦ f i
  have hu : Function.Injective u := Subtype.val_injective.comp (f.injective.comp Fin.val_injective)
  have hScaleBound7 (i : Fin n) : u i ∈ S ∩ Γ := (f i).2
  obtain ⟨g, hg⟩ := exists_uniform_rational_dist_bound hS (v := Sum.elim u w) fun
    | .inl i => (hScaleBound7 i).1
    | .inr j => (hwAux4 j).1
  have hN := hB g u w ⟨hu, hScaleBound7, fun i j ↦ hg (.inl i) (.inl j)⟩ hw hwAux4
    (by rintro _ ⟨j, rfl⟩ i; exact hg (.inr j) (.inl i))
  have hPair2 : u ⟨0, by omega⟩ ≠ u ⟨1, by omega⟩ := hu.ne (by simp [Fin.ext_iff])
  exact hinf (finite_of_rational_dist_two_centers hPair2 fun z hz ↦ ⟨hN z hz _, hN z hz _⟩)

theorem off_line_or_circle_bound : LineCircleBoundConsequences := fun _ ↦
  ⟨fun hB S hS a b c hab ↦ encard_off_curve_le_four le_rfl hS fun g ↦ hB g S hS a b c hab,
    fun hB S hS c r hr ↦ encard_off_curve_le_four (by norm_num) hS fun g ↦ hB g S hS c r hr⟩

end ArithmeticResults.HomogeneousMap
