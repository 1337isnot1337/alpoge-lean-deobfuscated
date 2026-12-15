/- Reading edition
Selects five distinct points outside a curve and restricts reference configurations to the
curve to combine line, circle and auxiliary distance estimates.
-/

module
public import P.Consequences.R.RationalDistanceHeightReductions

@[expose] public section

namespace ArithmeticResults.HomogeneousMap

open ArithmeticCore.V.Vojta

private theorem exists_five_of_four_lt_encard {α : Type} {T : Set α} (hT : 4 < T.encard) :
    ∃ w : Fin 5 → α, Function.Injective w ∧ ∀ j, w j ∈ T := by
  obtain ⟨t, htT, ht⟩ := Set.exists_subset_encard_eq (s := T) (k := 5) (Order.add_one_le_of_lt hT)
  have hfin : t.Finite := Set.finite_of_encard_eq_coe ht
  have hcard : hfin.toFinset.card = 5 := by
    rw [← ENat.natCast_inj, ← Set.Finite.encard_eq_coe_toFinset_card, ht]; rfl
  let e := hfin.toFinset.equivFin.symm
  refine ⟨fun j => (e (Fin.cast hcard.symm j) : α), fun i j hij => ?_, fun j => htT ?_⟩
  · simpa using e.injective (Subtype.ext hij)
  · exact (Set.Finite.mem_toFinset hfin).1 (e _).2

private theorem BoundedPointConfiguration.restrict_to_intersection {α : Type} [PseudoMetricSpace α] {m n g b : ℕ} {S Γ : Set α}
    {p : Fin m → α} (hp : BoundedPointConfiguration g S p) (f : Fin n ↪ Fin m) (hf : ∀ k, p (f k) ∈ Γ)
    (hgb : g ≤ b) : BoundedPointConfiguration b (S ∩ Γ) (p ∘ f) :=
  ⟨hp.1.comp f.injective, fun k => ⟨hp.2.1 _, hf k⟩, fun _ _ => (hp.2.2 _ _).mono hgb⟩

private theorem BoundedDistancesTo.comp {α : Type} [PseudoMetricSpace α] {m n b : ℕ} {T : Set α}
    {p : Fin m → α} (h : BoundedDistancesTo b T p) (f : Fin n → Fin m) : BoundedDistancesTo b T (p ∘ f) :=
  fun z hz k => h z hz (f k)

theorem combine_curve_distance_bounds : ComplexBoundedExceptionReduction := by
  intro G G' hGG' hSplitAux4 hStep82 hRestriction12 hDichotomy13 g S p hS hp hp3
  have hG := hGG'.1
  have hb : G g ≤ G' g := hGG'.le (i := 1) le_rfl (by norm_num)
  have hTripleIterLe : G (G (G g)) ≤ G' g := hGG'.le (i := 3) le_rfl (by norm_num)
  have hLeDoubleIter : g ≤ G (G g) := (hG.lowerTail g).le.trans (hG.lowerTail _).le
  rcases hDichotomy13 g S p hS hp hp3 with hDegenerate | ⟨Γ, hΓ, ⟨e, he⟩, hoff⟩
  · exact Or.inr fun z hz i => (hDegenerate z hz i).mono hb
  by_cases h4 : (S \ Γ).encard ≤ 4
  · exact Or.inl ⟨Γ, hΓ, h4, fun z hz i => (hoff z hz i).mono hb⟩
  obtain ⟨w, hw, hwSpec⟩ := exists_five_of_four_lt_encard (not_le.1 h4)
  have hRangeBound8 : BoundedDistancesTo (G g) (Set.range w) p := by
    rintro _ ⟨j, rfl⟩ i
    exact hoff _ (hwSpec j) i
  refine Or.inr fun z hz i => ?_
  by_cases hzMem49 : z ∈ Γ
  swap
  · exact (hoff z ⟨hz, hzMem49⟩ i).mono hb
  have hon : BoundedRationalDistance (G (G g)) z (p (e 0)) ∧ BoundedRationalDistance (G (G g)) z (p (e 1)) := by
    rcases hΓ with ⟨a, b, c, hab, rfl⟩ | ⟨c, r, hr, rfl⟩
    · let f : Fin 2 ↪ Fin 20 := (Fin.castLEEmb (by norm_num)).trans e
      have h := hStep82 (G g) S hS a b c hab (p ∘ f) w
        (hp.restrict_to_intersection f (fun k => he _) (hG.lowerTail g).le) hw hwSpec (hRangeBound8.comp f) z ⟨hz, hzMem49⟩
      exact ⟨h 0, h 1⟩
    · have h := hRestriction12 (G g) S hS c r hr (p ∘ e) w (hp.restrict_to_intersection e he (hG.lowerTail g).le) hw hwSpec
        (hRangeBound8.comp e) z ⟨hz, hzMem49⟩
      exact ⟨h 0, h 1⟩
  have hpDistinct : p (e 0) ≠ p (e 1) := fun h => by simpa using e.injective (hp.1 h)
  obtain ⟨t, ht⟩ := hS z hz (p i) (hp.2.1 i)
  exact (hSplitAux4 (G (G g)) _ _ z (p i) hpDistinct ((hp.2.2 _ _).mono hLeDoubleIter) hon.1 hon.2
    ((hp.2.2 _ _).mono hLeDoubleIter) ((hp.2.2 _ _).mono hLeDoubleIter) ⟨t, by rw [dist_eq_norm, ht]⟩).mono hTripleIterLe

theorem derive_weaker_curve_distance_bound : ComplexFourExceptionReduction :=
  fun G G' hL hSplitAux4 hStep82 hRestriction12 hDichotomy13 g S p hS hp hp3 =>
    (combine_curve_distance_bounds G G' hL hSplitAux4 hStep82 hRestriction12 hDichotomy13 g S p hS hp hp3).imp
      (fun ⟨Γ, hΓ, h4, _⟩ => ⟨Γ, hΓ, h4⟩) id

end ArithmeticResults.HomogeneousMap
