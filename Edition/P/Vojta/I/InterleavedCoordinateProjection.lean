/- Reading edition
Reindexes sparse coordinate tuples through interleaved even and odd embeddings, preserving
suprema, mean log heights and heights, and combines definable encodings to derive the
uniform search bound.
-/

import P.Vojta.C.CoordinateRatioHeightEstimates

noncomputable section

namespace ArithmeticCore.Vojta

open MvPolynomial Module ValuedFunctionFields Coordinates4 BogomolovMiyaokaYauTheory CoordinateRatioHeights SearchHeights2 Encodable V.SchemeSetting2
open scoped Classical

namespace InterleavedProjection

theorem mono_bound2 {V : Type} {b b' : ℕ} {R : (V → ℂ) → Prop} (h : IsBoundedDiophantine b R) (le : b ≤ b') : IsBoundedDiophantine b' R :=
  let ⟨E, v, l, h⟩ := h; ⟨E, v, l.trans le, h⟩

theorem sizeMeasure_ite_X_le_two {V : Type} (q : Prop) (u : V) : polynomialSize3 (if q then 0 else X u : MvPolynomial V ℤ) ≤ 2 := by
  split_ifs
  · simp [polynomialSize3]
  · simp [polynomialSize3, support_X]

theorem iSup_eq_of_support_range {k I ι : Type} [Zero k] [Finite I] [Finite ι] (g : k → ℝ) (h0 : g 0 = 0) (hg : ∀ c, 0 ≤ g c)
    (a : ι → k) (e : I → ι) (h : ∀ i ∉ Set.range e, a i = 0) : ⨆ i, g (a i) = ⨆ i, g (a (e i)) := by
  refine le_antisymm (Real.iSup_le (fun i => ?_) (Real.iSup_nonneg fun _ => hg _))
    (Real.iSup_le (fun i => le_ciSup (Finite.bddAbove_range fun i => g (a i)) (e i)) (Real.iSup_nonneg fun _ => hg _))
  by_cases hi : i ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hi
    exact le_ciSup (Finite.bddAbove_range fun i => g (a (e i))) i
  · rw [h i hi, h0]
    exact Real.iSup_nonneg fun _ => hg _

theorem meanLogHeight_reindex {L Ω I ι : Type} [Field L] [Field Ω] [Algebra L Ω] [Finite I] [Finite ι] (τ : Ω) (a : ι → Ω) (e : I → ι)
    (h : ∀ i ∉ Set.range e, a i = 0) : logSupFirstMoment L τ a = logSupFirstMoment L τ fun i => a (e i) :=
  congrArg mean2 (funext fun b => congrArg Real.log
    (iSup_eq_of_support_range (fun c => (b.1 c : ℝ)) (by simp) (fun _ => NNReal.coe_nonneg _) a e h))

theorem height_reindex (hP : TangentFrame.PlaceProperties) {I ι : Type} [Finite I] [Finite ι] (a : ι → Qbar) (e : I → ι)
    (h : ∀ i ∉ Set.range e, a i = 0) {s : I → Qbar} (hs : ∀ i, a (e i) = s i) (h0 : s ≠ 0) : absoluteLogHeight2 a = absoluteLogHeight2 s := by
  obtain rfl : (fun i => a (e i)) = s := funext hs
  obtain ⟨E, _, _, _, T, hE⟩ := exists_number_field_supporting_family hP ι a
  have h1 := ((hP.sum E T ι a hE).1 fun z => h0 (by rw [z]; rfl)).2
  have h2 := ((hP.sum E T I _ fun i => hE (e i)).1 h0).2
  rw [show (fun v : AbsoluteValue Qbar ℝ => Real.log (⨆ i, v (a i))) = fun v => Real.log (⨆ i, v (a (e i))) from
    funext fun v => congrArg Real.log (iSup_eq_of_support_range v v.map_zero v.nonneg a e h), h2] at h1
  have hd : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  exact (mul_left_cancel₀ hd.ne' h1).symm

theorem reindexed_ne_zero {k I : Type} [Zero k] {r : ℕ} (a : ℕ → k) (e : I → Fin r) (h : ∀ i ∉ Set.range e, a i = 0)
    (h0 : ∃ i < r, a i ≠ 0) : (fun i => a (e i)) ≠ 0 := by
  obtain ⟨i, hi, h0⟩ := h0
  intro z
  refine h0 (by_cases (p := ⟨i, hi⟩ ∈ Set.range e) (fun ⟨j, hj⟩ => ?_) (h ⟨i, hi⟩))
  have := congrFun z j
  rwa [hj] at this

variable {I J : Type} {r : ℕ} (leftIndex4 : I → Fin r) (rightIndex3 : J → Fin r)

def discriminant_estimates_le_bound : I ⊕ J → ℕ := Sum.elim (fun i => 2 * leftIndex4 i) fun j => 2 * rightIndex3 j + 1

theorem interleave_lt : ∀ v, discriminant_estimates_le_bound leftIndex4 rightIndex3 v < 2 * r
  | .inl i => by have := (leftIndex4 i).2; simp only [discriminant_estimates_le_bound, Sum.elim_inl]; omega
  | .inr i => by have := (rightIndex3 i).2; simp only [discriminant_estimates_le_bound, Sum.elim_inr]; omega

theorem interleave_injective (hI : leftIndex4.Injective) (hIndexJ : rightIndex3.Injective) : (discriminant_estimates_le_bound leftIndex4 rightIndex3).Injective := by
  rintro (i | i) (j | j) h <;> simp only [discriminant_estimates_le_bound, Sum.elim_inl, Sum.elim_inr] at h
  · rw [hI (Fin.ext (by omega) : leftIndex4 i = leftIndex4 j)]
  · omega
  · omega
  · rw [hIndexJ (Fin.ext (by omega) : rightIndex3 i = rightIndex3 j)]

theorem even_odd_zero_of_zero_off_combined_range {k : Type} [Zero k] {x : ℕ → k} (h : ∀ u < 2 * r, u ∉ Set.range (discriminant_estimates_le_bound leftIndex4 rightIndex3) → x u = 0) :
    (∀ i ∉ Set.range leftIndex4, x (2 * i) = 0) ∧ ∀ i ∉ Set.range rightIndex3, x (2 * i + 1) = 0 := by
  refine ⟨fun i hi => h _ (by omega) ?_, fun i hi => h _ (by omega) ?_⟩ <;> rintro ⟨j | j, hj⟩ <;>
    simp only [discriminant_estimates_le_bound, Sum.elim_inl, Sum.elim_inr] at hj
  · exact hi ⟨j, Fin.ext (by omega)⟩
  · omega
  · omega
  · exact hi ⟨j, Fin.ext (by omega)⟩

theorem exists_bounded_proj_with_zero_padding {G : ℕ → ℕ} (hG : DefinabilityClosure G) {R : (I ⊕ J → ℂ) → Prop} {c : ℕ} (h : IsBoundedDiophantine c R) : ∃ E : List SignedPolynomialCode,
    encode E ≤ G (G (c + G 2 + (2 * r + 1)) + 2 * r) ∧ ∀ x, Proj E r x ↔ R (x ∘ discriminant_estimates_le_bound leftIndex4 rightIndex3) ∧
      ∀ u < 2 * r, u ∉ Set.range (discriminant_estimates_le_bound leftIndex4 rightIndex3) → x u = 0 := by
  let e : I ⊕ J → Fin (2 * r) := fun v => ⟨_, interleave_lt leftIndex4 rightIndex3 v⟩
  have h1 := hG.all (Fin (2 * r)) (Option (Fin (2 * r))) (fun o y => o.elim (R (y ∘ e)) fun u =>
    aeval y (if u.1 ∈ Set.range (discriminant_estimates_le_bound leftIndex4 rightIndex3) then 0 else X u : MvPolynomial _ ℤ) = 0) (c + G 2 + (2 * r + 1))
    (by simp) fun o => by
      cases o with
      | none => exact mono_bound2 (h.reindex2 e) (by omega)
      | some u => exact mono_bound2 (hG.zero _ _ 2 (by convert sizeMeasure_ite_X_le_two _ u)) (by omega)
  obtain ⟨E, le, hE⟩ := hG.order _ _ Fin.val _ (mono_bound2 h1 (Nat.le_add_right _ (2 * r))) fun v => by omega
  refine ⟨E, le, fun x => ?_⟩
  have e1 (y : ℕ → ℂ) : (fun i => if i < 2 * r then x i else y i) ∘ (Fin.val : Fin (2 * r) → ℕ) = x ∘ Fin.val :=
    funext fun i => ite_eq_left i.2
  simp only [Proj, ← hE, e1, exists_const, Option.forall, Option.elim]
  refine and_congr Iff.rfl ⟨fun h u hu hr => ?_, fun h u => ?_⟩
  · have := h ⟨u, hu⟩
    rwa [ite_eq_right hr, aeval_X] at this
  · split_ifs with hr
    · exact map_zero _
    · rw [aeval_X]
      exact h u u.2 hr

theorem exists_injective_fin_of_card_le (I : Type) [Finite I] {r : ℕ} (h : Nat.card I ≤ r) : ∃ e : I → Fin r, e.Injective :=
  ⟨Fin.castLE h ∘ Finite.equivFin I, (Fin.castLE_injective h).comp (Finite.equivFin I).injective⟩

end InterleavedProjection

open InterleavedProjection in
theorem search_bound_of_inputs : SourceHeightImplication := by
  rintro hP ⟨G, germVar, hG⟩ - - ⟨W, ⟨B, relationDegreeBound, powerFourBound, hB⟩, hW⟩ - hS P _ I J _ _ R m fI hFamily ⟨c, threeBallBound, hc⟩ tm
  have hTr := ShiftChainCondition.of_computable relationDegreeBound
  obtain ⟨r, tr, hr⟩ : ∃ r : P → ℕ, ShiftChainCondition r ∧ ∀ π, r π = Nat.card (I π) + Nat.card (J π) :=
    ⟨_, fI.2.add hFamily.2, fun _ => rfl⟩
  replace threeBallBound : ShiftChainCondition (α := P) c := threeBallBound
  have t2 := (ShiftChainCondition.const 2).mul tr
  refine ⟨fun π => (B (G (G (c π + G 2 + (2 * r π + 1)) + 2 * r π) + r π + (m π + 1)) + 2).factorial,
    ((hTr.comp (((germVar.comp ((germVar.comp ((threeBallBound.add (.const _)).add (t2.add (.const 1)))).add t2)).add tr).add
      (tm.add (.const 1)))).add (.const 2)).factorial2.nat_cast_real, fun π hb σ s hs t ht' hR => ?_⟩
  obtain ⟨R', d, hR'⟩ := hc π
  have d' : IsBoundedDiophantine (c π) (R π) := by
    rcases isEmpty_or_nonempty (I π) with h | h
    · exact absurd (Subsingleton.elim _ _) hs
    have := d.reindex2 (Sum.elim Empty.elim id : Empty ⊕ (I π ⊕ J π) → I π ⊕ J π)
    convert this using 2 with y
    exact hR' (⟨⟩, y) _ ⟨trivial, rfl⟩
  obtain ⟨leftIndex4, hI⟩ := exists_injective_fin_of_card_le (I π) (r := r π) (by rw [hr]; omega)
  obtain ⟨rightIndex3, hIndexJ⟩ := exists_injective_fin_of_card_le (J π) (r := r π) (by rw [hr]; omega)
  obtain ⟨E, le, hE⟩ := exists_bounded_proj_with_zero_padding leftIndex4 rightIndex3 hG d'
  let y : ℕ → Qbar := Function.extend (discriminant_estimates_le_bound leftIndex4 rightIndex3) (Sum.elim s t) 0
  have hyExtend (v) : y (discriminant_estimates_le_bound leftIndex4 rightIndex3 v) = Sum.elim s t v := (interleave_injective leftIndex4 rightIndex3 hI hIndexJ).extend_apply _ _ v
  have hyZero (u) (h : u ∉ Set.range (discriminant_estimates_le_bound leftIndex4 rightIndex3)) : y u = 0 := Function.extend_apply' _ _ _ h
  obtain ⟨p1, p2⟩ := even_odd_zero_of_zero_off_combined_range leftIndex4 rightIndex3 fun u _ => hyZero u
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hs
  obtain ⟨j₀, hj0Ne⟩ := Function.ne_iff.1 ht'
  have l1 : y (2 * leftIndex4 i₀) ≠ 0 := fun h => hi₀ ((hyExtend (.inl i₀)).symm.trans h)
  have hyNe : y (2 * rightIndex3 j₀ + 1) ≠ 0 := fun h => hj0Ne ((hyExtend (.inr j₀)).symm.trans h)
  obtain ⟨n, hn⟩ := hW E (r π) (m π + 1) (fun L τ b x hx2 lx => by
      obtain ⟨hx, hEvalCoords⟩ := (hE x).1 hx2
      obtain ⟨hBoundedPreds, hFormulaScalars⟩ := even_odd_zero_of_zero_off_combined_range leftIndex4 rightIndex3 hEvalCoords
      rw [meanLogHeight_reindex τ _ leftIndex4 hBoundedPreds, meanLogHeight_reindex τ _ rightIndex3 hFormulaScalars]
      refine hb L τ b _ (reindexed_ne_zero (fun i => x (2 * i)) leftIndex4 hBoundedPreds lx.1) _ (reindexed_ne_zero (fun i => x (2 * i + 1)) rightIndex3 hFormulaScalars lx.2) ?_
      convert hx using 1
      funext v
      cases v <;> rfl) (σ ∘ y)
    ((hE _).2 ⟨by rwa [Function.comp_assoc, show y ∘ discriminant_estimates_le_bound leftIndex4 rightIndex3 = _ from funext hyExtend],
      fun u _ h => by rw [Function.comp, hyZero u h, map_zero]⟩)
    ⟨⟨_, (leftIndex4 i₀).2, (map_ne_zero σ).2 l1⟩, _, (rightIndex3 j₀).2, (map_ne_zero σ).2 hyNe⟩
  have key := hS σ _ _ _ _ y ⟨⟨_, (leftIndex4 i₀).2, l1⟩, _, (rightIndex3 j₀).2, hyNe⟩ hn
  rw [height_reindex hP _ leftIndex4 p1 (fun i => hyExtend (.inl i)) hs, height_reindex hP _ rightIndex3 p2 (fun i => hyExtend (.inr i)) ht'] at key
  have h1 := (hP.part.1 _ _ (Sum.elim s t) (fun i : Fin (2 * r π) => y i) fun u => by
    by_cases h : u.1 ∈ Set.range (discriminant_estimates_le_bound leftIndex4 rightIndex3)
    · obtain ⟨v, hvEq⟩ := h
      exact .inr (.inr ⟨v, by rw [← hvEq, hyExtend]⟩)
    · exact .inl (hyZero u h)).2
  refine key.trans (add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right h1 (by positivity))) ?_)
  exact Nat.cast_le.2 (Nat.factorial_le (Nat.add_le_add_right ((hB _).trans (powerFourBound (by rw [sz_nat]; omega))) 2))

end ArithmeticCore.Vojta
