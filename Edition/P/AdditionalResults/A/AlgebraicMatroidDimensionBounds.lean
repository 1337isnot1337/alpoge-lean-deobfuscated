/- Reading edition
Relates the algebraic independence matroid rank to transcendence degree and ratio sets,
then counts algebraically independent monomial products to lower-bound submodule
dimensions and deduce an unspecified growth property.
-/

import P.AdditionalResults.V.VolumeFiberMeasureAndInterpolationLemmas

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace Bound2.MatroidDimensionBounds.HasDominatingPower
open Bound2.A MvPolynomial Filter Topology Classical Set
variable {Ω : Type} [Field Ω] [Algebra ℂ Ω]

abbrev M (Ω : Type) [Field Ω] [Algebra ℂ Ω] := AlgebraicIndependent.matroid ℂ Ω

theorem mem_closure_iff_is_algebraic {s : Set Ω} {x : Ω} : x ∈ (M Ω).closure s ↔ IsAlgebraic (IntermediateField.adjoin ℂ s) x := by
  rw [AlgebraicIndependent.matroid_closure_eq, IntermediateField.isAlgebraic_adjoin_iff]
  rfl
theorem adjoin_subset_closure (s : Set Ω) : (IntermediateField.adjoin ℂ s : Set Ω) ⊆ (M Ω).closure s :=
  fun x hx => mem_closure_iff_is_algebraic.2 (isAlgebraic_algebraMap (⟨x, hx⟩ : IntermediateField.adjoin ℂ s))
theorem crk_eq_of_mutual_closure {s t : Set Ω} (h : s ⊆ (M Ω).closure t) (h' : t ⊆ (M Ω).closure s) : (M Ω).cRk s = (M Ω).cRk t :=
  le_antisymm (((M Ω).cRk_mono h).trans_eq ((M Ω).cRk_closure t)) (((M Ω).cRk_mono h').trans_eq ((M Ω).cRk_closure s))
theorem crk_eq_trdeg_adjoin (s : Set Ω) : (M Ω).cRk s = Algebra.trdeg ℂ (Algebra.adjoin ℂ s) := by
  obtain ⟨I, hI⟩ := (M Ω).exists_isBasis s (subset_univ _)
  obtain ⟨h1, h2, h3⟩ := AlgebraicIndependent.matroid_isBasis_iff.1 hI
  let v : I → Algebra.adjoin ℂ s := fun i => ⟨i, Algebra.subset_adjoin (h2 i.2)⟩
  have h4 : AlgebraicIndependent ℂ v := .of_comp (Algebra.adjoin ℂ s).val h1
  rw [← hI.cardinalMk_eq_cRk]
  refine (h4.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun x => by_contra fun hx => ?_⟩).cardinalMk_eq_trdeg
  replace hx := (h4.option_iff_transcendental x).2 hx
  have h5 := h1.option_iff_transcendental x.1
  have hClosureMem2 : x.1 ∈ (M Ω).closure I := hI.closure_eq_closure ▸ adjoin_subset_closure s (IntermediateField.algebra_adjoin_le_adjoin _ _ x.2)
  rw [mem_closure_iff_is_algebraic, IntermediateField.isAlgebraic_adjoin_iff] at hClosureMem2
  rw [show (range fun i : I => id i.1) = I from Subtype.range_coe] at h5
  refine h5.1 ?_ hClosureMem2
  convert hx.map' (f := (Algebra.adjoin ℂ s).val) Subtype.val_injective using 1
  ext (_ | i) <;> rfl
theorem adjoin_rank_eq_crk (s : Set Ω) : BoundContext.translateWitt ℂ s = (M Ω).cRk s := by
  rw [← crk_eq_of_mutual_closure (adjoin_subset_closure s) ((IntermediateField.subset_adjoin ℂ s).trans ((M Ω).subset_closure _ (subset_univ _))),
    crk_eq_trdeg_adjoin]
  exact (Subalgebra.equivOfEq _ _ (Algebra.adjoin_eq (IntermediateField.adjoin ℂ s).toSubalgebra)).trdeg_eq.symm

theorem exists_nested_bases_of_subset_closure {s t : Set Ω} {j r : ℕ} (hs : (M Ω).cRk s = j) (ht : (M Ω).cRk t = r) (h : s ⊆ (M Ω).closure t) :
    ∃ I J : Finset Ω, I.card = j ∧ J.card = r ∧ I ⊆ J ∧ (M Ω).IsBasis I s ∧ (M Ω).IsBasis J (I ∪ t) := by
  obtain ⟨I, hI⟩ := (M Ω).exists_isBasis s (subset_univ _)
  obtain ⟨J, hIndexJ, hIJ⟩ := hI.indep.subset_isBasis_of_subset (subset_union_left (t := t)) (subset_univ _)
  have h1 := (M Ω).subset_closure t (subset_univ _)
  have h2 := crk_eq_of_mutual_closure (union_subset (hI.subset.trans h) h1) (subset_union_right.trans ((M Ω).subset_closure _ (subset_univ _)))
  obtain ⟨I, rfl, h3⟩ := Cardinal.mk_set_eq_nat_iff_finset.1 (hI.cardinalMk_eq_cRk.trans hs)
  obtain ⟨J, rfl, h4⟩ := Cardinal.mk_set_eq_nat_iff_finset.1 (hIndexJ.cardinalMk_eq_cRk.trans (h2.trans ht))
  exact ⟨I, J, h3, h4, hIJ, hI, hIndexJ⟩

theorem ratios_subset_closure_div {κ : Type} (a : κ → Ω) {k : κ} (h : a k ≠ 0) : BoundContext.embed2 a ⊆ (M Ω).closure (range fun i => a i / a k) := by
  rintro _ ⟨i, j, rfl⟩
  rw [← div_div_div_cancel_right₀ h]
  exact adjoin_subset_closure _ (div_mem (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩))
theorem range_div_subset_ratios {κ : Type} (a : κ → Ω) (k : κ) : (range fun i => a i / a k) ⊆ BoundContext.embed2 a := by
  rintro _ ⟨i, rfl⟩
  exact ⟨i, k, rfl⟩

theorem pow_mul_pow_mem_submodule_pow {A : Submodule ℂ Ω} {u a : Ω} (h : u * a ∈ A) (ha : a ∈ A) {m n : ℕ} (le : m ≤ n) : u ^ m * a ^ n ∈ A ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [pow_add, pow_add, ← mul_assoc, ← mul_pow]
  exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ h _) (Submodule.pow_mem_pow _ ha _)
theorem prod_mem_pow_card3 {σ : Type} {V : Submodule ℂ Ω} (x : σ → Ω) (h : ∀ i, x i ∈ V) (T : Finset σ) : ∏ i ∈ T, x i ∈ V ^ T.card := by
  induction T using Finset.induction with
  | empty => simp
  | insert i T hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
    exact Submodule.mul_mem_mul (h i) ih

theorem count2 {σ : Type} [Fintype σ] {u : σ → Ω} (hu : AlgebraicIndependent ℂ u) (m : σ → ℕ) {D : Ω} (hD : D ≠ 0) (W : Submodule ℂ Ω)
    [Module.Finite ℂ W] (h : ∀ α : σ → ℕ, (∀ i, α i < m i) → (∏ i, u i ^ α i) * D ∈ W) : ∏ i, m i ≤ Module.finrank ℂ W := by
  have h1 := ((basisMonomials σ ℂ).linearIndependent.map' (LinearMap.mulRight ℂ D ∘ₗ (aeval u).toLinearMap)
    (LinearMap.ker_eq_bot.2 ((mul_left_injective₀ hD).comp hu))).comp
    (fun α : ∀ i, Fin (m i) => Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ))
    fun α β e => funext fun i => Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective e) i)
  have h2 : LinearIndependent ℂ fun α : ∀ i, Fin (m i) => (⟨_, h (fun i => α i) fun i => (α i).2⟩ : W) := by
    refine .of_comp W.subtype ?_
    convert h1 using 1
    ext α
    simp [aeval_monomial, Finsupp.prod_fintype]
  simpa using h2.fintype_card_le_finrank

theorem low {A A' W : Submodule ℂ Ω} [Module.Finite ℂ W] {a a' : Ω} (ha : a ∈ A) (ha' : a' ∈ A') (h0 : a ≠ 0) (hANe6 : a' ≠ 0)
    {I J : Finset Ω} (le : I ⊆ J) (hIndexJ : (M Ω).Indep J) (h1 : ∀ u ∈ I, u * a ∈ A) (h2 : ∀ u ∈ J, u ∉ I → u * a' ∈ A') (b t : ℕ)
    (hW : (A' * A ^ b) ^ (t * (J.card + 1)) ≤ W) : b ^ I.card * t ^ J.card ≤ Module.finrank ℂ W := by
  have h3 := count2 (σ := J) (AlgebraicIndependent.matroid_indep_iff.1 hIndexJ) (fun i => (if i.1 ∈ I then b else 1) * t)
    (D := ((a' * a ^ b) ^ t) ^ (J.card + 1)) (by positivity) W fun α hα => hW ?_
  · rwa [Finset.prod_coe_sort J fun i => (if i ∈ I then b else 1) * t, Finset.prod_mul_distrib, Finset.prod_ite_mem,
      Finset.inter_eq_right.2 le, Finset.prod_const, Finset.prod_const] at h3
  have h4 := prod_mem_pow_card3 (V := (A' * A ^ b) ^ t) (fun i : J => i.1 ^ α i * (a' * a ^ b) ^ t) (fun i => ?_) Finset.univ
  · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe] at h4
    rw [pow_mul, pow_succ, pow_succ, ← mul_assoc]
    exact Submodule.mul_mem_mul h4 (Submodule.pow_mem_pow _ (Submodule.mul_mem_mul ha' (Submodule.pow_mem_pow _ ha _)) _)
  have h5 := (hα i).le
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  split_ifs at h5 with hi
  · rw [mul_left_comm]
    exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ ha' _) (pow_mul_pow_mem_submodule_pow (h1 _ hi) ha h5)
  · rw [← mul_assoc]
    exact Submodule.mul_mem_mul (pow_mul_pow_mem_submodule_pow (h2 _ i.2 hi) ha' (by simpa using h5)) (Submodule.pow_mem_pow _ ha _)

theorem dimension_bounds_of_span_and_basis_bounds : DominanceTheoryAssembly := by
  intro hS hB ι _ p r ⟨hp, hr⟩
  refine ⟨fun B L N => ⟨(hS ι p hp B L N).2.1, (hS ι p hp B L N).2.2.1⟩, fun κ Ω _ _ _ y s e hs => ?_⟩
  subst e
  have hY : (M Ω).cRk (range y) = r := by
    rw [crk_eq_trdeg_adjoin, Algebra.adjoin_range_eq_range_aeval, ← hr]
    exact (Ideal.quotientKerEquivRange (aeval y : Place2 ι →ₐ[ℂ] Ω)).trdeg_eq.symm
  have h1 : ∀ f : Place2 ι, aeval y f ∈ IntermediateField.adjoin ℂ (range y) := fun f =>
    IntermediateField.algebra_adjoin_le_adjoin _ _ (Algebra.adjoin_range_eq_range_aeval ℂ y ▸ ⟨f, rfl⟩)
  have h2 : ∀ {κ : Type} (s : κ → Place2 ι), (BoundContext.embed2 fun k => aeval y (s k)) ⊆ (M Ω).closure (range y) := by
    rintro κ s _ ⟨i, j, rfl⟩
    exact adjoin_subset_closure _ (div_mem (h1 _) (h1 _))
  have h3 : ∀ {κ : Type} [Finite κ] (s : κ → Place2 ι), (∃ k, aeval y (s k) ≠ 0) → HasDominatingPower (BoundContext.defectIdeal ℂ y) s →
      range y ⊆ (M Ω).closure (BoundContext.embed2 fun k => aeval y (s k)) := by
    rintro κ _ s hs h _ ⟨i, rfl⟩
    exact mem_closure_iff_is_algebraic.2 ((hB ι κ _ Ω y s (affineCoordinates4 ι) hs).1 h _ ⟨some i, none, by simp [affineCoordinates4]⟩)
  have h4 : range y ⊆ (M Ω).closure (BoundContext.embed2 fun k => aeval y (s k)) → ∀ (κ' : Type) [Finite κ'] (b : κ' → Place2 ι),
      ∃ m, Sub (toFamily2 (BoundContext.defectIdeal ℂ y) b) (toFamily2 (BoundContext.defectIdeal ℂ y) s ^ (m + 1)) := fun h κ' _ b =>
    (hB ι κ _ Ω y s b hs).2 fun k => mem_closure_iff_is_algebraic.1 (Matroid.closure_subset_closure_of_subset_closure h (adjoin_subset_closure _ (h1 _)))
  rw [adjoin_rank_eq_crk]
  refine ⟨⟨fun h => (crk_eq_of_mutual_closure (h2 s) (h3 s hs h)).trans hY, fun h => h4 ?_ _ _⟩, fun h B hB => ?_, fun n s' j h hj => ?_⟩
  · obtain ⟨I, J, c1, c2, le, hI, hIndexJ⟩ := exists_nested_bases_of_subset_closure h hY (h2 s)
    obtain rfl := Finset.eq_of_subset_of_card_le le (by omega)
    exact subset_union_right.trans (hIndexJ.subset_closure.trans_eq hI.closure_eq_closure)
  · obtain ⟨n, v, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hB
    choose b hb using fun i => Ideal.Quotient.mk_surjective (v i)
    simpa only [toFamily2, hb] using h4 (h3 s hs h) _ b
  have fg := fun (κ : Type) [Finite κ] (s : κ → Place2 ι) => (hS ι _ hp ⊥ ⊥ ⊥).2.2.2.2.2.2.2 κ κ s s
  obtain ⟨k, hk⟩ : ∃ k, aeval y (s k) ≠ 0 := hs
  obtain ⟨k', hk'⟩ : ∃ k, aeval y (s' k) ≠ 0 := by
    by_contra hn
    obtain ⟨m, g, N, hg, hN, -, h5⟩ := h
    rw [(fg _ s').2.1.2 fun k => not_not.1 fun h => hn ⟨k, h⟩, pow_succ, Submodule.mul_bot, Submodule.bot_mul] at h5
    obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
    have := h5 (Submodule.mul_mem_mul (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self g)
      (Submodule.subset_span ⟨none, rfl⟩)) hx)
    simp [affineCoordinates4, hg, x0] at this
  have sc := fun s : Set Ω => (M Ω).subset_closure s (subset_univ _)
  have h5 := (h3 s' ⟨k', hk'⟩ h).trans (Matroid.closure_subset_closure_of_subset_closure (ratios_subset_closure_div _ hk'))
  obtain ⟨I, J, rfl, rfl, le, hI, hIndexJ⟩ := exists_nested_bases_of_subset_closure ((crk_eq_of_mutual_closure ((range_div_subset_ratios _ k).trans (sc _)) (ratios_subset_closure_div _ hk)).trans hj)
    ((crk_eq_of_mutual_closure ((range_div_subset_ratios _ k').trans (h2 s')) h5).trans hY)
    (((range_div_subset_ratios _ k).trans (h2 s)).trans (Matroid.closure_subset_closure_of_subset_closure h5))
  refine ⟨1 / (J.card + 1) ^ J.card, by positivity, fun b δ ⟨_, b₀, hb0Mem, hV⟩ => ?_⟩
  have f1 := hb0Mem.sup (Submodule.fg_span_singleton 1)
  refine ge_of_tendsto ((hV _ f1 le_sup_left).comp (tendsto_id.atTop_mul_const' J.card.succ_pos)) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  obtain ⟨φ, m1⟩ : ∃ φ : (Place2 ι ⧸ BoundContext.defectIdeal ℂ y) →ₐ[ℂ] Ω, ∀ {κ : Type} (s : κ → Place2 ι) k,
      aeval y (s k) ∈ (toFamily2 (BoundContext.defectIdeal ℂ y) s).map φ.toLinearMap :=
    ⟨Ideal.kerLiftAlg (aeval y : Place2 ι →ₐ[ℂ] Ω), fun s k => ⟨_, Submodule.subset_span ⟨k, rfl⟩, rfl⟩⟩
  have := Module.Finite.iff_fg.2 ((((fg _ s').1.mul ((fg _ s).1.pow b)).pow (t * (J.card + 1))).mul f1)
  clear hV fg h1 h2 h3 h4 h5 hj hr hY
  have hClosureMem2 := (low (m1 s k) (m1 s' k') hk hk' le hIndexJ.indep (fun u hu => by
    obtain ⟨i, rfl⟩ := hI.subset hu
    simpa only [div_mul_cancel₀ _ hk] using m1 s i) (fun u hu hu' => by
    obtain ⟨i, rfl⟩ := (hIndexJ.subset hu).resolve_left hu'
    simpa only [div_mul_cancel₀ _ hk'] using m1 s' i) b t (by
    rw [Submodule.map_mul, Submodule.map_pow, Submodule.map_mul, Submodule.map_pow]
    intro x hx
    simpa using Submodule.mul_mem_mul hx (show φ 1 ∈ (b₀ ⊔ .span ℂ {1}).map φ.toLinearMap from
      ⟨1, Submodule.mem_sup_right (Submodule.mem_span_singleton_self 1), rfl⟩))).trans
    (Submodule.finrank_map_le φ.toLinearMap ((toFamily2 _ s' * toFamily2 _ s ^ b) ^ (t * (J.card + 1)) * (b₀ ⊔ .span ℂ {1})))
  have h7 : (1 : ℝ) ≤ J.card.factorial := by exact_mod_cast J.card.factorial_pos
  simp only [Function.comp, id, Nat.succ_eq_add_one]
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) (mul_le_mul (Nat.cast_le.2 hClosureMem2) h7 zero_le_one (by positivity))
  push_cast
  rw [mul_pow]
  field_simp

end Bound2.MatroidDimensionBounds.HasDominatingPower
