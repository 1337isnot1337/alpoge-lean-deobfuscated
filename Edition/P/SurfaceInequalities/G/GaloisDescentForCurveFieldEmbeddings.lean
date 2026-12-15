/- Reading edition
Uses Galois descent and preservation of linear independence to construct compatible
function field embeddings after extending the base field of a smooth curve.
-/

import P.SurfaceInequalities.V.VolumeArgumentStepInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 TangentFrame Polynomial
open SmoothCurveData (embeddingMass IsBaseChange2 IsBoundedPlanePresentation coefficientHeightSum3)
open scoped Classical

namespace curve_field_embedding_after_base_change

section

variable {F K L : Type} [Field F] [Algebra F Qbar] [Field K] [Algebra Qbar K] [Field L]
  [Algebra F L] (ρ : (Qbar ≃ₐ[F] Qbar) →* (K ≃+* K)) (j : L →+* K)

theorem coeff_eq_zero_of_independent_sum_eq_zero (hRhoAlg : ∀ γ c, ρ γ (algebraMap Qbar K c) = algebraMap Qbar K (γ c))
    (hfix : ∀ γ f, ρ γ (j f) = j f)
    (hj : ∀ a : F, j (algebraMap F L a) = algebraMap Qbar K (algebraMap F Qbar a))
    (hIsBasis : ∀ a : Qbar, (∀ γ : Qbar ≃ₐ[F] Qbar, γ a = a) → ∃ c : F, algebraMap F Qbar c = a)
    (n : ℕ) : ∀ (s : Finset L), s.card = n → LinearIndepOn F id (s : Set L) →
      ∀ a : L → Qbar, ∑ f ∈ s, algebraMap Qbar K (a f) * j f = 0 → ∀ f ∈ s, a f = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hs hli a ha pivot9 hfMem17
  by_contra h0
  have hSumZero : ∑ f ∈ s, algebraMap Qbar K (a f / a pivot9) * j f = 0 := by
    have e1 : ∑ f ∈ s, algebraMap Qbar K (a f / a pivot9) * j f
        = algebraMap Qbar K (a pivot9)⁻¹ * ∑ f ∈ s, algebraMap Qbar K (a f) * j f := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [div_eq_mul_inv, map_mul]; ring
    rw [e1, ha, mul_zero]
  have hFixed : ∀ γ : Qbar ≃ₐ[F] Qbar, ∀ f ∈ s, γ (a f / a pivot9) = a f / a pivot9 := by
    intro γ
    have h1 : ∑ f ∈ s, algebraMap Qbar K (γ (a f / a pivot9) - a f / a pivot9) * j f = 0 := by
      have h2 : ρ γ (∑ f ∈ s, algebraMap Qbar K (a f / a pivot9) * j f)
          = ∑ f ∈ s, algebraMap Qbar K (γ (a f / a pivot9)) * j f := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [map_mul, hRhoAlg, hfix]
      rw [hSumZero, map_zero] at h2
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib, ← h2, hSumZero, sub_zero]
    have h3 : γ (a pivot9 / a pivot9) - a pivot9 / a pivot9 = 0 := by rw [div_self h0, map_one, sub_self]
    rw [← Finset.sum_erase_add _ _ hfMem17, h3, map_zero, zero_mul, add_zero] at h1
    have hcard : (s.erase pivot9).card < n := by
      rw [Finset.card_erase_of_mem hfMem17, ← hs]
      exact Nat.sub_lt (Finset.card_pos.2 ⟨pivot9, hfMem17⟩) one_pos
    have h4 := ih _ hcard (s.erase pivot9) rfl
      (hli.mono (by rw [Finset.coe_erase]; exact Set.sdiff_subset)) _ h1
    intro f hf
    by_cases hff : f = pivot9
    · subst hff; rw [div_self h0, map_one]
    · exact sub_eq_zero.1 (h4 f (Finset.mem_erase.2 ⟨hff, hf⟩))
  have hex : ∀ f ∈ s, ∃ c : F, algebraMap F Qbar c = a f / a pivot9 :=
    fun f hf => hIsBasis _ fun γ => hFixed γ f hf
  choose! e he using hex
  have hsum : ∑ f ∈ s, e f • (id f : L) = 0 := by
    apply j.injective
    rw [map_sum, map_zero, ← hSumZero]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [id, Algebra.smul_def, map_mul, hj, he f hf]
  have h5 := linearIndepOn_finset_iff.1 hli e hsum pivot9 hfMem17
  have hE0 := he pivot9 hfMem17
  rw [h5, map_zero, div_self h0] at hE0
  exact zero_ne_one hE0

theorem mem_of_fixed_linear_combination (E : Type) [Field E] [Algebra E Qbar] (R : Set K)
    (hRhoAlg : ∀ γ c, ρ γ (algebraMap Qbar K c) = algebraMap Qbar K (γ c))
    (hfix : ∀ γ f, ρ γ (j f) = j f)
    (hj : ∀ a : F, j (algebraMap F L a) = algebraMap Qbar K (algebraMap F Qbar a))
    (hIsBasis : ∀ a : Qbar, (∀ γ : Qbar ≃ₐ[F] Qbar, γ a = a) → ∃ c : F, algebraMap F Qbar c = a)
    (hFixedOver : ∀ a : Qbar, (∀ γ : Qbar ≃ₐ[F] Qbar, (∀ x : E, γ (algebraMap E Qbar x) =
      algebraMap E Qbar x) → γ a = a) → ∃ c : E, algebraMap E Qbar c = a)
    (hR : ∀ (s : Finset L) (e : L → E),
      ∑ f ∈ s, algebraMap Qbar K (algebraMap E Qbar (e f)) * j f ∈ R)
    (n : ℕ) : ∀ (s : Finset L), s.card = n → ∀ (a : L → Qbar) (y : K),
      y = ∑ f ∈ s, algebraMap Qbar K (a f) * j f →
      (∀ γ : Qbar ≃ₐ[F] Qbar, (∀ x : E, γ (algebraMap E Qbar x) = algebraMap E Qbar x) →
        ρ γ y = y) → y ∈ R := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hs a y hy hfy
  by_cases hli : LinearIndepOn F id (s : Set L)
  · have hInvariant : ∀ f ∈ s, ∀ γ : Qbar ≃ₐ[F] Qbar, (∀ x : E, γ (algebraMap E Qbar x) =
        algebraMap E Qbar x) → γ (a f) = a f := by
      intro f hf γ hγ
      have h1 : ∑ f ∈ s, algebraMap Qbar K (γ (a f) - a f) * j f = 0 := by
        have h2 : ρ γ y = ∑ f ∈ s, algebraMap Qbar K (γ (a f)) * j f := by
          rw [hy, map_sum]
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [map_mul, hRhoAlg, hfix]
        rw [hfy γ hγ] at h2
        simp only [map_sub, sub_mul, Finset.sum_sub_distrib, ← h2, ← hy, sub_self]
      exact sub_eq_zero.1 (coeff_eq_zero_of_independent_sum_eq_zero ρ j hRhoAlg hfix hj hIsBasis _ s rfl hli _ h1 f hf)
    have hex : ∀ f ∈ s, ∃ c : E, algebraMap E Qbar c = a f :=
      fun f hf => hFixedOver _ (hInvariant f hf)
    choose! e he using hex
    have h3 : y = ∑ f ∈ s, algebraMap Qbar K (algebraMap E Qbar (e f)) * j f := by
      rw [hy]; exact Finset.sum_congr rfl fun f hf => by rw [he f hf]
    rw [h3]; exact hR s e
  · obtain ⟨g, hg, pivot9, hfMem17, hg0⟩ := not_linearIndepOn_finset_iff.1 hli
    have hg' : ∑ f ∈ s, algebraMap Qbar K (algebraMap F Qbar (g f)) * j f = 0 := by
      rw [← map_zero j, ← hg, map_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [id, Algebra.smul_def, map_mul, hj]
    have hu : algebraMap F Qbar (g pivot9) ≠ 0 := (_root_.map_ne_zero _).2 hg0
    have hy' : y = ∑ f ∈ s.erase pivot9, algebraMap Qbar K
        (a f - a pivot9 / algebraMap F Qbar (g pivot9) * algebraMap F Qbar (g f)) * j f := by
      have h1 : ∑ f ∈ s, algebraMap Qbar K
          (a f - a pivot9 / algebraMap F Qbar (g pivot9) * algebraMap F Qbar (g f)) * j f = y := by
        have h4 : ∑ f ∈ s, algebraMap Qbar K (a pivot9 / algebraMap F Qbar (g pivot9)) *
            algebraMap Qbar K (algebraMap F Qbar (g f)) * j f = 0 := by
          simp only [mul_assoc, ← Finset.mul_sum, hg', mul_zero]
        simp only [map_sub, map_mul, sub_mul, Finset.sum_sub_distrib, ← hy, h4, sub_zero]
      have h2 : a pivot9 - a pivot9 / algebraMap F Qbar (g pivot9) * algebraMap F Qbar (g pivot9) = 0 := by
        rw [div_mul_cancel₀ _ hu, sub_self]
      rw [← h1, ← Finset.sum_erase_add _ _ hfMem17, h2, map_zero, zero_mul, add_zero]
    have hcard : (s.erase pivot9).card < n := by
      rw [Finset.card_erase_of_mem hfMem17, ← hs]
      exact Nat.sub_lt (Finset.card_pos.2 ⟨pivot9, hfMem17⟩) one_pos
    exact ih _ hcard (s.erase pivot9) rfl _ y hy' hfy

theorem exists_finset_linear_combination (hj : ∀ a : F, j (algebraMap F L a) = algebraMap Qbar K (algebraMap F Qbar a))
    (hint : ∀ c : Qbar, IsIntegral F c)
    (hadj : IntermediateField.adjoin Qbar (Set.range j) = ⊤) (y : K) :
    ∃ (s : Finset L) (a : L → Qbar), y = ∑ f ∈ s, algebraMap Qbar K (a f) * j f := by
  let : Algebra L K := j.toAlgebra
  have hintA : ∀ x ∈ Algebra.adjoin Qbar (Set.range j), IsIntegral L x := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨f, rfl⟩ := hx
      exact isIntegral_algebraMap (R := L) (A := K) (x := f)
    | algebraMap c =>
      obtain ⟨q, hq, hqEval⟩ := hint c
      refine ⟨q.map (algebraMap F L), hq.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have e1 : (algebraMap L K).comp (algebraMap F L)
          = (algebraMap Qbar K).comp (algebraMap F Qbar) := RingHom.ext fun a => hj a
      rw [e1, ← Polynomial.hom_eval₂, hqEval, map_zero]
    | add x y _ _ hx hy => exact hx.add hy
    | mul x y _ _ hx hy => exact hx.mul hy
  have hinv : ∀ x ∈ Algebra.adjoin Qbar (Set.range j),
      x⁻¹ ∈ Algebra.adjoin Qbar (Set.range j) := by
    intro x hx
    let subalg : Subalgebra L K :=
      { (Algebra.adjoin Qbar (Set.range j)).toSubsemiring with
        algebraMap_mem' := fun f => Algebra.subset_adjoin ⟨f, rfl⟩ }
    have e2 : Algebra.adjoin L {x} ≤ subalg := Algebra.adjoin_le (Set.singleton_subset_iff.2 hx)
    exact e2 (hintA x hx).inv_mem_adjoin
  have hAdjoin : ∀ x, x ∈ Algebra.adjoin Qbar (Set.range j) := by
    intro x
    have h1 : IntermediateField.adjoin Qbar (Set.range j) ≤
        (Algebra.adjoin Qbar (Set.range j)).toIntermediateField hinv :=
      IntermediateField.adjoin_le_iff.2 fun z hz => Algebra.subset_adjoin hz
    have h2 : x ∈ IntermediateField.adjoin Qbar (Set.range j) := by
      rw [hadj]; exact IntermediateField.mem_top
    exact h1 h2
  have hy : y ∈ Submodule.span Qbar (Set.range j) := by
    have h1 : y ∈ Subalgebra.toSubmodule (Algebra.adjoin Qbar (Set.range j)) := hAdjoin y
    rw [Algebra.adjoin_eq_span] at h1
    refine Submodule.span_mono ?_ h1
    intro z hz
    have h3 : Submonoid.closure (Set.range j) ≤ MonoidHom.mrange j :=
      Submonoid.closure_le.2 (by rintro _ ⟨f, rfl⟩; exact ⟨f, rfl⟩)
    obtain ⟨f, hf⟩ := h3 hz
    exact ⟨f, hf⟩
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy
  refine ⟨c.support, c, ?_⟩
  rw [← hc, Finsupp.sum]
  exact Finset.sum_congr rfl fun f _ => Algebra.smul_def _ _

end

end curve_field_embedding_after_base_change

theorem curve_field_embedding_after_base_change : BaseChangeOfSchemeAndPlaceFacts := by
  intro hS hPL F K _ _ _ _ _ _ C j hL n P hP E _ _ _ _ C' p hcomp hbc
  have : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  obtain ⟨i, hi1, hiProp, -⟩ := hS.baseChange7 F E C C' p hbc
  let : Algebra C.field C'.field := i.toAlgebra
  let : Algebra F C'.field := ((algebraMap E C'.field).comp (algebraMap F E)).toAlgebra
  have : IsScalarTower F C.field C'.field := IsScalarTower.of_algebraMap_eq fun a => (hi1 a).symm
  have : IsScalarTower F E C'.field := IsScalarTower.of_algebraMap_eq fun a => rfl
  have hMain := hS.familyData F C.field E C'.field (hS.curveFieldComparison F C).1 inferInstance hiProp
  have := hMain.1
  let : Algebra F K := ((algebraMap Qbar K).comp (algebraMap F Qbar)).toAlgebra
  let f : C.field →ₐ[F] K := { j with commutes' := fun a => hL.1 a }
  let g : E →ₐ[F] K :=
    { (algebraMap Qbar K).comp (algebraMap E Qbar) with
      commutes' := fun a => congrArg (algebraMap Qbar K) (hcomp a) }
  let J := Algebra.pushoutDesc C'.field f g fun x y => mul_comm _ _
  have hJi : ∀ x, J (i x) = j x := fun x => Algebra.pushoutDesc_left C'.field f g _ x
  have hJEq : ∀ e, J (algebraMap E C'.field e) = algebraMap Qbar K (up e) :=
    fun e => Algebra.pushoutDesc_right C'.field f g _ e
  have hRhoFix : ∀ (γ : Qbar ≃ₐ[F] Qbar) x, P.ρ γ (j x) = j x :=
    fun γ x => (hP (j x)).2 ⟨x, rfl⟩ γ fun a => γ.commutes a
  refine ⟨J.toRingHom, ⟨fun e => hJEq e, ?_⟩, fun y => ⟨fun hy => ?_, ?_⟩⟩
  · rw [eq_top_iff, ← hL.2]
    apply IntermediateField.adjoin.mono
    rintro _ ⟨x, rfl⟩
    exact ⟨i x, hJi x⟩
  · have : IsScalarTower F E Qbar := IsScalarTower.of_algebraMap_eq fun a => (hcomp a).symm
    have : IsScalarTower ℚ F Qbar := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
    have hFixedDescends : ∀ a : Qbar, (∀ γ : Qbar ≃ₐ[F] Qbar, γ a = a) → ∃ c : F, up c = a :=
      fun a h => (hPL.plain F).2.2.1 a h
    have hFixedOver : ∀ a : Qbar, (∀ γ : Qbar ≃ₐ[F] Qbar, (∀ x : E, γ (up x) = up x) → γ a = a) →
        ∃ c : E, up c = a :=
      fun a h => (hPL.plain E).2.2.1 a fun γ => h (γ.restrictScalars F) fun x => γ.commutes x
    have hint : ∀ c : Qbar, IsIntegral F c :=
      fun c => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).isIntegral.tower_top
    obtain ⟨s, a, hsa⟩ := curve_field_embedding_after_base_change.exists_finset_linear_combination j hL.1 hint hL.2 y
    refine curve_field_embedding_after_base_change.mem_of_fixed_linear_combination P.ρ j E _ P.hFixed66 hRhoFix hL.1 hFixedDescends hFixedOver ?_ _ s rfl a y hsa hy
    intro s e
    refine ⟨∑ x ∈ s, algebraMap E C'.field (e x) * i x, ?_⟩
    show J _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [map_mul, hJEq, hJi]
  · rintro ⟨c, rfl⟩
    let T : Subfield K :=
      { carrier := {y | P.IsDefinedOver E y}
        mul_mem' := fun {a b} ha hb γ hγ => by rw [map_mul, ha γ hγ, hb γ hγ]
        one_mem' := fun γ _ => map_one _
        add_mem' := fun {a b} ha hb γ hγ => by rw [map_add, ha γ hγ, hb γ hγ]
        zero_mem' := fun γ _ => map_zero _
        neg_mem' := fun {a} ha γ hγ => by rw [map_neg, ha γ hγ]
        inv_mem' := fun a ha γ hγ => by rw [map_inv₀, ha γ hγ] }
    let T' : IntermediateField E C'.field :=
      (T.comap J.toRingHom).toIntermediateField fun e γ hγ => by
        show P.ρ γ (J (algebraMap E C'.field e)) = J (algebraMap E C'.field e)
        rw [hJEq, P.hFixed66, hγ]
    have h1 : IntermediateField.adjoin E (Set.range i) ≤ T' := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨x, rfl⟩ γ _
      show P.ρ γ (J (i x)) = J (i x)
      rw [hJi, hRhoFix]
    rw [hiProp] at h1
    exact h1 IntermediateField.mem_top

end ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty
