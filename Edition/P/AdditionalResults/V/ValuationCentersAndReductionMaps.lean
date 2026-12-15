/- Reading edition
Develops valuation centers, reduction maps from valuation subrings, and codimension-one
place localizations, showing compatibility with polynomial evaluation, vanishing ideals,
and iterates of a polarized dynamical system.
-/

import P.AdditionalResults.V.ValuationsFieldDegreesAndSpecialization

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace BoundContext.exists_common_evaluation_bases
open MvPolynomial IntermediateField ArithmeticBackground
noncomputable section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] {O : ValuationSubring Ω} {a b : Ω}

theorem valuation_le_iff_div_mem3 (O : ValuationSubring Ω) (hb : b ≠ 0) : O.valuation a ≤ O.valuation b ↔ a / b ∈ O := by
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero O.valuation).2 hb))]
theorem comap_valuation_le_iff16 {E : Type} [Field E] (f : E →+* Ω) (a b : E) :
    (O.comap f).valuation a ≤ (O.comap f).valuation b ↔ O.valuation (f a) ≤ O.valuation (f b) := by
  by_cases h : b = 0
  · simp [h]
  · rw [valuation_le_iff_div_mem3 _ h, valuation_le_iff_div_mem3 _ ((map_ne_zero f).2 h), ValuationSubring.mem_comap, map_div₀]
theorem comap_valuation_lt_one_iff2 {E : Type} [Field E] (f : E →+* Ω) (a : E) : (O.comap f).valuation a < 1 ↔ O.valuation (f a) < 1 := by
  have := comap_valuation_le_iff16 (O := O) f 1 a
  rw [map_one, map_one, map_one] at this
  rw [← not_le, ← not_le, this]
theorem aeval_mem (hO : Over k O) {y : ι → Ω} (h : ∀ i, y i ∈ O) (P : MvPolynomial ι k) : aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using hO c
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (h i)
theorem aeval_comp_alg_hom {E : Type} [Field E] [Algebra k E] (φ : E →ₐ[k] Ω) (y : ι → E) (P : MvPolynomial ι k) :
    aeval (φ ∘ y) P = φ (aeval y P) := (comp_aeval_apply (f := y) φ P).symm
theorem defect_ideal_le_comp {E : Type} [Field E] [Algebra k E] (φ : E →ₐ[k] Ω) (y : ι → E) : defectIdeal k (φ ∘ y) = defectIdeal k y := by
  ext P
  show aeval _ P = 0 ↔ aeval _ P = 0
  rw [aeval_comp_alg_hom, map_eq_zero]
theorem centered_comap_iff {E : Type} [Field E] [Algebra k E] (φ : E →ₐ[k] Ω) (y : ι → E) (D : Ideal (MvPolynomial ι k)) :
    IsValuationCenter (O.comap (φ : E →+* Ω)) y D ↔ IsValuationCenter O (φ ∘ y) D := by
  refine and_congr (forall_congr' fun c => ?_) (and_congr Iff.rfl (forall_congr' fun P => ?_))
  · show φ (algebraMap k E c) ∈ O ↔ _
    rw [φ.commutes]
  · rw [comap_valuation_lt_one_iff2, aeval_comp_alg_hom]; rfl
theorem iterate_map_comp_alg_hom (S : PolarizedDynamicalSystem k) {E : Type} [Field E] [Algebra k E] (φ : E →ₐ[k] Ω) (y : S.ι → E) (l : ℕ) :
    S.map_mem2^[l] (φ ∘ y) = φ ∘ S.map_mem2^[l] y :=
  (Function.Semiconj.iterate_right (f := fun y : S.ι → E => φ ∘ y) (ga := S.map_mem2) (gb := S.map_mem2)
    (fun y => funext fun i => (aeval_comp_alg_hom φ y (S.F i)).symm) l y).symm
theorem centered_iterate_push (S : PolarizedDynamicalSystem k) {y : S.ι → Ω} {P : Ideal S.R} (h : IsValuationCenter O y P) (i : ℕ) :
    IsValuationCenter O (S.map_mem2^[i] y) (S.push^[i] P) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨ih.1, fun j => aeval_mem ih.1 ih.2.1 _, fun Q => (ih.2.2 (bind₁ S.F Q)).trans ?_⟩
    rw [aeval_bind₁]
    rfl
theorem exists_iterate_polys (S : PolarizedDynamicalSystem k) (l : ℕ) : ∃ G : S.ι → S.R, ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω),
    (fun i => aeval y (G i)) = S.map_mem2^[l] y := by
  induction l with
  | zero => exact ⟨X, fun Ω _ _ y => by funext i; rw [aeval_X, Function.iterate_zero_apply]⟩
  | succ l ih =>
    obtain ⟨G, hG⟩ := ih
    refine ⟨fun i => bind₁ S.F (G i), fun Ω _ _ y => ?_⟩
    rw [Function.iterate_succ_apply, ← hG Ω (S.map_mem2 y)]
    funext i
    rw [aeval_bind₁]
    rfl
def dropUnit (k : Type) [Field k] [Algebra k Ω] (y : ι → Ω) (i : ι) : adjoin k (Set.range y) := ⟨y i, subset_adjoin _ _ ⟨i, rfl⟩⟩
theorem adjoin_range_drop_unit_eq_top (y : ι → Ω) : adjoin k (Set.range (dropUnit k y)) = ⊤ := by
  apply map_injective (adjoin k (Set.range y)).val
  rw [adjoin_map, ← Set.range_comp, ← AlgHom.fieldRange_eq_map, fieldRange_val]
  rfl
theorem vanishing_ideal_to_adjoin (y : ι → Ω) : defectIdeal k (dropUnit k y) = defectIdeal k y := (defect_ideal_le_comp (adjoin k (Set.range y)).val (dropUnit k y)).symm
theorem eq_on_approxClosure {E : Type} [Field E] [Algebra k E] (φ φ' : E →ₐ[k] Ω) {y : ι → E} (hy : φ ∘ y = φ' ∘ y) :
    ∀ x ∈ adjoin k (Set.range y), φ x = φ' x := fun x hx => by
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_range_iff k y x).1 hx
  rw [map_div₀, map_div₀, ← aeval_comp_alg_hom, ← aeval_comp_alg_hom, ← aeval_comp_alg_hom, ← aeval_comp_alg_hom, hy]
theorem exists_aeval_eq_of_is_integral2 {y : ι → Ω} (hn : IsIntegrallyClosed (MvPolynomial ι k ⧸ defectIdeal k y)) (ht : adjoin k (Set.range y) = ⊤)
    (h : IsIntegral (Algebra.adjoin k (Set.range y)) a) : ∃ P : MvPolynomial ι k, aeval y P = a := by
  have : IsIntegrallyClosed (Algebra.adjoin k (Set.range y)) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact hn.of_equiv (Ideal.quotientKerEquivRange (aeval y : MvPolynomial ι k →ₐ[k] Ω)).toRingEquiv
  have : IsFractionRing (Algebra.adjoin k (Set.range y)) Ω := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨r, hr, s, hs, e⟩ := mem_adjoin_iff_div.1 (ht.ge (mem_top (x := z)))
    exact ⟨⟨r, hr⟩, ⟨s, hs⟩, e⟩
  obtain ⟨r, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 h
  exact (Algebra.adjoin_range_eq_range_aeval k y).le r.2
theorem place_ring_valuation_lt_one_iff (v : IndexSet k Ω) : (placeRing v).valuation a < 1 ↔ v.val a < 1 :=
  (v.val.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one).symm
theorem place_and_mem_iff_of_codim_one [Fintype ι] {y : ι → Ω} (hn : IsIntegrallyClosed (MvPolynomial ι k ⧸ defectIdeal k y))
    (ht : adjoin k (Set.range y) = ⊤) {D : Ideal (MvPolynomial ι k)} (h : IsValuationCenter O y D)
    (hD : Algebra.trdeg k (MvPolynomial ι k ⧸ D) + 1 = Algebra.trdeg k Ω) :
    (∃ w : IndexSet k Ω, placeRing w = O) ∧ ∀ a, a ∈ O ↔ ∃ P Q : MvPolynomial ι k, Q ∉ D ∧ a = aeval y P / aeval y Q := by
  have : FiniteDimensional (adjoin k (Set.range y)) Ω := by
    rw [ht]; exact Module.finite_of_finrank_pos (by rw [IntermediateField.finrank_top]; exact one_pos)
  obtain ⟨w, rfl, hw⟩ := center_trdeg_lt y O D h hD
  refine ⟨⟨w, rfl⟩, fun a => ⟨fun ha => ?_, ?_⟩⟩
  · obtain ⟨s, s1, s2, hsSpec⟩ := exists_uniformizing_element y hw (w.ordGe_zero_iff.2 ha)
    obtain ⟨Q, rfl⟩ := exists_aeval_eq_of_is_integral2 hn ht s2
    obtain ⟨P, hP⟩ := exists_aeval_eq_of_is_integral2 hn ht hsSpec
    refine ⟨P, Q, fun e => ((place_ring_valuation_lt_one_iff w).1 ((h.2.2 Q).1 e)).ne s1, ?_⟩
    rw [hP, mul_div_cancel_left₀ _ fun e => by simp [e] at s1]
  · rintro ⟨P, Q, hQ, rfl⟩
    have h1 := not_lt.1 (mt (h.2.2 Q).2 hQ)
    exact (valuation_le_iff_div_mem3 _ fun e => by simp [e] at h1).1
      ((((placeRing w).valuation_le_one_iff _).2 (aeval_mem h.1 h.2.1 P)).trans h1)
theorem ncard_eq_mul_of_fiber_ncard {α β : Type} {X : Set α} {Y : Set β} (hX : X.Finite) (hY : Y.Finite) (π : α → β) (h : Set.MapsTo π X Y)
    (e : ℕ) (he : ∀ b ∈ Y, {a | a ∈ X ∧ π a = b}.ncard = e) : X.ncard = e * Y.ncard := by
  classical
  lift X to Finset α using hX
  lift Y to Finset β using hY
  rw [Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_eq_sum_card_fiberwise h, mul_comm]
  refine Finset.sum_const_nat fun b hb => ?_
  rw [← he b hb, ← Set.ncard_coe_finset, Finset.coe_filter]
  rfl
structure IsResidueMap (k : Type) [Field k] [Algebra k Ω] (O : ValuationSubring Ω) {K : Type} [Field K] [Algebra k K]
    (r : Ω → K) : Prop where
  add : ∀ a ∈ O, ∀ b ∈ O, r (a + b) = r a + r b
  mul : ∀ a ∈ O, ∀ b ∈ O, r (a * b) = r a * r b
  const : ∀ c, r (algebraMap k Ω c) = algebraMap k K c
  zero : ∀ a ∈ O, r a = 0 ↔ O.valuation a < 1
theorem is_reduction_of_ring_hom {K : Type} [Field K] [Algebra k K] (hO : Over k O) (ρ : O →+* K)
    (h2 : ∀ c, ρ ⟨_, hO c⟩ = algebraMap k K c) (h3 : ∀ a : O, ρ a = 0 ↔ O.valuation a < 1) {r : Ω → K}
    (hr : ∀ a (ha : a ∈ O), r a = ρ ⟨a, ha⟩) : IsResidueMap k O r where
  add a ha b hb := by rw [hr a ha, hr b hb, hr _ (add_mem ha hb), ← map_add]; rfl
  mul a ha b hb := by rw [hr a ha, hr b hb, hr _ (mul_mem ha hb), ← map_mul]; rfl
  const c := (hr _ (hO c)).trans (h2 c)
  zero a ha := by rw [hr a ha]; exact h3 ⟨a, ha⟩
theorem exists_mem_place_ring_residue_eq (w : IndexSet k Ω) (b : ControlData w) : ∃ a ∈ placeRing w, reduce2 w a = b := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective b
  exact ⟨a, a.2, dite_eq_left a.2⟩
theorem is_reduction_residue_map (w : IndexSet k Ω) : IsResidueMap k (placeRing w) (reduce2 w) :=
  is_reduction_of_ring_hom (algebra_map_mem_place_ring w) (IsLocalRing.residue (placeRing w)) (fun _ => rfl)
    (fun a => (IsLocalRing.residue_eq_zero_iff a).trans ((placeRing w).valuation_lt_one_iff a)) fun _ ha => dite_eq_left ha
variable {K : Type} [Field K] [Algebra k K] {r : Ω → K}
theorem IsResidueMap.aeval (h : IsResidueMap k O r) (hO : Over k O) {y : ι → Ω} (hy : ∀ i, y i ∈ O) (P : MvPolynomial ι k) :
    aeval (r ∘ y) P = r (aeval y P) := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C, aeval_C, h.const]
  | add p q hp hq => rw [map_add, map_add, h.add _ (aeval_mem hO hy p) _ (aeval_mem hO hy q), hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, aeval_X, aeval_X, h.mul _ (aeval_mem hO hy p) _ (hy i), hp]; rfl
theorem IsResidueMap.eq_iff2 (h : IsResidueMap k O r) (ha : a ∈ O) (hb : b ∈ O) : r a = r b ↔ O.valuation (a - b) < 1 := by
  have := h.add _ (sub_mem ha hb) _ hb
  rw [sub_add_cancel] at this
  rw [← h.zero _ (sub_mem ha hb), this, add_eq_right]
theorem IsResidueMap.center2 (h : IsResidueMap k O r) (hO : Over k O) {y : ι → Ω} (hy : ∀ i, y i ∈ O) : IsValuationCenter O y (defectIdeal k (r ∘ y)) :=
  ⟨hO, hy, fun P => by rw [← h.zero _ (aeval_mem hO hy P), ← h.aeval hO hy]; rfl⟩
theorem IsResidueMap.ker_eq_of_centered (h : IsResidueMap k O r) {y : ι → Ω} {D : Ideal (MvPolynomial ι k)} (hc : IsValuationCenter O y D) : defectIdeal k (r ∘ y) = D :=
  Ideal.ext fun P => ((h.center2 hc.1 hc.2.1).2.2 P).trans (hc.2.2 P).symm
theorem IsResidueMap.map_mem2 (h : IsResidueMap k O r) (hO : Over k O) (S : PolarizedDynamicalSystem k) {y : S.ι → Ω} (hy : ∀ i, y i ∈ O) (l : ℕ) :
    S.map_mem2^[l] (r ∘ y) = r ∘ S.map_mem2^[l] y ∧ ∀ i, S.map_mem2^[l] y i ∈ O := by
  obtain ⟨G, hG⟩ := exists_iterate_polys S l
  rw [← hG, ← hG]
  exact ⟨funext fun i => h.aeval hO hy _, fun i => aeval_mem hO hy _⟩
theorem IsResidueMap.top (h : IsResidueMap k O r) (hs : ∀ b, ∃ a ∈ O, r a = b) {y : ι → Ω} {D : Ideal (MvPolynomial ι k)} (hc : IsValuationCenter O y D)
    (hl : ∀ a, a ∈ O ↔ ∃ P Q : MvPolynomial ι k, Q ∉ D ∧ a = MvPolynomial.aeval y P / MvPolynomial.aeval y Q) :
    adjoin k (Set.range (r ∘ y)) = ⊤ := top_unique fun b _ => by
  obtain ⟨a, ha, rfl⟩ := hs b
  obtain ⟨P, Q, hQ, e⟩ := (hl a).1 ha
  have h1 := aeval_mem hc.1 hc.2.1 Q
  have h2 := mt (hc.2.2 Q).2 hQ
  refine (mem_adjoin_range_iff k _ _).2 ⟨P, Q, ?_⟩
  rw [h.aeval hc.1 hc.2.1, h.aeval hc.1 hc.2.1, eq_div_iff (mt (h.zero _ h1).1 h2), ← h.mul _ ha _ h1, e,
    div_mul_cancel₀ _ fun e => h2 (by simp [e])]

end
end BoundContext.exists_common_evaluation_bases
