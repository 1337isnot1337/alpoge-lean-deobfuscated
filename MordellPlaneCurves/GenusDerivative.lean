import MordellPlaneCurves.Basic
import MordellPlaneCurves.RiemannRochAssembly

/-!
# Genus derivative lower bound on norm denominators

Standalone translation of project 11 genus-derivative modules:
- `P.M39387` (lines 1–117): places and fibers of the rational subfield `k⟮x⟯ → F`
- `P.M62953` (lines 1–258): proof of `MordellPlaneCurvesReading.genus_derivative : GenusDerivativeProp`,
  bounding from below the denominator degree of rational functions proportional to
  `Norm_{Ω / AlgebraicNumbers(t)}(l + d s)`
-/

noncomputable section

namespace MordellPlaneCurvesReading

open _root_.MordellPlaneCurvesReading.FunctionField hiding Place
open NumberField Polynomial IntermediateField Module WithZero

-- Project 11 · P.M39387 · lines 12–117
section RationalSubfieldPlaces

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [HasParameter k F]

omit [IsAlgClosed k] [HasParameter k F] in
private theorem adjoinSimple_gen_eq_top' (x : F) : k⟮AdjoinSimple.gen k x⟯ = ⊤ :=
  lift_injective _ (by rw [lift_adjoin_simple, lift_top]; rfl)

open Classical in
private theorem ord_adjoinSimple_gen_sub_eq {x : F} (hx : isSeparatingParameter k x) :
    have := hasParameter_adjoinSimple (k := k) hx
    ∃ e : Option k ≃ FunctionField.Place k k⟮x⟯, ∀ (c : k) (b : FunctionField.Place k k⟮x⟯),
      b.ord (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) =
        (if e (some c) = b then 1 else 0) - (if e none = b then 1 else 0) := by
  have := hasParameter_adjoinSimple (k := k) hx
  obtain ⟨e, -, he⟩ := exists_equiv_places_of_generator (adjoinSimple_gen_eq_top' (k := k) x)
  refine ⟨e, fun c b => ?_⟩
  rw [← principal_divisor_apply, he c, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]

private theorem ord_adjoinSimple_gen_sub_iff {x : F} (hx : isSeparatingParameter k x) :
    have := hasParameter_adjoinSimple (k := k) hx
    ∃ e : Option k ≃ FunctionField.Place k k⟮x⟯, ∀ (c : k) (b : FunctionField.Place k k⟮x⟯),
      (b.ord (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) < 0 ↔ b = e none) ∧
      (0 < b.ord (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) ↔ b = e (some c)) ∧
      (b = e none → b.ord (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) = -1) ∧
      (b = e (some c) → b.ord (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) = 1) := by
  have := hasParameter_adjoinSimple (k := k) hx
  obtain ⟨e, he⟩ := ord_adjoinSimple_gen_sub_eq hx
  refine ⟨e, fun c b => ?_⟩
  have ne : e (some c) ≠ e none := fun h => by simpa using e.injective h
  rw [he c b]
  by_cases h1 : e none = b
  · subst h1
    simp [ne]
  · by_cases h2 : e (some c) = b
    · subst h2
      simp [ne.symm]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

variable {x : F} (hx : isSeparatingParameter k x)
include hx

-- Project 11 · P.M39387 · w153759
/-- Unique infinite place of `k⟮x⟯ / k` where `AdjoinSimple.gen k x` has a simple pole. -/
theorem existsUnique_inf_place_adjoinSimple :
    have := hasParameter_adjoinSimple (k := k) hx
    ∃! b : FunctionField.Place k k⟮x⟯,
      b.ord (AdjoinSimple.gen k x) < 0 ∧ b.ord (AdjoinSimple.gen k x) = -1 := by
  have := hasParameter_adjoinSimple (k := k) hx
  obtain ⟨e, he⟩ := ord_adjoinSimple_gen_sub_iff hx
  have h := he 0
  simp only [map_zero, sub_zero] at h
  refine ⟨e none, ⟨(h _).1.2 rfl, (h _).2.2.1 rfl⟩, fun b hb => (h b).1.1 hb.1⟩

-- Project 11 · P.M39387 · w814036
/-- Characterization of the fiber over the infinite place of `k⟮x⟯`. -/
theorem placeMap_eq_inf_place_iff (Q : FunctionField.Place k F) :
    have := hasParameter_adjoinSimple (k := k) hx
    haveI : Nonempty (FunctionField.Place k k⟮x⟯) := inferInstance
    ∀ b : FunctionField.Place k k⟮x⟯, b.ord (AdjoinSimple.gen k x) < 0 →
      ((adjoinSimpleMorphism x).placeMap Q = b ↔ Q.ord x < 0) := by
  intro _ b hb
  obtain ⟨e, he⟩ := ord_adjoinSimple_gen_sub_iff hx
  have h := he 0
  simp only [map_zero, sub_zero] at h
  have hm := (adjoinSimpleMorphism x).ord_map Q (AdjoinSimple.gen k x)
  have hp := (adjoinSimpleMorphism x).ramification_index_pos Q
  change Q.ord x = _ at hm
  rw [(h b).1.1 hb]
  constructor
  · intro hQ
    rw [hm, hQ, (h _).2.2.1 rfl]
    omega
  · intro hQ
    refine (h _).1.1 ?_
    rw [hm] at hQ
    nlinarith

-- Project 11 · P.M39387 · w254464
/-- Unique finite place of `k⟮x⟯ / k` where `AdjoinSimple.gen k x - c` has a simple zero. -/
theorem existsUnique_finite_place_adjoinSimple (c : k) :
    have := hasParameter_adjoinSimple (k := k) hx
    ∃! b : FunctionField.Place k k⟮x⟯,
      0 < b.ord (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) ∧
        b.ord (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) = 1 := by
  have := hasParameter_adjoinSimple (k := k) hx
  obtain ⟨e, he⟩ := ord_adjoinSimple_gen_sub_iff hx
  have h := he c
  refine ⟨e (some c), ⟨(h _).2.1.2 rfl, (h _).2.2.2 rfl⟩, fun b hb => (h b).2.1.1 hb.1⟩

-- Project 11 · P.M39387 · w412602
/-- Characterization of the fiber over a finite place `x = c` of `k⟮x⟯`. -/
theorem placeMap_eq_finite_place_iff (c : k) (Q : FunctionField.Place k F) :
    have := hasParameter_adjoinSimple (k := k) hx
    haveI : Nonempty (FunctionField.Place k k⟮x⟯) := inferInstance
    ∀ b : FunctionField.Place k k⟮x⟯,
      0 < b.ord (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) →
      ((adjoinSimpleMorphism x).placeMap Q = b ↔ 0 < Q.ord (x - algebraMap k F c)) := by
  intro _ b hb
  obtain ⟨e, he⟩ := ord_adjoinSimple_gen_sub_iff hx
  have h := he c
  have hm := (adjoinSimpleMorphism x).ord_map Q (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c)
  have hp := (adjoinSimpleMorphism x).ramification_index_pos Q
  have hφ : (adjoinSimpleMorphism x).φ (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) =
      x - algebraMap k F c := by
    rw [map_sub]
    rfl
  rw [hφ] at hm
  rw [(h b).2.1.1 hb]
  constructor
  · intro hQ
    rw [hm, hQ, (h _).2.2.2 rfl]
    omega
  · intro hQ
    refine (h _).2.1.1 ?_
    rw [hm] at hQ
    nlinarith

end RationalSubfieldPlaces

-- Project 11 · P.M62953 · lines 13–258
section GenusDerivativeProof

private theorem push_apply_eq_sum_fiber {K Ω : Type} [Field K] [Algebra AlgebraicNumbers K]
    [HasParameter AlgebraicNumbers K] [Field Ω] [Algebra AlgebraicNumbers Ω]
    [HasParameter AlgebraicNumbers Ω] (m : FunctionFieldMorphism AlgebraicNumbers K AlgebraicNumbers Ω)
    (D : FunctionField.Divisor AlgebraicNumbers Ω) (P : FunctionField.Place AlgebraicNumbers K) :
    m.push D P = ∑ Q ∈ (m.finite_preimage P).toFinset, D Q := by
  classical
  rw [FunctionFieldMorphism.push, Finsupp.lmapDomain_apply, Finsupp.mapDomain, Finsupp.sum_apply,
    Finsupp.sum]
  simp only [Finsupp.single_apply, ← Finset.sum_filter]
  exact Finset.sum_subset (fun Q h => by simpa using (Finset.mem_filter.1 h).2) fun Q h h' =>
    by_contra fun c => h' (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 c, by simpa using h⟩)

private theorem sum_le_natDegree_of_X_sub_C_pow_dvd (S : Finset AlgebraicNumbers)
    (k : AlgebraicNumbers → ℕ) {p : AlgebraicNumbers[X]} (hp : p ≠ 0)
    (h : ∀ b ∈ S, (X - C b) ^ k b ∣ p) : ∑ b ∈ S, k b ≤ p.natDegree := by
  have hd : ∏ b ∈ S, (X - C b) ^ k b ∣ p :=
    Finset.prod_dvd_of_coprime (fun b _ b' _ hne =>
      (pairwise_coprime_X_sub_C (s := id) Function.injective_id hne).pow) h
  have := natDegree_le_of_dvd hd hp
  rw [natDegree_prod_of_monic _ _ fun b _ => (monic_X_sub_C _).pow _] at this
  simpa using this

-- Project 11 · P.M62953 · v796865
/-- Riemann–Roch lower bound on norm denominators for a good differential element on a curve of
genus at least `2`. -/
theorem genus_derivative : GenusDerivativeProp := by
  intro Ω _ _ C g s S hg hgen hunram hgood hS
  have : HasParameter AlgebraicNumbers Ω := ⟨⟨C.t, C.transcendental, C.finite⟩⟩
  have := C.finite
  set t := C.t with ht
  have hsep : isSeparatingParameter AlgebraicNumbers t := ⟨C.transcendental, inferInstance⟩
  have htne : ∀ b : AlgebraicNumbers, t - algebraMap AlgebraicNumbers Ω b ≠ 0 := fun b h =>
    C.transcendental (by
      rw [show C.t = algebraMap AlgebraicNumbers Ω b from sub_eq_zero.1 h]
      exact isAlgebraic_algebraMap b)
  have hgg : g = genus AlgebraicNumbers Ω := by
    obtain ⟨N, hN⟩ := hgen
    refine HasGenus.eq ⟨N, fun D hD => ?_⟩
    refine Eq.trans ?_ (hN D hD)
    congr 2
    exact congrArg (fun M : Submodule AlgebraicNumbers Ω => finrank AlgebraicNumbers M)
      (Submodule.span_eq (riemannRochSpace D)).symm
  have hn2 : 2 ≤ C.deg := by
    have hpos : 0 < C.deg := Module.finrank_pos
    by_contra hlt
    have htop : AlgebraicNumbers⟮t⟯ = ⊤ := by
      have hb : (⊤ : IntermediateField AlgebraicNumbers⟮t⟯ Ω) = ⊥ :=
        IntermediateField.finrank_eq_one_iff.1 (by
          rw [IntermediateField.finrank_top']
          change C.deg = 1
          omega)
      refine eq_top_iff.2 fun y _ => ?_
      have hy : y ∈ (⊥ : IntermediateField AlgebraicNumbers⟮t⟯ Ω) := hb ▸ IntermediateField.mem_top
      obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.1 hy
      exact a.2
    have := genus_eq_zero_of_adjoin_eq_top htop
    omega
  set R : FunctionField.Divisor AlgebraicNumbers Ω :=
      differentialDivisor AlgebraicNumbers t + (2 : ℤ) • (principalDivisor AlgebraicNumbers t)⁻ with
    hR
  have hR_inf : ∀ Q : FunctionField.Place AlgebraicNumbers Ω, Q.ord t < 0 → R Q = 0 := by
    intro Q hQ
    have h1 : 1 < Q.1 t := not_le.1 fun h => (not_le.2 hQ) ((Q.ord_nonneg_iff_val_le_one t).2 h)
    have h2 : Q.ord t = -1 := by
      rw [FunctionField.Place.ord, hunram Q h1, WithZero.log_exp]
    have ht0 : t ≠ 0 := fun e => by simp [e, FunctionField.Place.ord] at h2
    obtain ⟨-, h3⟩ := deriv_order_eq_order_sub_one Q ht0 (by rw [h2]; norm_num)
    rw [hR, Finsupp.add_apply, Finsupp.smul_apply, differential_divisor_apply hsep, differentialOrder,
      h3, show (principalDivisor AlgebraicNumbers t)⁻ Q = (principalDivisor AlgebraicNumbers t Q)⁻ from rfl,
      principal_divisor_apply, h2]
    simp
  have hR_fin : ∀ (Q : FunctionField.Place AlgebraicNumbers Ω) (b : AlgebraicNumbers),
      0 < Q.ord (t - algebraMap AlgebraicNumbers Ω b) →
      R Q = Q.ord (t - algebraMap AlgebraicNumbers Ω b) - 1 := by
    intro Q b hQ
    have hord_t : 0 ≤ Q.ord t := by
      rw [FunctionField.Place.ord_nonneg_iff_val_le_one]
      have := ((Q.ord_pos_iff_val_lt_one (htne b)).1 hQ).le
      rw [← sub_add_cancel t (algebraMap AlgebraicNumbers Ω b)]
      exact Q.1.map_add_le this (valuation_constant_le_one Q b)
    obtain ⟨-, h3⟩ := deriv_order_eq_order_sub_one Q (htne b) (Int.cast_ne_zero.2 hQ.ne')
    have hd : dualDerivation AlgebraicNumbers Q.u (t - algebraMap AlgebraicNumbers Ω b) =
        dualDerivation AlgebraicNumbers Q.u t := by
      rw [map_sub, Derivation.map_algebraMap, sub_zero]
    rw [hR, Finsupp.add_apply, Finsupp.smul_apply, differential_divisor_apply hsep, differentialOrder,
      ← hd, h3,
      show (principalDivisor AlgebraicNumbers t)⁻ Q = (principalDivisor AlgebraicNumbers t Q)⁻ from rfl,
      principal_divisor_apply, negPart_eq_zero.2 hord_t]
    simp
  have hR_deg : R.degree = 2 * (g : ℤ) - 2 + 2 * C.deg := by
    rw [hR, map_add, map_zsmul, (differentialDivisor_degree_and_dim hsep).1,
      degree_pole_divisor_eq_finrank C.transcendental, hgg, smul_eq_mul]
    rfl
  have hfin : ∀ Q : FunctionField.Place AlgebraicNumbers Ω, 0 ≤ Q.ord t →
      0 < Q.ord (t - algebraMap AlgebraicNumbers Ω (Q.ev t)) := fun Q hQ =>
    (Q.ord_pos_iff_val_lt_one (htne _)).2 (Q.valuation_sub_ev_lt_one ((Q.ord_nonneg_iff_val_le_one t).1 hQ))
  have hram : ∀ (Q : FunctionField.Place AlgebraicNumbers Ω) (b : AlgebraicNumbers),
      2 ≤ Q.ord (t - algebraMap AlgebraicNumbers Ω b) →
      b ∈ S ∧ Q.1 (C.d s) = exp (Q.ord (t - algebraMap AlgebraicNumbers Ω b) - 1) := by
    intro Q b hQ
    have hOver : C.Over Q b (Q.ord (t - algebraMap AlgebraicNumbers Ω b)).toNat := by
      refine ⟨by omega, ?_⟩
      rw [Int.toNat_of_nonneg (by omega), Q.val_eq_exp_neg_ord (htne b)]
    have h2 : 2 ≤ (Q.ord (t - algebraMap AlgebraicNumbers Ω b)).toNat := by omega
    refine ⟨hS Q b _ hOver h2, ?_⟩
    have hds := hgood.2.2 Q b _ hOver h2
    rwa [Int.toNat_of_nonneg (by omega)] at hds
  classical
  let T : AlgebraicNumbers → Finset (FunctionField.Place AlgebraicNumbers Ω) := fun b =>
    (principalDivisor AlgebraicNumbers (t - algebraMap AlgebraicNumbers Ω b))⁺.support
  have hT : ∀ b Q, Q ∈ T b ↔ 0 < Q.ord (t - algebraMap AlgebraicNumbers Ω b) := by
    intro b Q
    simp only [T, Finsupp.mem_support_iff,
      show ∀ f : FunctionField.Divisor AlgebraicNumbers Ω, f⁺ Q = (f Q)⁺ from fun _ => rfl,
      principal_divisor_apply]
    rw [Ne, posPart_eq_zero, not_le]
  have hTcard : ∀ b, (T b).card ≤ C.deg := by
    intro b
    have htr : Transcendental AlgebraicNumbers (t - algebraMap AlgebraicNumbers Ω b) := fun h =>
      C.transcendental (by simpa using h.add (isAlgebraic_algebraMap (R := AlgebraicNumbers) (A := Ω) b))
    have hadj : AlgebraicNumbers⟮t - algebraMap AlgebraicNumbers Ω b⟯ = AlgebraicNumbers⟮t⟯ := le_antisymm
      (IntermediateField.adjoin_simple_le_iff.2
        (sub_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ _)))
      (IntermediateField.adjoin_simple_le_iff.2 (by
        simpa using add_mem (mem_adjoin_simple_self AlgebraicNumbers (t - algebraMap AlgebraicNumbers Ω b))
          (IntermediateField.algebraMap_mem AlgebraicNumbers⟮t - algebraMap AlgebraicNumbers Ω b⟯ b)))
    have hdeg := degree_zero_divisor_eq_finrank htr
    rw [hadj, Finsupp.degree_apply] at hdeg
    have h1 : (T b).card • (1 : ℤ) ≤
        ∑ Q ∈ T b, (principalDivisor AlgebraicNumbers (t - algebraMap AlgebraicNumbers Ω b))⁺ Q :=
      Finset.card_nsmul_le_sum _ _ _ fun Q hQ => by
        have h0 := Finsupp.mem_support_iff.1 hQ
        have h1 : 0 ≤ (principalDivisor AlgebraicNumbers (t - algebraMap AlgebraicNumbers Ω b))⁺ Q :=
          posPart_nonneg (principalDivisor AlgebraicNumbers _ Q)
        omega
    have h2 : ((T b).card : ℤ) ≤ finrank AlgebraicNumbers⟮t⟯ Ω := by
      simpa using h1.trans hdeg.le
    exact_mod_cast h2
  let badShifts : Finset AlgebraicNumbers :=
    S.biUnion fun b => (T b).image fun Q => -Q.ev (C.d s)
  have hbadCard : badShifts.card ≤ S.card * C.deg := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ C.deg fun b _ =>
      Finset.card_image_le.trans (hTcard b)).trans ?_)
    simp
  obtain ⟨l', hl'_mem, hl'_notMem⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := badShifts) (t := (Finset.range (S.card * C.deg + 1)).image (Nat.cast : ℕ → AlgebraicNumbers)) (by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      omega)
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hl'_mem
  refine ⟨hn2, l, Nat.lt_succ_iff.1 (Finset.mem_range.1 hl), ?_⟩
  set x : Ω := (l : Ω) + C.d s with hx
  have hx_ge_one : ∀ b ∈ S, ∀ Q : FunctionField.Place AlgebraicNumbers Ω,
      0 < Q.ord (t - algebraMap AlgebraicNumbers Ω b) → ¬ Q.1 x < 1 := by
    intro b hb Q hQ hlt
    apply hl'_notMem
    refine Finset.mem_biUnion.2 ⟨b, hb, Finset.mem_image.2 ⟨Q, (hT b Q).2 hQ, ?_⟩⟩
    have : Q.ev (C.d s) = -(l : AlgebraicNumbers) := FunctionField.Place.ev_eq_of_residue Q (by
      convert hlt using 2
      rw [map_neg, map_natCast, hx]
      ring)
    rw [this, neg_neg]
  have hx_ram : ∀ (Q : FunctionField.Place AlgebraicNumbers Ω) (b : AlgebraicNumbers),
      2 ≤ Q.ord (t - algebraMap AlgebraicNumbers Ω b) →
      b ∈ S ∧ x ≠ 0 ∧ Q.ord x = -(Q.ord (t - algebraMap AlgebraicNumbers Ω b) - 1) := by
    intro Q b hQ
    obtain ⟨hb, hds⟩ := hram Q b hQ
    have hv1 : 1 < Q.1 (C.d s) := by
      rw [hds, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
    have hlv : Q.1 (l : Ω) ≤ 1 := by simpa using valuation_constant_le_one Q (l : AlgebraicNumbers)
    have hxv : Q.1 x = Q.1 (C.d s) := Q.1.map_add_eq_of_lt_right (hlv.trans_lt hv1)
    refine ⟨hb, fun h => ?_, by rw [FunctionField.Place.ord, hxv, hds, WithZero.log_exp]⟩
    rw [h, map_zero] at hxv
    exact (zero_lt_one.trans hv1).ne hxv
  intro A B hB hAB
  have := hasParameter_adjoinSimple (k := AlgebraicNumbers) hsep
  set m := adjoinSimpleMorphism (k := AlgebraicNumbers) t with hm
  set y := AdjoinSimple.gen AlgebraicNumbers t with hy
  have hex : ∀ b : AlgebraicNumbers,
      ∃ P : FunctionField.Place AlgebraicNumbers AlgebraicNumbers⟮t⟯,
        P.ord (y - algebraMap AlgebraicNumbers AlgebraicNumbers⟮t⟯ b) = 1 := fun b => by
    obtain ⟨P, ⟨-, hP⟩, -⟩ := existsUnique_finite_place_adjoinSimple hsep b
    exact ⟨P, hP⟩
  choose P' hP' using hex
  have hy_sub_ne : ∀ b, y - algebraMap AlgebraicNumbers AlgebraicNumbers⟮t⟯ b ≠ 0 := fun b h => by
    have := hP' b
    rw [h] at this
    simp [FunctionField.Place.ord] at this
  have hyv : ∀ b, (P' b).1 (y - algebraMap AlgebraicNumbers AlgebraicNumbers⟮t⟯ b) = exp (-1) := fun b => by
    rw [(P' b).val_eq_exp_neg_ord (hy_sub_ne b), hP' b]
  have hylt : ∀ b, (P' b).1 (y - algebraMap AlgebraicNumbers AlgebraicNumbers⟮t⟯ b) < 1 := fun b =>
    ((P' b).ord_pos_iff_val_lt_one (hy_sub_ne b)).1 (by rw [hP' b]; norm_num)
  have hfiber : ∀ b (Q : FunctionField.Place AlgebraicNumbers Ω), Q ∈ (m.finite_preimage (P' b)).toFinset ↔
      0 < Q.ord (t - algebraMap AlgebraicNumbers Ω b) := fun b Q =>
    (Set.Finite.mem_toFinset _).trans
      (placeMap_eq_finite_place_iff hsep b Q (P' b) (by rw [hP' b]; norm_num))
  have hpush_nonneg : ∀ b, 0 ≤ m.push R (P' b) := fun b => by
    rw [push_apply_eq_sum_fiber]
    refine Finset.sum_nonneg fun Q hQ => ?_
    have := (hfiber b Q).1 hQ
    rw [hR_fin Q b this]
    omega
  have hord_norm_le : ∀ b ∈ S, (P' b).ord (m.norm x) ≤ -m.push R (P' b) := by
    intro b hb
    rw [order_norm_eq_sum_fiber, push_apply_eq_sum_fiber, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun Q hQ => ?_
    have hQ' := (hfiber b Q).1 hQ
    rw [hR_fin Q b hQ']
    rcases lt_or_ge 1 (Q.ord (t - algebraMap AlgebraicNumbers Ω b)) with h | h
    · exact ((hx_ram Q b h).2.2).le
    · have hx0 : x ≠ 0 := fun h0 => hx_ge_one b hb Q hQ' (by rw [h0, map_zero]; exact zero_lt_one)
      have : ¬ 0 < Q.ord x := fun hpos => hx_ge_one b hb Q hQ' ((Q.ord_pos_iff_val_lt_one hx0).1 hpos)
      omega
  have hx0 : x ≠ 0 := by
    have hpos : 0 < R.degree := by rw [hR_deg]; omega
    rw [Finsupp.degree_apply] at hpos
    obtain ⟨Q, -, hQ⟩ := Finset.exists_lt_of_sum_lt (by simpa using hpos :
      ∑ Q ∈ R.support, (0 : ℤ) < ∑ Q ∈ R.support, R Q)
    have ht_nonneg : 0 ≤ Q.ord t := by
      by_contra h
      rw [hR_inf Q (not_le.1 h)] at hQ
      exact lt_irrefl _ hQ
    have := hR_fin Q (Q.ev t) (hfin Q ht_nonneg)
    exact (hx_ram Q (Q.ev t) (by omega)).2.1
  have hAB' : m.norm x * aeval y B = aeval y A := by
    apply (algebraMap AlgebraicNumbers⟮t⟯ Ω).injective
    rw [map_mul, ← aeval_algebraMap_apply, ← aeval_algebraMap_apply, hy,
      AdjoinSimple.algebraMap_gen]
    exact hAB
  have hnorm0 : m.norm x ≠ 0 := norm_ne_zero m hx0
  have hB0 : aeval y B ≠ 0 := fun h => hB ((transcendental_iff.1 (isSeparatingParameter_adjoinSimple_gen hsep).1) B h)
  have hdvd : ∀ b ∈ S, (X - Polynomial.C b) ^ (m.push R (P' b)).toNat ∣ B := by
    intro b hb
    refine X_sub_C_pow_dvd_of_val_aeval_le (hyv b) hB ?_
    have hy_le : (P' b).1 y ≤ 1 := by
      rw [← sub_add_cancel y (algebraMap AlgebraicNumbers AlgebraicNumbers⟮t⟯ b)]
      exact (P' b).1.map_add_le (hylt b).le (valuation_constant_le_one _ b)
    have hA : 0 ≤ (P' b).ord (aeval y A) := ((P' b).ord_nonneg_iff_val_le_one _).2 (valuation_aeval_le_one _ hy_le A)
    have hA0 : aeval y A ≠ 0 := hAB' ▸ mul_ne_zero hnorm0 hB0
    have hmul := (P' b).ord_mul hnorm0 hB0
    rw [hAB'] at hmul
    have := hord_norm_le b hb
    rw [(P' b).val_eq_exp_neg_ord hB0, WithZero.exp_le_exp, Int.toNat_of_nonneg (hpush_nonneg b)]
    omega
  have hinj : Set.InjOn P' S := by
    intro b₁ _ b₂ _ h
    have e₁ : (P' b₁).ev y = b₁ := FunctionField.Place.ev_eq_of_residue _ (hylt b₁)
    have e₂ : (P' b₂).ev y = b₂ := FunctionField.Place.ev_eq_of_residue _ (hylt b₂)
    rw [← e₁, ← e₂, h]
  have hsupp : (m.push R).support ⊆ S.image P' := by
    intro P hP
    rw [Finsupp.mem_support_iff, push_apply_eq_sum_fiber] at hP
    obtain ⟨Q, hQ, hRQ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hP
    have ht_nonneg : 0 ≤ Q.ord t := by
      by_contra h
      exact hRQ (hR_inf Q (not_le.1 h))
    have h1 := hfin Q ht_nonneg
    have h2 := hR_fin Q _ h1
    have h3 : 2 ≤ Q.ord (t - algebraMap AlgebraicNumbers Ω (Q.ev t)) := by omega
    have hres := (Set.Finite.mem_toFinset _).1 hQ
    refine Finset.mem_image.2 ⟨Q.ev t, (hx_ram Q _ h3).1, ?_⟩
    rw [← hres]
    exact ((placeMap_eq_finite_place_iff hsep (Q.ev t) Q (P' (Q.ev t)) (by rw [hP' _]; norm_num)).2 h1).symm
  have hsum : (m.push R).degree = ∑ b ∈ S, m.push R (P' b) := by
    rw [Finsupp.degree_apply, Finset.sum_subset hsupp fun P _ hP => Finsupp.notMem_support_iff.1 hP,
      Finset.sum_image hinj]
  have hle := sum_le_natDegree_of_X_sub_C_pow_dvd S (fun b => (m.push R (P' b)).toNat) hB hdvd
  have hcast : ∑ b ∈ S, ((m.push R (P' b)).toNat : ℤ) ≤ B.natDegree := by exact_mod_cast hle
  rw [Finset.sum_congr rfl fun b _ => Int.toNat_of_nonneg (hpush_nonneg b), ← hsum,
    FunctionFieldMorphism.degree_push, hR_deg] at hcast
  omega

end GenusDerivativeProof

end MordellPlaneCurvesReading
