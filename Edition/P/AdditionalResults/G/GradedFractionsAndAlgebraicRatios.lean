/- Reading edition
Defines graded fractions for submodules and proves an equivalence between algebraicity of
section ratios over a ratio field and existence of a nonzero multiplier and finitely
generated module witnessing graded power containment.
-/

import P.AdditionalResults.V.VolumeFiberMeasureAndInterpolationLemmas
set_option autoImplicit false

noncomputable section
namespace Bound2.GradedFractions
open MvPolynomial Bound2.A Submodule
variable {R Ω κ κ' : Type} [CommRing R] [Algebra ℂ R] [Field Ω] [Algebra ℂ Ω] (φ : R →ₐ[ℂ] Ω)

theorem div_pow_mem_adjoin_of_mem_span_pow (s : κ → R) (k₀ : κ) (e : ℕ) : ∀ u ∈ span ℂ (Set.range s) ^ e,
    φ u / φ (s k₀) ^ e ∈ IntermediateField.adjoin ℂ (BoundContext.embed2 fun k => φ (s k)) := by
  induction e with
  | zero =>
    intro u hu
    rw [pow_zero] at hu
    obtain ⟨c, rfl⟩ := mem_one.1 hu
    simp
  | succ e ih =>
    intro u hu
    rw [pow_succ] at hu
    refine Submodule.mul_induction_on hu (fun a ha b hb => ?_) fun a b ha hb => ?_
    · rw [map_mul, pow_succ, mul_div_mul_comm]
      refine mul_mem (ih a ha) ?_
      induction hb using span_induction with
      | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        exact IntermediateField.subset_adjoin _ _ ⟨k, k₀, rfl⟩
      | zero => simp
      | add x y _ _ hx hy =>
        rw [map_add, add_div]
        exact add_mem hx hy
      | smul c x _ hx =>
        rw [map_smul, smul_div_assoc]
        exact IntermediateField.smul_mem _ hx
    · rw [map_add, add_div]
      exact add_mem ha hb

theorem is_algebraic_div_pow_of_mul_mem (hφ : Function.Injective φ) (s : κ → R) (k₀ : κ) (e : ℕ) {N : Submodule ℂ R} (h0 : N ≠ ⊥) (hN : N.FG) {a : R}
    (ha : ∀ t ∈ N, a * t ∈ span ℂ (Set.range s) ^ e * N) :
    IsAlgebraic (IntermediateField.adjoin ℂ (BoundContext.embed2 fun k => φ (s k))) (φ a / φ (s k₀) ^ e) := by
  have q := div_pow_mem_adjoin_of_mem_span_pow φ s k₀ e
  generalize IntermediateField.adjoin ℂ (BoundContext.embed2 fun k => φ (s k)) = K at *
  obtain ⟨T, rfl⟩ := hN
  have h1 : ∀ t ∈ span ℂ (T : Set R), φ t ∈ span K (φ '' T) := fun t ht => by
    have := mem_map_of_mem (f := φ.toLinearMap) ht
    rw [map_span] at this
    exact span_le_restrictScalars ℂ K _ this
  refine (isIntegral_of_smul_mem_submodule (span K (φ '' T)) ?_ (fg_span (T.finite_toSet.image _)) _ fun n hn => ?_).isAlgebraic
  · intro h
    refine h0 (eq_bot_iff.2 fun t ht => hφ ?_)
    have := h1 t ht
    rwa [h, mem_bot, ← map_zero φ] at this
  · induction hn using span_induction with
    | mem x hx =>
      obtain ⟨t, ht, rfl⟩ := hx
      rw [smul_eq_mul, div_mul_eq_mul_div, ← map_mul]
      refine Submodule.mul_induction_on (C := fun u => φ u / φ (s k₀) ^ e ∈ span K (φ '' T)) (ha t (subset_span ht))
        (fun a ha b hb => ?_) fun a b ha hb => ?_
      · rw [map_mul, ← div_mul_eq_mul_div]
        exact smul_mem _ (⟨_, q a ha⟩ : K) (h1 b hb)
      · rw [map_add, add_div]
        exact add_mem ha hb
    | zero => simp
    | add x y _ _ hx hy =>
      rw [smul_add]
      exact add_mem hx hy
    | smul c x _ hx =>
      rw [smul_comm]
      exact smul_mem _ _ hx

def quadRelation (L N : Submodule ℂ R) (x : Ω) : Prop := ∃ e : ℕ, ∃ v ∈ L ^ e, φ v ≠ 0 ∧ ∃ w ∈ L ^ e * N, x * φ v = φ w
variable {φ} {L N N' : Submodule ℂ R}
theorem shift {e e' : ℕ} {v w : R} (hWitness : v ∈ L ^ e) (hw : w ∈ L ^ e' * N) : v * w ∈ L ^ (e + e') * N := by
  rw [pow_add, mul_assoc]
  exact mul_mem_mul hWitness hw
theorem quadRelation.map_mem8 {t : R} (ht : t ∈ N) : quadRelation φ L N (φ t) :=
  ⟨0, 1, by rw [pow_zero]; exact one_le.1 le_rfl, by simp, t, by simpa using ht, by simp⟩
theorem quadRelation.add {x x' : Ω} (h : quadRelation φ L N x) (h' : quadRelation φ L N x') : quadRelation φ L N (x + x') := by
  obtain ⟨e, v, hWitness, v0, w, hw, q⟩ := h
  obtain ⟨e', v', hv', heSpec, w', hw', q'⟩ := h'
  refine ⟨e + e', v * v', by rw [pow_add]; exact mul_mem_mul hWitness hv', by simp [v0, heSpec], v' * w + v * w',
    add_mem (by rw [add_comm]; exact shift hv' hw) (shift hWitness hw'), ?_⟩
  simp only [map_add, map_mul, ← q, ← q']
  ring
theorem quadRelation.mul {x x' : Ω} (h : quadRelation φ L 1 x) (h' : quadRelation φ L N x') : quadRelation φ L N (x * x') := by
  obtain ⟨e, v, hWitness, v0, w, hw, q⟩ := h
  obtain ⟨e', v', hv', heSpec, w', hw', q'⟩ := h'
  refine ⟨e + e', v * v', by rw [pow_add]; exact mul_mem_mul hWitness hv', by simp [v0, heSpec], w * w', shift (by simpa using hw) hw', ?_⟩
  simp only [map_mul, ← q, ← q']
  ring
theorem quadRelation.zero30 : quadRelation φ L N 0 := by simpa using quadRelation.map_mem8 (φ := φ) (L := L) N.zero_mem
theorem quadRelation.field (s : κ → R) {x : Ω} (hx : x ∈ IntermediateField.adjoin ℂ (BoundContext.embed2 fun k => φ (s k))) :
    quadRelation φ (span ℂ (Set.range s)) 1 x := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, j, rfl⟩ := hx
    by_cases h : φ (s j) = 0
    · simpa [h] using quadRelation.zero30
    · exact ⟨1, s j, by rw [pow_one]; exact subset_span ⟨j, rfl⟩, h, s i, by rw [pow_one, mul_one]; exact subset_span ⟨i, rfl⟩,
        div_mul_cancel₀ _ h⟩
  | algebraMap c => simpa using quadRelation.map_mem8 (φ := φ) (L := span ℂ (Set.range s)) (algebraMap_mem (A := R) c)
  | add x y _ _ hx hy => exact hx.add hy
  | mul x y _ _ hx hy => exact hx.mul hy
  | inv x _ hx =>
    by_cases h : x = 0
    · simpa [h] using quadRelation.zero30
    · obtain ⟨e, v, hWitness, v0, w, hw, q⟩ := hx
      exact ⟨e, w, by simpa using hw, by rw [← q]; exact mul_ne_zero h v0, v, by simpa using hWitness, by rw [← q, inv_mul_cancel_left₀ h]⟩
theorem exists_common_graded_denominator {v₀ : R} (h0 : v₀ ∈ L) (h1 : φ v₀ ≠ 0) {F : Set Ω} (hF : F.Finite) : (∀ x ∈ F, quadRelation φ L N x) →
    ∃ e : ℕ, ∃ v ∈ L ^ (e + 1), φ v ≠ 0 ∧ ∀ x ∈ F, ∃ w ∈ L ^ (e + 1) * N, x * φ v = φ w := by
  induction F, hF using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨0, v₀, by simpa using h0, h1, by simp⟩
  | @insert a F _ _ ih =>
    intro h
    obtain ⟨e, v, hWitness, v0, q⟩ := ih fun x hx => h x (.inr hx)
    obtain ⟨e', v', hv', heSpec, w', hw', q'⟩ := h a (.inl rfl)
    refine ⟨e' + e, v' * v, by rw [add_assoc, pow_add]; exact mul_mem_mul hv' hWitness, by simp [v0, heSpec], ?_⟩
    rintro x (rfl | hx)
    · exact ⟨v * w', by rw [add_assoc, add_comm]; exact shift hWitness hw', by simp only [map_mul, ← q']; ring⟩
    · obtain ⟨w, hw, q⟩ := q x hx
      exact ⟨v' * w, by rw [add_assoc]; exact shift hv' hw, by simp only [map_mul, ← q]; ring⟩

theorem exists_multiplier_module_of_algebraic [Finite κ'] (hφ : Function.Injective φ) (s : κ → R) (b : κ' → R) {k₀ : κ} (h0 : φ (s k₀) ≠ 0)
    (hb : ∀ k, IsAlgebraic (IntermediateField.adjoin ℂ (BoundContext.embed2 fun k => φ (s k))) (φ (b k))) :
    ∃ (m : ℕ) (g : R) (N : Submodule ℂ R), g ≠ 0 ∧ N ≠ ⊥ ∧ N.FG ∧
      span ℂ {g} * span ℂ (Set.range b) * N ≤ span ℂ (Set.range s) ^ (m + 1) * N := by
  have q := fun x => quadRelation.field (φ := φ) s (x := x)
  generalize IntermediateField.adjoin ℂ (BoundContext.embed2 fun k => φ (s k)) = K at *
  have fg := fg_adjoin_of_finite (R := K) (Set.finite_range fun k => φ (b k)) (by rintro _ ⟨k, rfl⟩; exact (hb k).isIntegral)
  rw [Algebra.adjoin_eq_span] at fg
  obtain ⟨T', hT, e⟩ := (fg_span_iff_fg_span_finset_subset _).1 fg
  have cl : Submonoid.closure (Set.range fun k => φ (b k)) ≤ φ.range.toSubmonoid := Submonoid.closure_le.2 (by rintro _ ⟨k, rfl⟩; exact ⟨_, rfl⟩)
  obtain ⟨T, -, hTFinite, eT⟩ := (T'.finite_toSet).exists_subset_finite_image_eq (s := Set.univ) (f := φ) fun x hx => by
    obtain ⟨t, rfl⟩ := cl (hT hx)
    exact ⟨t, trivial, rfl⟩
  rw [← eT] at hT e
  have all : ∀ x ∈ span K (φ '' T), quadRelation φ (span ℂ (Set.range s)) (span ℂ T) x := fun x hx => by
    induction hx using span_induction with
    | mem x hx =>
      obtain ⟨t, ht, rfl⟩ := hx
      exact quadRelation.map_mem8 (subset_span ht)
    | zero => exact quadRelation.zero30
    | add x y _ _ hx hy => exact hx.add hy
    | smul c x _ hx => exact (q c c.2).mul hx
  obtain ⟨m, v, -, v0, hWitness⟩ := exists_common_graded_denominator (N := span ℂ T) (subset_span (R := ℂ) (Set.mem_range_self k₀)) h0
    ((Set.finite_range b).image2 (fun a t => φ (a * t)) hTFinite) (by
      rintro _ ⟨_, ⟨k, rfl⟩, t, ht, rfl⟩
      refine all _ (e ▸ subset_span ?_)
      simp only [map_mul]
      exact mul_mem (Submonoid.subset_closure ⟨k, rfl⟩) (hT ⟨t, ht, rfl⟩))
  refine ⟨m, v, span ℂ T, fun h => v0 (by rw [h, map_zero]), fun h => ?_, fg_span hTFinite, ?_⟩
  · obtain ⟨_, v, _, v0, w, hw, q⟩ := all 1 (e ▸ subset_span (one_mem _))
    rw [h, mul_bot, mem_bot] at hw
    exact v0 (by simpa [hw] using q)
  · rw [span_mul_span, span_mul_span, span_le]
    rintro _ ⟨_, ⟨_, rfl, a, ha, rfl⟩, t, ht, rfl⟩
    obtain ⟨w, hw, q⟩ := hWitness _ ⟨a, ha, t, ht, rfl⟩
    rw [← map_mul] at q
    rw [← hφ q] at hw
    simpa only [mul_comm, mul_left_comm, mul_assoc, SetLike.mem_coe] using hw

theorem is_algebraic_ratio_of_module_bound (hφ : Function.Injective φ) (s : κ → R) (b : κ' → R) {k₀ : κ} (h0 : φ (s k₀) ≠ 0) {m : ℕ} {g : R} (hgNeZero8 : g ≠ 0)
    (hNNeBot2 : N ≠ ⊥) (fg : N.FG) (h : span ℂ {g} * span ℂ (Set.range b) * N ≤ span ℂ (Set.range s) ^ m * N) (i j : κ') :
    IsAlgebraic (IntermediateField.adjoin ℂ (BoundContext.embed2 fun k => φ (s k))) (φ (b i) / φ (b j)) := by
  have a := fun k => is_algebraic_div_pow_of_mul_mem φ hφ s k₀ m hNNeBot2 fg (a := g * b k) fun t ht =>
    h (mul_mem_mul (mul_mem_mul (mem_span_singleton_self g) (subset_span (Set.mem_range_self k))) ht)
  have := (a i).mul (a j).inv
  have g1 : φ g ≠ 0 := fun e => hgNeZero8 (hφ (by rw [e, map_zero]))
  rwa [← div_eq_mul_inv, div_div_div_cancel_right₀ (pow_ne_zero _ h0), map_mul, map_mul, mul_div_mul_left _ _ g1] at this

theorem copyIndex {ι : Type} (y : ι → Ω) :
    ∃ φ : (Place2 ι ⧸ BoundContext.defectIdeal ℂ y) →ₐ[ℂ] Ω, Function.Injective φ ∧ ∀ f, φ (Ideal.Quotient.mk _ f) = aeval y f := by
  refine ⟨Ideal.Quotient.liftₐ (BoundContext.defectIdeal ℂ y) (aeval y) fun a h => h, (injective_iff_map_eq_zero _).2 fun a h => ?_, fun f => rfl⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact Ideal.Quotient.eq_zero_iff_mem.2 h

theorem dominance_iff_algebraic (_ : jacobianBoundUnderEmbedding) : DominanceIffAlgebraic := by
  intro ι κ κ' Ω _ _ _ _ y s b ⟨k₀, h0⟩ K P
  obtain ⟨φ, hφ, e⟩ := copyIndex y
  have h1 : φ (Ideal.Quotient.mk _ (s k₀)) ≠ 0 := by rwa [e]
  have eK : IntermediateField.adjoin ℂ (BoundContext.embed2 fun k => φ (Ideal.Quotient.mk _ (s k))) = K := by simp only [e, K]
  constructor
  · rintro ⟨m, g, N, hgNeZero8, hNNeBot2, fg, h⟩ _ ⟨i, j, rfl⟩
    have := is_algebraic_ratio_of_module_bound hφ (fun k => Ideal.Quotient.mk _ (s k)) (fun k => Ideal.Quotient.mk _ (b k)) h1 hgNeZero8 hNNeBot2 fg h i j
    rw [eK] at this
    simpa only [e] using this
  · intro h
    have := exists_multiplier_module_of_algebraic hφ (fun k => Ideal.Quotient.mk _ (s k)) (fun k => Ideal.Quotient.mk _ (b k)) h1
    rw [eK] at this
    obtain ⟨m, g, N, q⟩ := this (by simpa only [e] using h)
    exact ⟨m, g, N, q⟩

end Bound2.GradedFractions
