/- Reading edition
Shows valuation rings of places in a function field are Noetherian, using that elements
with strictly increasing small valuations are linearly independent over a rational
subfield of finite index.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap

namespace ArithmeticCore.ValuedFunctionFields

open Polynomial

variable {k F : Type} [Field k] [Field F] [Algebra k F] (A : ValuationSubring F)

private theorem valuation_algebra_map_eq_one16 (hk : ∀ c : k, algebraMap k F c ∈ A) {c : k}
    (hc : c ≠ 0) : A.valuation (algebraMap k F c) = 1 := by
  let u : Aˣ :=
    ⟨⟨algebraMap k F c, hk c⟩, ⟨algebraMap k F c⁻¹, hk c⁻¹⟩,
      by ext; simp [hc], by ext; simp [hc]⟩
  exact A.valuation_unit u

private theorem aeval_mem_of_mem6 (hk : ∀ c : k, algebraMap k F c ∈ A) {x : F} (hx : x ∈ A)
    (p : k[X]) : aeval x p ∈ A := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c => rw [aeval_monomial]; exact mul_mem (hk c) (pow_mem hx n)

private theorem valuation_aeval_eq_pow5 (hk : ∀ c : k, algebraMap k F c ∈ A) {x : F}
    (hx : A.valuation x < 1) {p : k[X]} (hp : p ≠ 0) :
    ∃ m : ℕ, A.valuation (aeval x p) = A.valuation x ^ m := by
  obtain ⟨q, hpq, hq⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  simp only [map_zero, sub_zero] at hpq hq
  refine ⟨p.rootMultiplicity 0, ?_⟩
  have hqCoeffNeZero : q.coeff 0 ≠ 0 := fun h => hq (X_dvd_iff.2 h)
  have hxA : x ∈ A := (A.valuation_le_one_iff x).1 hx.le
  have hunit : A.valuation (aeval x q) = 1 := by
    have h : aeval x q = aeval x q.divX * x + algebraMap k F (q.coeff 0) := by
      conv_lhs => rw [← divX_mul_X_add q]
      simp
    rw [h, Valuation.map_add_eq_of_lt_right, valuation_algebra_map_eq_one16 A hk hqCoeffNeZero]
    rw [valuation_algebra_map_eq_one16 A hk hqCoeffNeZero, Valuation.map_mul]
    calc A.valuation (aeval x q.divX) * A.valuation x ≤ 1 * A.valuation x := by
          gcongr
          exact (A.valuation_le_one_iff _).2 (aeval_mem_of_mem6 A hk hxA _)
      _ < 1 := by rwa [one_mul]
  nth_rewrite 1 [hpq]
  rw [map_mul, map_pow, aeval_X, Valuation.map_mul, Valuation.map_pow, hunit, mul_one]

private theorem valuation_adjoin_mul_pow_eq_pow3 (hk : ∀ c : k, algebraMap k F c ∈ A) {x : F}
    (hx : A.valuation x < 1) {c : F} (hc : c ∈ IntermediateField.adjoin k {x}) (hc0 : c ≠ 0) :
    ∃ a b : ℕ, A.valuation c * A.valuation x ^ b = A.valuation x ^ a := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff k c).1 hc
  have hs : aeval x s ≠ 0 := fun h => hc0 (by rw [h, div_zero])
  have hr : aeval x r ≠ 0 := fun h => hc0 (by rw [h, zero_div])
  have hr' : r ≠ 0 := by rintro rfl; exact hr (map_zero _)
  have hs' : s ≠ 0 := by rintro rfl; exact hs (map_zero _)
  obtain ⟨a, ha⟩ := valuation_aeval_eq_pow5 A hk hx hr'
  obtain ⟨b, hb⟩ := valuation_aeval_eq_pow5 A hk hx hs'
  exact ⟨a, b, by rw [← ha, ← hb, ← Valuation.map_mul, div_mul_cancel₀ _ hs]⟩

private theorem pow_mul_ne_pow_mul_of_strict {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {u s t : Γ}
    (hu : 0 < u) (hus : u ≤ s) (hst : s < t) (ht : t < 1) (a b : ℕ) : u ^ a * s ≠ u ^ b * t := by
  have hu1 : u ≤ 1 := hus.trans (hst.trans ht).le
  rcases le_or_gt b a with hab | hab
  · apply ne_of_lt
    calc u ^ a * s ≤ u ^ b * s := mul_le_mul_of_nonneg_right (pow_le_pow_right_of_le_one' hu1 hab) zero_le
      _ < u ^ b * t := mul_lt_mul_of_pos_left hst (pow_pos hu b)
  · apply ne_of_gt
    calc u ^ b * t ≤ u ^ (a + 1) * t := mul_le_mul_of_nonneg_right (pow_le_pow_right_of_le_one' hu1 hab) zero_le
      _ = u ^ a * (u * t) := by rw [pow_succ, mul_assoc]
      _ < u ^ a * u := mul_lt_mul_of_pos_left (mul_lt_of_lt_one_right hu ht) (pow_pos hu a)
      _ ≤ u ^ a * s := by gcongr

private theorem valuation_mul_ne_of_strict_gap (hk : ∀ c : k, algebraMap k F c ∈ A) {x : F} (hx0 : x ≠ 0)
    (hx : A.valuation x < 1) {c d s t : F} (hc : c ∈ IntermediateField.adjoin k {x})
    (hd : d ∈ IntermediateField.adjoin k {x}) (hc0 : c ≠ 0) (hDNe10 : d ≠ 0)
    (hxs : A.valuation x ≤ A.valuation s) (hst : A.valuation s < A.valuation t)
    (ht : A.valuation t < 1) : A.valuation (c * s) ≠ A.valuation (d * t) := by
  obtain ⟨a, b, hab⟩ := valuation_adjoin_mul_pow_eq_pow3 A hk hx hc hc0
  obtain ⟨a', b', hab'⟩ := valuation_adjoin_mul_pow_eq_pow3 A hk hx hd hDNe10
  have hu : 0 < A.valuation x := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hx0
  intro h
  rw [Valuation.map_mul, Valuation.map_mul] at h
  apply pow_mul_ne_pow_mul_of_strict hu hxs hst ht (a + b') (a' + b)
  calc A.valuation x ^ (a + b') * A.valuation s
      = A.valuation c * A.valuation s * (A.valuation x ^ b * A.valuation x ^ b') := by
        rw [pow_add, ← hab]; ac_rfl
    _ = A.valuation d * A.valuation t * (A.valuation x ^ b * A.valuation x ^ b') := by rw [h]
    _ = A.valuation x ^ (a' + b) * A.valuation t := by rw [pow_add, ← hab']; ac_rfl

private theorem linearIndependent_of_strictMono_valuation (hk : ∀ c : k, algebraMap k F c ∈ A)
    {x : F} (hx0 : x ≠ 0) (hx : A.valuation x < 1) {r : ℕ} (y : Fin r → F)
    (hy : ∀ i, A.valuation x ≤ A.valuation (y i) ∧ A.valuation (y i) < 1)
    (hmono : StrictMono fun i => A.valuation (y i)) :
    LinearIndependent (IntermediateField.adjoin k {x}) y := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum i hi
  by_contra hgi
  let f : Fin r → F := fun j => (g j : F) * y j
  have hsum' : ∑ j ∈ s, f j = 0 := hsum
  have hValNeZero : ∀ j, g j ≠ 0 → A.valuation (f j) ≠ 0 := by
    intro j hj
    rw [Valuation.ne_zero_iff]
    refine mul_ne_zero (by simpa using hj) ?_
    rw [← Valuation.ne_zero_iff A.valuation, ← zero_lt_iff]
    exact lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx0)) (hy j).1
  obtain ⟨j, hj, hmax⟩ := (s.filter fun j => g j ≠ 0).exists_max_image (fun j => A.valuation (f j))
    ⟨i, Finset.mem_filter.2 ⟨hi, hgi⟩⟩
  rw [Finset.mem_filter] at hj
  have hlt : ∀ l ∈ s \ {j}, A.valuation (f l) < A.valuation (f j) := by
    intro l hl
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hl
    by_cases hgl : g l = 0
    · have : f l = 0 := by simp [f, hgl]
      rw [this, Valuation.map_zero, zero_lt_iff]
      exact hValNeZero j hj.2
    · refine lt_of_le_of_ne (hmax l (Finset.mem_filter.2 ⟨hl.1, hgl⟩)) ?_
      have hglNeZero : (g l : F) ≠ 0 := by simpa using hgl
      have hgjNe : (g j : F) ≠ 0 := by simpa using hj.2
      rcases lt_or_gt_of_ne hl.2 with hlj | hlj
      · exact valuation_mul_ne_of_strict_gap A hk hx0 hx (g l).2 (g j).2 hglNeZero hgjNe (hy l).1 (hmono hlj) (hy j).2
      · exact (valuation_mul_ne_of_strict_gap A hk hx0 hx (g j).2 (g l).2 hgjNe hglNeZero (hy j).1 (hmono hlj)
          (hy l).2).symm
  have h := Valuation.map_sum_eq_of_lt A.valuation hj.1 hlt
  rw [hsum', Valuation.map_zero] at h
  exact hValNeZero j hj.2 h.symm

private theorem isNoetherianRing_of_finiteDimensional (hk : ∀ c : k, algebraMap k F c ∈ A)
    (hfin : ∀ x : F, (∀ c : k, x ≠ algebraMap k F c) →
      FiniteDimensional (IntermediateField.adjoin k {x}) F) : IsNoetherianRing A := by
  rw [isNoetherianRing_iff, isNoetherian_iff]
  refine RelEmbedding.wellFounded_iff_isEmpty.2 ⟨fun f => ?_⟩
  have hlt : ∀ n, f n < f (n + 1) := fun n => f.map_rel_iff.2 (Nat.lt_succ_self n)
  choose a ha hna using fun n => SetLike.exists_of_lt (hlt n)
  have haNeZero : ∀ n, (a n : F) ≠ 0 := by
    intro n h
    exact hna n (by rw [show a n = 0 from Subtype.ext h]; exact Submodule.zero_mem _)
  have hValStrictMono : ∀ n, A.valuation (a n) < A.valuation (a (n + 1)) := by
    intro n
    by_contra h
    rw [not_lt] at h
    have hq : (a (n + 1) : F) / a n ∈ A := by
      rw [← A.valuation_le_one_iff, Valuation.map_div]
      exact div_le_one_of_le₀ h zero_le
    apply hna (n + 1)
    have : a (n + 1) = (⟨_, hq⟩ : A) • a n := Subtype.ext (by simp [div_mul_cancel₀ _ (haNeZero n)])
    rw [this]
    exact Submodule.smul_mem _ _ (ha n)
  have hmono : StrictMono fun n => A.valuation (a n) := strictMono_nat_of_lt_succ hValStrictMono
  have hValLtOne : ∀ n, A.valuation (a n) < 1 := by
    intro n
    have htop : f (n + 1) ≠ ⊤ := ne_top_of_lt (hlt (n + 1))
    exact (A.valuation_lt_one_iff (a n)).1 (IsLocalRing.le_maximalIdeal htop (ha n))
  set x : F := (a 0 : F)
  have hnc : ∀ c : k, x ≠ algebraMap k F c := by
    intro c hc
    have hc0 : c ≠ 0 := by rintro rfl; exact haNeZero 0 (by simpa [x] using hc)
    have := hValLtOne 0
    rw [show ((a 0 : A) : F) = algebraMap k F c from hc, valuation_algebra_map_eq_one16 A hk hc0] at this
    exact lt_irrefl _ this
  have := hfin x hnc
  have hind := linearIndependent_of_strictMono_valuation A hk (haNeZero 0) (hValLtOne 0)
    (r := Module.finrank (IntermediateField.adjoin k {x}) F + 1) (fun i => (a i : F))
    (fun i => ⟨hmono.monotone (Nat.zero_le _), hValLtOne i⟩) (hmono.comp Fin.val_strictMono)
  have := hind.fintype_card_le_finrank
  simp only [Fintype.card_fin] at this
  exact Nat.lt_irrefl _ this

theorem place_ring_isNoetherian : DVRFromFiniteExtensionStep := by
  intro hMain k F _ _ _ _ P
  have hk : ∀ c : k, algebraMap k F c ∈ P.R := P.algebraMapMem
  have := isNoetherianRing_of_finiteDimensional P.R hk fun x hx => (hMain k F x hx).2
  have hNotField : ¬IsField P.R := by
    obtain ⟨b, hb⟩ : ∃ b : F, b ∉ P.R := by
      by_contra h
      exact P.ne_top (eq_top_iff.2 fun b _ => not_not.1 fun hb => h ⟨b, hb⟩)
    have hbInvMem : b⁻¹ ∈ P.R := (P.R.mem_or_inv_mem b).resolve_left hb
    have hbNeZero : b ≠ 0 := by rintro rfl; exact hb P.R.zero_mem
    rw [IsLocalRing.isField_iff_maximalIdeal_eq]
    intro hbot
    have hmem : (⟨b⁻¹, hbInvMem⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ValuationSubring.valuation_eq_one_iff]
      intro h1
      apply hb
      rw [← P.R.valuation_le_one_iff]
      have h2 : P.R.valuation b⁻¹ = 1 := h1
      rw [Valuation.map_inv, inv_eq_one] at h2
      exact h2.le
    rw [hbot, Ideal.mem_bot] at hmem
    exact inv_ne_zero hbNeZero (congrArg Subtype.val hmem)
  exact ((IsDiscreteValuationRing.TFAE P.R hNotField).out 2 1).1 (inferInstance : ValuationRing P.R)

end ArithmeticCore.ValuedFunctionFields
