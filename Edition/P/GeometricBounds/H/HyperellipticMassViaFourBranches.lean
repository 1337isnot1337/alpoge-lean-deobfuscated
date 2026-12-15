/- Reading edition
Combines four holomorphic square root branches, rational function derivative formulas and
a weighted area inequality to deduce unit mass from a polynomial integral bound.
-/

import P.GeometricBounds.H.HyperellipticHeightSharpnessAssembly

noncomputable section

namespace ArithmeticCore.MilnorWood2.Algebra3

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open ArithmeticCore.MilnorWood2.Field ArithmeticCore.MilnorWood2.Genus2

namespace laplacian_mass_from_stokes_flux

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem isIntegral_of_regularOff_of_pole (j : K →ₐ[k] k⸨X⸩) {φ f : K} (hφ : (j φ).order < 0)
    (hf : IsRegularAwayFromCenter j f) : IsIntegral (Algebra.adjoin k {φ}) f := by
  have hmem : f ∈
      (integralClosure (Subring.closure (Set.range (algebraMap k K) ∪ {φ})) K).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    intro V
    exact hf V.1 (fun a => V.2 (Or.inl ⟨a, rfl⟩)) ⟨φ, V.2 (Or.inr rfl), hφ⟩
  rw [← Algebra.adjoin_eq_ring_closure] at hmem
  exact hmem

def regularOffSubalgebra (j : K →ₐ[k] k⸨X⸩) : Subalgebra k K where
  carrier := {f | IsRegularAwayFromCenter j f}
  mul_mem' ha hb P h1 h2 := P.mul_mem _ _ (ha P h1 h2) (hb P h1 h2)
  add_mem' ha hb P h1 h2 := P.add_mem _ _ (ha P h1 h2) (hb P h1 h2)
  algebraMap_mem' a _ h1 _ := h1 a

theorem mem_regular_off_subalgebra_iff {j : K →ₐ[k] k⸨X⸩} {f : K} : f ∈ regularOffSubalgebra j ↔ IsRegularAwayFromCenter j f := Iff.rfl

theorem not_mem_base_range_of_order_neg {j : K →ₐ[k] k⸨X⸩} {φ : K} (hφ : (j φ).order < 0) :
    φ ∉ (algebraMap k K).range := by
  rintro ⟨a, rfl⟩
  rw [AlgHom.commutes] at hφ
  have h : (algebraMap k k⸨X⸩ a) = HahnSeries.C a := by
    exact LaurentSeries.algebraMap_apply (K := k) a
  by_cases ha : a = 0
  · simp [ha] at hφ
  · rw [h, HahnSeries.order_C] at hφ
    exact lt_irrefl _ hφ

theorem exists_polynomial_multiple_regularOff [CharZero k] (e : FieldArithmeticInputs) (j : K →ₐ[k] k⸨X⸩) {g : ℕ}
    (hK : HasRiemannRochGenus k K g) {φ c : K} (hφ : (j φ).order < 0) (hPhiReg : IsRegularAwayFromCenter j φ) (hc : c ≠ 0)
    (hcMem17 : IsRegularAwayFromCenter j c) : ∃ P : k[X], P ≠ 0 ∧ ∃ q : K, IsRegularAwayFromCenter j q ∧ aeval φ P = c * q := by
  obtain ⟨hTrans11, hfd, -⟩ := hK.2 φ (not_mem_base_range_of_order_neg hφ)
  obtain ⟨-, -, hint, -, -⟩ := e.closure k K φ hTrans11 hfd
  obtain ⟨r, hr, hr0, m, hm, hmSpec⟩ := hint c⁻¹
  set n := m.natDegree
  have h1 : ∑ i ∈ Finset.range (n + 1), (m.coeff i : K) * (r * c⁻¹) ^ i = 0 := by
    rw [← hmSpec, eval₂_eq_sum_range]; rfl
  have key : ∀ i < n, (m.coeff i : K) * (r * c⁻¹) ^ i * c ^ n =
      c * ((m.coeff i : K) * r ^ i * c ^ (n - 1 - i)) := by
    intro i hi
    have : c ^ n = c ^ i * c * c ^ (n - 1 - i) := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    rw [this, mul_pow, inv_pow]; field_simp
  have last : (m.coeff n : K) * (r * c⁻¹) ^ n * c ^ n = r ^ n := by
    rw [hm.coeff_natDegree, OneMemClass.coe_one, mul_pow, inv_pow]; field_simp
  have h2 : r ^ n = c * -∑ i ∈ Finset.range n, (m.coeff i : K) * r ^ i * c ^ (n - 1 - i) := by
    have h3 := congrArg (· * c ^ n) h1
    simp only [Finset.sum_range_succ, add_mul, Finset.sum_mul, zero_mul] at h3
    rw [last, Finset.sum_congr rfl (fun i hi => key i (Finset.mem_range.1 hi)),
      ← Finset.mul_sum] at h3
    linear_combination h3
  have hA : Algebra.adjoin k {φ} ≤ regularOffSubalgebra j := Algebra.adjoin_le (Set.singleton_subset_iff.2 hPhiReg)
  refine ?_
  obtain ⟨P0, hP0⟩ := (AlgHom.mem_range _).1 (show r ∈ (aeval (R := k) φ).range by
    rwa [← Algebra.adjoin_singleton_eq_range_aeval])
  refine ⟨P0 ^ n, ?_, _, ?_, by rw [map_pow, hP0, h2]⟩
  · intro h
    apply hr0
    rw [← hP0, pow_eq_zero_iff'.1 h |>.1, map_zero]
  · refine (mem_regular_off_subalgebra_iff).1 (Subalgebra.neg_mem _ (Subalgebra.sum_mem _ fun i _ => ?_))
    refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hA (m.coeff i).2) ?_) ?_
    · exact Subalgebra.pow_mem _ (hA hr) _
    · exact Subalgebra.pow_mem _ hcMem17 _


theorem map_mem_regularOff (j : K →ₐ[k] k⸨X⸩) {f : K} (hf : IsRegularAwayFromCenter j f) : j f ∈ regularOff2 j :=
  Algebra.subset_adjoin ⟨f, hf, rfl⟩

def regularOffEmbedding (j : K →ₐ[k] k⸨X⸩) : regularOffSubalgebra j →ₐ[k] regularOff2 j :=
  (j.comp (regularOffSubalgebra j).val).codRestrict (regularOff2 j) fun f => map_mem_regularOff j f.2

def pull (j : K →ₐ[k] k⸨X⸩) (χ : regularOff2 j →+* ℂ) : regularOffSubalgebra j →+* ℂ :=
  χ.comp (regularOffEmbedding j).toRingHom

theorem pullback_apply (j : K →ₐ[k] k⸨X⸩) (χ : regularOff2 j →+* ℂ) {f : K} (hf : f ∈ regularOffSubalgebra j) :
    pull j χ ⟨f, hf⟩ = χ ⟨j f, map_mem_regularOff j hf⟩ := rfl

theorem pull_comp_algebra_map (j : K →ₐ[k] k⸨X⸩) {σ : k →+* ℂ} (χ : regularOff2 j →+* ℂ)
    (hχ : χ.comp (algebraMap k (regularOff2 j)) = σ) :
    (pull j χ).comp (algebraMap k (regularOffSubalgebra j)) = σ := by
  rw [← hχ]
  ext a
  simp only [pull, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]

theorem hom_aeval_eq_eval_map {B : Subalgebra k K} (ε : B →+* ℂ) {σ : k →+* ℂ}
    (hε : ε.comp (algebraMap k B) = σ) (b : B) (P : k[X]) :
    ε (aeval b P) = (P.map σ).eval (ε b) := by
  rw [aeval_def, hom_eval₂, hε, eval_map]

theorem eval_eq_zero_of_factor_maps_to_zero {j : K →ₐ[k] k⸨X⸩} (ε : regularOffSubalgebra j →+* ℂ) {σ : k →+* ℂ}
    (hε : ε.comp (algebraMap k (regularOffSubalgebra j)) = σ) {φ c q : K} (hPhiReg : φ ∈ regularOffSubalgebra j) (hcMem17 : c ∈ regularOffSubalgebra j)
    (hqMem26 : q ∈ regularOffSubalgebra j) {P : k[X]} (hP : aeval φ P = c * q) (h : ε ⟨c, hcMem17⟩ = 0) :
    (P.map σ).eval (ε ⟨φ, hPhiReg⟩) = 0 := by
  have e : aeval (⟨φ, hPhiReg⟩ : regularOffSubalgebra j) P = ⟨c, hcMem17⟩ * ⟨q, hqMem26⟩ := by
    apply Subtype.ext
    rw [MulMemClass.coe_mul, ← hP]
    exact Polynomial.aeval_subalgebra_coe P (regularOffSubalgebra j) ⟨φ, hPhiReg⟩
  rw [← hom_aeval_eq_eval_map ε hε, e, map_mul, h, zero_mul]

theorem laurent_derivative_single_one :
    LaurentSeries.derivative k (HahnSeries.single (1 : ℤ) (1 : k)) = 1 := by
  ext n
  have h := LaurentSeries.derivative_iterate_coeff (R := k) 1 (HahnSeries.single (1 : ℤ) (1 : k)) n
  simp only [Function.iterate_one] at h
  rw [h]
  by_cases hn : n = 0
  · subst hn; simp
  · have : n + 1 ≠ 1 := by omega
    simp [this, hn]

theorem derivation_fraction_expanded (D : Derivation k k⸨X⸩ k⸨X⸩) {x0 ySeries f : k⸨X⸩}
    {G s p q : k[X]} (hx : D x0 = 1) (hy : ySeries ^ 2 = aeval x0 G)
    (hf : f * aeval x0 s = aeval x0 p + aeval x0 q * ySeries) :
    D f * (2 * ySeries * aeval x0 s ^ 2) = 2 * ySeries * ((aeval x0 (derivative p) +
      aeval x0 (derivative q) * ySeries) * aeval x0 s - (aeval x0 p + aeval x0 q * ySeries) *
        aeval x0 (derivative s)) + aeval x0 q * aeval x0 (derivative G) * aeval x0 s := by
  have h1 := congrArg D hf
  have h2 := congrArg D hy
  simp only [Derivation.leibniz, Derivation.map_add, Derivation.map_aeval, hx, smul_eq_mul,
    mul_one] at h1
  simp only [Derivation.leibniz_pow, Derivation.map_aeval, hx, smul_eq_mul, nsmul_eq_mul,
    mul_one] at h2
  linear_combination (2 * ySeries * aeval x0 s) * h1 + (aeval x0 q * aeval x0 s) * h2 -
    (2 * ySeries * aeval x0 (derivative s)) * hf

section Eval
variable {B : Subalgebra k K} (ε : B →+* ℂ) {σ : k →+* ℂ} {c x : K} (hc : c ∈ B) (hcx : c * x ∈ B)

theorem pow_mul_aeval_eq_homogeneous_sum (r : k[X]) {N : ℕ} (hN : r.natDegree ≤ N) :
    c ^ N * aeval x r = ∑ i ∈ Finset.range (N + 1),
      algebraMap k K (r.coeff i) * (c * x) ^ i * c ^ (N - i) := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hN), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [Algebra.smul_def, mul_pow, ← pow_sub_mul_pow c hi']
  ring

include hc hcx in
theorem pow_mul_aeval_mem_subalgebra (r : k[X]) {N : ℕ} (hN : r.natDegree ≤ N) : c ^ N * aeval x r ∈ B := by
  rw [pow_mul_aeval_eq_homogeneous_sum r hN]
  exact B.sum_mem fun i _ =>
    B.mul_mem (B.mul_mem (B.algebraMap_mem _) (B.pow_mem hcx _)) (B.pow_mem hc _)

theorem map_scaled_aeval (hε : ε.comp (algebraMap k B) = σ) (r : k[X]) {N : ℕ}
    (hN : r.natDegree ≤ N) (h0 : ε ⟨c, hc⟩ ≠ 0) :
    ε ⟨_, pow_mul_aeval_mem_subalgebra hc hcx r hN⟩ =
      ε ⟨c, hc⟩ ^ N * (r.map σ).eval (ε ⟨_, hcx⟩ / ε ⟨c, hc⟩) := by
  have he : (⟨_, pow_mul_aeval_mem_subalgebra hc hcx r hN⟩ : B) = ∑ i ∈ Finset.range (N + 1),
      algebraMap k B (r.coeff i) * (⟨_, hcx⟩ : B) ^ i * (⟨c, hc⟩ : B) ^ (N - i) := by
    apply Subtype.ext
    simp [pow_mul_aeval_eq_homogeneous_sum r hN]
  have hσ : ∀ a, ε (algebraMap k B a) = σ a := fun a => by rw [← hε]; rfl
  rw [he, eval_map, eval₂_eq_sum_range' σ (Nat.lt_succ_of_le hN), map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [map_mul, map_mul, map_pow, map_pow, hσ, div_pow, ← pow_sub_mul_pow (ε ⟨c, hc⟩) hi']
  field_simp

include hc hcx in
theorem map_hyperelliptic_fraction (hε : ε.comp (algebraMap k B) = σ) {y : K} (hcyMem : c * y ∈ B) {f : K}
    (hf : f ∈ B) {s p q : k[X]} (hfr : f * aeval x s = aeval x p + aeval x q * y)
    (h0 : ε ⟨c, hc⟩ ≠ 0) (hs : (s.map σ).eval (ε ⟨_, hcx⟩ / ε ⟨c, hc⟩) ≠ 0) :
    ε ⟨f, hf⟩ = ((p.map σ).eval (ε ⟨_, hcx⟩ / ε ⟨c, hc⟩) +
      (q.map σ).eval (ε ⟨_, hcx⟩ / ε ⟨c, hc⟩) * (ε ⟨_, hcyMem⟩ / ε ⟨c, hc⟩)) /
        (s.map σ).eval (ε ⟨_, hcx⟩ / ε ⟨c, hc⟩) := by
  set N := max s.natDegree (max p.natDegree q.natDegree)
  have hsN : s.natDegree ≤ N := le_max_left _ _
  have hpDeg : p.natDegree ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hqDeg : q.natDegree ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
  have key : (⟨_, pow_mul_aeval_mem_subalgebra hc hcx s hsN⟩ : B) * ⟨f, hf⟩ * ⟨c, hc⟩ =
      ⟨c, hc⟩ * ⟨_, pow_mul_aeval_mem_subalgebra hc hcx p hpDeg⟩ +
        ⟨_, pow_mul_aeval_mem_subalgebra hc hcx q hqDeg⟩ * ⟨_, hcyMem⟩ := by
    apply Subtype.ext
    simp only [MulMemClass.coe_mul, AddMemClass.coe_add]
    linear_combination (c ^ N * c) * hfr
  have h := congrArg ε key
  simp only [map_mul, map_add] at h
  rw [map_scaled_aeval ε hc hcx hε s hsN h0, map_scaled_aeval ε hc hcx hε p hpDeg h0,
    map_scaled_aeval ε hc hcx hε q hqDeg h0] at h
  have hC : ε ⟨c, hc⟩ ^ N ≠ 0 := pow_ne_zero _ h0
  have hY : ε ⟨_, hcyMem⟩ = ε ⟨c, hc⟩ * (ε ⟨_, hcyMem⟩ / ε ⟨c, hc⟩) := (mul_div_cancel₀ _ h0).symm
  rw [hY] at h
  rw [eq_div_iff hs]
  apply mul_left_cancel₀ (mul_ne_zero hC h0)
  linear_combination h

include hc hcx in
theorem mapped_coordinates_sq_eq_eval (hε : ε.comp (algebraMap k B) = σ) {y : K} (hcyMem : c * y ∈ B) {G : k[X]}
    (hy : y ^ 2 = aeval x G) (hG : 2 ≤ G.natDegree) (h0 : ε ⟨c, hc⟩ ≠ 0) :
    (ε ⟨_, hcyMem⟩ / ε ⟨c, hc⟩) ^ 2 = (G.map σ).eval (ε ⟨_, hcx⟩ / ε ⟨c, hc⟩) := by
  have key : (⟨_, pow_mul_aeval_mem_subalgebra hc hcx G le_rfl⟩ : B) =
      ⟨_, hcyMem⟩ ^ 2 * ⟨c, hc⟩ ^ (G.natDegree - 2) := by
    apply Subtype.ext
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, ← hy]
    rw [← pow_sub_mul_pow c hG]
    ring
  have h := congrArg ε key
  rw [map_scaled_aeval ε hc hcx hε G le_rfl h0, map_mul, map_pow, map_pow] at h
  apply mul_left_cancel₀ (pow_ne_zero G.natDegree h0)
  rw [h, ← pow_sub_mul_pow (ε ⟨c, hc⟩) hG, div_pow]
  field_simp

end Eval

section DivisibleSubgroup

def stripOffset (i : Fin 4) (k : ℤ) : ℂ := ((3 * k + (i : ℕ) : ℤ) : ℂ)

def verticalStrip2 (n : ℤ) : Set ℂ := {u | (n : ℝ) < u.re ∧ u.re < n + 1}

theorem isOpen_verticalStrip (n : ℤ) : IsOpen (verticalStrip2 n) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

def stripIndex (u : ℂ) : Fin 4 × ℤ := (⟨(⌊u.re⌋ % 4).toNat, by omega⟩, ⌊u.re⌋ / 4)

theorem strip_index_of_mem_vertical_strip {u : ℂ} {i : Fin 4} {k : ℤ} (hu : u ∈ verticalStrip2 (4 * k + (i : ℕ))) : stripIndex u = (i, k) := by
  have hf : ⌊u.re⌋ = 4 * k + (i : ℕ) := by
    rw [Int.floor_eq_iff]
    obtain ⟨h1, h2⟩ := hu
    push_cast at h1 h2 ⊢
    exact ⟨h1.le, h2⟩
  have hi := i.2
  simp only [stripIndex, hf, Prod.mk.injEq]
  constructor
  · ext; simp only; omega
  · omega

theorem mem_strip_iff_sub_shift_mem {u : ℂ} {i : Fin 4} {k : ℤ} :
    u ∈ verticalStrip2 (4 * k + (i : ℕ)) ↔ u - stripOffset i k ∈ verticalStrip2 k := by
  simp only [verticalStrip2, stripOffset, Set.mem_ofPred_eq, Complex.sub_re, Complex.intCast_re]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

def translatedStripDomain (U : Fin 4 → Set ℂ) (p : Fin 4 × ℤ) : Set ℂ :=
  verticalStrip2 (4 * p.2 + (p.1 : ℕ)) ∩ (fun u => u - stripOffset p.1 p.2) ⁻¹' U p.1

def gluedStripDomain (U : Fin 4 → Set ℂ) : Set ℂ := ⋃ p, translatedStripDomain U p

def glueStrips {β : Type} (F : Fin 4 → ℂ → β) (u : ℂ) : β := F (stripIndex u).1 (u - stripOffset (stripIndex u).1 (stripIndex u).2)

theorem isOpen_combinedDomain {U : Fin 4 → Set ℂ} (hU : ∀ i, IsOpen (U i)) : IsOpen (gluedStripDomain U) :=
  isOpen_iUnion fun p => (isOpen_verticalStrip _).inter ((hU p.1).preimage (by fun_prop))

theorem glue_strips_of_mem_vertical_strip {β : Type} (F : Fin 4 → ℂ → β) {u : ℂ} {i : Fin 4} {k : ℤ}
    (hu : u ∈ verticalStrip2 (4 * k + (i : ℕ))) : glueStrips F u = F i (u - stripOffset i k) := by
  simp only [glueStrips, strip_index_of_mem_vertical_strip hu]

theorem combined_eventually_eq_branch {β : Type} (F : Fin 4 → ℂ → β) {u : ℂ} {i : Fin 4} {k : ℤ}
    (hu : u ∈ verticalStrip2 (4 * k + (i : ℕ))) : glueStrips F =ᶠ[nhds u] fun v => F i (v - stripOffset i k) :=
  Filter.eventually_of_mem ((isOpen_verticalStrip _).mem_nhds hu) fun _ hWitness => glue_strips_of_mem_vertical_strip F hWitness

theorem mem_combinedDomain_iff {U : Fin 4 → Set ℂ} {u : ℂ} :
    u ∈ gluedStripDomain U ↔ ∃ (i : Fin 4) (k : ℤ), u ∈ verticalStrip2 (4 * k + (i : ℕ)) ∧ u - stripOffset i k ∈ U i := by
  simp only [gluedStripDomain, translatedStripDomain, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Prod.exists]

theorem deriv_glue_strips_of_mem_vertical_strip (Φ : Fin 4 → ℂ → ℂ) {u : ℂ} {i : Fin 4} {k : ℤ}
    (hu : u ∈ verticalStrip2 (4 * k + (i : ℕ))) : deriv (glueStrips Φ) u = deriv (Φ i) (u - stripOffset i k) := by
  rw [(combined_eventually_eq_branch Φ hu).deriv_eq, deriv_comp_sub_const]

theorem differentiableOn_combined {U : Fin 4 → Set ℂ} {Φ : Fin 4 → ℂ → ℂ} (hU : ∀ i, IsOpen (U i))
    (hΦ : ∀ i, DifferentiableOn ℂ (Φ i) (U i)) : DifferentiableOn ℂ (glueStrips Φ) (gluedStripDomain U) := by
  intro u hu
  obtain ⟨i, k, hs, hm⟩ := mem_combinedDomain_iff.1 hu
  have hd : DifferentiableAt ℂ (fun v => Φ i (v - stripOffset i k)) u :=
    ((hΦ i _ hm).differentiableAt ((hU i).mem_nhds hm)).comp u (by fun_prop)
  exact (hd.congr_of_eventuallyEq (combined_eventually_eq_branch Φ hs)).differentiableWithinAt

theorem measurable_combined {h : Fin 4 → ℂ → ℝ≥0∞} (hh : ∀ i, Measurable (h i)) :
    Measurable (glueStrips h) := by
  have : glueStrips h = (fun q : ℂ × ℤ =>
      h (stripIndex (q.2 : ℂ)).1 (q.1 - stripOffset (stripIndex (q.2 : ℂ)).1 (stripIndex (q.2 : ℂ)).2))
      ∘ fun u => (u, ⌊u.re⌋) := by
    funext u
    simp [glueStrips, stripIndex]
  rw [this]
  refine Measurable.comp ?_ (measurable_id.prodMk (Int.measurable_floor.comp Complex.measurable_re))
  exact measurable_from_prod_countable_left fun n =>
    (hh (stripIndex (n : ℂ)).1).comp (measurable_id.sub_const (stripOffset (stripIndex (n : ℂ)).1 (stripIndex (n : ℂ)).2))

end DivisibleSubgroup

section AuxiliaryLemmas18

theorem pairwise_disjoint_verticalStrips : Pairwise (Function.onFun Disjoint verticalStrip2) := by
  intro m n hmn
  rw [Function.onFun, Set.disjoint_left]
  rintro u ⟨h1, h2⟩ ⟨h3, h4⟩
  rcases lt_or_gt_of_ne hmn with h | h
  · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
    linarith
  · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
    linarith

theorem translated_strip_domain_eq_preimage (U : Fin 4 → Set ℂ) (i : Fin 4) (k : ℤ) :
    translatedStripDomain U (i, k) = (fun u => u - stripOffset i k) ⁻¹' (verticalStrip2 k ∩ U i) := by
  ext u
  simp only [translatedStripDomain, Set.mem_inter_iff, Set.mem_preimage, mem_strip_iff_sub_shift_mem]

theorem combined_integral_le_sum {U : Fin 4 → Set ℂ} (hU : ∀ i, IsOpen (U i)) (Φ : Fin 4 → ℂ → ℂ)
    {h : Fin 4 → ℂ → ℝ≥0∞} (hh : ∀ i, Measurable (h i)) :
    ∫⁻ u in gluedStripDomain U, glueStrips h u * ‖deriv (glueStrips Φ) u‖ₑ ^ 2 ≤
      ∑ i, ∫⁻ z in U i, h i z * ‖deriv (Φ i) z‖ₑ ^ 2 := by
  refine (lintegral_iUnion_le _ _).trans ?_
  have hp : ∀ p : Fin 4 × ℤ, ∫⁻ u in translatedStripDomain U p, glueStrips h u * ‖deriv (glueStrips Φ) u‖ₑ ^ 2 =
      ∫⁻ z in verticalStrip2 p.2 ∩ U p.1, h p.1 z * ‖deriv (Φ p.1) z‖ₑ ^ 2 := by
    rintro ⟨i, k⟩
    have hm : MeasurableSet (verticalStrip2 k ∩ U i) := ((isOpen_verticalStrip k).inter (hU i)).measurableSet
    show _ = ∫⁻ z in verticalStrip2 k ∩ U i, h i z * ‖deriv (Φ i) z‖ₑ ^ 2
    rw [← (measurePreserving_sub_right volume (stripOffset i k)).setLIntegral_comp_preimage hm
      (f := fun z => h i z * ‖deriv (Φ i) z‖ₑ ^ 2)
      ((hh i).mul ((measurable_deriv (Φ i)).enorm.pow_const 2)), ← translated_strip_domain_eq_preimage]
    refine setLIntegral_congr_fun ((translated_strip_domain_eq_preimage U i k) ▸ hm.preimage (by fun_prop)) fun u hu => ?_
    rw [glue_strips_of_mem_vertical_strip h hu.1, deriv_glue_strips_of_mem_vertical_strip Φ hu.1]
  simp_rw [hp]
  rw [ENNReal.tsum_prod', tsum_fintype]
  refine Finset.sum_le_sum fun i _ => ?_
  dsimp only
  rw [← lintegral_iUnion (fun k => ((isOpen_verticalStrip k).inter (hU i)).measurableSet)
    (fun m n hmn => (pairwise_disjoint_verticalStrips hmn).mono Set.inter_subset_left Set.inter_subset_left)]
  exact lintegral_mono_set (Set.iUnion_subset fun k => Set.inter_subset_right)

def integerRealPartSet : Set ℂ := {z | ∃ n : ℤ, z.re = n}

theorem volume_integer_vertical_lines_zero : volume integerRealPartSet = 0 := by
  have hl : integerRealPartSet = ⋃ n : ℤ, Complex.re ⁻¹' {(n : ℝ)} := by
    ext z; simp [integerRealPartSet]
  rw [hl, measure_iUnion_null_iff]
  intro n
  have h := Complex.volume_preserving_equiv_real_prod.measure_preimage
    (s := {(n : ℝ)} ×ˢ Set.univ)
    ((measurableSet_singleton _).prod MeasurableSet.univ).nullMeasurableSet
  have e : Complex.measurableEquivRealProd ⁻¹' ({(n : ℝ)} ×ˢ Set.univ) =
      Complex.re ⁻¹' {(n : ℝ)} := by
    ext z; simp [Complex.measurableEquivRealProd]
  rw [e] at h
  rw [h, Measure.volume_eq_prod, Measure.prod_prod]
  simp

theorem volume_image_vertical_lines_zero {U : Set ℂ} {Φ : ℂ → ℂ} (hΦ : DifferentiableOn ℂ Φ U) :
    volume (Φ '' (U ∩ integerRealPartSet)) = 0 :=
  addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _
    ((hΦ.mono Set.inter_subset_left).restrictScalars ℝ)
    (measure_mono_null Set.inter_subset_right volume_integer_vertical_lines_zero)

theorem sum_fiber_tsum_le_glued_fiber_tsum {U : Fin 4 → Set ℂ} (Φ : Fin 4 → ℂ → ℂ) (h : Fin 4 → ℂ → ℝ≥0∞) {T : ℂ}
    (hT : T ∉ ⋃ i, Φ i '' (U i ∩ integerRealPartSet)) :
    ∑ i, ∑' z : {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}, h i z ≤
      ∑' u : {u ∈ gluedStripDomain U | glueStrips Φ u = T ∧ deriv (glueStrips Φ) u ≠ 0}, glueStrips h u := by
  have hl : ∀ i (z : ℂ), z ∈ U i → Φ i z = T → z.re ∉ Set.range (Int.cast : ℤ → ℝ) := by
    rintro i z hz hzProp3 ⟨n, hn⟩
    exact hT (Set.mem_iUnion.2 ⟨i, z, ⟨hz, n, hn.symm⟩, hzProp3⟩)
  have hs : ∀ i (z : ℂ), z ∈ U i → Φ i z = T →
      z + stripOffset i ⌊z.re⌋ ∈ verticalStrip2 (4 * ⌊z.re⌋ + (i : ℕ)) := by
    intro i z hz hzProp3
    rw [mem_strip_iff_sub_shift_mem, add_sub_cancel_right]
    exact ⟨lt_of_le_of_ne (Int.floor_le z.re) fun e => hl i z hz hzProp3 ⟨_, e⟩,
      Int.lt_floor_add_one z.re⟩
  let e : (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}) →
      {u ∈ gluedStripDomain U | glueStrips Φ u = T ∧ deriv (glueStrips Φ) u ≠ 0} := fun x =>
    ⟨x.2.1 + stripOffset x.1 ⌊x.2.1.re⌋, by
      obtain ⟨i, z, hz, hzProp3, hd⟩ := x
      have hm := hs i z hz hzProp3
      refine ⟨mem_combinedDomain_iff.2 ⟨i, _, hm, by rwa [add_sub_cancel_right]⟩, ?_, ?_⟩
      · rw [glue_strips_of_mem_vertical_strip Φ hm, add_sub_cancel_right, hzProp3]
      · rw [deriv_glue_strips_of_mem_vertical_strip Φ hm, add_sub_cancel_right]; exact hd⟩
  have he : Function.Injective e := by
    rintro ⟨i, z, hz, hzProp3, hd⟩ ⟨i', z', hz', hzBranch, hd'⟩ hee
    have hu : z + stripOffset i ⌊z.re⌋ = z' + stripOffset i' ⌊z'.re⌋ := congrArg Subtype.val hee
    have h1 := strip_index_of_mem_vertical_strip (hs i z hz hzProp3)
    have h2 := strip_index_of_mem_vertical_strip (hs i' z' hz' hzBranch)
    rw [hu, h2] at h1
    obtain ⟨rfl, hk⟩ := Prod.mk.inj h1
    rw [hk] at hu
    exact Sigma.subtype_ext rfl (add_right_cancel hu)
  calc ∑ i, ∑' z : {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}, h i z
      = ∑' x : (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}), glueStrips h (e x) := by
        rw [ENNReal.tsum_sigma', tsum_fintype]
        refine Finset.sum_congr rfl fun i _ => tsum_congr fun z => ?_
        obtain ⟨z, hz, hzProp3, hd⟩ := z
        simp only [e]
        rw [glue_strips_of_mem_vertical_strip h (hs i z hz hzProp3), add_sub_cancel_right]
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective he (fun u => glueStrips h u.1)

theorem four_branch_area_inequality (hAnalyticInput5 : HolomorphicRegularFiberAreaBound) {U : Fin 4 → Set ℂ} (hU : ∀ i, IsOpen (U i))
    {Φ : Fin 4 → ℂ → ℂ} (hΦ : ∀ i, DifferentiableOn ℂ (Φ i) (U i)) {h : Fin 4 → ℂ → ℝ≥0∞}
    (hh : ∀ i, Measurable (h i)) :
    ∫⁻ T, ∑ i, ∑' z : {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}, h i z ≤
      ∑ i, ∫⁻ z in U i, h i z * ‖deriv (Φ i) z‖ₑ ^ 2 := by
  have hN : volume (⋃ i, Φ i '' (U i ∩ integerRealPartSet)) = 0 :=
    measure_iUnion_null fun i => volume_image_vertical_lines_zero (hΦ i)
  calc _ ≤ ∫⁻ T, ∑' u : {u ∈ gluedStripDomain U | glueStrips Φ u = T ∧ deriv (glueStrips Φ) u ≠ 0}, glueStrips h u := by
        refine lintegral_mono_ae ?_
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with T hT
        exact sum_fiber_tsum_le_glued_fiber_tsum Φ h hT
    _ ≤ ∫⁻ u in gluedStripDomain U, glueStrips h u * ‖deriv (glueStrips Φ) u‖ₑ ^ 2 :=
        hAnalyticInput5 _ _ _ (isOpen_combinedDomain hU) (differentiableOn_combined hU hΦ) (measurable_combined hh)
    _ ≤ _ := combined_integral_le_sum hU Φ hh

end AuxiliaryLemmas18

section RegularityLemmas

def branchSign (i : Fin 4) : ℂ := if (i : ℕ) < 2 then 1 else -1

def branchFactor2 (i : Fin 4) : ℂ :=
  (if (i : ℕ) < 2 then 1 else Complex.I) * (if (i : ℕ) % 2 = 0 then 1 else -1)

theorem branchFactor_sq_mul_sign (i : Fin 4) : branchFactor2 i ^ 2 * branchSign i = 1 := by
  fin_cases i <;> simp [branchFactor2, branchSign]

def polynomialSqrtBranch (Gc : ℂ[X]) (i : Fin 4) (z : ℂ) : ℂ := branchFactor2 i * (branchSign i * Gc.eval z) ^ (2⁻¹ : ℂ)

def rotatedSlitDomain (Gc : ℂ[X]) (i : Fin 4) : Set ℂ := {z | branchSign i * Gc.eval z ∈ Complex.slitPlane}

theorem is_open_rotated_slit_domain (Gc : ℂ[X]) (i : Fin 4) : IsOpen (rotatedSlitDomain Gc i) :=
  Complex.isOpen_slitPlane.preimage (continuous_const.mul (Polynomial.continuous Gc))

theorem sqrtBranch_sq (Gc : ℂ[X]) (i : Fin 4) (z : ℂ) : polynomialSqrtBranch Gc i z ^ 2 = Gc.eval z := by
  rw [polynomialSqrtBranch, mul_pow, Complex.cpow_ofNat_inv_pow, ← mul_assoc, branchFactor_sq_mul_sign, one_mul]

theorem sqrtBranch_ne_zero {Gc : ℂ[X]} {i : Fin 4} {z : ℂ} (hz : z ∈ rotatedSlitDomain Gc i) : polynomialSqrtBranch Gc i z ≠ 0 := by
  intro h
  have h2 := sqrtBranch_sq Gc i z
  rw [h, zero_pow two_ne_zero] at h2
  have : branchSign i * Gc.eval z = 0 := by rw [← h2, mul_zero]
  exact Complex.slitPlane_ne_zero hz this

theorem hasDerivAt_sqrtBranch {Gc : ℂ[X]} {i : Fin 4} {z : ℂ} (hz : z ∈ rotatedSlitDomain Gc i) :
    HasDerivAt (polynomialSqrtBranch Gc i) ((derivative Gc).eval z / (2 * polynomialSqrtBranch Gc i z)) z := by
  have hd : HasDerivAt (fun z => branchSign i * Gc.eval z) (branchSign i * (derivative Gc).eval z) z :=
    (Gc.hasDerivAt z).const_mul _
  have h := (hd.cpow_const (c := 2⁻¹) hz).const_mul (branchFactor2 i)
  refine h.congr_deriv ?_
  have hb := sqrtBranch_ne_zero hz
  have hs : (branchSign i * Gc.eval z) ^ (2⁻¹ : ℂ) ≠ 0 := by
    intro h0; apply hb; rw [polynomialSqrtBranch, h0, mul_zero]
  have e1 : (branchSign i * Gc.eval z) ^ ((2⁻¹ : ℂ) - 1) =
      ((branchSign i * Gc.eval z) ^ (2⁻¹ : ℂ))⁻¹ := by
    rw [show (2⁻¹ : ℂ) - 1 = -2⁻¹ by norm_num, Complex.cpow_neg]
  rw [e1, polynomialSqrtBranch]
  have hk := branchFactor_sq_mul_sign i
  have hbf : branchFactor2 i ≠ 0 := by
    intro h0; rw [h0] at hk; simp at hk
  generalize (branchSign i * Gc.eval z) ^ (2⁻¹ : ℂ) = r at hs ⊢
  calc branchFactor2 i * (2⁻¹ * r⁻¹ * (branchSign i * (derivative Gc).eval z))
      = (branchFactor2 i ^ 2 * branchSign i) * (derivative Gc).eval z / (2 * (branchFactor2 i * r)) := by
        field_simp
    _ = _ := by rw [hk, one_mul]

theorem exists_sqrtBranch_eq {Gc : ℂ[X]} {z w : ℂ} (hw : w ^ 2 = Gc.eval z) (h0 : w ≠ 0) :
    ∃ i, z ∈ rotatedSlitDomain Gc i ∧ polynomialSqrtBranch Gc i z = w := by
  have key : ∀ i, z ∈ rotatedSlitDomain Gc i → polynomialSqrtBranch Gc i z = w ∨ polynomialSqrtBranch Gc i z = -w := by
    intro i _
    have h := sqrtBranch_sq Gc i z
    rw [← hw] at h
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hneg : ∀ i : Fin 4, branchFactor2 (i + 1 + 1 - 1 - 1) = branchFactor2 i := fun i => by simp
  by_cases hs : Gc.eval z ∈ Complex.slitPlane
  · have hzDomainZero : z ∈ rotatedSlitDomain Gc 0 := by simpa [rotatedSlitDomain, branchSign] using hs
    have hzDomainOne : z ∈ rotatedSlitDomain Gc 1 := by simpa [rotatedSlitDomain, branchSign] using hs
    rcases key 0 hzDomainZero with h | h
    · exact ⟨0, hzDomainZero, h⟩
    · refine ⟨1, hzDomainOne, ?_⟩
      have : polynomialSqrtBranch Gc 1 z = -polynomialSqrtBranch Gc 0 z := by simp [polynomialSqrtBranch, branchFactor2, branchSign]
      rw [this, h, neg_neg]
  · have hG : Gc.eval z ≠ 0 := by rw [← hw]; exact pow_ne_zero 2 h0
    have hs' : -Gc.eval z ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff] at hs ⊢
      simp only [not_or, not_lt, ne_eq, not_not] at hs
      left
      simp only [Complex.neg_re]
      have : (Gc.eval z).re ≠ 0 := fun hRe => hG (Complex.ext hRe hs.2)
      exact neg_pos.2 (lt_of_le_of_ne hs.1 this)
    have h2' : z ∈ rotatedSlitDomain Gc 2 := by simpa [rotatedSlitDomain, branchSign] using hs'
    have hzDomainThree : z ∈ rotatedSlitDomain Gc 3 := by simpa [rotatedSlitDomain, branchSign] using hs'
    rcases key 2 h2' with h | h
    · exact ⟨2, h2', h⟩
    · refine ⟨3, hzDomainThree, ?_⟩
      have : polynomialSqrtBranch Gc 3 z = -polynomialSqrtBranch Gc 2 z := by simp [polynomialSqrtBranch, branchFactor2, branchSign]
      rw [this, h, neg_neg]

end RegularityLemmas

section Approximation3

def sqrtQuotientDerivativeNumerator {R : Type} [CommRing R] (G Q S : R[X]) : R[X] :=
  2 * derivative Q * S * G - 2 * Q * derivative S * G + Q * derivative G * S

def derivativeYCoeff {R : Type} [CommRing R] (P S : R[X]) : R[X] := 2 * derivative P * S - 2 * P * derivative S

theorem map_derivativeConstantCoeff {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (G Q S : R[X]) :
    (sqrtQuotientDerivativeNumerator G Q S).map f = sqrtQuotientDerivativeNumerator (G.map f) (Q.map f) (S.map f) := by
  simp [sqrtQuotientDerivativeNumerator, Polynomial.map_sub, Polynomial.map_mul, Polynomial.derivative_map]

theorem map_derivativeYCoeff {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (P S : R[X]) :
    (derivativeYCoeff P S).map f = derivativeYCoeff (P.map f) (S.map f) := by
  simp [derivativeYCoeff, Polynomial.map_sub, Polynomial.map_mul, Polynomial.derivative_map]

theorem derivative_ne_zero_of_order_neg2 [CharZero k] {f : k⸨X⸩} (hf : f.order < 0) :
    LaurentSeries.derivative k f ≠ 0 := by
  have hfNeZero : f ≠ 0 := by intro h; simp [h] at hf
  intro hd
  have h := LaurentSeries.derivative_iterate_coeff (R := k) 1 f (f.order - 1)
  simp only [Function.iterate_one, hd, HahnSeries.coeff_zero] at h
  have hc : f.coeff f.order ≠ 0 := fun h0 => hfNeZero (HahnSeries.coeff_order_eq_zero.1 h0)
  simp [descPochhammer_one] at h
  rcases h with h | h
  · omega
  · exact hfNeZero h

theorem hasDerivAt_branch_fraction {Gc mappedP mappedQ Sc : ℂ[X]} {i : Fin 4} {z : ℂ} (hz : z ∈ rotatedSlitDomain Gc i)
    (hS : Sc.eval z ≠ 0) :
    HasDerivAt (fun z => (mappedP.eval z + mappedQ.eval z * polynomialSqrtBranch Gc i z) / Sc.eval z)
      (((sqrtQuotientDerivativeNumerator Gc mappedQ Sc).eval z + (derivativeYCoeff mappedP Sc).eval z * polynomialSqrtBranch Gc i z) /
        (2 * polynomialSqrtBranch Gc i z * Sc.eval z ^ 2)) z := by
  have h := ((mappedP.hasDerivAt z).add ((mappedQ.hasDerivAt z).mul (hasDerivAt_sqrtBranch hz))).div
    (Sc.hasDerivAt z) hS
  refine h.congr_deriv ?_
  have hb := sqrtBranch_ne_zero hz
  have hsq := sqrtBranch_sq Gc i z
  simp only [Pi.add_apply, Pi.mul_apply, sqrtQuotientDerivativeNumerator, derivativeYCoeff, eval_add, eval_sub, eval_mul, eval_ofNat]
  field_simp
  linear_combination
    (2 * (derivative mappedQ).eval z * Sc.eval z - 2 * mappedQ.eval z * (derivative Sc).eval z) * hsq

theorem derivation_fraction_coefficients (D : Derivation k k⸨X⸩ k⸨X⸩) {x0 ySeries f : k⸨X⸩}
    {G s p q : k[X]} (hx : D x0 = 1) (hy : ySeries ^ 2 = aeval x0 G)
    (hf : f * aeval x0 s = aeval x0 p + aeval x0 q * ySeries) :
    D f * (2 * ySeries * aeval x0 s ^ 2) = aeval x0 (sqrtQuotientDerivativeNumerator G q s) + aeval x0 (derivativeYCoeff p s) * ySeries := by
  rw [derivation_fraction_expanded D hx hy hf]
  simp only [sqrtQuotientDerivativeNumerator, derivativeYCoeff, map_sub, map_add, map_mul, map_ofNat]
  linear_combination (2 * aeval x0 (derivative q) * aeval x0 s -
    2 * aeval x0 q * aeval x0 (derivative s)) * hy

theorem hom_apply_eq_of_scaled_generators {B : Subalgebra k K} {σ : k →+* ℂ} (ε₁ ε₂ : B →+* ℂ)
    (h₁ : ε₁.comp (algebraMap k B) = σ) (h₂ : ε₂.comp (algebraMap k B) = σ) {ι : Type}
    [Fintype ι] (φ D : B) (E : ι → B) (hφ : ε₁ φ = ε₂ φ) (hD : ε₁ D = ε₂ D) (hD0 : ε₁ D ≠ 0)
    (hE : ∀ l, ε₁ (E l) = ε₂ (E l))
    (hSpanRepr : ∀ f : B, ∃ R : ι → k[X], D * f = ∑ l, aeval φ (R l) * E l) (f : B) :
    ε₁ f = ε₂ f := by
  obtain ⟨R, hR⟩ := hSpanRepr f
  have e₁ := congrArg ε₁ hR
  have e₂ := congrArg ε₂ hR
  simp only [map_mul, map_sum, hom_aeval_eq_eval_map ε₁ h₁, hom_aeval_eq_eval_map ε₂ h₂] at e₁ e₂
  simp only [hφ, hE, ← e₂, hD] at e₁
  exact mul_left_cancel₀ (hD ▸ hD0) e₁

theorem exists_scaled_finite_generators_regular_off [CharZero k] (e : FieldArithmeticInputs) (j : K →ₐ[k] k⸨X⸩) {g : ℕ} (hK : HasRiemannRochGenus k K g)
    (hDenominators : ∀ f : K, ∃ c ≠ 0, IsRegularAwayFromCenter j c ∧ IsRegularAwayFromCenter j (c * f)) {φ : K} (hφ : (j φ).order < 0) :
    ∃ (ι : Type) (_ : Fintype ι) (D : K) (E : ι → K), D ≠ 0 ∧ IsRegularAwayFromCenter j D ∧
      (∀ l, IsRegularAwayFromCenter j (E l)) ∧ ∀ f, IsRegularAwayFromCenter j f → ∃ R : ι → k[X], D * f = ∑ l, aeval φ (R l) * E l := by
  classical
  obtain ⟨hTrans11, hfd, -⟩ := hK.2 φ (not_mem_base_range_of_order_neg hφ)
  obtain ⟨hfin, -, -, -, -⟩ := e.closure k K φ hTrans11 hfd
  obtain ⟨s, hs⟩ := hfin.fg_top
  choose d hdNe6 hdMem8 hProdMem12 using fun l : s => hDenominators (l.1 : K)
  refine ⟨s, inferInstance, ∏ l, d l, fun l => (∏ l, d l) * (l.1 : K),
    Finset.prod_ne_zero_iff.2 fun l _ => hdNe6 l, ?_, ?_, ?_⟩
  · exact (mem_regular_off_subalgebra_iff).1 (Subalgebra.prod_mem _ fun l _ => hdMem8 l)
  · intro l
    have : (∏ l, d l) * (l.1 : K) = (∏ l' ∈ Finset.univ.erase l, d l') * (d l * l.1) := by
      rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ l)]; ring
    show IsRegularAwayFromCenter j ((∏ l, d l) * (l.1 : K))
    rw [this]
    exact (mem_regular_off_subalgebra_iff).1 (Subalgebra.mul_mem _ (Subalgebra.prod_mem _ fun l' _ => hdMem8 l') (hProdMem12 l))
  · intro f hf
    have hi : IsIntegral (Algebra.adjoin k {φ}) f := isIntegral_of_regularOff_of_pole j hφ hf
    have hm : (⟨f, hi⟩ : integralClosure (Algebra.adjoin k {φ}) K) ∈
        Submodule.span (Algebra.adjoin k {φ}) (s : Set _) := by rw [hs]; trivial
    obtain ⟨r, -, hr⟩ := Submodule.mem_span_finset.1 hm
    have hr' : f = ∑ a ∈ s, (r a : K) * (a : K) := by
      rw [show f = ((⟨f, hi⟩ : integralClosure (Algebra.adjoin k {φ}) K) : K) from rfl, ← hr]
      simp [Algebra.smul_def]
    choose R hR using fun l : s => (AlgHom.mem_range _).1
      (show (r l : K) ∈ (aeval (R := k) φ).range by
        rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact (r l).2)
    refine ⟨R, ?_⟩
    rw [hr', Finset.mul_sum, ← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hR l]; ring

theorem countable_values_at_zeros [CharZero k] (e : FieldArithmeticInputs) (j : K →ₐ[k] k⸨X⸩) {g : ℕ} (hK : HasRiemannRochGenus k K g)
    {φ : K} (hφ : (j φ).order < 0) (hPhiReg : IsRegularAwayFromCenter j φ) (σ : k →+* ℂ) {u : K} (hu0 : u ≠ 0)
    (huo : IsRegularAwayFromCenter j u) :
    {T : ℂ | ∃ χ : regularOff2 j →+* ℂ, χ.comp (algebraMap k (regularOff2 j)) = σ ∧
      χ ⟨j φ, map_mem_regularOff j hPhiReg⟩ = T ∧ pull j χ ⟨u, huo⟩ = 0}.Countable := by
  obtain ⟨P, hP0, q, hqMem26, hP⟩ := exists_polynomial_multiple_regularOff e j hK hφ hPhiReg hu0 huo
  refine (Polynomial.finite_setOfPred_isRoot
    (Polynomial.map_ne_zero (f := σ) hP0)).countable.mono ?_
  rintro T ⟨χ, hχ, rfl, h0⟩
  exact eval_eq_zero_of_factor_maps_to_zero (pull j χ) (pull_comp_algebra_map j χ hχ) hPhiReg huo hqMem26 hP h0

theorem enorm_sq_ratio_mul_le {p w d G : ℂ} (hw : w ^ 2 = G) (hw0 : w ≠ 0) :
    ‖p / (w * d)‖ₑ ^ 2 * ‖d‖ₑ ^ 2 ≤ ‖p‖ₑ ^ 2 / ‖G‖ₑ := by
  by_cases hd : d = 0
  · simp [hd]
  refine le_of_eq ?_
  calc ‖p / (w * d)‖ₑ ^ 2 * ‖d‖ₑ ^ 2 = ‖p ^ 2 * (w ^ 2)⁻¹‖ₑ := by
        rw [← enorm_pow, ← enorm_pow, ← enorm_mul]
        congr 1
        field_simp
    _ = ‖p‖ₑ ^ 2 / ‖G‖ₑ := by
        rw [enorm_mul, enorm_pow, hw, enorm_inv (hw ▸ pow_ne_zero 2 hw0), div_eq_mul_inv]

theorem simplify_rationalized_quadratic_quotient {coeffA coeffB2 denom2 multiplier5 scaleS hNPos4 N2 w : ℂ} (hDenomNe18 : denom2 ≠ 0) (hS : scaleS ≠ 0) (hw : w ≠ 0)
    (hd : coeffA + coeffB2 * w ≠ 0) (hp : hNPos4 + N2 * w ≠ 0) (hm : hNPos4 - N2 * w ≠ 0) :
    (coeffA * (2 * multiplier5 * scaleS ^ 2 * hNPos4) + coeffB2 * -(2 * multiplier5 * scaleS ^ 2 * N2) * w ^ 2 +
      (coeffA * -(2 * multiplier5 * scaleS ^ 2 * N2) + coeffB2 * (2 * multiplier5 * scaleS ^ 2 * hNPos4)) * w) /
        (denom2 * (hNPos4 ^ 2 - N2 ^ 2 * w ^ 2)) / ((coeffA + coeffB2 * w) / denom2) =
      multiplier5 / (w * ((hNPos4 + N2 * w) / (2 * w * scaleS ^ 2))) := by
  have e : coeffA * (2 * multiplier5 * scaleS ^ 2 * hNPos4) + coeffB2 * -(2 * multiplier5 * scaleS ^ 2 * N2) * w ^ 2 +
      (coeffA * -(2 * multiplier5 * scaleS ^ 2 * N2) + coeffB2 * (2 * multiplier5 * scaleS ^ 2 * hNPos4)) * w =
      2 * multiplier5 * scaleS ^ 2 * (coeffA + coeffB2 * w) * (hNPos4 - N2 * w) := by ring
  have e2 : hNPos4 ^ 2 - N2 ^ 2 * w ^ 2 = (hNPos4 + N2 * w) * (hNPos4 - N2 * w) := by ring
  have hm' : hNPos4 - w * N2 ≠ 0 := by rwa [mul_comm w]
  have hp' : hNPos4 + w * N2 ≠ 0 := by rwa [mul_comm w]
  rw [e, e2]
  field_simp

end Approximation3

end laplacian_mass_from_stokes_flux

theorem laplacian_mass_from_stokes_flux : UnitMassCriterionFromArithmeticInputs := by
  intro e hPowSubSmul hLeftCombined hAnalyticInput5 k K _ _ _ _ g G p x y a b j hG hH hgen hat hp σ hSigma
  classical
  obtain ⟨h2, hsep, hGDeg, -⟩ := hG
  have hGDegPos : 0 < G.natDegree := by omega
  have hGDegTwo : 2 ≤ G.natDegree := by omega
  have hGNeZero : G ≠ 0 := fun h => by simp [h] at hGDeg
  obtain ⟨hxTransc, hy, -⟩ := id hH
  have hax : ∀ r : k[X], r ≠ 0 → aeval x r ≠ 0 := fun r hr h => hxTransc ⟨r, hr, h⟩
  have hy0 : y ≠ 0 := by
    intro h; apply hax G hGNeZero; rw [← hy, h, zero_pow two_ne_zero]
  have ht : (j (x - algebraMap k K a)).order = 1 := by
    rw [map_sub, AlgHom.commutes, hat.1, add_sub_cancel_left]; simp
  obtain ⟨phiElem, hPhiReg, hφ⟩ := e.closureBound k K g j hgen ⟨_, ht⟩
  obtain ⟨-, -, hDenominators⟩ := e.order_nonpos_and_gap_encard_eq k K g j hgen ⟨_, ht⟩
  obtain ⟨hGen, -⟩ := e.place_properties k K g j hgen ⟨_, ht⟩
  obtain ⟨-, hind, hrep⟩ := hLeftCombined k K G x y h2 hsep hGDegPos hH
  obtain ⟨c1, hc1NeZero, hxBound4, hxSpec6⟩ := hDenominators x
  obtain ⟨c2, hc2NeZero, hyBound6, hySpec7⟩ := hDenominators y
  have hc0 : c1 * c2 ≠ 0 := mul_ne_zero hc1NeZero hc2NeZero
  have hcMem17 : c1 * c2 ∈ laplacian_mass_from_stokes_flux.regularOffSubalgebra j := Subalgebra.mul_mem _ hxBound4 hyBound6
  have hcx : c1 * c2 * x ∈ laplacian_mass_from_stokes_flux.regularOffSubalgebra j := by
    rw [show c1 * c2 * x = c1 * x * c2 by ring]; exact Subalgebra.mul_mem _ hxSpec6 hyBound6
  have hcyMem : c1 * c2 * y ∈ laplacian_mass_from_stokes_flux.regularOffSubalgebra j := by
    rw [show c1 * c2 * y = c1 * (c2 * y) by ring]; exact Subalgebra.mul_mem _ hxBound4 hySpec7
  obtain ⟨⟨P, Q, S, hS0, hRepRel⟩, -⟩ := hrep phiElem
  obtain ⟨D, hD⟩ := hPowSubSmul k
  have hDjx : D (j x) = 1 := by
    rw [hat.1, map_add, D.map_algebraMap, zero_add, hD, laplacian_mass_from_stokes_flux.laurent_derivative_single_one]
  have hjySq : (j y) ^ 2 = aeval (j x) G := by rw [← map_pow, hy, aeval_algHom_apply]
  have hjRel : j phiElem * aeval (j x) S = aeval (j x) P + aeval (j x) Q * j y := by
    simpa [← aeval_algHom_apply] using congrArg j hRepRel
  have hDerivAux := laplacian_mass_from_stokes_flux.derivation_fraction_coefficients D hDjx hjySq hjRel
  set n1 := laplacian_mass_from_stokes_flux.sqrtQuotientDerivativeNumerator G Q S with hn1
  set derivYCoeff := laplacian_mass_from_stokes_flux.derivativeYCoeff P S with hn2
  set ν := aeval x n1 + aeval x derivYCoeff * y with hν
  have hjNu : j ν = aeval (j x) n1 + aeval (j x) derivYCoeff * j y := by
    simp only [hν, map_add, map_mul, ← aeval_algHom_apply]
  have hS1 : aeval x S ≠ 0 := hax S hS0
  have hSEvalNe2 : aeval (j x) S ≠ 0 := by rw [aeval_algHom_apply]; exact (map_ne_zero j).2 hS1
  have hjyNe : j y ≠ 0 := (map_ne_zero j).2 hy0
  have hDerivNeZero3 : D (j phiElem) ≠ 0 := by rw [hD]; exact laplacian_mass_from_stokes_flux.derivative_ne_zero_of_order_neg2 hφ
  have hNuNe : ν ≠ 0 := by
    intro h
    have h' : j ν = 0 := by rw [h, map_zero]
    rw [hjNu, ← hDerivAux] at h'
    have hTwoNe5 : (2 : k⸨X⸩) ≠ 0 := by
      have := (map_ne_zero (algebraMap k k⸨X⸩)).2 h2; rwa [map_ofNat] at this
    exact mul_ne_zero hDerivNeZero3 (mul_ne_zero (mul_ne_zero hTwoNe5 hjyNe) (pow_ne_zero 2 hSEvalNe2)) h'
  have hν' : aeval x n1 - aeval x derivYCoeff * y ≠ 0 := by
    intro h
    have h' := hind n1 (-derivYCoeff) (by rw [map_neg]; linear_combination h)
    apply hNuNe; rw [hν, h'.1, neg_eq_zero.1 h'.2]; simp
  set m := n1 ^ 2 - derivYCoeff ^ 2 * G with hmDef
  have hm : aeval x m = ν * (aeval x n1 - aeval x derivYCoeff * y) := by
    simp only [hmDef, hν, map_sub, map_mul, map_pow]; linear_combination (aeval x derivYCoeff) ^ 2 * hy
  have hm0 : aeval x m ≠ 0 := by rw [hm]; exact mul_ne_zero hNuNe hν'
  set f := 2 * aeval x p * aeval x S ^ 2 / ν with hF4
  have hfr : f * aeval x m = aeval x (2 * p * S ^ 2 * n1) +
      aeval x (-(2 * p * S ^ 2 * derivYCoeff)) * y := by
    rw [hm, hF4]; simp only [map_mul, map_neg, map_pow, map_ofNat]; field_simp; ring
  obtain ⟨d, hdNe6, hdMem8, hdfMem⟩ := hDenominators f
  obtain ⟨⟨pd, hpdSpec, sd, hsdSpec, hdr⟩, -⟩ := hrep d
  set A := 2 * p * S ^ 2 * n1 with hA
  set B := -(2 * p * S ^ 2 * derivYCoeff) with hB
  have hEvalIdentity : d * f * aeval x (sd * m) = aeval x (pd * A + hpdSpec * B * G) +
      aeval x (pd * B + hpdSpec * A) * y := by
    have e1 : d * f * aeval x (sd * m) = (d * aeval x sd) * (f * aeval x m) := by
      rw [map_mul]; ring
    rw [e1, hdr, hfr]
    simp only [map_add, map_mul]
    linear_combination (aeval x hpdSpec * aeval x B) * hy
  have hφA : j phiElem ∈ regularOff2 j := laplacian_mass_from_stokes_flux.map_mem_regularOff j hPhiReg
  have hjdMem : j d ∈ regularOff2 j := laplacian_mass_from_stokes_flux.map_mem_regularOff j hdMem8
  have hjdfMem : j (d * f) ∈ regularOff2 j := laplacian_mass_from_stokes_flux.map_mem_regularOff j hdfMem
  refine ⟨⟨j phiElem, hφA⟩, ⟨j (d * f), hjdfMem⟩, ⟨j d, hjdMem⟩, ?_, ?_, ?_⟩
  · intro h; exact hdNe6 ((map_eq_zero j).1 (congrArg Subtype.val h))
  · show j d * j (aeval x p / y) = j (d * f) * LaurentSeries.derivative k (j phiElem) ^ 1
    rw [pow_one, ← hD]
    have hNonzero : 2 * j y * aeval (j x) S ^ 2 ≠ 0 := by
      have hTwoNe5 : (2 : k⸨X⸩) ≠ 0 := by
        have := (map_ne_zero (algebraMap k k⸨X⸩)).2 h2; rwa [map_ofNat] at this
      exact mul_ne_zero (mul_ne_zero hTwoNe5 hjyNe) (pow_ne_zero 2 hSEvalNe2)
    have hDerivEq4 : D (j phiElem) = j (ν / (2 * y * aeval x S ^ 2)) := by
      rw [map_div₀, map_mul, map_mul, map_pow, map_ofNat, ← aeval_algHom_apply, eq_div_iff hNonzero,
        hjNu]
      exact hDerivAux
    rw [hDerivEq4, ← map_mul, ← map_mul]
    congr 1
    have h2K : (2 : K) ≠ 0 := by
      have := (map_ne_zero (algebraMap k K)).2 h2; rwa [map_ofNat] at this
    rw [hF4]
    field_simp
  · have hex : ((2 : ℝ) / ((1 : ℕ) : ℝ)) = ((2 : ℕ) : ℝ) := by norm_num
    simp only [hex, ENNReal.rpow_natCast]
    obtain ⟨ι, _, domainSize, E, hE7, hEBound11, hEmbedBound, hSpanRepr⟩ := laplacian_mass_from_stokes_flux.exists_scaled_finite_generators_regular_off e j hgen hDenominators hφ
    obtain ⟨⟨hIsIndexPullback, weights, hDBound, hWeightBound11, hDAux⟩, -⟩ := hrep domainSize
    choose pE qLift chosenIndex3 hPolyNeZero4 hMulVec2 using fun l => (hrep (E l)).1
    set c := c1 * c2 with hcEq
    set Gc := G.map σ with hGAux
    set mappedP := P.map σ with hPc
    set mappedQ := Q.map σ with hDenPos
    set Sc := S.map σ with hSc
    set pc := p.map σ with hpc
    let U : Fin 4 → Set ℂ := fun i => laplacian_mass_from_stokes_flux.rotatedSlitDomain Gc i ∩ {z | Sc.eval z ≠ 0}
    let Φ : Fin 4 → ℂ → ℂ := fun i z => (mappedP.eval z + mappedQ.eval z * laplacian_mass_from_stokes_flux.polynomialSqrtBranch Gc i z) / Sc.eval z
    let hh : Fin 4 → ℂ → ℝ≥0∞ := fun i z =>
      ‖pc.eval z / (laplacian_mass_from_stokes_flux.polynomialSqrtBranch Gc i z * deriv (Φ i) z)‖ₑ ^ 2
    have hUo : ∀ i, IsOpen (U i) := fun i =>
      (laplacian_mass_from_stokes_flux.is_open_rotated_slit_domain Gc i).inter (isOpen_ne_fun (Polynomial.continuous _) continuous_const)
    have hPhiDiff : ∀ i, DifferentiableOn ℂ (Φ i) (U i) := fun i z hz =>
      (laplacian_mass_from_stokes_flux.hasDerivAt_branch_fraction hz.1 hz.2).differentiableAt.differentiableWithinAt
    have hhMeas : ∀ i, Measurable (hh i) := fun i => by
      have hMeas12 : Measurable (laplacian_mass_from_stokes_flux.polynomialSqrtBranch Gc i) := by
        unfold laplacian_mass_from_stokes_flux.polynomialSqrtBranch
        exact measurable_const.mul
          ((measurable_const.mul (Polynomial.continuous Gc).measurable).pow_const _)
      exact ((Polynomial.continuous _).measurable.div
        (hMeas12.mul (measurable_deriv _))).enorm.pow_const 2
    have hScaledEvalMem : ∀ r : k[X], c ^ r.natDegree * aeval x r ∈ laplacian_mass_from_stokes_flux.regularOffSubalgebra j := fun r =>
      laplacian_mass_from_stokes_flux.pow_mul_aeval_mem_subalgebra hcMem17 hcx r le_rfl
    have hScaledNe : ∀ r : k[X], r ≠ 0 → c ^ r.natDegree * aeval x r ≠ 0 := fun r hr =>
      mul_ne_zero (pow_ne_zero _ hc0) (hax r hr)
    have hmp : m ≠ 0 := fun h => hm0 (by rw [h, map_zero])
    let good : (regularOff2 j →+* ℂ) → Prop := fun χ =>
      laplacian_mass_from_stokes_flux.pull j χ ⟨c, hcMem17⟩ ≠ 0 ∧ laplacian_mass_from_stokes_flux.pull j χ ⟨c * y, hcyMem⟩ ≠ 0 ∧
      laplacian_mass_from_stokes_flux.pull j χ ⟨_, hScaledEvalMem S⟩ ≠ 0 ∧ laplacian_mass_from_stokes_flux.pull j χ ⟨_, hScaledEvalMem m⟩ ≠ 0 ∧
      laplacian_mass_from_stokes_flux.pull j χ ⟨d, hdMem8⟩ ≠ 0 ∧ laplacian_mass_from_stokes_flux.pull j χ ⟨_, hScaledEvalMem sd⟩ ≠ 0 ∧
      laplacian_mass_from_stokes_flux.pull j χ ⟨domainSize, hEBound11⟩ ≠ 0 ∧ laplacian_mass_from_stokes_flux.pull j χ ⟨_, hScaledEvalMem hDBound⟩ ≠ 0 ∧
      ∀ l, laplacian_mass_from_stokes_flux.pull j χ ⟨_, hScaledEvalMem (chosenIndex3 l)⟩ ≠ 0
    let valueSet : Set ℂ := {T | ∃ χ : regularOff2 j →+* ℂ, χ.comp (algebraMap k (regularOff2 j)) = σ ∧
      χ ⟨j phiElem, hφA⟩ = T ∧ ¬ good χ}
    have hCountable : valueSet.Countable := by
      have Z := fun (u : K) (hu0 : u ≠ 0) (huo : IsRegularAwayFromCenter j u) =>
        laplacian_mass_from_stokes_flux.countable_values_at_zeros e j hgen hφ hPhiReg σ hu0 huo
      refine (((((((((Z _ hc0 hcMem17).union (Z _ (mul_ne_zero hc0 hy0) hcyMem)).union
        (Z _ (hScaledNe S hS0) (hScaledEvalMem S))).union (Z _ (hScaledNe m hmp) (hScaledEvalMem m))).union
        (Z _ hdNe6 hdMem8)).union (Z _ (hScaledNe sd hsdSpec) (hScaledEvalMem sd))).union (Z _ hE7 hEBound11)).union
        (Z _ (hScaledNe hDBound hWeightBound11) (hScaledEvalMem hDBound))).union
        (Set.countable_iUnion fun l => Z _ (hScaledNe (chosenIndex3 l) (hPolyNeZero4 l)) (hScaledEvalMem (chosenIndex3 l)))).mono ?_
      rintro T ⟨χ, h1, h2, hg⟩
      simp only [good, not_and_or, not_not, not_forall] at hg
      rcases hg with h | h | h | h | h | h | h | h | ⟨l, h⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (⟨χ, h1, h2, h⟩))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨χ, h1, h2, h⟩))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨χ, h1, h2, h⟩)))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨χ, h1, h2, h⟩))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨χ, h1, h2, h⟩)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (⟨χ, h1, h2, h⟩))))
      · exact Or.inl (Or.inl (Or.inr (⟨χ, h1, h2, h⟩)))
      · exact Or.inl (Or.inr (⟨χ, h1, h2, h⟩))
      · exact Or.inr (Set.mem_iUnion.2 ⟨l, ⟨χ, h1, h2, h⟩⟩)
    have hOffSet : ∀ T, T ∉ valueSet → (∑' χ : {χ : regularOff2 j →+* ℂ //
        χ.comp (algebraMap k (regularOff2 j)) = σ ∧ χ ⟨j phiElem, hφA⟩ = T},
          ‖χ.1 ⟨j (d * f), hjdfMem⟩ / χ.1 ⟨j d, hjdMem⟩‖ₑ ^ 2) ≤
        ∑ i, ∑' z : {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}, hh i z := by
      intro T hT
      have hChiSpec : ∀ χ : regularOff2 j →+* ℂ, χ.comp (algebraMap k (regularOff2 j)) = σ →
          χ ⟨j phiElem, hφA⟩ = T → good χ :=
        fun χ h1 h2 => by_contra fun hg => hT ⟨χ, h1, h2, hg⟩
      let zc : (regularOff2 j →+* ℂ) → ℂ := fun χ =>
        laplacian_mass_from_stokes_flux.pull j χ ⟨c * x, hcx⟩ / laplacian_mass_from_stokes_flux.pull j χ ⟨c, hcMem17⟩
      let ratioFn : (regularOff2 j →+* ℂ) → ℂ := fun χ =>
        laplacian_mass_from_stokes_flux.pull j χ ⟨c * y, hcyMem⟩ / laplacian_mass_from_stokes_flux.pull j χ ⟨c, hcMem17⟩
      have key : ∀ χ : {χ : regularOff2 j →+* ℂ //
          χ.comp (algebraMap k (regularOff2 j)) = σ ∧ χ ⟨j phiElem, hφA⟩ = T},
          ∃ i : Fin 4, ∃ hz : zc χ.1 ∈ U i, Φ i (zc χ.1) = T ∧ deriv (Φ i) (zc χ.1) ≠ 0 ∧
            laplacian_mass_from_stokes_flux.polynomialSqrtBranch Gc i (zc χ.1) = ratioFn χ.1 ∧
            ‖χ.1 ⟨j (d * f), hjdfMem⟩ / χ.1 ⟨j d, hjdMem⟩‖ₑ ^ 2 = hh i (zc χ.1) := by
        rintro ⟨χ, h1, h2⟩
        obtain ⟨g1, g2, hPosLevelConj, hArithInv, hUniformizerOrd, hLocalIntegral, hDestabilizing, hSubfoliation, hDegreeLogBound⟩ := hChiSpec χ h1 h2
        have hε := laplacian_mass_from_stokes_flux.pull_comp_algebra_map j χ h1
        have hAux := laplacian_mass_from_stokes_flux.mapped_coordinates_sq_eq_eval (laplacian_mass_from_stokes_flux.pull j χ) hcMem17 hcx hε hcyMem hy hGDegTwo g1
        have hw0 : ratioFn χ ≠ 0 := div_ne_zero g2 g1
        obtain ⟨i, hzi, hMeas12⟩ := laplacian_mass_from_stokes_flux.exists_sqrtBranch_eq hAux hw0
        have ev := fun r : k[X] =>
          laplacian_mass_from_stokes_flux.map_scaled_aeval (laplacian_mass_from_stokes_flux.pull j χ) hcMem17 hcx hε r (le_refl r.natDegree) g1
        have hScNe : Sc.eval (zc χ) ≠ 0 := by
          intro h0; apply hPosLevelConj; rw [ev S, h0, mul_zero]
        have hmNe : (m.map σ).eval (zc χ) ≠ 0 := by
          intro h0; apply hArithInv; rw [ev m, h0, mul_zero]
        have hsdEvalNeZero : (sd.map σ).eval (zc χ) ≠ 0 := by
          intro h0; apply hLocalIntegral; rw [ev sd, h0, mul_zero]
        have hEstY := laplacian_mass_from_stokes_flux.map_hyperelliptic_fraction (laplacian_mass_from_stokes_flux.pull j χ) hcMem17 hcx hε hcyMem hPhiReg hRepRel g1 hScNe
        have hEstDF := laplacian_mass_from_stokes_flux.map_hyperelliptic_fraction (laplacian_mass_from_stokes_flux.pull j χ) hcMem17 hcx hε hcyMem hdMem8 hdr g1 hsdEvalNeZero
        have hPullEval := laplacian_mass_from_stokes_flux.map_hyperelliptic_fraction (laplacian_mass_from_stokes_flux.pull j χ) hcMem17 hcx hε hcyMem hdfMem hEvalIdentity g1
          (by rw [Polynomial.map_mul, eval_mul]; exact mul_ne_zero hsdEvalNeZero hmNe)
        have hDeriv2 := (laplacian_mass_from_stokes_flux.hasDerivAt_branch_fraction (mappedP := mappedP) (mappedQ := mappedQ) hzi hScNe).deriv
        have hN : (m.map σ).eval (zc χ) = (laplacian_mass_from_stokes_flux.sqrtQuotientDerivativeNumerator Gc mappedQ Sc).eval (zc χ) ^ 2 -
            (laplacian_mass_from_stokes_flux.derivativeYCoeff mappedP Sc).eval (zc χ) ^ 2 * Gc.eval (zc χ) := by
          simp only [hmDef, hn1, hn2, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
            laplacian_mass_from_stokes_flux.map_derivativeConstantCoeff, laplacian_mass_from_stokes_flux.map_derivativeYCoeff, eval_sub, eval_mul, eval_pow]
          rfl
        have hPlusNe : (laplacian_mass_from_stokes_flux.sqrtQuotientDerivativeNumerator Gc mappedQ Sc).eval (zc χ) +
            (laplacian_mass_from_stokes_flux.derivativeYCoeff mappedP Sc).eval (zc χ) * ratioFn χ ≠ 0 := by
          intro h0; apply hmNe; rw [hN, ← hAux]; linear_combination
            ((laplacian_mass_from_stokes_flux.sqrtQuotientDerivativeNumerator Gc mappedQ Sc).eval (zc χ) - (laplacian_mass_from_stokes_flux.derivativeYCoeff mappedP Sc).eval (zc χ) * ratioFn χ) * h0
        have hMinusNe : (laplacian_mass_from_stokes_flux.sqrtQuotientDerivativeNumerator Gc mappedQ Sc).eval (zc χ) -
            (laplacian_mass_from_stokes_flux.derivativeYCoeff mappedP Sc).eval (zc χ) * ratioFn χ ≠ 0 := by
          intro h0; apply hmNe; rw [hN, ← hAux]; linear_combination
            ((laplacian_mass_from_stokes_flux.sqrtQuotientDerivativeNumerator Gc mappedQ Sc).eval (zc χ) + (laplacian_mass_from_stokes_flux.derivativeYCoeff mappedP Sc).eval (zc χ) * ratioFn χ) * h0
        have h2C : (2 : ℂ) ≠ 0 := two_ne_zero
        refine ⟨i, ⟨hzi, hScNe⟩, ?_, ?_, hMeas12, ?_⟩
        · show (mappedP.eval _ + mappedQ.eval _ * laplacian_mass_from_stokes_flux.polynomialSqrtBranch Gc i _) / Sc.eval _ = T
          rw [hMeas12]
          exact hEstY.symm.trans h2
        · show deriv (fun z => (mappedP.eval z + mappedQ.eval z * laplacian_mass_from_stokes_flux.polynomialSqrtBranch Gc i z) / Sc.eval z)
            (zc χ) ≠ 0
          rw [hDeriv2, hMeas12]
          exact div_ne_zero hPlusNe (mul_ne_zero (mul_ne_zero h2C hw0) (pow_ne_zero 2 hScNe))
        · show ‖χ ⟨j (d * f), hjdfMem⟩ / χ ⟨j d, hjdMem⟩‖ₑ ^ 2 = ‖pc.eval (zc χ) /
            (laplacian_mass_from_stokes_flux.polynomialSqrtBranch Gc i (zc χ) * deriv (fun z => (mappedP.eval z + mappedQ.eval z *
              laplacian_mass_from_stokes_flux.polynomialSqrtBranch Gc i z) / Sc.eval z) (zc χ))‖ₑ ^ 2
          congr 2
          have ha : χ ⟨j (d * f), hjdfMem⟩ = laplacian_mass_from_stokes_flux.pull j χ ⟨d * f, hdfMem⟩ := rfl
          have hb : χ ⟨j d, hjdMem⟩ = laplacian_mass_from_stokes_flux.pull j χ ⟨d, hdMem8⟩ := rfl
          have hnum : (pd.map σ).eval (zc χ) + (hpdSpec.map σ).eval (zc χ) * ratioFn χ ≠ 0 := by
            intro h0; apply hUniformizerOrd; rw [hEstDF, h0, zero_div]
          rw [ha, hb, hPullEval, hEstDF, hDeriv2, hMeas12]
          have hSqEq : ratioFn χ ^ 2 = (G.map σ).eval (zc χ) := hAux
          have hSumEq : (laplacian_mass_from_stokes_flux.sqrtQuotientDerivativeNumerator (G.map σ) (Q.map σ) (S.map σ)).eval (zc χ) +
              (laplacian_mass_from_stokes_flux.derivativeYCoeff (P.map σ) (S.map σ)).eval (zc χ) * ratioFn χ ≠ 0 := hPlusNe
          have hMappedEvalSub : (laplacian_mass_from_stokes_flux.sqrtQuotientDerivativeNumerator (G.map σ) (Q.map σ) (S.map σ)).eval (zc χ) -
              (laplacian_mass_from_stokes_flux.derivativeYCoeff (P.map σ) (S.map σ)).eval (zc χ) * ratioFn χ ≠ 0 := hMinusNe
          have hSEvalNe : (S.map σ).eval (zc χ) ≠ 0 := hScNe
          have hAEval : (A.map σ).eval (zc χ) = 2 * pc.eval (zc χ) * Sc.eval (zc χ) ^ 2 *
              (laplacian_mass_from_stokes_flux.sqrtQuotientDerivativeNumerator Gc mappedQ Sc).eval (zc χ) := by
            rw [hA, hn1]
            simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_ofNat, eval_mul,
              eval_pow, eval_ofNat, laplacian_mass_from_stokes_flux.map_derivativeConstantCoeff]
            rfl
          have hBEval : (B.map σ).eval (zc χ) = -(2 * pc.eval (zc χ) * Sc.eval (zc χ) ^ 2 *
              (laplacian_mass_from_stokes_flux.derivativeYCoeff mappedP Sc).eval (zc χ)) := by
            rw [hB, hn2]
            simp only [Polynomial.map_neg, Polynomial.map_mul, Polynomial.map_pow,
              Polynomial.map_ofNat, eval_neg, eval_mul, eval_pow, eval_ofNat, laplacian_mass_from_stokes_flux.map_derivativeYCoeff]
            rfl
          simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul]
          have hEvalSqSub : (laplacian_mass_from_stokes_flux.sqrtQuotientDerivativeNumerator Gc mappedQ Sc).eval (zc χ) ^ 2 -
              (laplacian_mass_from_stokes_flux.derivativeYCoeff mappedP Sc).eval (zc χ) ^ 2 * ratioFn χ ^ 2 ≠ 0 := by
            rw [hAux]; rwa [hN] at hmNe
          rw [hAEval, hBEval, hN, ← hSqEq]
          exact laplacian_mass_from_stokes_flux.simplify_rationalized_quadratic_quotient hsdEvalNeZero hScNe hw0 hnum hPlusNe hMinusNe
      have hChiAll : ∀ χ : {χ : regularOff2 j →+* ℂ //
          χ.comp (algebraMap k (regularOff2 j)) = σ ∧ χ ⟨j phiElem, hφA⟩ = T},
          ∀ (u : K) (hu : u ∈ laplacian_mass_from_stokes_flux.regularOffSubalgebra j) (pu numPoly denPoly : k[X]),
          u * aeval x denPoly = aeval x pu + aeval x numPoly * y →
          laplacian_mass_from_stokes_flux.pull j χ.1 ⟨_, hScaledEvalMem denPoly⟩ ≠ 0 →
          laplacian_mass_from_stokes_flux.pull j χ.1 ⟨u, hu⟩ = ((pu.map σ).eval (zc χ.1) +
            (numPoly.map σ).eval (zc χ.1) * ratioFn χ.1) / (denPoly.map σ).eval (zc χ.1) := by
        rintro ⟨χ, h1, h2⟩ u hu pu numPoly denPoly hr hNonzero
        have hε := laplacian_mass_from_stokes_flux.pull_comp_algebra_map j χ h1
        have g1 := (hChiSpec χ h1 h2).1
        have hEvalNe : (denPoly.map σ).eval (zc χ) ≠ 0 := by
          intro h0; apply hNonzero
          rw [laplacian_mass_from_stokes_flux.map_scaled_aeval (laplacian_mass_from_stokes_flux.pull j χ) hcMem17 hcx hε denPoly le_rfl g1, h0,
            mul_zero]
        exact laplacian_mass_from_stokes_flux.map_hyperelliptic_fraction (laplacian_mass_from_stokes_flux.pull j χ) hcMem17 hcx hε hcyMem hu hr g1 hEvalNe
      choose ii hzi hFactorEval hdi hwi hsum using key
      let emb : {χ : regularOff2 j →+* ℂ //
          χ.comp (algebraMap k (regularOff2 j)) = σ ∧ χ ⟨j phiElem, hφA⟩ = T} →
          (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}) :=
        fun χ => ⟨ii χ, zc χ.1, hzi χ, hFactorEval χ, hdi χ⟩
      have hEmbInj : Function.Injective emb := by
        intro firstPoint secondPoint h12
        have hi : ii firstPoint = ii secondPoint := congrArg Sigma.fst h12
        have hz : zc firstPoint.1 = zc secondPoint.1 :=
          congrArg (fun s : (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}) => (s.2 : ℂ)) h12
        have hw : ratioFn firstPoint.1 = ratioFn secondPoint.1 := by rw [← hwi firstPoint, ← hwi secondPoint, hi, hz]
        obtain ⟨-, -, -, -, -, -, hGoodAux3, hGoodBound, hGoodFinal⟩ := hChiSpec firstPoint.1 firstPoint.2.1 firstPoint.2.2
        obtain ⟨-, -, -, -, -, -, -, hBallBound, hBallSpec2⟩ := hChiSpec secondPoint.1 secondPoint.2.1 secondPoint.2.2
        have hDistinct := laplacian_mass_from_stokes_flux.hom_apply_eq_of_scaled_generators (laplacian_mass_from_stokes_flux.pull j firstPoint.1) (laplacian_mass_from_stokes_flux.pull j secondPoint.1)
          (laplacian_mass_from_stokes_flux.pull_comp_algebra_map j firstPoint.1 firstPoint.2.1) (laplacian_mass_from_stokes_flux.pull_comp_algebra_map j secondPoint.1 secondPoint.2.1)
          ⟨phiElem, hPhiReg⟩ ⟨domainSize, hEBound11⟩ (fun l => ⟨E l, hEmbedBound l⟩) (firstPoint.2.2.trans secondPoint.2.2.symm)
          (by rw [hChiAll firstPoint domainSize hEBound11 hIsIndexPullback weights hDBound hDAux hGoodBound, hChiAll secondPoint domainSize hEBound11 hIsIndexPullback weights hDBound hDAux hBallBound, hz, hw])
          hGoodAux3
          (fun l => by
            rw [hChiAll firstPoint (E l) (hEmbedBound l) (pE l) (qLift l) (chosenIndex3 l) (hMulVec2 l) (hGoodFinal l),
              hChiAll secondPoint (E l) (hEmbedBound l) (pE l) (qLift l) (chosenIndex3 l) (hMulVec2 l) (hBallSpec2 l), hz, hw])
          (fun f => by
            obtain ⟨R, hR⟩ := hSpanRepr f.1 f.2
            refine ⟨R, Subtype.ext ?_⟩
            simp only [MulMemClass.coe_mul, AddSubmonoidClass.coe_finsetSum,
              Polynomial.aeval_subalgebra_coe]
            exact hR)
        apply Subtype.ext
        ext v
        obtain ⟨f, hfo, hfv⟩ := (hGen v.1).1 v.2
        have hWitness : v = ⟨j f, laplacian_mass_from_stokes_flux.map_mem_regularOff j hfo⟩ := Subtype.ext hfv.symm
        rw [hWitness]
        exact hDistinct ⟨f, hfo⟩
      calc _ = ∑' χ, (fun s : (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}) =>
            hh s.1 s.2) (emb χ) := tsum_congr fun χ => hsum χ
        _ ≤ ∑' s : (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}), hh s.1 s.2 :=
            ENNReal.tsum_comp_le_tsum_of_injective hEmbInj
              (fun s : (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}) => hh s.1 s.2)
        _ = _ := by rw [ENNReal.tsum_sigma', tsum_fintype]
    calc _ ≤ ∫⁻ T, ∑ i, ∑' z : {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}, hh i z := by
          refine lintegral_mono_ae ?_
          filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hCountable.measure_zero volume)] with T hT
          exact hOffSet T hT
      _ ≤ ∑ i, ∫⁻ z in U i, hh i z * ‖deriv (Φ i) z‖ₑ ^ 2 := laplacian_mass_from_stokes_flux.four_branch_area_inequality hAnalyticInput5 hUo hPhiDiff hhMeas
      _ ≤ ∑ _i : Fin 4, mass2 pc Gc := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine (setLIntegral_mono' (hUo i).measurableSet fun z hz => ?_).trans
            (setLIntegral_le_lintegral _ _)
          exact laplacian_mass_from_stokes_flux.enorm_sq_ratio_mul_le (laplacian_mass_from_stokes_flux.sqrtBranch_sq Gc i z) (laplacian_mass_from_stokes_flux.sqrtBranch_ne_zero hz.1)
      _ = 4 * mass2 pc Gc := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
      _ ≤ 1 := hSigma

end ArithmeticCore.MilnorWood2.Algebra3
