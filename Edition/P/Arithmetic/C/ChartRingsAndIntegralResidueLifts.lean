/- Reading edition
Clears denominators in chart rings, restricts residue maps to subrings, and uses a finite
chart cover to lift integral elements from a residue field.
-/

import P.Arithmetic.S.SmoothPointRegularityTransfer
import P.Arithmetic.H.HypothesisBundleChainSecondHalf

noncomputable section
namespace ArithmeticCore.Pipeline.Local4
open coordinateData.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [hasGraphSizeBound K L] {m : ℕ}
  {Q : Fin m → Place2 K L} {R : Subring K} {c : GaussianRayAgreement K L m}

omit [IsAlgClosed K] [CharZero K] [hasGraphSizeBound K L] in
theorem ring_le_of_generators {S : Subring L} (hc : ∀ a ∈ R, algebraMap K L a ∈ S) (hφ : c.φ ∈ S) (hz : c.z ∈ S)
    (hh : (c.val c.h)⁻¹ ∈ S) : c.ring R ≤ S := gen_le_iff.2 ⟨hc, by rintro _ (rfl | rfl | rfl) <;> assumption⟩

omit [IsAlgClosed K] [CharZero K] [hasGraphSizeBound K L] in
theorem chart_generators_mem_ring : c.φ ∈ c.ring R ∧ c.z ∈ c.ring R ∧ (c.val c.h)⁻¹ ∈ c.ring R :=
  ⟨mem_gen_of_mem (by simp), mem_gen_of_mem (by simp), mem_gen_of_mem (by simp)⟩

theorem exists_polynomial_clear_denominator (h : PlaneModelStructure) (g : c.Good R Q) {y : L} (hy : y ∈ c.ring R) :
    ∃ (n : ℕ) (p : K[X][Y]), (∀ i j, (p.coeff i).coeff j ∈ R) ∧ c.val p = c.val c.h ^ n * y := by
  obtain ⟨-, -, h₁, h₂, -⟩ := h K L m Q R c g
  obtain ⟨n, hn⟩ := (h₂ y).1 hy
  obtain ⟨p, -, hp⟩ := (h₁ _).1 hn
  exact ⟨n, p, hp⟩

omit [CharZero K] in
theorem exists_refinement4 (A : Subring L) (hc : ∀ a, algebraMap K L a ∈ A) (I : Ideal A) (h0 : I ≠ ⊥) (h1 : I ≠ ⊤) :
    ∃ P : Place2 K L, (∀ f ∈ A, P.1 f ≤ 1) ∧ ∀ f ∈ I, P.1 (f : L) < 1 :=
  exists_place_over_nonzero_ideal ⟨A.toSubsemiring, hc⟩ I h0 h1

theorem chart_smooth_of_integral_closure_le (h : HypUniformModelBounds) (g : c.Good ⊤ Q) (le : hScaleBound10 (⊤ : Subring K) c.φ ≤ c.ring ⊤) :
    c.PartialDerivativesGenerateUnitIdeal ⊤ := by
  by_contra n
  have hc : ∀ a, algebraMap K L a ∈ c.ring ⊤ := fun a => algebraMap_mem_gen trivial
  have mem : ∀ p, c.val p ∈ c.ring ⊤ := fun p =>
    aeval_aeval_mem_of_coeff_mem2 (R := ⊤) (fun a _ => hc a) chart_generators_mem_ring.1 chart_generators_mem_ring.2.1 fun _ _ => trivial
  obtain ⟨h₁, h₂, -⟩ := h.transfer19 K L m Q ⊤ c g
  obtain ⟨P, hP, hI⟩ := exists_refinement4 (c.ring ⊤) hc (Ideal.span {⟨_, mem (coeffDerivative5 c.G)⟩, ⟨_, mem (derivative c.G)⟩})
    (fun e => h₂ (congrArg Subtype.val (Ideal.span_eq_bot.1 e ⟨_, mem (derivative c.G)⟩ (by simp)))) fun e => by
      obtain ⟨a, b, e⟩ := Ideal.mem_span_pair.1 ((Ideal.eq_top_iff_one _).1 e)
      exact n ⟨a, a.2, b, b.2, congrArg Subtype.val e⟩
  have hφ := hP _ chart_generators_mem_ring.1
  refine not_both_partials_small P hφ (hP _ chart_generators_mem_ring.2.1) g.tr h₁ (fun y hy => ?_)
    (hI ⟨_, mem _⟩ (Ideal.subset_span (by simp))) (hI ⟨_, mem _⟩ (Ideal.subset_span (by simp)))
  obtain ⟨w, e, hw⟩ := exists_denominator_unit_at_point g.tr P hφ hy
  have cl := (h.closure K L ⊤ (fun _ => trivial) c.φ g.tr).2.2.2.1
  obtain ⟨n, q, -, hq⟩ := exists_polynomial_clear_denominator h.transfer19 g (le ((cl w).2 fun P l => (hw P l).1))
  obtain ⟨n', p, -, hp⟩ := exists_polynomial_clear_denominator h.transfer19 g (le ((cl _).2 fun P l => (hw P l).2))
  have u : P.1 (c.val c.h) = 1 := le_antisymm (hP _ (mem _)) (by
    have := hP _ chart_generators_mem_ring.2.2
    rwa [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 g.ne)] at this)
  unfold GaussianRayAgreement.val at *
  exact ⟨c.h ^ n * p, c.h ^ n' * q, by simp only [map_mul, map_pow, hq, u, e, one_pow, mul_one],
    by simp only [map_mul, map_pow, hq, hp]; ring⟩

variable {W : ValuationSubring K} (V : ResidualTranscendentalValuation L W)

omit [IsAlgClosed K] [CharZero K] [hasGraphSizeBound K L] in
def residueOnSubring {S : Subring L} (h : S ≤ V.V.toSubring) : S →+* V.residueField4 :=
  (residue V.V).comp (S.subtype.codRestrict V.V fun a => h a.2)

omit [IsAlgClosed K] [CharZero K] [hasGraphSizeBound K L] in
theorem residue_on_subring_apply {S : Subring L} (h : S ≤ V.V.toSubring) (a : S) : residueOnSubring V h a = V.reduce2 a :=
  (V.reduce_of_mem3 (h a.2)).symm

theorem valuation_eq_one_iff3 {F : Type} [Field F] (U : ValuationSubring F) {x : F} (h : x ∈ U) :
    U.valuation x = 1 ↔ ¬ U.valuation x < 1 := by rw [not_lt, ((U.valuation_le_one_iff x).2 h).ge_iff_eq]

theorem inv_mem_of_valuation_eq_one3 {F : Type} [Field F] (U : ValuationSubring F) {x : F} (h : U.valuation x = 1) : x⁻¹ ∈ U :=
  (U.valuation_le_one_iff _).1 (by simp [h])

theorem exists_integral_lift_of_residue (h : HypUniformModelBounds) (hW : ∀ q : ℚ, (q : K) ∈ W) {φ : L} (hV : V ∈ residualTranscendenceLocus W φ)
    (cs : Finset (GaussianRayAgreement K L m)) (hc : ∀ c ∈ cs, c.φ = φ ∧ c.Good W.toSubring Q ∧ c.z ∈ hScaleBound10 W.toSubring φ ∧
      hScaleBound10 W.toSubring φ ≤ c.ring W.toSubring ∧ c.PartialDerivativesGenerateUnitIdeal W.toSubring) (β : GaussianRayAgreement K L m → L)
    (hβ : ∀ c, β c ∈ hScaleBound10 W.toSubring φ) (sum : ∑ c ∈ cs, β c * c.val c.h = 1) {y : V.residueField4}
    (hy : y ∈ hScaleBound10 (⊤ : Subring (ResidueField W)) (V.reduce2 φ)) : ∃ y' ∈ hScaleBound10 W.toSubring φ, V.reduce2 y' = y := by
  obtain ⟨_, _, hb, hb', -⟩ := h.basic K L W hW
  obtain ⟨_, -, mv, tr⟩ := hb V
  have le : hScaleBound10 W.toSubring φ ≤ V.V.toSubring := integral_closure_le_valuation_subring (fun a ha => (V.above a).2 ha) hV.1
  set A := (residueOnSubring V le).range
  have hMemA : ∀ a, a ∈ A ↔ ∃ y' ∈ hScaleBound10 W.toSubring φ, V.reduce2 y' = a := fun a =>
    ⟨fun ⟨b, e⟩ => ⟨b, b.2, by rw [← e, residue_on_subring_apply]⟩, fun ⟨b, m, e⟩ => ⟨⟨b, m⟩, by rw [← e, residue_on_subring_apply]⟩⟩
  have hDecompMem : ∀ {a}, a ∈ hScaleBound10 W.toSubring φ → V.reduce2 a ∈ A := fun m => (hMemA _).2 ⟨_, m, rfl⟩
  have hAlgMapMem : ∀ a ∈ W.toSubring, algebraMap K L a ∈ hScaleBound10 W.toSubring φ := fun a m => gen_le_integral_closure (algebraMap_mem_gen m)
  have hPhiMem : φ ∈ hScaleBound10 W.toSubring φ := gen_le_integral_closure (mem_gen_of_mem rfl)
  have hResidueMem : ∀ a, algebraMap (ResidueField W) V.residueField4 a ∈ A := fun a => by
    obtain ⟨a, rfl⟩ := residue_surjective a
    exact V.reduce_algebraMap3 a ▸ hDecompMem (hAlgMapMem a a.2)
  obtain ⟨y, hyV, rfl⟩ := V.reduce_surjective5 y
  obtain ⟨s, hs, s1, hsy⟩ := (h.closure K L W hW φ (tr φ hV).1).2.2.2.2.2.2.2.1 V hV y hyV
  have s0 := V.reduce_ne_zero_iff.2 s1
  rw [← hMemA]
  by_contra n
  let I : Ideal A :=
    { carrier := {a | a.1 * V.reduce2 y ∈ A}
      add_mem' := fun a b => by simpa [add_mul] using add_mem a b
      zero_mem' := by simp
      smul_mem' := fun a b e => by simpa [mul_assoc] using mul_mem a.2 e }
  obtain ⟨P, hP, hI⟩ := exists_refinement4 A hResidueMem I (fun e => by
    have : (⟨_, hDecompMem hs⟩ : A) ∈ I := show V.reduce2 s * V.reduce2 y ∈ A from V.residue_mul2 (le hs) hyV ▸ hDecompMem hsy
    rw [e] at this
    exact s0 (congrArg Subtype.val this)) fun e => n (by
      have : (1 : A).1 * V.reduce2 y ∈ A := (Ideal.eq_top_iff_one _).1 e
      simpa using this)
  obtain ⟨hbV, hU⟩ := hb' ⟨V, P⟩
  set U := GoodReductionData.ring ⟨V, P⟩
  have hClosureLe : hScaleBound10 W.toSubring φ ≤ U.toSubring := fun a m => (hU a).2.1.2 ⟨le m, hP _ (hDecompMem m)⟩
  have lt : ∀ a ∈ U, ∀ b, U.valuation b < 1 → U.valuation (a * b) < 1 := fun a m b l => by
    rw [map_mul]; exact (mul_le_of_le_one_left' ((U.valuation_le_one_iff a).2 m)).trans_lt l
  have one : ∀ a ∈ hScaleBound10 W.toSubring φ, ¬ U.valuation a < 1 → P.1 (V.reduce2 a) = 1 := fun a m l =>
    (hP _ (hDecompMem m)).eq_of_not_lt fun e => l ((hU a).2.2.2 ⟨le m, e⟩)
  obtain ⟨c, m, hh⟩ : ∃ c ∈ cs, ¬ U.valuation (c.val c.h) < 1 := by
    by_contra! e
    have := U.valuation.map_sum_lt one_ne_zero fun c m => lt _ (hClosureLe (hβ c)) _ (e c m)
    simp [sum] at this
  obtain ⟨rfl, g, hLiftSum, lc, a, ha, b, hb, hRest⟩ := hc c m
  have hB : c.val c.h ∈ hScaleBound10 W.toSubring c.φ := aeval_aeval_mem_of_coeff_mem2 hAlgMapMem hPhiMem hLiftSum fun i j => (g.coeff i j).2
  have hRingLe : c.ring W.toSubring ≤ U.toSubring := ring_le_of_generators (fun a m => hClosureLe (hAlgMapMem a m)) (hClosureLe hPhiMem) (hClosureLe hLiftSum)
    (inv_mem_of_valuation_eq_one3 U ((valuation_eq_one_iff3 U (hClosureLe hB)).2 hh))
  obtain ⟨G, hG⟩ := exists_bivariate_valuation_ring_lift c.G fun i j => (g.coeff i j).1
  have hIntegral := fun p => (aeval_aeval_mem_and_residue V (le hPhiMem) (le hLiftSum) p).2
  have hValMem : ∀ p : W[X][Y], c.val (p.map (mapRingHom W.subtype)) ∈ hScaleBound10 W.toSubring c.φ := fun p =>
    aeval_aeval_mem_of_coeff_mem2 hAlgMapMem hPhiMem hLiftSum fun i j => by simp
  have t' := (mv _).1 hV
  have : V.reduce2 (s * y) / V.reduce2 s ∈ localizationAtPlace A P := by
    refine div_mem_localization_of_smooth_relation P A hP hResidueMem (hDecompMem hPhiMem) (hDecompMem hLiftSum) t' (G := G.map (mapRingHom (residue W))) ?_ ?_ ?_ (hDecompMem hsy) (hDecompMem hs) ?_
    · rw [← hIntegral, hG]; exact (congrArg V.reduce2 g.root).trans V.residue_zero
    · rw [partial_x_eq_derivative_x, derivative_x_map, derivative_map, ← hIntegral, ← hIntegral]
      rw [← hG, partial_x_eq_derivative_x, derivative_x_map, derivative_map] at hRest
      by_contra! e
      have := U.valuation.map_add_lt (lt a (hRingLe ha) _ (not_not.1 (mt (one _ (hValMem _)) e.1)))
        (lt b (hRingLe hb) _ (not_not.1 (mt (one _ (hValMem _)) e.2)))
      simp [hRest] at this
    · intro a₀ m₀
      obtain ⟨a, m, rfl⟩ := (hMemA a₀).1 m₀
      obtain ⟨n, p, hp, e⟩ := exists_polynomial_clear_denominator h.transfer19 g (lc m)
      obtain ⟨p, rfl⟩ := exists_bivariate_valuation_ring_lift p hp
      refine ⟨_, pow_mem (hDecompMem hB) n, by rw [map_pow, one _ hB hh, one_pow], _, Eq.trans ?_ (hIntegral p)⟩
      rw [← V.reduce_pow5 (le hB), ← V.residue_mul2 (pow_mem (le hB) n) (le m), ← e]; rfl
    · rw [V.residue_mul2 (le hs) hyV, mul_div_cancel_left₀ _ s0]
      exact ((h.closure _ _ ⊤ (fun _ => trivial) _ t').2.2.2.1 _).1 hy P (hP _ (hDecompMem hPhiMem))
  rw [V.residue_mul2 (le hs) hyV, mul_div_cancel_left₀ _ s0] at this
  obtain ⟨t, ht, e, m⟩ := this
  exact (hI ⟨t, ht⟩ m).ne e

end ArithmeticCore.Pipeline.Local4
