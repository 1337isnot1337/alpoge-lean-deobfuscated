/- Reading edition
Derives consequences of a good chart datum, including transcendence, membership criteria
for Riemann–Roch spaces, generation of integral closures, and partitions of unity built
from suitable combination data.
-/

import P.Arithmetic.V.ValuationRefinementAndChartEvaluation
import P.Arithmetic.G.GoodChartDataConstruction

namespace ArithmeticCore.Pipeline.GoodChartData
open coordinateData.V IsLocalRing Module Polynomial
open scoped Classical
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {m : ℕ} {Q : Fin m → Place2 K L}
  {d : Derivation K L L} {C : Divisor3 K L} {f η : L} {n : ℕ} {e : Fin n → L}

theorem GoodGeneratorData.translateWitt (H : GoodGeneratorData W Q d C f η) : Transcendental K f := H.components2.elim fun ν _ => ν.tr

theorem weighted_span_bound_self {R : Subring K} (e : Fin n → L) (i : Fin n) : InSubringSpan R e (e i) :=
  ⟨Pi.single i 1, fun j => by rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _], by
    simp [Pi.single_apply]⟩

variable [IsAlgClosed K] [hasGraphSizeBound K L]

theorem GoodGeneratorData.mul_mem_iff_mem_twice_pole_divisor (H : GoodGeneratorData W Q d C f η) (y : L) :
    η * y ∈ combinedStageValue (16 • (C + ∑ j, point2 (Q j))) ↔ y ∈ combinedStageValue (2 • (principalDivisorOfFunction K f)⁻) := by
  rcases eq_or_ne y 0 with rfl | hyPos
  · simp
  · rw [mem_riemann_roch_iff_effective hyPos, mem_riemann_roch_iff_effective (mul_ne_zero H.ne hyPos), principal_divisor_mul H.ne hyPos, ← H.div, add_comm (principalDivisorOfFunction K η) (principalDivisorOfFunction K y), add_assoc]

theorem twice_pole_divisor_apply_eq_zero {P : Place2 K L} (hP : P.1 f ≤ 1) : (2 • (principalDivisorOfFunction K f)⁻) P = 0 := by
  have := (P.order_nonneg_iff_valuation_le_one2 f).2 hP
  rw [← principal_divisor_apply] at this
  simp [negPart_def, this]

theorem GoodGeneratorData.is_generator (H : GoodGeneratorData W Q d C f η) : IsNormalizedDifferentialPower W d 16 (C + ∑ j, point2 (Q j)) f η :=
  ⟨H.unit, fun P hP => by
    rw [eq_neg_iff_add_eq_zero, ← principal_divisor_apply, ← Finsupp.add_apply, H.div, twice_pole_divisor_apply_eq_zero hP]⟩

variable [CharZero K] (h : HypGeneration) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem mem_integralClosure_of_pole_bound (tr : Transcendental K f) {x : L} (hx : x ∈ combinedStageValue (2 • (principalDivisorOfFunction K f)⁻))
    (hV : ∀ V ∈ residualTranscendenceLocus W f, x ∈ V.V) : x ∈ hScaleBound10 W.toSubring f := by
  obtain ⟨-, -, -, a, b, -⟩ := h.closure K L W hW f tr
  refine (b x).2 ⟨(a x).2 fun P hP => ?_, hV⟩
  have := mem_riemann_roch_iff_valuation_le.1 hx P
  rwa [twice_pole_divisor_apply_eq_zero hP] at this

theorem GoodGeneratorData.gen_div_eq_integral_closure (H : GoodGeneratorData W Q d C f η) (hs : ∀ y, InSubringSpan W.toSubring e y ↔
    y ∈ combinedStageValue (16 • (C + ∑ j, point2 (Q j))) ∧ ∀ V ∈ residualTranscendenceLocus W f, y / η ∈ V.V) :
    gen W.toSubring (Set.range fun i => e i / η) = hScaleBound10 W.toSubring f := by
  obtain ⟨ν, -, deg⟩ := H.components2
  refine le_antisymm (gen_le_iff.2 ⟨fun a ha => gen_le_integral_closure_of_generator _ _ (algebraMap_mem_gen ha), ?_⟩)
    ((h.generate K L W hW f m Q ν deg).trans (gen_le_iff.2 ⟨fun a ha => algebraMap_mem_gen ha, fun x hx => ?_⟩))
  · rintro _ ⟨i, rfl⟩
    obtain ⟨a, b⟩ := (hs _).1 (weighted_span_bound_self e i)
    exact mem_integralClosure_of_pole_bound h hW ν.tr ((H.mul_mem_iff_mem_twice_pole_divisor _).1 (by rwa [mul_div_cancel₀ _ H.ne])) b
  · obtain ⟨a, ha, c⟩ := (hs (η * x)).2 ⟨(H.mul_mem_iff_mem_twice_pole_divisor x).2 hx.1, by
      rw [mul_div_cancel_left₀ _ H.ne]; exact hx.2⟩
    have : x = ∑ i, algebraMap K L (a i) * (e i / η) := by
      rw [← mul_div_cancel_left₀ x H.ne, c, Finset.sum_div]
      simp only [Algebra.smul_def, mul_div_assoc]
    rw [this]
    exact sum_mem fun i _ => mul_mem (algebraMap_mem_gen (ha i)) (mem_gen_of_mem ⟨i, rfl⟩)

theorem integral_closure_top_le_gen_of_eq (tr : Transcendental K f) {s : Set L} (hs : gen W.toSubring s = hScaleBound10 W.toSubring f) :
    hScaleBound10 (⊤ : Subring K) f ≤ gen (⊤ : Subring K) s := fun x hx => by
  obtain ⟨fin, -, -, -, b, -⟩ := h.closure K L W hW f tr
  have : ∀ V : ResidualTranscendentalValuation L W, ∃ a ∈ W, a ≠ 0 ∧ algebraMap K L a * x ∈ V.V := fun V => by
    by_cases c : x ∈ V.V
    · exact ⟨1, one_mem _, one_ne_zero, by simpa using c⟩
    obtain ⟨a, ha⟩ := ((h.basic K L W hW).2.2.1 V).2.1 x
    have haNotMem : a ∉ W := by rwa [← V.above, ← V.V.valuation_le_one_iff, ← ha, V.V.valuation_le_one_iff]
    have a0 : a ≠ 0 := fun z => haNotMem (z ▸ zero_mem _)
    refine ⟨a⁻¹, (W.mem_or_inv_mem a).resolve_left haNotMem, inv_ne_zero a0, (V.V.valuation_le_one_iff _).1 ?_⟩
    rw [map_mul, ha, ← map_mul, ← map_mul, inv_mul_cancel₀ a0]
    simp
  choose a hUnitMem9 a0 ha using this
  have p0 : ∏ V ∈ fin.toFinset, a V ≠ 0 := Finset.prod_ne_zero_iff.2 fun V _ => a0 V
  have : algebraMap K L (∏ V ∈ fin.toFinset, a V) * x ∈ hScaleBound10 W.toSubring f := by
    refine (b _).2 ⟨mul_mem (gen_le_integral_closure_of_generator _ _ (algebraMap_mem_gen trivial)) hx, fun V hV => ?_⟩
    rw [← Finset.prod_erase_mul _ _ (fin.mem_toFinset.2 hV), map_mul, mul_assoc]
    exact mul_mem ((V.above _).2 (prod_mem fun V _ => hUnitMem9 V)) (ha V)
  have := mul_mem (algebraMap_mem_gen (a := (∏ V ∈ fin.toFinset, a V)⁻¹) (Subring.mem_top _))
    (gen_mono le_top subset_rfl (hs.ge this))
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ p0, map_one, one_mul] at this

theorem GoodGeneratorData.exists_finite_good_chart_cover (hd : d ≠ 0) (hC : IsDerivationDivisor d C) (H : GoodGeneratorData W Q d C f η) : ∃ s : Finset (GaussianRayAgreement K L m),
    (∀ c ∈ s, c.φ = f ∧ c.IsChartAtValuation W ⊤ ∧ c.Good W.toSubring Q ∧ IsSubringUnit (c.ring W.toSubring) (η / c.chartRatio Q d ^ 16)) ∧
      ∃ β : GaussianRayAgreement K L m → L, (∀ c, β c ∈ hScaleBound10 W.toSubring f) ∧ ∑ c ∈ s, β c * c.val c.h = 1 := by
  obtain ⟨ν, t, -⟩ := H.components2
  let S : Set (GaussianRayAgreement K L m) := {c | c.φ = f ∧ c.IsChartAtValuation W ⊤ ∧ c.Good W.toSubring Q ∧
    IsSubringUnit (c.ring W.toSubring) (η / c.chartRatio Q d ^ 16)}
  have const : ∀ a ∈ W, algebraMap K L a ∈ hScaleBound10 W.toSubring f := fun a ha => gen_le_integral_closure_of_generator _ _ (algebraMap_mem_gen ha)
  have mem : ∀ c ∈ S, c.val c.h ∈ hScaleBound10 W.toSubring f := by
    rintro c ⟨rfl, c₁, c₂, -⟩
    exact val_mem_of_coeff_mem3 c (gen_le_integral_closure_of_generator _ _ (mem_gen_of_mem rfl)) c₁.1 fun i j => const _ (c₂.coeff i j).2
  let v : GaussianRayAgreement K L m → hScaleBound10 W.toSubring f := fun c => if hc : c ∈ S then ⟨_, mem c hc⟩ else 0
  have hvEq : ∀ c ∈ S, (v c : L) = c.val c.h := fun c hc => by simp only [v, dite_eq_left hc]
  have top : Ideal.span (v '' S) = ⊤ := by
    by_contra ne
    obtain ⟨U₀, le, hU₀⟩ := Ideal.image_subset_nonunits_valuationSubring _ ne
    obtain ⟨U, hUMem, hU⟩ := exists_rational_pair_preserving_lt_one (W := W) U₀ fun a ha => le (const a ha)
    have lt : ∀ c ∈ S, U.valuation (c.val c.h) < 1 := fun c hc =>
      hU _ (U₀.mem_nonunits_iff.1 (hU₀ ⟨v c, Ideal.subset_span ⟨c, hc, rfl⟩, hvEq c hc⟩))
    obtain ⟨c, p, c₁, hp, c₂, c₃⟩ := h.not_mem_of_same_center K L W hW f m Q ν t d C hd hC 16 η H.is_generator
    have := lt c ⟨c₁, c₃⟩
    rw [c₂, GaussianRayAgreement.val, aevalAeval_C, c₁] at this
    obtain ⟨a, hUnitMem9, ha⟩ := exists_close_constant_of_monic_aeval (W := W) U hp (fun i => by simpa [c₂] using (c₃.2.1.coeff 0 i).2) this
    obtain ⟨c, c₁, c₂, c₃⟩ := (h.toImportedCharts K L W hW f m Q ν t d C hd hC).2.2 16 η H.is_generator U hUMem
      (fun c => ha.not_ge (c.2 a)) (by
        simpa using add_mem ((U.valuation_le_one_iff _).1 ha.le) ((hUMem a).2 hUnitMem9))
    have hc : c ∈ S := ⟨c₁, ⟨c₂.1, c₂.2.1, fun _ _ => trivial⟩, c₃⟩
    exact (lt c hc).ne (valuation_eq_one_of_unit2 c₃.1.ne ((U.valuation_le_one_iff _).1 (lt c hc).le)
      (c₂.2.2 (mem_gen_of_mem (by simp))))
  obtain ⟨s, hs, β, hβ⟩ := (Submodule.mem_span_image_iff_exists_fun _).1 ((Ideal.eq_top_iff_one _).1 top)
  refine ⟨s, fun c hc => hs hc, fun c => if hc : c ∈ s then β ⟨c, hc⟩ else 0, fun c => ?_, ?_⟩
  · dsimp only
    split_ifs
    exacts [Subtype.prop _, zero_mem _]
  · have := congrArg (Subring.subtype _) hβ
    rw [map_sum, map_one] at this
    rw [← this, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun c _ => by simp [hvEq c (hs c.2)]

theorem exists_trace_coeff_matrix_unit_det (tr : Transcendental K f) (he : ∀ i, e i ∈ hScaleBound10 W.toSubring f)
    (hi : LinearIndependent (ResidueField W) fun i (V : residualTranscendenceLocus W f) => V.1.reduce2 (e i)) :
    ∃ (γ : Fin n → L) (p : Fin n → Fin n → K[X]) (i : Fin n → ℕ), (∀ a, γ a ∈ hScaleBound10 W.toSubring f) ∧
    (∀ a a', HasPolynomialTrace f (e a * γ a') (p a a')) ∧
      IsSubringUnit W.toSubring (Matrix.of fun a a' => (p a a').coeff (i a')).det := by
  obtain ⟨-, -, -, -, b, T, -⟩ := h.closure K L W hW f tr
  choose p hp hCoeffMem62 using fun (a : Fin n) (γ : hScaleBound10 W.toSubring f) => T _ (mul_mem (he a) γ.2)
  let w : hScaleBound10 W.toSubring f × ℕ → Fin n → W := fun x a => ⟨(p a x.1).coeff x.2, hCoeffMem62 _ _ _⟩
  obtain ⟨σ, hσ⟩ := exists_det_ne_zero_of_trivial_annihilator (fun x a => residue W (w x a)) fun c hc => by
    choose c' hc' using fun a => residue_surjective (c a)
    have small := (h.frame K L W hW f tr).2.1 (∑ a, algebraMap K L (c' a) * e a)
      (sum_mem fun a _ => mul_mem (gen_le_integral_closure_of_generator _ _ (algebraMap_mem_gen (c' a).2)) (he a)) fun β hβ q i hq => by
        have : q = ∑ a, (c' a : K) • p a ⟨β, hβ⟩ := by
          refine transcendental_iff_injective.1 tr ?_
          rw [← hq, map_sum, Finset.sum_mul, map_sum, IntermediateField.coe_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [map_smul, ← hp, mul_assoc, ← Algebra.smul_def, LinearMap.map_smul_of_tower]
          rfl
        have z := hc (⟨β, hβ⟩, i)
        simp only [← hc', ← map_mul, ← map_sum] at z
        rw [residue_eq_zero_iff, W.valuation_lt_one_iff] at z
        simpa [this, w] using z
    refine funext (Fintype.linearIndependent_iff.1 hi c (funext fun V => ?_))
    have hBe := fun a => ((b _).1 (he a)).2 V.1 V.2
    have := (V.1.reduce_eq_zero_iff2 ((V.1.V.valuation_le_one_iff _).1 (small V.1 V.2).le)).2 (small V.1 V.2)
    have e' : ∑ a, algebraMap K L (c' a) * e a = (∑ a, V.1.genericFiberProjection (c' a) * ⟨e a, hBe a⟩ : V.1.V) := by
      rw [AddSubmonoidClass.coe_finsetSum]; rfl
    rw [e', V.1.reduce_coe4, map_sum] at this
    rw [Finset.sum_apply]
    refine (Finset.sum_congr rfl fun a _ => ?_).trans this
    rw [Pi.smul_apply, Algebra.smul_def, map_mul, ← hc', V.1.reduce_of_mem3 (hBe a)]
    rfl
  refine ⟨fun a => (σ a).1, fun a a' => p a (σ a').1, fun a => (σ a).2, fun a => (σ a).1.2, fun a a' => hp _ _, ?_⟩
  let M : Matrix (Fin n) (Fin n) W := .of fun a a' => w (σ a') a
  have u : IsUnit M.det := by
    rw [← residue_ne_zero_iff_isUnit, RingHom.map_det]; exact hσ
  have e' : (Matrix.of fun a a' => (p a (σ a').1).coeff (σ a').2).det = (M.det : K) := (W.subtype.map_det M).symm
  have v := (W.valuation_eq_one_iff _).1 u
  rw [e']
  exact ⟨fun z => by simp [z] at v, M.det.2, (W.valuation_le_one_iff _).1 (by rw [map_inv₀, v, inv_one])⟩

end ArithmeticCore.Pipeline.GoodChartData
