/- Reading edition
Studies subrings generated over a base subring, showing unit criteria, non-integrality at
unmarked places, and an étale local equation for the marked divisor, then proves the chart
ring property.
-/

import P.Arithmetic.P.PlaneCurveJacobianDerivations
import P.Arithmetic.G.GeneratedSubringsAndResidueReduction

noncomputable section
namespace ArithmeticCore.Pipeline
open coordinateData.V Polynomial SmoothCurveData
open scoped Polynomial.Bivariate

namespace ChartRing2
variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {R : Subring K}

theorem nonempty_lift_int {p : K[X][Y]} (h : ∀ i j, (p.coeff i).coeff j ∈ R) :
    ∃ q : R[X][Y], q.map (mapRingHom R.subtype) = p := by
  refine (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i =>
    (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun j => ?_))
  exact ⟨⟨_, h i j⟩, rfl⟩

theorem coe_aevalAeval_gen {s : Set L} (x y : gen R s) (p : R[X][Y]) :
    ((aevalAeval x y p : gen R s) : L) = aevalAeval (x : L) (y : L) (p.map (mapRingHom R.subtype)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Subring.coe_add, hp, hq]
  | monomial n a =>
    rw [map_monomial, aeval_aeval_monomial2, aeval_aeval_monomial2, Subring.coe_mul, Subring.coe_pow]
    congr 1
    induction a using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, Subring.coe_add, hp, hq]
    | monomial n a => simp [coe_algebraMap_gen]

theorem adjoin_eq_top_of_generators {s : Set L} (t : Set (gen R s)) (h : ∀ x : gen R s, x.1 ∈ s → x ∈ t) : Algebra.adjoin R t = ⊤ := by
  have : gen R s ≤ (Algebra.adjoin R t).toSubring.map (gen R s).subtype := gen_le_iff.2
    ⟨fun a ha => ⟨_, (Algebra.adjoin R t).algebraMap_mem ⟨a, ha⟩, rfl⟩,
      fun x hx => ⟨⟨x, mem_gen_of_mem hx⟩, Algebra.subset_adjoin (h _ hx), rfl⟩⟩
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨y, hy, e⟩ := this x.2
  rwa [← Subtype.ext e]

theorem isUnit_of_isSubringUnit {C : Subring L} {x : C} (h : IsSubringUnit C x.1) : IsUnit x :=
  .of_mul_eq_one ⟨_, h.2.2⟩ (Subtype.ext (mul_inv_cancel₀ h.1))

theorem aeval_aeval_mem_gen_of_coeff_mem {s : Set L} {x y : L} (hx : x ∈ gen R s) (hy : y ∈ gen R s) {p : K[X][Y]}
    (h : ∀ i j, (p.coeff i).coeff j ∈ R) : aevalAeval x y p ∈ gen R s := by
  obtain ⟨q, rfl⟩ := nonempty_lift_int h
  rw [← coe_aevalAeval_gen ⟨x, hx⟩ ⟨y, hy⟩]
  exact Subtype.property _

theorem exists_dualising_nodal_derivation {Q : Fin m → Place2 K L} {c : GaussianRayAgreement K L m} (g : c.Good R Q) (hG : ∀ p, c.val p = 0 ↔ c.G ∣ p)
    (ne : c.val (derivative c.G) ≠ 0) : ∃ δ : Derivation R (c.ring R) (c.ring R), IsDualising2 δ ∧ IsNodal2 δ ∧
      ∀ y : c.ring R, y.1 = c.φ → IsSubringUnit (c.ring R) ((δ y).1 / c.val (derivative c.G)) := by
  obtain ⟨G, hG2⟩ := nonempty_lift_int fun i j => (g.coeff i j).1
  obtain ⟨h, hH⟩ := nonempty_lift_int fun i j => (g.coeff i j).2
  let x : c.ring R := ⟨c.φ, mem_gen_of_mem (by simp)⟩
  let y : c.ring R := ⟨c.z, mem_gen_of_mem (by simp)⟩
  let w : c.ring R := ⟨(c.val c.h)⁻¹, mem_gen_of_mem (by simp)⟩
  have v : ∀ p : R[X][Y], (aevalAeval x y p).1 = c.val (p.map (mapRingHom R.subtype)) := coe_aevalAeval_gen x y
  have inj : Function.Injective (mapRingHom R.subtype) := map_injective _ Subtype.val_injective
  obtain ⟨δ, h₁, h₂, h₃⟩ := exists_dualising_nodal_derivation3 x y w G h (fun p => by
      rw [Subtype.ext_iff, v, ← map_dvd_map _ inj (monic_of_injective inj (hG2 ▸ g.monic)), hG2, ← hG]; rfl)
    (Subtype.ext (by rw [Subring.coe_mul, v, hH]; exact inv_mul_cancel₀ g.ne))
    (adjoin_eq_top_of_generators _ (by rintro ⟨_, _⟩ (rfl | rfl | rfl) <;> simp [x, y, w])) (by
      obtain ⟨p, rfl | rfl | rfl, hp⟩ := g.nodal
      · exact ⟨_, .inl rfl, isUnit_of_isSubringUnit (by rwa [v, ← partial_x_map, hG2])⟩
      · exact ⟨_, .inr (.inl rfl), isUnit_of_isSubringUnit (by rwa [v, ← derivative_map, hG2])⟩
      · refine ⟨_, .inr (.inr rfl), isUnit_of_isSubringUnit ?_⟩
        simp only [v, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, ← partial_x_map, ← derivative_map, hG2]
        exact hp)
  refine ⟨δ, h₁, h₂, fun y' e => ?_⟩
  rw [show y' = x from Subtype.ext e, h₃, Subring.coe_mul, v, v, ← derivative_map, hG2, hH, mul_div_cancel_left₀ _ ne]
  exact ⟨g.ne, hH ▸ v h ▸ Subtype.property _, w.2⟩

theorem valuation_algebra_map_le_one2 (P : Place2 K L) (a : K) : P.1 (algebraMap K L a) ≤ 1 := by
  by_cases h : a = 0
  · simp [h]
  · exact (P.2.2 a h).le

theorem not_integral_at_unmarked_place {Q : Fin m → Place2 K L} {c : GaussianRayAgreement K L m} (g : c.Good R Q) {j : Fin m} (h : c.points9 ≠ some j) :
    ¬ ∀ z ∈ c.ring R, (Q j).1 z ≤ 1 := fun H => by
  rcases g.off j h with e | e
  · exact e.not_ge (H _ (mem_gen_of_mem (by simp)))
  · have := H (c.val c.h)⁻¹ (mem_gen_of_mem (by simp))
    rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using g.ne))] at this
    exact e.not_ge this

variable [IsAlgClosed K] [hasGraphSizeBound K L]

theorem ofBase {Q : Fin m → Place2 K L} {c : GaussianRayAgreement K L m} (g : c.Good R Q) : ∃ a : c.ring R, a.1 = c.residualTerm Q ∧ a ≠ 0 ∧
    Algebra.Etale R (c.ring R ⧸ Ideal.span {a}) ∧ ∀ y : c.ring R, y ∈ Ideal.span {a} ↔
      ∀ j, (∀ z ∈ c.ring R, (Q j).1 z ≤ 1) → (Q j).1 y.1 < 1 := by
  rcases e : c.points9 with _ | j
  · refine ⟨1, by simp [GaussianRayAgreement.residualTerm, e], one_ne_zero, ?_, fun y => iff_of_true (by simp) fun j H => ?_⟩
    · have : Subsingleton (c.ring R ⧸ Ideal.span {(1 : c.ring R)}) := by simp
      have : IsLocalization.Away (0 : R) (c.ring R ⧸ Ideal.span {(1 : c.ring R)}) :=
        .mk _ (isUnit_of_subsingleton _) (fun _ => ⟨0, 0, Subsingleton.elim _ _⟩) fun _ _ _ => ⟨1, by simp⟩
      exact .of_isLocalizationAway (0 : R)
    · exact (not_integral_at_unmarked_place g (by simp [e]) H).elim
  obtain ⟨-, on, hz⟩ := g.point j e
  have hEvalEq : c.residualTerm Q = c.φ - algebraMap K L ((Q j).ev c.φ) := by simp [GaussianRayAgreement.residualTerm, e]
  have all : ∀ z ∈ c.ring R, (Q j).1 z ≤ 1 := fun z hz => (gen_le_iff (C := (Q j).1.valuationSubring.toSubring)).2
    ⟨fun a _ => valuation_algebra_map_le_one2 _ a, fun y hy => (on y hy).1⟩ hz
  let a : c.ring R := ⟨c.residualTerm Q, hEvalEq ▸ sub_mem (mem_gen_of_mem (by simp)) (algebraMap_mem_gen (on _ (by simp)).2)⟩
  have a0 : c.residualTerm Q ≠ 0 := fun z => g.tr (by rw [sub_eq_zero.1 (hEvalEq.symm.trans z)]; exact isAlgebraic_algebraMap _)
  have lt : ∀ y ∈ Ideal.span {a}, (Q j).1 y.1 < 1 := fun y hy => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    rw [Subring.coe_mul, map_mul]
    exact (mul_le_of_le_one_left' (all _ b.2)).trans_lt
      ((congrArg (Q j).1 hEvalEq).trans_lt ((Q j).valuation_sub_ev_lt_one (on _ (by simp)).1))
  let π := Ideal.Quotient.mk (Ideal.span {a})
  let S : Subring L := ((π.comp (algebraMap R _)).range.comap π).map (c.ring R).subtype
  have mem : ∀ (y : c.ring R) (r : R), (y.1 - algebraMap K L r) / c.residualTerm Q ∈ c.ring R → y.1 ∈ S := fun y r h =>
    ⟨y, ⟨r, (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton'.2
      ⟨⟨_, h⟩, Subtype.ext (div_mul_cancel₀ _ a0)⟩)).symm⟩, rfl⟩
  have out : ∀ y : c.ring R, y.1 ∈ S → ∃ r : R, y - algebraMap R _ r ∈ Ideal.span {a} := by
    rintro y ⟨y', ⟨r, hr⟩, e⟩
    exact ⟨r, Ideal.Quotient.eq.1 (Subtype.ext e ▸ hr.symm)⟩
  have cs : ∀ r ∈ R, algebraMap K L r ∈ S := fun r hr => mem ⟨_, algebraMap_mem_gen hr⟩ ⟨r, hr⟩ (by simp)
  have s₁ : c.φ ∈ S := mem ⟨_, mem_gen_of_mem (by simp)⟩ ⟨_, (on c.φ (by simp)).2⟩ (by simp [← hEvalEq, a0])
  have s₂ : c.z ∈ S := mem ⟨_, mem_gen_of_mem (by simp)⟩ ⟨_, (on c.z (by simp)).2⟩ hz
  have hm : c.val c.h ∈ c.ring R := aeval_aeval_mem_gen_of_coeff_mem (mem_gen_of_mem (by simp)) (mem_gen_of_mem (by simp)) fun i j => (g.coeff i j).2
  have s₃ : (c.val c.h)⁻¹ ∈ S := by
    have hi : (c.val c.h)⁻¹ ∈ c.ring R := mem_gen_of_mem (by simp)
    obtain ⟨r, hr⟩ := out ⟨_, hm⟩ ((gen_le_iff (s := {c.φ, c.z})).2 ⟨cs, by rintro _ (rfl | rfl) <;> assumption⟩
      (aeval_aeval_mem_gen_of_coeff_mem (mem_gen_of_mem (by simp)) (mem_gen_of_mem (by simp)) fun i j => (g.coeff i j).2))
    have e₁ := (Q j).ev_mul (all _ hm) (all _ hi)
    rw [mul_inv_cancel₀ g.ne, (Q j).ev_eq_of_residue (a := 1) (by simp), (Q j).ev_eq_of_residue (a := r) (lt _ hr)] at e₁
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 hr
    have hb' : b.1 * c.residualTerm Q = c.val c.h - algebraMap K L r := congrArg Subtype.val hb
    have e₂ := congrArg (algebraMap K L) e₁
    rw [map_one, map_mul] at e₂
    have hr' := (on (c.val c.h)⁻¹ (by simp)).2
    generalize (Q j).ev (c.val c.h)⁻¹ = r' at e₂ hr'
    refine mem ⟨_, hi⟩ ⟨_, hr'⟩ ?_
    convert neg_mem (mul_mem (mul_mem hi (algebraMap_mem_gen hr')) b.2) using 1
    have := g.ne
    field_simp
    linear_combination e₂ + algebraMap K L r' * hb'
  have hResidue : ∀ y : c.ring R, ∃ r : R, y - algebraMap R _ r ∈ Ideal.span {a} := fun y =>
    out y (gen_le_iff.2 ⟨cs, by rintro _ (rfl | rfl | rfl) <;> assumption⟩ y.2)
  have zero : ∀ r : R, (Q j).1 (algebraMap K L r) < 1 → r = 0 := fun r h =>
    Subtype.ext (by_contra fun n => h.ne ((Q j).2.2 _ n))
  refine ⟨a, rfl, fun z => a0 (congrArg Subtype.val z), ?_, fun y => ⟨fun hy j' H => ?_, fun H => ?_⟩⟩
  · refine .of_equiv (AlgEquiv.ofBijective (Algebra.ofId R _)
      ⟨(injective_iff_map_eq_zero _).2 fun r hr => ?_, fun y => ?_⟩)
    · exact zero r (lt _ (Ideal.Quotient.eq_zero_iff_mem.1 hr))
    · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨r, hr⟩ := hResidue y
      exact ⟨r, (Ideal.Quotient.eq.2 hr).symm⟩
  · obtain rfl : j = j' := by_contra fun n => not_integral_at_unmarked_place g (by simpa [e] using n) H
    exact lt y hy
  · obtain ⟨r, hr⟩ := hResidue y
    have := (Q j).1.map_sub_lt (H j all) (lt _ hr)
    obtain rfl := zero r (by simpa [coe_algebraMap_gen] using this)
    simpa using hr

end ChartRing2

theorem chart_ring_of_projective_charts (h : HypProjectiveCharts) : NodalChartMarkedIdealCriterion := by
  intro K L _ _ _ _ _ _ m Q R c g
  obtain ⟨h₁, h₂, -⟩ := h.transfer19 K L m Q R c g
  exact ⟨ChartRing2.exists_dualising_nodal_derivation g h₁ h₂, ChartRing2.ofBase g⟩

end ArithmeticCore.Pipeline
