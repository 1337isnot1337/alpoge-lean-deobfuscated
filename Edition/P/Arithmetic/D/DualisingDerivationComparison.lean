/- Reading edition
Defines dense subrings up to units, records unit closure facts, and compares dualising
derivations across ring isomorphisms to show differential ratios of two charts lie in a
common ring.
-/

import P.Arithmetic.C.ChartRingDerivationsAndEtaleEquations
import P.Arithmetic.D.DualisingDerivationTransport

noncomputable section
namespace ArithmeticCore.Pipeline.ChartDifferentials2
open coordinateData.V Polynomial SmoothCurveData
open scoped Polynomial.Bivariate

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {R : Subring K}

def IsDenseUpToUnits (C O : Subring L) : Prop := C ≤ O ∧ ∀ x ∈ O, ∃ s ∈ C, IsSubringUnit O s ∧ s * x ∈ C

theorem IsDenseUpToUnits.mono {C C' O : Subring L} (h : IsDenseUpToUnits C O) (le : C ≤ C') (le' : C' ≤ O) : IsDenseUpToUnits C' O :=
  ⟨le', fun x hx => let ⟨s, a, b, c⟩ := h.2 x hx; ⟨s, le a, b, le c⟩⟩

theorem mul_unit2 {O : Subring L} {x y : L} (h : IsSubringUnit O x) (h' : IsSubringUnit O y) : IsSubringUnit O (x * y) :=
  ⟨mul_ne_zero h.1 h'.1, mul_mem h.2.1 h'.2.1, mul_inv x y ▸ mul_mem h.2.2 h'.2.2⟩

theorem isUnit_of_valuation_eq_one3 {O : Subring L} {x : L} (h : IsSubringUnit O x) : IsSubringUnit O x⁻¹ :=
  ⟨inv_ne_zero h.1, h.2.2, (inv_inv x).symm ▸ h.2.1⟩

theorem is_subring_unit_mono {O O' : Subring L} {x : L} (h : IsSubringUnit O x) (le : O ≤ O') : IsSubringUnit O' x :=
  ⟨h.1, le h.2.1, le h.2.2⟩

def forgetMarkedPoints (c : GaussianRayAgreement K L m) : GaussianRayAgreement K L 0 := ⟨c.φ, c.z, c.G, c.h, none⟩

theorem growth_of_forget_marks {Q : Fin m → Place2 K L} {c : GaussianRayAgreement K L m} (g : c.Good R Q) {R' : Subring K} (le : R ≤ R') :
    (forgetMarkedPoints c).Good R' Fin.elim0 :=
  ⟨g.tr, g.monic, g.degree, g.root, g.top, fun i j => ⟨le (g.coeff i j).1, le (g.coeff i j).2⟩, g.ne,
    let ⟨p, a, b⟩ := g.nodal; ⟨p, a, is_subring_unit_mono b (gen_mono le subset_rfl)⟩, fun j => j.elim0, fun j => j.elim0⟩

theorem exists_subringUnit_denom_triple {t : Set L} {O : Subring L} (h : IsDenseUpToUnits (gen R t) O) {x y z : L} (le : gen R {x, y, z} ≤ O) :
    ∃ s ∈ gen R t, IsSubringUnit O s ∧ ∀ C, gen R t ≤ C → s⁻¹ ∈ C → gen R {x, y, z} ≤ C := by
  obtain ⟨a, a₁, a₂, a₃⟩ := h.2 x (le (mem_gen_of_mem (by simp)))
  obtain ⟨b, b₁, b₂, b₃⟩ := h.2 y (le (mem_gen_of_mem (by simp)))
  obtain ⟨c, c₁, c₂, c₃⟩ := h.2 z (le (mem_gen_of_mem (by simp)))
  refine ⟨a * b * c, mul_mem (mul_mem a₁ b₁) c₁, mul_unit2 (mul_unit2 a₂ b₂) c₂, fun C hC hs =>
    gen_le_iff.2 ⟨(gen_le_iff.1 hC).1, ?_⟩⟩
  have := a₂.1
  have := b₂.1
  have := c₂.1
  rintro _ (rfl | rfl | rfl)
  · convert mul_mem hs (hC (mul_mem (mul_mem a₃ b₁) c₁)) using 1
    rw [SetLike.mem_coe]; congr! 1; field_simp
  · convert mul_mem hs (hC (mul_mem (mul_mem a₁ b₃) c₁)) using 1
    rw [SetLike.mem_coe]; congr! 1; field_simp
  · convert mul_mem hs (hC (mul_mem (mul_mem a₁ b₁) c₃)) using 1
    rw [SetLike.mem_coe]; congr! 1; field_simp

theorem div_ratios_mem_of_cross_mul_eq {C : Subring L} {a x x' y p p' G G' : L} (ne : p' ≠ 0) (ha : a ∈ C) (k : a * y = x')
    (cr : x * p' = y * p) (v : IsSubringUnit C (x / G)) (v' : IsSubringUnit C (x' / G')) : p / G / (p' / G') ∈ C := by
  subst k
  convert mul_mem (mul_mem v.2.1 ha) v'.2.2 using 1
  obtain ⟨n₁, n₂⟩ := div_ne_zero_iff.1 v.1
  obtain ⟨n₃, n₄⟩ := div_ne_zero_iff.1 v'.1
  obtain ⟨hNumNe, hDenNe⟩ := mul_ne_zero_iff.1 n₃
  field_simp
  linear_combination -cr

theorem dualising_derivations_proportional {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] [Algebra A B] [Algebra A B'] (f : B' ≃+* B)
    (hf : ∀ a, f (algebraMap A B' a) = algebraMap A B a) {δ : Derivation A B B} {δ' : Derivation A B' B'}
    (h₁ : IsDualising2 δ) (h₁' : IsDualising2 δ') (h₂' : IsNodal2 δ') : ∃ a, ∀ x, f (δ' x) = a * δ (f x) := by
  obtain ⟨δ'', hDelta, -, k⟩ := exists_transfer_of_equiv (RingEquiv.refl A) f hf h₁' h₂'
  obtain ⟨a, rfl⟩ := (WeightedCopyFamily.effective_height_results.nodeInput A B).2 δ δ'' h₁ hDelta
  exact ⟨a, fun x => (k x).symm⟩

theorem dualising_derivation_cross_eq {s : Set L} {δ : Derivation R (gen R s) (gen R s)} (h₁ : IsDualising2 δ) (d : Derivation K L L)
    (x y : gen R s) : (δ x).1 * d y.1 = (δ y).1 * d x.1 :=
  dualising_derivation_cross_map h₁ d (gen R s).subtype (fun a => d.map_algebraMap a.1) x y

theorem exists_differential_equiv_rat {C C' : Subring L} (e : C = C') : ∃ f : C ≃+* C', ∀ x, (f x).1 = x.1 := by
  subst e
  exact ⟨.refl _, fun _ => rfl⟩

theorem descend_point_through_preimmersion {s t : Set L} (e : gen R t = gen R s) {δ : Derivation R (gen R s) (gen R s)}
    {δ' : Derivation R (gen R t) (gen R t)} (h₁ : IsDualising2 δ) (h₁' : IsDualising2 δ') (h₂' : IsNodal2 δ')
    (d : Derivation K L L) (x : gen R s) (x' : gen R t) :
    ∃ a ∈ gen R s, ∃ y, a * y = (δ' x').1 ∧ (δ x).1 * d x'.1 = y * d x.1 := by
  obtain ⟨f, hf⟩ := exists_differential_equiv_rat e
  obtain ⟨a, ha⟩ := dualising_derivations_proportional f (fun a => Subtype.ext ((hf _).trans
    ((coe_algebraMap_gen a).trans (coe_algebraMap_gen a).symm))) h₁ h₁' h₂'
  refine ⟨a, a.2, δ (f x'), ?_, ?_⟩
  · rw [← hf (δ' x'), ha, Subring.coe_mul]
  · rw [← hf x']
    exact dualising_derivation_cross_eq h₁ d x (f x')

variable [IsAlgClosed K] [CharZero K] [hasGraphSizeBound K L]

theorem exists_chart_adjoining_inverse (free : PlaneModelStructure) {c : GaussianRayAgreement K L 0} (g : c.Good R Fin.elim0) {s : L} (hs : s ∈ c.ring R) (ne : s ≠ 0) :
    ∃ c' : GaussianRayAgreement K L 0, c'.Good R Fin.elim0 ∧ c'.φ = c.φ ∧ c'.val (derivative c'.G) = c.val (derivative c.G) ∧
      ∀ C, c'.ring R ≤ C ↔ c.ring R ≤ C ∧ s⁻¹ ∈ C := by
  obtain ⟨-, -, h₁, h₂, -⟩ := free K L 0 _ R c g
  obtain ⟨n, hn⟩ := (h₂ s).1 hs
  obtain ⟨p, -, hp, e⟩ := (h₁ _).1 hn
  let c' : GaussianRayAgreement K L 0 := { c with h := c.h * p }
  have v : c'.val c'.h = c.val c.h * (c.val c.h ^ n * s) := by rw [← e]; exact map_mul (aevalAeval c.φ c.z) _ _
  have h0 := g.ne
  have key : ∀ C, c'.ring R ≤ C ↔ c.ring R ≤ C ∧ s⁻¹ ∈ C := fun C => by
    refine ⟨fun le => ?_, fun ⟨le, hi⟩ => gen_le_iff.2 ⟨(gen_le_iff.1 le).1, ?_⟩⟩
    · have le' : gen R {c.φ, c.z} ≤ C := (gen_mono le_rfl (by rintro _ (rfl | rfl) <;> simp [c'])).trans le
      have a : (c.val c.h * (c.val c.h ^ n * s))⁻¹ ∈ C := v ▸ le (mem_gen_of_mem (by simp))
      have b : c.val c.h ∈ C :=
        le' (ChartRing2.aeval_aeval_mem_gen_of_coeff_mem (mem_gen_of_mem (by simp)) (mem_gen_of_mem (by simp)) fun i j => (g.coeff i j).2)
      refine ⟨gen_le_iff.2 ⟨(gen_le_iff.1 le).1, ?_⟩, ?_⟩
      · rintro _ (rfl | rfl | rfl)
        · exact le' (mem_gen_of_mem (by simp))
        · exact le' (mem_gen_of_mem (by simp))
        · convert mul_mem a (le' hn) using 1
          rw [SetLike.mem_coe]; congr! 1; field_simp
      · convert mul_mem a (pow_mem b (n + 1)) using 1
        field_simp
        ring
    · rintro _ (rfl | rfl | rfl)
      · exact le (mem_gen_of_mem (by simp [c']))
      · exact le (mem_gen_of_mem (by simp [c']))
      · have a : (c.val c.h)⁻¹ ∈ C := le (mem_gen_of_mem (by simp))
        rw [v, mul_inv, mul_inv, ← inv_pow]
        exact mul_mem a (mul_mem (pow_mem a n) hi)
  refine ⟨c', ⟨g.tr, g.monic, g.degree, g.root, g.top, fun i j => ⟨(g.coeff i j).1, ?_⟩, by rw [v]; simp [h0, ne],
    let ⟨p, a, b⟩ := g.nodal; ⟨p, a, is_subring_unit_mono b ((key _).1 le_rfl).1⟩, fun j => j.elim0, fun j => j.elim0⟩,
    rfl, rfl, key⟩
  simp only [c', coeff_mul, finsetSum_coeff]
  exact sum_mem fun _ _ => sum_mem fun _ _ => mul_mem (g.coeff _ _).2 (hp _ _)

theorem target_matches (ring : NodalChartMarkedIdealCriterion) {c c' : GaussianRayAgreement K L 0} (g : c.Good R Fin.elim0) (g' : c'.Good R Fin.elim0)
    (e : c'.ring R = c.ring R) (d : Derivation K L L) (ne : d c'.φ ≠ 0) :
    d c.φ / c.val (derivative c.G) / (d c'.φ / c'.val (derivative c'.G)) ∈ c.ring R := by
  obtain ⟨⟨δ, h₁, -, u⟩, -⟩ := ring K L 0 _ R c g
  obtain ⟨⟨δ', h₁', h₂', u'⟩, -⟩ := ring K L 0 _ R c' g'
  obtain ⟨a, ha, y, k, cr⟩ := descend_point_through_preimmersion e h₁ h₁' h₂' d ⟨c.φ, mem_gen_of_mem (.inl rfl)⟩ ⟨c'.φ, mem_gen_of_mem (.inl rfl)⟩
  exact div_ratios_mem_of_cross_mul_eq ne ha k cr (u _ rfl) (is_subring_unit_mono (u' _ rfl) e.le)

theorem comparison_bound (free : PlaneModelStructure) (ring : NodalChartMarkedIdealCriterion) {Q : Fin m → Place2 K L} {c c' : GaussianRayAgreement K L m} {R' : Subring K}
    (g : c.Good R Q) (g' : c'.Good R' Q) {O : Subring L} (l : IsDenseUpToUnits (c.ring R) O) (l' : IsDenseUpToUnits (c'.ring R') O)
    (d : Derivation K L L) (ne : d c'.φ ≠ 0) :
    d c.φ / c.val (derivative c.G) / (d c'.φ / c'.val (derivative c'.G)) ∈ O := by
  let S := O.comap (algebraMap K L)
  have le : R ≤ S := (gen_le_iff.1 l.1).1
  have le' : R' ≤ S := (gen_le_iff.1 l'.1).1
  have p : IsDenseUpToUnits ((forgetMarkedPoints c).ring S) O := l.mono (gen_mono le subset_rfl) (gen_le_iff.2 ⟨fun _ a => a, (gen_le_iff.1 l.1).2⟩)
  have p' : IsDenseUpToUnits ((forgetMarkedPoints c').ring S) O :=
    l'.mono (gen_mono le' subset_rfl) (gen_le_iff.2 ⟨fun _ a => a, (gen_le_iff.1 l'.1).2⟩)
  obtain ⟨s, s₁, s₂, s₃⟩ := exists_subringUnit_denom_triple p p'.1
  obtain ⟨c₁, g₁, a₁, b₁, k₁⟩ := exists_chart_adjoining_inverse free (growth_of_forget_marks g le) s₁ s₂.1
  have o₁ := (k₁ O).2 ⟨p.1, s₂.2.2⟩
  have i₁ := s₃ _ ((k₁ _).1 le_rfl).1 ((k₁ _).1 le_rfl).2
  obtain ⟨t, t₁, t₂, t₃⟩ := exists_subringUnit_denom_triple p' o₁
  obtain ⟨c₂, g₂, a₂, b₂, k₂⟩ := exists_chart_adjoining_inverse free g₁ (i₁ t₁) t₂.1
  obtain ⟨c₃, g₃, a₃, b₃, k₃⟩ := exists_chart_adjoining_inverse free (growth_of_forget_marks g' le') t₁ t₂.1
  have e₂ := (k₂ _).1 le_rfl
  have e₃ := (k₃ _).1 le_rfl
  have := target_matches ring g₂ g₃ (le_antisymm ((k₃ _).2 ⟨i₁.trans e₂.1, e₂.2⟩) ((k₂ _).2 ⟨t₃ _ e₃.1 e₃.2, e₃.2⟩)) d
    (a₃ ▸ ne)
  rw [a₃, b₃, a₂, b₂, a₁, b₁] at this
  exact (k₂ O).2 ⟨o₁, t₂.2.2⟩ this

end ArithmeticCore.Pipeline.ChartDifferentials2
