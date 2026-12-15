/- Reading edition
Establishes properties of coordinate reduction, integer lifts, and maximum coordinate
norms for integral bases, defines basis covering and house comparison bounds, and derives
multiplicative, division, and quotient-representative coordinate estimates.
-/

module
public import P.ZeroEstimates.C.CoordinateReductionMod
public import Mathlib.NumberTheory.NumberField.House

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field

section Ring
variable {O : Type} [CommRing O] {D : Type} [Fintype D] (b : Module.Basis D ℤ O)

theorem repr_integerLift {q : ℕ} (x : ResidueVector D q) (j : D) : b.repr (lift2 b x) j = ((x j).val : ℤ) := by
  have h : lift2 b x = b.equivFun.symm (fun c => ((x c).val : ℤ)) := by
    simp [lift2, Module.Basis.equivFun_symm_apply]
  rw [h, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

theorem coordReduce_integerLift {q : ℕ} [NeZero q] (x : ResidueVector D q) : coordReduce b q (lift2 b x) = x := by
  funext j
  simp [coordReduce, repr_integerLift]

theorem coordReduce_add (q : ℕ) (s t : O) : coordReduce b q (s + t) = coordReduce b q s + coordReduce b q t := by
  funext j
  simp [coordReduce]

theorem coordReduce_zero (q : ℕ) : coordReduce b q 0 = 0 := by
  funext j
  simp [coordReduce]

def coordReduceHom (q : ℕ) : O →+ ResidueVector D q where
  toFun := coordReduce b q
  map_zero' := coordReduce_zero b q
  map_add' := coordReduce_add b q

theorem coordReduceHom_apply (q : ℕ) (t : O) : coordReduceHom b q t = coordReduce b q t := rfl

theorem coordReduce_eq_zero_iff (q : ℕ) (t : O) : coordReduce b q t = 0 ↔ t ∈ Ideal.span {(q : O)} := by
  constructor
  · intro h
    have hd : ∀ j, (q : ℤ) ∣ b.repr t j := fun j =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun h j)
    choose f hf using hd
    refine Ideal.mem_span_singleton'.2 ⟨b.equivFun.symm f, ?_⟩
    have e : b.equivFun.symm f * (q : O) = (q : ℤ) • b.equivFun.symm f := by
      rw [zsmul_eq_mul, mul_comm]; push_cast; rfl
    rw [e]
    apply b.equivFun.injective
    funext j
    rw [map_zsmul, LinearEquiv.apply_symm_apply, Module.Basis.equivFun_apply]
    simp [hf j]
  · intro h
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 h
    have e : y * (q : O) = (q : ℤ) • y := by
      rw [zsmul_eq_mul, mul_comm]; push_cast; rfl
    funext j
    show (((b.repr (y * (q : O))) j : ℤ) : ZMod q) = 0
    rw [e, map_zsmul, Finsupp.smul_apply, smul_eq_mul, Int.cast_mul]
    simp

theorem integerLift_injective {q : ℕ} [NeZero q] : Function.Injective (lift2 b : ResidueVector D q → O) := by
  intro x y h
  have := congrArg (coordReduce b q) h
  rwa [coordReduce_integerLift, coordReduce_integerLift] at this

theorem maxCoordAbs_integerLift_lt {q : ℕ} [NeZero q] (x : ResidueVector D q) : maxCoordAbs b (lift2 b x) < q := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  unfold maxCoordAbs
  rw [Finset.sup_lt_iff (by simpa using hq)]
  intro j _
  show (b.repr (lift2 b x) j).natAbs < q
  rw [repr_integerLift, Int.natAbs_natCast]
  exact ZMod.val_lt (x j)

theorem abs_repr_le_maxCoordAbs2 (t : O) (j : D) : (|(b.repr t j : ℝ)|) ≤ maxCoordAbs b t := by
  have h : (b.repr t j).natAbs ≤ maxCoordAbs b t :=
    Finset.le_sup (f := fun j => (b.repr t j).natAbs) (Finset.mem_univ j)
  have h' : ((b.repr t j).natAbs : ℝ) ≤ maxCoordAbs b t := by exact_mod_cast h
  rwa [Nat.cast_natAbs, Int.cast_abs] at h'

theorem maxCoordAbs_le_of_repr_le {r : ℝ} (hr : 0 ≤ r) {t : O} (h : ∀ j, (|(b.repr t j : ℝ)|) ≤ r) :
    (maxCoordAbs b t : ℝ) ≤ r := by
  rcases isEmpty_or_nonempty D with hD | hD
  · simp [maxCoordAbs, Finset.univ_eq_empty, hr]
  · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun j => (b.repr t j).natAbs)
    rw [maxCoordAbs, hj, Nat.cast_natAbs, Int.cast_abs]
    exact h j

end Ring

section NumberField
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D]

theorem absNorm_span_singleton_le_house_pow (b : Module.Basis D ℤ (𝓞 L)) (π : 𝓞 L) :
    (Ideal.absNorm (Ideal.span {π}) : ℝ) ≤ NumberField.house (π : L) ^ Fintype.card D := by
  have hd : Fintype.card D = Module.finrank ℚ L := by
    rw [← Module.finrank_eq_card_basis b, NumberField.RingOfIntegers.rank]
  have hpos : 0 < Module.finrank ℚ L := Module.finrank_pos
  obtain ⟨σ⟩ : Nonempty (L →+* ℂ) := inferInstance
  have h1 := NumberField.norm_norm_le_norm_mul_house_pow (π : L) σ
  have h2 : ‖σ (π : L)‖ ≤ NumberField.house (π : L) := NumberField.norm_embedding_le_house _ σ
  have h3 : (Ideal.absNorm (Ideal.span {π}) : ℝ) = ‖Algebra.norm ℚ (π : L)‖ := by
    rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, ← Algebra.coe_norm_int, ← Rat.norm_cast_real,
      Rat.cast_intCast, Real.norm_eq_abs, Int.cast_abs]
  rw [h3, hd]
  calc ‖Algebra.norm ℚ (π : L)‖ ≤ ‖σ (π : L)‖ * NumberField.house (π : L) ^ (Module.finrank ℚ L - 1) := h1
    _ ≤ NumberField.house (π : L) * NumberField.house (π : L) ^ (Module.finrank ℚ L - 1) :=
        mul_le_mul_of_nonneg_right h2 (pow_nonneg (NumberField.house_nonneg _) _)
    _ = NumberField.house (π : L) ^ Module.finrank ℚ L := by
        rw [← pow_succ']; congr 1; omega

structure IntegralBasisBounds2 (b : Module.Basis D ℤ (𝓞 L)) (c : ℝ) : Prop where
  one_le : 1 ≤ c
  card_le : (Fintype.card D : ℝ) ≤ c
  cover : ∀ 𝔞 : Ideal (𝓞 L), 𝔞 ≠ ⊥ → ∀ x : 𝓞 L, ∃ y : 𝓞 L, x - y ∈ 𝔞 ∧
    ∀ j, (|b.repr y j| : ℝ) ≤ c * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card D)
  hCoordBound9 : ∀ (a : 𝓞 L) j, (|b.repr a j| : ℝ) ≤ c * NumberField.house (a : L)
  houseBound3 : ∀ a : 𝓞 L, NumberField.house (a : L) ≤ c * ∑ j, (|b.repr a j| : ℝ)

namespace IntegralBasisBounds2
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (hb : IntegralBasisBounds2 b c)
include hb

theorem house_le_maxCoordAbs (a : 𝓞 L) : NumberField.house (a : L) ≤ c ^ 2 * maxCoordAbs b a := by
  have hc : 0 ≤ c := le_trans zero_le_one hb.one_le
  have hs : ∑ j, (|b.repr a j| : ℝ) ≤ Fintype.card D * (maxCoordAbs b a : ℝ) := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun j => (|b.repr a j| : ℝ)) (maxCoordAbs b a)
      (fun j _ => by simpa using abs_repr_le_maxCoordAbs2 b a j)
    simpa [nsmul_eq_mul] using this
  calc NumberField.house (a : L) ≤ c * ∑ j, (|b.repr a j| : ℝ) := hb.houseBound3 a
    _ ≤ c * (Fintype.card D * (maxCoordAbs b a : ℝ)) := by gcongr
    _ ≤ c * (c * (maxCoordAbs b a : ℝ)) := by gcongr; exact hb.card_le
    _ = c ^ 2 * maxCoordAbs b a := by ring

theorem maxCoordAbs_le_house (a : 𝓞 L) : (maxCoordAbs b a : ℝ) ≤ c * NumberField.house (a : L) := by
  have hc : 0 ≤ c := le_trans zero_le_one hb.one_le
  exact maxCoordAbs_le_of_repr_le b (mul_nonneg hc (NumberField.house_nonneg _)) (fun j => by
    simpa using hb.hCoordBound9 a j)

theorem maxCoordAbs_mul_le (a t : 𝓞 L) :
    (maxCoordAbs b (a * t) : ℝ) ≤ c ^ 3 * NumberField.house (a : L) * maxCoordAbs b t := by
  have hc : 0 ≤ c := le_trans zero_le_one hb.one_le
  calc (maxCoordAbs b (a * t) : ℝ) ≤ c * NumberField.house ((a * t : 𝓞 L) : L) := hb.maxCoordAbs_le_house _
    _ ≤ c * (NumberField.house (a : L) * NumberField.house (t : L)) := by
        gcongr; push_cast; exact NumberField.house_mul_le _ _
    _ ≤ c * (NumberField.house (a : L) * (c ^ 2 * maxCoordAbs b t)) := by
        gcongr
        · exact NumberField.house_nonneg _
        · exact hb.house_le_maxCoordAbs t
    _ = c ^ 3 * NumberField.house (a : L) * maxCoordAbs b t := by ring

theorem maxCoordAbs_le_of_mul_eq {π t z : 𝓞 L} {s : ℝ} (hπ : π ≠ 0)
    (hs : NumberField.house ((π : L)⁻¹) ≤ s) (h : π * t = z) :
    (maxCoordAbs b t : ℝ) ≤ c ^ 3 * s * maxCoordAbs b z := by
  have hc : 0 ≤ c := le_trans zero_le_one hb.one_le
  have hπ' : (π : L) ≠ 0 := by exact_mod_cast hπ
  have ht : (t : L) = (π : L)⁻¹ * (z : L) := by
    rw [← h]; push_cast; field_simp
  have hs0 : 0 ≤ s := le_trans (NumberField.house_nonneg _) hs
  calc (maxCoordAbs b t : ℝ) ≤ c * NumberField.house (t : L) := hb.maxCoordAbs_le_house t
    _ ≤ c * (s * (c ^ 2 * maxCoordAbs b z)) := by
        gcongr
        rw [ht]
        calc NumberField.house ((π : L)⁻¹ * (z : L)) ≤ NumberField.house ((π : L)⁻¹) * NumberField.house (z : L) :=
              NumberField.house_mul_le _ _
          _ ≤ s * (c ^ 2 * maxCoordAbs b z) :=
              mul_le_mul hs (hb.house_le_maxCoordAbs z) (NumberField.house_nonneg _) hs0
    _ = c ^ 3 * s * maxCoordAbs b z := by ring

theorem exists_measurable_rep {𝔞 : Ideal (𝓞 L)} (hNeBot4 : 𝔞 ≠ ⊥) :
    ∃ rep : 𝓞 L ⧸ 𝔞 → 𝓞 L, (∀ r, Ideal.Quotient.mk 𝔞 (rep r) = r) ∧
      ∀ r, (maxCoordAbs b (rep r) : ℝ) ≤ c * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card D) := by
  have hc : 0 ≤ c := le_trans zero_le_one hb.one_le
  have hr : ∀ r : 𝓞 L ⧸ 𝔞, ∃ y : 𝓞 L, Ideal.Quotient.mk 𝔞 y = r ∧
      (maxCoordAbs b y : ℝ) ≤ c * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card D) := by
    intro r
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨y, hxy, hy⟩ := hb.cover 𝔞 hNeBot4 x
    refine ⟨y, (Ideal.Quotient.eq.2 hxy).symm, ?_⟩
    exact maxCoordAbs_le_of_repr_le b (mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (fun j => by simpa using hy j)
  choose rep h1 h2 using hr
  exact ⟨rep, h1, h2⟩

end IntegralBasisBounds2
end NumberField

end ZeroEstimates.Field
