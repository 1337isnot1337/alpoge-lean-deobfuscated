/- Reading edition
Defines lift-difference residuals and decodable box-coset labels, proves coordinate box,
integer division, max-coordinate, and modular boundary-counting lemmas, and establishes a
quantitative grid-coset decoding estimate under basis and house bounds.
-/

module
public import P.ZeroEstimates.I.IdealCosetBoxCounting

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
open Classical
namespace ZeroEstimates.Field
namespace GridCosetCoding

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

def liftDiff (b : Module.Basis D ℤ (𝓞 L)) (π : 𝓞 L) {q modulus8 : ℕ} (x : ResidueVector D q) (y : ResidueVector D modulus8) : 𝓞 L :=
  lift2 b x - π * lift2 b y

def cellAndResidue (b : Module.Basis D ℤ (𝓞 L)) (π : 𝓞 L) (𝔫 : Ideal (𝓞 L)) (Ω : ℕ) {q modulus8 : ℕ} (x : ResidueVector D q)
    (y : ResidueVector D modulus8) : (D → ℤ) × (𝓞 L ⧸ 𝔫) :=
  (fun j => b.repr (liftDiff b π x y) j / Ω, Ideal.Quotient.mk 𝔫 (liftDiff b π x y))

def IsDecodableLabel (b : Module.Basis D ℤ (𝓞 L)) (π : 𝓞 L) (𝔫 : Ideal (𝓞 L)) (Ω modulus8 t : ℕ) {q : ℕ} (x : ResidueVector D q)
    (l : (D → ℤ) × (𝓞 L ⧸ 𝔫)) : Prop :=
  (∀ z : 𝓞 L, Ideal.Quotient.mk 𝔫 z = l.2 → lift2 b x - z ∈ Ideal.span {π}) ∧
    ∀ z w : 𝓞 L, (∀ j, (Ω : ℤ) * l.1 j - t ≤ b.repr z j ∧ b.repr z j < (Ω : ℤ) * l.1 j + Ω + t) →
      lift2 b x - z = π * w → ∀ j, 0 ≤ b.repr w j ∧ b.repr w j < modulus8

namespace CellDecoding

theorem mem_gridBox_iff {O : Type} [CommRing O] (b : Module.Basis D ℤ O) (v : D → ℤ) (Ω : ℕ) (z : O) :
    z ∈ coordBox b v Ω ↔ ∀ j, v j ≤ b.repr z j ∧ b.repr z j < v j + Ω := by
  unfold coordBox
  simp only [Finset.mem_map, Fintype.mem_piFinset, Finset.mem_Ico, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨f, hf, rfl⟩ j
    have h : b.repr (b.equivFun.symm f) j = f j := by
      rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    rw [h]
    exact hf j
  · intro h
    refine ⟨b.equivFun z, fun j => ?_, b.equivFun.symm_apply_apply z⟩
    rw [Module.Basis.equivFun_apply]
    exact h j

theorem ediv_eq_iff_bounds {r v Ω : ℤ} (hPos22 : 0 < Ω) : r / Ω = v ↔ Ω * v ≤ r ∧ r < Ω * v + Ω := by
  constructor
  · rintro rfl
    obtain ⟨h1, h2, h3⟩ := (Int.ediv_emod_unique (a := r) (q := r / Ω) (r := r % Ω) hPos22).mp ⟨rfl, rfl⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    have hr : r = (r - Ω * v) + v * Ω := by ring
    rw [hr, Int.add_mul_ediv_right _ _ hPos22.ne', Int.ediv_eq_zero_of_lt (by linarith) (by linarith), zero_add]

theorem abs_repr_le_maxCoordAbs {O : Type} [CommRing O] (b : Module.Basis D ℤ O) (u : O) (j : D) :
    |((b.repr u j : ℤ) : ℝ)| ≤ maxCoordAbs b u := by
  have h : (b.repr u j).natAbs ≤ maxCoordAbs b u :=
    Finset.le_sup (f := fun j => (b.repr u j).natAbs) (Finset.mem_univ j)
  rw [← Int.cast_abs, Int.abs_eq_natAbs]
  exact_mod_cast h

theorem maxCoordAbs_le_of_abs_repr_le {O : Type} [CommRing O] (b : Module.Basis D ℤ O) (u : O) (n : ℕ)
    (h : ∀ j, |b.repr u j| ≤ n) : maxCoordAbs b u ≤ n := by
  refine Finset.sup_le fun j _ => ?_
  have hj := h j
  rw [Int.abs_eq_natAbs] at hj
  exact_mod_cast hj

theorem integerLift_coordReduce_of_mem_range {O : Type} [CommRing O] (b : Module.Basis D ℤ O) {modulus8 : ℕ} [NeZero modulus8] (w : O)
    (h : ∀ j, 0 ≤ b.repr w j ∧ b.repr w j < modulus8) : lift2 b (coordReduce b modulus8 w) = w := by
  refine b.ext_elem fun j => ?_
  rw [repr_integerLift]
  simp only [coordReduce]
  rw [ZMod.val_intCast]
  exact Int.emod_eq_of_lt (h j).1 (h j).2

theorem card_filter_coord_mem {modulus8 : ℕ} [NeZero modulus8] (j : D) (S : Finset (ZMod modulus8)) :
    (Finset.univ.filter fun y : ResidueVector D modulus8 => y j ∈ S).card * modulus8 = S.card * modulus8 ^ Fintype.card D := by
  have e : (Finset.univ.filter fun y : ResidueVector D modulus8 => y j ∈ S) =
      Fintype.piFinset (Function.update (fun _ : D => (Finset.univ : Finset (ZMod modulus8))) j S) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h k
      rw [Function.update_apply]
      split_ifs with hk
      · subst hk
        exact h
      · exact Finset.mem_univ _
    · intro h
      simpa using h j
  have h2 : ∀ k, (Function.update (fun _ : D => (Finset.univ : Finset (ZMod modulus8))) j S k).card =
      if k = j then S.card else modulus8 := by
    intro k
    rw [Function.update_apply]
    split_ifs
    · rfl
    · rw [Finset.card_univ, ZMod.card]
  rw [e, Fintype.card_piFinset, Finset.prod_congr rfl (fun k _ => h2 k), Finset.prod_ite,
    Finset.prod_const, Finset.prod_const]
  have hf1 : (Finset.univ.filter fun k : D => k = j) = {j} := by
    ext k
    simp
  have hf2 : (Finset.univ.filter fun k : D => ¬ k = j).card = Fintype.card D - 1 := by
    rw [Finset.filter_not, hf1, Finset.card_sdiff_of_subset (by simp), Finset.card_univ, Finset.card_singleton]
  rw [hf1, hf2, Finset.card_singleton, pow_one]
  have hd : 0 < Fintype.card D := Fintype.card_pos_iff.mpr ⟨j⟩
  rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hd]

theorem card_boundary_zmod_le (modulus8 : ℕ) [NeZero modulus8] {r : ℝ} (hr : 0 ≤ r) :
    (((Finset.univ : Finset (ZMod modulus8)).filter fun k => (k.val : ℝ) < r ∨ (modulus8 : ℝ) - r ≤ k.val).card : ℝ) ≤
      2 * r + 2 := by
  obtain ⟨m, hm⟩ : ∃ m, m = ⌈r⌉₊ := ⟨_, rfl⟩
  have hm1 : (m : ℝ) < r + 1 := hm ▸ Nat.ceil_lt_add_one hr
  have hRLeM : r ≤ (m : ℝ) := hm ▸ Nat.le_ceil r
  have hsub : ((Finset.univ : Finset (ZMod modulus8)).filter
      fun k => (k.val : ℝ) < r ∨ (modulus8 : ℝ) - r ≤ k.val).image ZMod.val ⊆
      Finset.range m ∪ Finset.Ico (modulus8 - m) modulus8 := by
    intro n hn
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hn
    obtain ⟨k, hk, rfl⟩ := hn
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    have hkv := ZMod.val_lt k
    rcases hk with h | h
    · left
      have : (k.val : ℝ) < m := lt_of_lt_of_le h hRLeM
      exact_mod_cast this
    · right
      have h' : (modulus8 : ℝ) ≤ k.val + m := by linarith
      have h'' : modulus8 ≤ k.val + m := by exact_mod_cast h'
      omega
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (ZMod.val_injective modulus8)] at h1
  have h2 := Finset.card_union_le (Finset.range m) (Finset.Ico (modulus8 - m) modulus8)
  rw [Finset.card_range, Nat.card_Ico] at h2
  have h3 : ((Finset.univ : Finset (ZMod modulus8)).filter
      fun k => (k.val : ℝ) < r ∨ (modulus8 : ℝ) - r ≤ k.val).card ≤ 2 * m := by omega
  have h4 : (((Finset.univ : Finset (ZMod modulus8)).filter
      fun k => (k.val : ℝ) < r ∨ (modulus8 : ℝ) - r ≤ k.val).card : ℝ) ≤ 2 * m := by exact_mod_cast h3
  linarith

end CellDecoding

theorem grid_coset_coding_bound {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (hb : IntegralBasisBounds2 b c) {π : 𝓞 L} (hπ : π ≠ 0)
    {𝔫 : Ideal (𝓞 L)} (hIdealNeZero : 𝔫 ≠ ⊥) (hCongruence : 𝔫 ≤ Ideal.span {π}) {normRoot : ℝ}
    (hNormOne7 : (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ normRoot) (hOneLeDeg : 1 ≤ normRoot) {R : ℝ}
    (hR : NumberField.house (π : L) ≤ R) (hInvAux4 : NumberField.house ((π : L)⁻¹) ≤ R) {Ω t : ℕ}
    (ht : c * normRoot ≤ t) (hCard11 : 2 * t < Ω) {q modulus8 : ℕ} [NeZero modulus8] (x : ResidueVector D q) :
    let s : ℕ := ⌈((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫⌉₊
    let upperBound7 : ℝ := ((Ω : ℝ) + 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫
    1 ≤ s ∧ (s : ℝ) ≤ upperBound7 ∧
      (∀ l, IsDecodableLabel b π 𝔫 Ω modulus8 t x l →
        s ≤ (Finset.univ.filter fun y : ResidueVector D modulus8 => cellAndResidue b π 𝔫 Ω x y = l).card ∧
        (((Finset.univ.filter fun y : ResidueVector D modulus8 => cellAndResidue b π 𝔫 Ω x y = l).card : ℕ) : ℝ) ≤ upperBound7) ∧
      (((Finset.univ.filter fun y : ResidueVector D modulus8 =>
          ¬ IsDecodableLabel b π 𝔫 Ω modulus8 t x (cellAndResidue b π 𝔫 Ω x y)).card : ℕ) : ℝ) ≤
        2 * c ^ 4 * R * (Ω + t + 1) / modulus8 * (modulus8 : ℝ) ^ Fintype.card D := by
  intro s upperBound7
  have hc1 : 1 ≤ c := hb.one_le
  have hdc : (Fintype.card D : ℝ) ≤ c := hb.card_le
  haveI : Nonempty D := b.index_nonempty
  have hd : 0 < Fintype.card D := Fintype.card_pos
  have hdR : (0 : ℝ) < Fintype.card D := by exact_mod_cast hd
  have hNormNeZero : Ideal.absNorm 𝔫 ≠ 0 := fun h => hIdealNeZero (Ideal.absNorm_eq_zero_iff.mp h)
  have hN : (0 : ℝ) < Ideal.absNorm 𝔫 := by exact_mod_cast Nat.pos_of_ne_zero hNormNeZero
  have hPos22 : 0 < Ω := by omega
  have hOmegaPos2 : (0 : ℤ) < Ω := by exact_mod_cast hPos22
  have hTwiceTLtOmega : (2 : ℝ) * t < Ω := by exact_mod_cast hCard11
  have hTNonneg : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hAuxLeT : normRoot ≤ t := by nlinarith
  have hct : c * (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ t :=
    le_trans (mul_le_mul_of_nonneg_left hNormOne7 (by linarith)) ht
  have hR1 : 1 ≤ R := le_trans (NumberField.one_le_house_of_isIntegral
    (NumberField.RingOfIntegers.isIntegral_coe π)
    (fun h => hπ (NumberField.RingOfIntegers.coe_eq_zero_iff.mp h))) hR
  have hB0 : (0 : ℝ) ≤ (Ω : ℝ) - 2 * t := by linarith
  have hNormLe : (Ideal.absNorm 𝔫 : ℝ) ≤ (t : ℝ) ^ Fintype.card D := by
    have h0 : (0 : ℝ) ≤ (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card D) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    calc (Ideal.absNorm 𝔫 : ℝ)
        = ((Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card D)) ^ Fintype.card D := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), one_div,
            inv_mul_cancel₀ hdR.ne', Real.rpow_one]
      _ ≤ (t : ℝ) ^ Fintype.card D := pow_le_pow_left₀ h0 (by linarith) _
  have hAB : (t : ℝ) ^ Fintype.card D + ((Ω : ℝ) - 2 * t) ^ Fintype.card D ≤
      ((Ω : ℝ) + 2 * t) ^ Fintype.card D := by
    obtain ⟨k, hk⟩ : ∃ k, Fintype.card D = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hd).symm⟩
    rw [hk, pow_succ, pow_succ, pow_succ]
    have p1 : ((Ω : ℝ) - 2 * t) ^ k ≤ ((Ω : ℝ) + 2 * t) ^ k := pow_le_pow_left₀ hB0 (by linarith) k
    have p2 : (t : ℝ) ^ k ≤ ((Ω : ℝ) + 2 * t) ^ k := pow_le_pow_left₀ hTNonneg (by linarith) k
    have hPowNonneg : 0 ≤ ((Ω : ℝ) + 2 * t) ^ k := by positivity
    have hMulLe := mul_le_mul_of_nonneg_right p2 hTNonneg
    have hMulLeB := mul_le_mul_of_nonneg_right p1 hB0
    have hPowMulLe : ((Ω : ℝ) + 2 * t) ^ k * ((t : ℝ) + ((Ω : ℝ) - 2 * t)) ≤
        ((Ω : ℝ) + 2 * t) ^ k * ((Ω : ℝ) + 2 * t) := mul_le_mul_of_nonneg_left (by linarith) hPowNonneg
    nlinarith
  have hs1 : 1 ≤ s := Nat.ceil_pos.mpr (div_pos (pow_pos (by linarith) _) hN)
  have hsa : (s : ℝ) ≤ upperBound7 := by
    have hSLtInnerVolumeAddOne : (s : ℝ) < ((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫 + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (pow_nonneg hB0 _) hN.le)
    have h2 : ((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫 + 1 ≤ upperBound7 := by
      rw [div_add_one hN.ne']
      exact div_le_div_of_nonneg_right (by linarith) hN.le
    linarith
  refine ⟨hs1, hsa, ?_, ?_⟩
  · rintro ⟨v, a⟩ hl
    unfold IsDecodableLabel at hl
    dsimp only at hl
    obtain ⟨hg1, hg2⟩ := hl
    obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective a
    have key : (Finset.univ.filter fun y : ResidueVector D modulus8 => cellAndResidue b π 𝔫 Ω x y = (v, a)).card =
        ((coordBox b (fun j => (Ω : ℤ) * v j) Ω).filter fun z => z - a' ∈ 𝔫).card := by
      refine Finset.card_nbij (fun y => liftDiff b π x y) ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        simp only [cellAndResidue, Prod.mk.injEq] at hy
        obtain ⟨h1, h2⟩ := hy
        refine ⟨(CellDecoding.mem_gridBox_iff b _ Ω _).mpr fun j => ?_, ?_⟩
        · have h3 := congrFun h1 j
          exact (CellDecoding.ediv_eq_iff_bounds hOmegaPos2).mp h3
        · exact Ideal.Quotient.eq.mp (h2.trans ha'.symm)
      · intro leftPoint _ y2 _ h
        simp only [liftDiff] at h
        have h' : π * lift2 b leftPoint = π * lift2 b y2 := by linear_combination -h
        exact integerLift_injective b (mul_left_cancel₀ hπ h')
      · intro z hz
        have hz' := Finset.mem_filter.mp (Finset.mem_coe.mp hz)
        have hZMem := (CellDecoding.mem_gridBox_iff b _ Ω z).mp hz'.1
        beta_reduce at hZMem
        have hQuotZEqA : Ideal.Quotient.mk 𝔫 z = a := (Ideal.Quotient.eq.mpr hz'.2).trans ha'
        obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp (hg1 z hQuotZEqA)
        have hw' : lift2 b x - z = π * w := by rw [← hw]; ring
        have hwb := hg2 z w (fun j => ⟨by linarith [(hZMem j).1], by linarith [(hZMem j).2]⟩) hw'
        have hEvalEqZ : liftDiff b π x (coordReduce b modulus8 w) = z := by
          rw [liftDiff, CellDecoding.integerLift_coordReduce_of_mem_range b w hwb]
          linear_combination hw'
        refine ⟨coordReduce b modulus8 w, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩), hEvalEqZ⟩
        simp only [cellAndResidue, hEvalEqZ]
        refine Prod.ext (funext fun j => (CellDecoding.ediv_eq_iff_bounds hOmegaPos2).mpr (hZMem j)) hQuotZEqA
    rw [key]
    have hScaledCoord := hb.coset_card_mul_absNorm_le hIdealNeZero a' (fun j => (Ω : ℤ) * v j) Ω t hct
    have hlo := hb.le_coset_card_mul_absNorm hIdealNeZero a' (fun j => (Ω : ℤ) * v j) Ω t hct hCard11.le
    exact ⟨Nat.ceil_le.mpr ((div_le_iff₀ hN).mpr hlo), (le_div_iff₀ hN).mpr hScaledCoord⟩
  · obtain ⟨r, hr⟩ : ∃ r : ℝ, r = c ^ 3 * R * (Ω + t) := ⟨_, rfl⟩
    have hOneLeCubeMulR : 1 ≤ c ^ 3 * R := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc1) hR1
    have hr0 : 0 ≤ r := by rw [hr]; positivity
    obtain ⟨badResidues, hBadResiduesDef⟩ : ∃ badResidues : Finset (ZMod modulus8), badResidues = (Finset.univ : Finset (ZMod modulus8)).filter
        fun k => (k.val : ℝ) < r ∨ (modulus8 : ℝ) - r ≤ k.val := ⟨_, rfl⟩
    have hBadCoordExists : ∀ y : ResidueVector D modulus8, ¬ IsDecodableLabel b π 𝔫 Ω modulus8 t x (cellAndResidue b π 𝔫 Ω x y) → ∃ j, y j ∈ badResidues := by
      intro y hy
      by_contra hno
      push_neg at hno
      apply hy
      unfold IsDecodableLabel
      refine ⟨fun z hz => ?_, fun z w hz hw j => ?_⟩
      · simp only [cellAndResidue] at hz
        have h2 := hCongruence (Ideal.Quotient.eq.mp hz)
        have e : lift2 b x - z = π * lift2 b y - (z - liftDiff b π x y) := by simp only [liftDiff]; ring
        rw [e]
        exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self π)) h2
      · simp only [cellAndResidue] at hz
        have hmul : π * (w - lift2 b y) = liftDiff b π x y - z := by
          simp only [liftDiff]
          linear_combination -hw
        have hMulBound := hb.maxCoordAbs_le_of_mul_eq hπ hInvAux4 hmul
        have hDiffNormLe : maxCoordAbs b (liftDiff b π x y - z) ≤ Ω + t := by
          refine CellDecoding.maxCoordAbs_le_of_abs_repr_le b _ _ fun k => ?_
          have hReprCoord := (CellDecoding.ediv_eq_iff_bounds hOmegaPos2 (r := b.repr (liftDiff b π x y) k)).mp rfl
          have hZCoord := hz k
          rw [map_sub, Finsupp.sub_apply, abs_le]
          push_cast
          constructor <;> linarith [hReprCoord.1, hReprCoord.2, hZCoord.1, hZCoord.2]
        have hDiffNormRealLe : (maxCoordAbs b (liftDiff b π x y - z) : ℝ) ≤ Ω + t := by exact_mod_cast hDiffNormLe
        have hResidualNormLe : (maxCoordAbs b (w - lift2 b y) : ℝ) ≤ r := by
          rw [hr]
          calc (maxCoordAbs b (w - lift2 b y) : ℝ) ≤ c ^ 3 * R * maxCoordAbs b (liftDiff b π x y - z) := hMulBound
            _ ≤ c ^ 3 * R * (Ω + t) := mul_le_mul_of_nonneg_left hDiffNormRealLe (by positivity)
        have hj := (CellDecoding.abs_repr_le_maxCoordAbs b (w - lift2 b y) j).trans hResidualNormLe
        rw [map_sub, Finsupp.sub_apply, repr_integerLift] at hj
        push_cast at hj
        rw [abs_le] at hj
        have hnj := hno j
        rw [hBadResiduesDef, Finset.mem_filter] at hnj
        simp only [Finset.mem_univ, true_and, not_or, not_lt, not_le] at hnj
        constructor
        · have h0 : (0 : ℝ) ≤ (b.repr w j : ℝ) := by linarith [hj.1, hnj.1]
          exact_mod_cast h0
        · have h0 : (b.repr w j : ℝ) < (modulus8 : ℝ) := by linarith [hj.2, hnj.2]
          exact_mod_cast h0
    have hsub : (Finset.univ.filter fun y : ResidueVector D modulus8 =>
        ¬ IsDecodableLabel b π 𝔫 Ω modulus8 t x (cellAndResidue b π 𝔫 Ω x y)) ⊆
        Finset.univ.biUnion fun j => Finset.univ.filter fun y : ResidueVector D modulus8 => y j ∈ badResidues := by
      intro y hy
      obtain ⟨j, hj⟩ := hBadCoordExists y (Finset.mem_filter.mp hy).2
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hLowerPos : (0 : ℝ) < modulus8 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne modulus8)
    have hcol : ∀ j, ((Finset.univ.filter fun y : ResidueVector D modulus8 => y j ∈ badResidues).card : ℝ) =
        badResidues.card * (modulus8 : ℝ) ^ Fintype.card D / modulus8 := by
      intro j
      rw [eq_div_iff hLowerPos.ne']
      exact_mod_cast CellDecoding.card_filter_coord_mem j badResidues
    have hSc : (badResidues.card : ℝ) ≤ 2 * r + 2 := by
      rw [hBadResiduesDef]
      exact CellDecoding.card_boundary_zmod_le modulus8 hr0
    have hsum : (((Finset.univ.filter fun y : ResidueVector D modulus8 =>
        ¬ IsDecodableLabel b π 𝔫 Ω modulus8 t x (cellAndResidue b π 𝔫 Ω x y)).card : ℕ) : ℝ) ≤
        Fintype.card D * (badResidues.card * (modulus8 : ℝ) ^ Fintype.card D / modulus8) := by
      calc (((Finset.univ.filter fun y : ResidueVector D modulus8 =>
            ¬ IsDecodableLabel b π 𝔫 Ω modulus8 t x (cellAndResidue b π 𝔫 Ω x y)).card : ℕ) : ℝ)
          ≤ ((∑ j, (Finset.univ.filter fun y : ResidueVector D modulus8 => y j ∈ badResidues).card : ℕ) : ℝ) := by
            exact_mod_cast hcard
        _ = ∑ j : D, (badResidues.card * (modulus8 : ℝ) ^ Fintype.card D / modulus8) := by
            push_cast
            exact Finset.sum_congr rfl fun j _ => hcol j
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hX : 0 ≤ (modulus8 : ℝ) ^ Fintype.card D / modulus8 := by positivity
    have hCLePowMulR : c ≤ c ^ 4 * R := by
      calc c = c * 1 := (mul_one c).symm
        _ ≤ c * (c ^ 3 * R) := mul_le_mul_of_nonneg_left hOneLeCubeMulR (by linarith)
        _ = c ^ 4 * R := by ring
    have hK : (Fintype.card D : ℝ) * badResidues.card ≤ 2 * c ^ 4 * R * (Ω + t + 1) := by
      have h1 : (Fintype.card D : ℝ) * badResidues.card ≤ c * (2 * r + 2) :=
        mul_le_mul hdc hSc (Nat.cast_nonneg _) (by linarith)
      have h2 : c * (2 * r + 2) = 2 * c ^ 4 * R * (Ω + t) + 2 * c := by rw [hr]; ring
      nlinarith
    calc (((Finset.univ.filter fun y : ResidueVector D modulus8 =>
          ¬ IsDecodableLabel b π 𝔫 Ω modulus8 t x (cellAndResidue b π 𝔫 Ω x y)).card : ℕ) : ℝ)
        ≤ Fintype.card D * (badResidues.card * (modulus8 : ℝ) ^ Fintype.card D / modulus8) := hsum
      _ = (Fintype.card D * badResidues.card) * ((modulus8 : ℝ) ^ Fintype.card D / modulus8) := by ring
      _ ≤ (2 * c ^ 4 * R * (Ω + t + 1)) * ((modulus8 : ℝ) ^ Fintype.card D / modulus8) :=
          mul_le_mul_of_nonneg_right hK hX
      _ = 2 * c ^ 4 * R * (Ω + t + 1) / modulus8 * (modulus8 : ℝ) ^ Fintype.card D := by ring

end GridCosetCoding
end ZeroEstimates.Field
