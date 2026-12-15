/- Reading edition
Studies matrices g in SL2(𝔽ₚ) commuting or anticommuting with a traceless J having
eigenvalues ±c, showing they are determined by one nonzero vector image and number at most
2p.
-/

module
public import P.Consequences.S.SplitCartanThetaAndHeightCriteria

@[expose] public section

namespace ArithmeticResults.ThetaTensorEstimates

open Real UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

def detVecMulVec (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (v : Fin 2 → ZMod p) : ZMod p :=
  v 0 * (J *ᵥ v) 1 - v 1 * (J *ᵥ v) 0

theorem lower_left_ne_zero_of_opposite_eigenvalues (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {a b : Fin 2 → ZMod p}
    {c : ZMod p} (hc : c ≠ 0) (haJ : a ᵥ* J = c • a) (hBNegEigen : b ᵥ* J = -c • b) (ha0 : a 0 ≠ 0)
    (hBNonzero2 : b 0 ≠ 0) : J 1 0 ≠ 0 := by
  intro hEntry18
  have hRowFirst := congrFun haJ 0
  have hRowZero := congrFun hBNegEigen 0
  simp only [vecMul, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, hEntry18, mul_zero,
    add_zero] at hRowFirst hRowZero
  have h1 : J 0 0 = c := by
    have : a 0 * (J 0 0 - c) = 0 := by linear_combination hRowFirst
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left ha0)
  have h2 : J 0 0 = -c := by
    have : b 0 * (J 0 0 + c) = 0 := by linear_combination hRowZero
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_left hBNonzero2)
  have h2p : (2 : ZMod p) ≠ 0 := by
    have : ((2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have := Nat.le_of_dvd (by norm_num) hd
      omega
    exact_mod_cast this
  have : 2 * c = 0 := by linear_combination h2 - h1
  exact hc ((mul_eq_zero.1 this).resolve_left h2p)

theorem trace_zero_and_det_neg_sq (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {a b : Fin 2 → ZMod p}
    {c : ZMod p} (hc : c ≠ 0) (haJ : a ᵥ* J = c • a) (hBNegEigen : b ᵥ* J = -c • b) (ha0 : a 0 ≠ 0)
    (hBNonzero2 : b 0 ≠ 0) : J 1 1 = -J 0 0 ∧ J 0 0 * J 1 1 - J 0 1 * J 1 0 = -c ^ 2 := by
  have hRowFirst := congrFun haJ 0
  have E2 := congrFun haJ 1
  have hRowZero := congrFun hBNegEigen 0
  have hRowOne := congrFun hBNegEigen 1
  simp only [vecMul, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at hRowFirst E2 hRowZero hRowOne
  have hDetSub : (J 0 0 - c) * (J 1 1 - c) - J 0 1 * J 1 0 = 0 := by
    have : a 0 * ((J 0 0 - c) * (J 1 1 - c) - J 0 1 * J 1 0) = 0 := by
      linear_combination (J 1 1 - c) * hRowFirst - J 1 0 * E2
    exact (mul_eq_zero.1 this).resolve_left ha0
  have hDetAdd : (J 0 0 + c) * (J 1 1 + c) - J 0 1 * J 1 0 = 0 := by
    have : b 0 * ((J 0 0 + c) * (J 1 1 + c) - J 0 1 * J 1 0) = 0 := by
      linear_combination (J 1 1 + c) * hRowZero - J 1 0 * hRowOne
    exact (mul_eq_zero.1 this).resolve_left hBNonzero2
  have h2p : (2 : ZMod p) ≠ 0 := by
    have : ((2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have := Nat.le_of_dvd (by norm_num) hd
      omega
    exact_mod_cast this
  have hTrace15 : J 0 0 + J 1 1 = 0 := by
    have : (2 * c) * (J 0 0 + J 1 1) = 0 := by linear_combination hDetAdd - hDetSub
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero h2p hc)
  refine ⟨by linear_combination hTrace15, ?_⟩
  linear_combination hDetSub + c * hTrace15

theorem sl2_preserves_det_pairing (g : SL(2, ZMod p)) (v w : Fin 2 → ZMod p) :
    (g.1 *ᵥ v) 0 * (g.1 *ᵥ w) 1 - (g.1 *ᵥ v) 1 * (g.1 *ᵥ w) 0 = v 0 * w 1 - v 1 * w 0 := by
  have hDetEq37 : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    have := g.2
    rwa [det_fin_two] at this
  simp only [mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination (v 0 * w 1 - v 1 * w 0) * hDetEq37

theorem detVectorAndImage_normalizer_sign {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (hg : g ∈ cartanNormalizer J) (v : Fin 2 → ZMod p) :
    detVecMulVec J (g.1 *ᵥ v) = detVecMulVec J v ∨ detVecMulVec J (g.1 *ᵥ v) = -detVecMulVec J v := by
  simp only [cartanNormalizer, Finset.mem_filter, Finset.mem_univ, true_and] at hg
  rcases hg with h | h
  · left
    have hIndexJ : J *ᵥ (g.1 *ᵥ v) = g.1 *ᵥ (J *ᵥ v) := by rw [mulVec_mulVec, mulVec_mulVec, h]
    unfold detVecMulVec
    rw [hIndexJ, sl2_preserves_det_pairing]
  · right
    have h' : J * g.1 = -(g.1 * J) := by rw [h, neg_neg]
    have hIndexJ : J *ᵥ (g.1 *ᵥ v) = -(g.1 *ᵥ (J *ᵥ v)) := by
      rw [mulVec_mulVec, mulVec_mulVec, h', neg_mulVec]
    unfold detVecMulVec
    rw [hIndexJ]
    have := sl2_preserves_det_pairing g v (J *ᵥ v)
    simp only [Pi.neg_apply]
    linear_combination -this

theorem upper_triangular_normalizer_shape (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {a b : Fin 2 → ZMod p} {c : ZMod p} (hc : c ≠ 0) (haJ : a ᵥ* J = c • a)
    (hBNegEigen : b ᵥ* J = -c • b) (ha0 : a 0 ≠ 0) (hBNonzero2 : b 0 ≠ 0) {g : SL(2, ZMod p)}
    (hg : g ∈ cartanNormalizer J) (hEntry18 : g 1 0 = 0) (h1 : g ≠ 1) (h2 : g ≠ -1) :
    g 1 1 = -g 0 0 ∧ g 0 1 * J 1 0 = -2 * J 0 0 * g 0 0 ∧ g 0 0 ^ 2 = -1 := by
  have hWeightNe3 := lower_left_ne_zero_of_opposite_eigenvalues hp hc haJ hBNegEigen ha0 hBNonzero2
  have hDetEq37 : g.1 0 0 * g.1 1 1 = 1 := by
    have := g.2
    rw [det_fin_two, hEntry18, mul_zero, sub_zero] at this
    exact this
  simp only [cartanNormalizer, Finset.mem_filter, Finset.mem_univ, true_and] at hg
  rcases hg with h | h
  · exfalso
    have hBottomLeft3 := congrFun (congrFun h 1) 0
    have hTopLeft := congrFun (congrFun h 0) 0
    simp only [mul_apply, Fin.sum_univ_two, hEntry18, zero_mul, mul_zero, zero_add, add_zero] at hBottomLeft3 hTopLeft
    have hd : g.1 1 1 = g.1 0 0 := by
      have : J 1 0 * (g.1 1 1 - g.1 0 0) = 0 := by linear_combination hBottomLeft3
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hWeightNe3)
    have hb : g.1 0 1 = 0 := by
      have : J 1 0 * g.1 0 1 = 0 := by linear_combination hTopLeft
      exact (mul_eq_zero.1 this).resolve_left hWeightNe3
    rw [hd] at hDetEq37
    have hsq : (g.1 0 0 - 1) * (g.1 0 0 + 1) = 0 := by linear_combination hDetEq37
    rcases mul_eq_zero.1 hsq with hx | hx
    · apply h1
      have hx' : g.1 0 0 = 1 := sub_eq_zero.1 hx
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hx', hb, hEntry18, hd]
    · apply h2
      have hx' : g.1 0 0 = -1 := eq_neg_of_add_eq_zero_left hx
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hx', hb, hEntry18, hd]
  · have hBottomLeft3 := congrFun (congrFun h 1) 0
    have hTopLeft := congrFun (congrFun h 0) 0
    simp only [Matrix.neg_apply, mul_apply, Fin.sum_univ_two, hEntry18, zero_mul, mul_zero, zero_add,
      add_zero] at hBottomLeft3 hTopLeft
    have hd : g.1 1 1 = -g.1 0 0 := by
      have : J 1 0 * (g.1 1 1 + g.1 0 0) = 0 := by linear_combination hBottomLeft3
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_left hWeightNe3)
    refine ⟨hd, by linear_combination hTopLeft, ?_⟩
    rw [hd] at hDetEq37
    linear_combination -hDetEq37

theorem upper_triangular_sq_neg_one (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {a b : Fin 2 → ZMod p} {c : ZMod p} (hc : c ≠ 0) (haJ : a ᵥ* J = c • a)
    (hBNegEigen : b ᵥ* J = -c • b) (ha0 : a 0 ≠ 0) (hBNonzero2 : b 0 ≠ 0) {g : SL(2, ZMod p)}
    (hg : g ∈ cartanNormalizer J) (hEntry18 : g 1 0 = 0) (h1 : g ≠ 1) (h2 : g ≠ -1) :
    g 0 0 ^ 2 = -1 :=
  (upper_triangular_normalizer_shape hp hc haJ hBNegEigen ha0 hBNonzero2 hg hEntry18 h1 h2).2.2

theorem card_sqrt_neg_one_le_two :
    (Finset.univ.filter fun x : ZMod p => x ^ 2 = -1).card ≤ 2 := by
  by_cases hNonzero : (Finset.univ.filter fun x : ZMod p => x ^ 2 = -1).Nonempty
  · obtain ⟨r, hr⟩ := hNonzero
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    calc (Finset.univ.filter fun x : ZMod p => x ^ 2 = -1).card ≤ ({r, -r} : Finset (ZMod p)).card := by
          refine Finset.card_le_card fun x hx => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have : (x - r) * (x + r) = 0 := by linear_combination hx - hr
          rcases mul_eq_zero.1 this with h | h
          · simp [sub_eq_zero.1 h]
          · simp [eq_neg_of_add_eq_zero_left h]
      _ ≤ 2 := Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.1 hNonzero]
    simp

theorem card_upper_triangular_nontrivial_le_two (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {a b : Fin 2 → ZMod p} {c : ZMod p} (hc : c ≠ 0) (haJ : a ᵥ* J = c • a)
    (hBNegEigen : b ᵥ* J = -c • b) (ha0 : a 0 ≠ 0) (hBNonzero2 : b 0 ≠ 0) :
    ((cartanNormalizer J).filter fun g => g 1 0 = 0 ∧ g ≠ 1 ∧ g ≠ -1).card ≤ 2 := by
  have hWeightNe3 := lower_left_ne_zero_of_opposite_eigenvalues hp hc haJ hBNegEigen ha0 hBNonzero2
  refine le_trans (Finset.card_le_card_of_injOn (fun g : SL(2, ZMod p) => g 0 0) ?_ ?_)
    card_sqrt_neg_one_le_two
  · intro g hg
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hg
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    exact upper_triangular_sq_neg_one hp hc haJ hBNegEigen ha0 hBNonzero2 hg.1 hg.2.1 hg.2.2.1 hg.2.2.2
  · intro g hg g' hg' hgg
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hg hg'
    simp only at hgg
    obtain ⟨d1, c1, -⟩ := upper_triangular_normalizer_shape hp hc haJ hBNegEigen ha0 hBNonzero2 hg.1 hg.2.1 hg.2.2.1 hg.2.2.2
    obtain ⟨d2, c2, -⟩ :=
      upper_triangular_normalizer_shape hp hc haJ hBNegEigen ha0 hBNonzero2 hg'.1 hg'.2.1 hg'.2.2.1 hg'.2.2.2
    have hEntry01 : g.1 0 1 = g'.1 0 1 := by
      have : J 1 0 * (g.1 0 1 - g'.1 0 1) = 0 := by linear_combination c1 - c2 - 2 * J 0 0 * hgg
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hWeightNe3)
    ext i j
    fin_cases i <;> fin_cases j
    · exact hgg
    · exact hEntry01
    · simp [hg.2.1, hg'.2.1]
    · simp only [Fin.mk_one, Fin.isValue]
      rw [d1, d2, hgg]



theorem two_ne_zero_zmod3 (hp : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  omega

theorem trace_eq_two_of_fixed_vector {h : SL(2, ZMod p)} {v : Fin 2 → ZMod p} (hWitness : v ≠ 0)
    (hfix : h.1 *ᵥ v = v) : h 0 0 + h 1 1 = 2 := by
  have h0 : (h.1 - 1) *ᵥ v = 0 := by rw [sub_mulVec, one_mulVec, hfix, sub_self]
  have hDetEq37 : (h.1 - 1).det = 0 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hWitness, h0⟩
  have hDetOne18 : h.1.det = 1 := h.2
  rw [det_fin_two] at hDetEq37 hDetOne18
  simp only [Matrix.sub_apply, one_apply_eq, one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    one_apply_ne (by decide : (1 : Fin 2) ≠ 0), sub_zero] at hDetEq37
  linear_combination hDetOne18 - hDetEq37

theorem eq_one_of_fixed_nonzero_vector (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {c : ZMod p}
    (hc : c ≠ 0) (hl : J 1 0 ≠ 0) (hTrace15 : J 1 1 = -J 0 0)
    (hDetEq37 : J 0 0 * J 1 1 - J 0 1 * J 1 0 = -c ^ 2) {h : SL(2, ZMod p)}
    (hh : h.1 * J = J * h.1 ∨ h.1 * J = -(J * h.1)) {v : Fin 2 → ZMod p} (hWitness : v ≠ 0)
    (hfix : h.1 *ᵥ v = v) : h = 1 := by
  have htwo := trace_eq_two_of_fixed_vector hWitness hfix
  have h2 := two_ne_zero_zmod3 hp
  have hDetOne18 : h 0 0 * h 1 1 - h 0 1 * h 1 0 = 1 := by
    have hd : h.1.det = 1 := h.2
    rwa [det_fin_two] at hd
  have hC : J 0 0 ^ 2 + J 0 1 * J 1 0 = c ^ 2 := by
    rw [hTrace15] at hDetEq37
    linear_combination -hDetEq37
  rcases hh with hh | hh
  · have hTopLeft := congrFun (congrFun hh 0) 0
    have hBottomLeft3 := congrFun (congrFun hh 1) 0
    simp only [mul_apply, Fin.sum_univ_two] at hTopLeft hBottomLeft3
    have h1 : h 0 1 * J 1 0 = J 0 1 * h 1 0 := by linear_combination hTopLeft
    have h3 : J 1 0 * (h 0 0 - h 1 1) = 2 * J 0 0 * h 1 0 := by
      rw [hTrace15] at hBottomLeft3
      linear_combination -hBottomLeft3
    have hz : 4 * c ^ 2 * h 1 0 ^ 2 = 0 := by
      linear_combination (-4 * h 1 0 ^ 2) * hC -
        (2 * J 0 0 * h 1 0 + J 1 0 * (h 0 0 - h 1 1)) * h3 - 4 * J 1 0 * h 1 0 * h1 +
        J 1 0 ^ 2 * (h 0 0 + h 1 1 + 2) * htwo - 4 * J 1 0 ^ 2 * hDetOne18
    have h4 : (4 : ZMod p) ≠ 0 := by
      have : (4 : ZMod p) = 2 * 2 := by norm_num
      rw [this]
      exact mul_ne_zero h2 h2
    have hz' : h 1 0 = 0 := by
      rcases mul_eq_zero.1 hz with h' | h'
      · rcases mul_eq_zero.1 h' with h'' | h''
        · exact absurd h'' h4
        · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h'') hc
      · exact pow_eq_zero_iff two_ne_zero |>.1 h'
    have hy : h 0 1 = 0 := by
      rw [hz', mul_zero] at h1
      exact (mul_eq_zero.1 h1).resolve_right hl
    have hxw : h 0 0 = h 1 1 := by
      rw [hz', mul_zero] at h3
      have := (mul_eq_zero.1 h3).resolve_left hl
      linear_combination this
    have hx : h 0 0 = 1 := by
      have : 2 * (h 0 0 - 1) = 0 := by linear_combination htwo + hxw
      have := (mul_eq_zero.1 this).resolve_left h2
      linear_combination this
    ext i j
    fin_cases i <;> fin_cases j
    · simpa using hx
    · simpa using hy
    · simpa using hz'
    · simpa [← hxw] using hx
  · have hBottomLeft3 := congrFun (congrFun hh 1) 0
    simp only [mul_apply, Fin.sum_univ_two, Matrix.neg_apply] at hBottomLeft3
    rw [hTrace15] at hBottomLeft3
    have hs : J 1 0 * (h 0 0 + h 1 1) = 0 := by linear_combination hBottomLeft3
    have := (mul_eq_zero.1 hs).resolve_left hl
    rw [htwo] at this
    exact absurd this h2

theorem inv_semi_commutes {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)} {s : ZMod p}
    (hs : s * s = 1) (e : g.1 * J = s • (J * g.1)) : (g⁻¹).1 * J = s • (J * (g⁻¹).1) := by
  have hl : (g⁻¹).1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
  have hr : g.1 * (g⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel g)
  have e' : J * g.1 = s • (g.1 * J) := by
    rw [e, smul_smul, hs, one_smul]
  calc (g⁻¹).1 * J = (g⁻¹).1 * (J * g.1) * (g⁻¹).1 := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hr, Matrix.mul_one]
    _ = s • ((g⁻¹).1 * g.1 * J * (g⁻¹).1) := by
        rw [e', Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc (g⁻¹).1 g.1 J]
    _ = s • (J * (g⁻¹).1) := by rw [hl, Matrix.one_mul]

theorem exists_sign_semi_commutes {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (hg : g ∈ cartanNormalizer J) : ∃ s : ZMod p, s * s = 1 ∧ (s = 1 ∨ s = -1) ∧
      g.1 * J = s • (J * g.1) := by
  simp only [cartanNormalizer, Finset.mem_filter, Finset.mem_univ, true_and] at hg
  rcases hg with h | h
  · exact ⟨1, by ring, Or.inl rfl, by rw [h, one_smul]⟩
  · exact ⟨-1, by ring, Or.inr rfl, by rw [h, neg_one_smul]⟩

theorem cartan_normalizer_eq_of_mul_vec_eq (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {a b : Fin 2 → ZMod p} {c : ZMod p} (hc : c ≠ 0) (haJ : a ᵥ* J = c • a)
    (hBNegEigen : b ᵥ* J = -c • b) (ha0 : a 0 ≠ 0) (hBNonzero2 : b 0 ≠ 0) {v : Fin 2 → ZMod p} (hWitness : v ≠ 0)
    {g g' : SL(2, ZMod p)} (hg : g ∈ cartanNormalizer J) (hg' : g' ∈ cartanNormalizer J)
    (e : g.1 *ᵥ v = g'.1 *ᵥ v) : g = g' := by
  have hl := lower_left_ne_zero_of_opposite_eigenvalues hp hc haJ hBNegEigen ha0 hBNonzero2
  obtain ⟨hTrace15, hDetEq37⟩ := trace_zero_and_det_neg_sq hp hc haJ hBNegEigen ha0 hBNonzero2
  obtain ⟨s, hss, hs1, hs⟩ := exists_sign_semi_commutes hg
  obtain ⟨s', hss', hsSign, hs'⟩ := exists_sign_semi_commutes hg'
  have hi := inv_semi_commutes hss' hs'
  have hm : (g'⁻¹ * g).1 = (g'⁻¹).1 * g.1 := rfl
  have hCommSign : (g'⁻¹ * g).1 * J = (s * s') • (J * (g'⁻¹ * g).1) := by
    rw [hm, Matrix.mul_assoc, hs, Matrix.mul_smul, ← Matrix.mul_assoc, hi,
      Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
  have hCommOrAnti : (g'⁻¹ * g).1 * J = J * (g'⁻¹ * g).1 ∨ (g'⁻¹ * g).1 * J = -(J * (g'⁻¹ * g).1) := by
    rcases hs1 with rfl | rfl <;> rcases hsSign with rfl | rfl
    · left; simpa using hCommSign
    · right; simpa using hCommSign
    · right; simpa using hCommSign
    · left; simpa using hCommSign
  have hfix : (g'⁻¹ * g).1 *ᵥ v = v := by
    have hInvMul : (g'⁻¹).1 * g'.1 = 1 := congrArg Subtype.val (inv_mul_cancel g')
    rw [hm, ← mulVec_mulVec, e, mulVec_mulVec, hInvMul, one_mulVec]
  have h1 := eq_one_of_fixed_nonzero_vector hp hc hl hTrace15 hDetEq37 hCommOrAnti hWitness hfix
  exact (inv_mul_eq_one.1 h1).symm

theorem card_cartan_normalizer_fiber_le_two (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {a b : Fin 2 → ZMod p} {c : ZMod p} (hc : c ≠ 0) (haJ : a ᵥ* J = c • a)
    (hBNegEigen : b ᵥ* J = -c • b) (ha0 : a 0 ≠ 0) (hBNonzero2 : b 0 ≠ 0) {v : Fin 2 → ZMod p} (hWitness : v ≠ 0)
    (w : Fin 2 → ZMod p) : ((cartanNormalizer J).filter fun g => g.1 *ᵥ v = w).card ≤ 2 := by
  refine (Finset.card_le_one.2 fun g hg g' hg' => ?_).trans (by norm_num)
  simp only [Finset.mem_filter] at hg hg'
  exact cartan_normalizer_eq_of_mul_vec_eq hp hc haJ hBNegEigen ha0 hBNonzero2 hWitness hg.1 hg'.1 (hg.2.trans hg'.2.symm)

theorem card_normalizer_le_two_mul (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {a b : Fin 2 → ZMod p} {c : ZMod p} (hc : c ≠ 0) (haJ : a ᵥ* J = c • a)
    (hBNegEigen : b ᵥ* J = -c • b) (ha0 : a 0 ≠ 0) (hBNonzero2 : b 0 ≠ 0) :
    (cartanNormalizer J).card ≤ 2 * p := by
  have hl := lower_left_ne_zero_of_opposite_eigenvalues hp hc haJ hBNegEigen ha0 hBNonzero2
  obtain ⟨hTrace15, hDetEq37⟩ := trace_zero_and_det_neg_sq hp hc haJ hBNegEigen ha0 hBNonzero2
  set α : Fin 2 → ZMod p := ![c + J 0 0, J 1 0] with hAlphaEq2
  have hα : α ≠ 0 := fun h => hl (by simpa [α] using congrFun h 1)
  have hJEigenvector : J *ᵥ α = c • α := by
    ext i
    fin_cases i
    · simp only [α, mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue]
      rw [hTrace15] at hDetEq37
      linear_combination -hDetEq37
    · simp only [α, mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue]
      rw [hTrace15]
      ring
  have hK : ∀ μ : ZMod p, (Finset.univ.filter fun u : Fin 2 → ZMod p => J *ᵥ u = μ • u).card ≤ p := by
    intro μ
    calc (Finset.univ.filter fun u : Fin 2 → ZMod p => J *ᵥ u = μ • u).card
        ≤ (Finset.univ : Finset (ZMod p)).card := by
          refine Finset.card_le_card_of_injOn (fun u => u 1) (by intro u _; simp) ?_
          intro u hu u' hu' e
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hu hu'
          have h1 := congrFun hu 1
          have hRowOne2 := congrFun hu' 1
          simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h1 hRowOne2
          have e' : u 1 = u' 1 := e
          have h0 : u 0 = u' 0 := by
            apply mul_left_cancel₀ hl
            linear_combination h1 - hRowOne2 + (μ - J 1 1) * e'
          funext i
          fin_cases i
          · exact h0
          · exact e'
      _ = p := by simp [ZMod.card]
  have hinj : Set.InjOn (fun g : SL(2, ZMod p) => g.1 *ᵥ α) (cartanNormalizer J) :=
    fun g hg g' hg' e => cartan_normalizer_eq_of_mul_vec_eq hp hc haJ hBNegEigen ha0 hBNonzero2 hα hg hg' e
  have hsub : (cartanNormalizer J).image (fun g : SL(2, ZMod p) => g.1 *ᵥ α) ⊆
      (Finset.univ.filter fun u : Fin 2 → ZMod p => J *ᵥ u = c • u) ∪
        (Finset.univ.filter fun u : Fin 2 → ZMod p => J *ᵥ u = (-c) • u) := by
    intro u hu
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hu
    simp only [cartanNormalizer, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hg with h | h
    · left
      rw [mulVec_mulVec, ← h, ← mulVec_mulVec, hJEigenvector, mulVec_smul]
    · right
      have h' : J * g.1 = -(g.1 * J) := by rw [h, neg_neg]
      rw [mulVec_mulVec, h', neg_mulVec, ← mulVec_mulVec, hJEigenvector, mulVec_smul]
      simp
  calc (cartanNormalizer J).card
      = ((cartanNormalizer J).image fun g : SL(2, ZMod p) => g.1 *ᵥ α).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ p + p := add_le_add (hK c) (hK (-c))
    _ = 2 * p := by ring

end ArithmeticResults.ThetaTensorEstimates
