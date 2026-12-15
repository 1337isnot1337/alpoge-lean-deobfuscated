/- Reading edition
Develops traceless parts of 2×2 matrices and shows a non-central element of a p-coprime
subgroup of GL2(𝔽ₚ) fixes exactly two commuting traceless involutions over 𝔽ₚ².
-/

module

public import P.Consequences.E.ExceptionalPrimesAndSpecialJEstimates

@[expose] public section

namespace ArithmeticResults.CommutingInvolutionAction

open Matrix MulAction

open scoped MatrixGroups Classical

section Fricke

variable {F : Type*} [Field F]

noncomputable def tracelessPart (A : Matrix (Fin 2) (Fin 2) F) :
    Matrix (Fin 2) (Fin 2) F :=
  A - (A.trace / 2) • 1

def IsNonScalar (A : Matrix (Fin 2) (Fin 2) F) : Prop :=
  A 0 1 ≠ 0 ∨ A 1 0 ≠ 0 ∨ A 0 0 ≠ A 1 1

lemma traceless_part_eq_matrix (h2 : (2 : F) ≠ 0) (A : Matrix (Fin 2) (Fin 2) F) :
    tracelessPart A = !![(A 0 0 - A 1 1) / 2, A 0 1; A 1 0, (A 1 1 - A 0 0) / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tracelessPart, trace_fin_two] <;> field_simp <;> ring

lemma trace_traceless_part (h2 : (2 : F) ≠ 0) (A : Matrix (Fin 2) (Fin 2) F) :
    (tracelessPart A).trace = 0 := by
  rw [traceless_part_eq_matrix h2, trace_fin_two_of]
  ring

lemma eq_half_trace_smul_add_traceless (A : Matrix (Fin 2) (Fin 2) F) :
    A = (A.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) F) + tracelessPart A := by
  simp [tracelessPart]

lemma commute_traceless_part (A : Matrix (Fin 2) (Fin 2) F) :
    A * tracelessPart A = tracelessPart A * A := by
  simp [tracelessPart, mul_sub, sub_mul]

lemma mul_self_eq_neg_det_of_trace_zero {J : Matrix (Fin 2) (Fin 2) F} (hIndexJ : J.trace = 0) :
    J * J = (-J.det) • (1 : Matrix (Fin 2) (Fin 2) F) := by
  rw [trace_fin_two] at hIndexJ
  have hTraceRel : J 1 1 = -J 0 0 := by linear_combination hIndexJ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, det_fin_two, hTraceRel] <;> ring

lemma eq_smul_traceless_of_commute (h2 : (2 : F) ≠ 0) {A J : Matrix (Fin 2) (Fin 2) F}
    (hA : IsNonScalar A) (hIndexJ : J.trace = 0) (hc : A * J = J * A) :
    ∃ c : F, J = c • tracelessPart A := by
  rw [trace_fin_two] at hIndexJ
  have hTraceRel : J 1 1 = -J 0 0 := by linear_combination hIndexJ
  have hcZeroZero := congrFun (congrFun hc 0) 0
  have hcZeroOne := congrFun (congrFun hc 0) 1
  have hcOneZero := congrFun (congrFun hc 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hTraceRel] at hcZeroZero hcZeroOne hcOneZero
  rw [traceless_part_eq_matrix h2]
  rcases hA with hb | hc' | hd
  · refine ⟨J 0 1 / A 0 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hTraceRel] <;> field_simp <;>
      (first
        | linear_combination hcZeroOne
        | linear_combination -hcZeroOne
        | linear_combination hcZeroZero)
  · refine ⟨J 1 0 / A 1 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hTraceRel] <;> field_simp <;>
      (first
        | linear_combination hcOneZero
        | linear_combination -hcOneZero
        | linear_combination hcZeroZero
        | linear_combination -hcZeroZero)
  · have hd' : A 0 0 - A 1 1 ≠ 0 := sub_ne_zero.mpr hd
    refine ⟨2 * J 0 0 / (A 0 0 - A 1 1), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hTraceRel] <;> field_simp <;>
      (first
        | linear_combination hcOneZero
        | linear_combination -hcOneZero
        | linear_combination hcZeroOne
        | linear_combination -hcZeroOne
        | ring)

end Fricke


section Modular

variable {p : ℕ} [Fact p.Prime]

lemma two_ne_zero_of_ne_two2 (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff (ZMod p) p] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  have := (Fact.out : p.Prime).two_le
  omega

lemma exists_scalar_of_mem_center {g : GL (Fin 2) (ZMod p)}
    (hg : g ∈ Subgroup.center (GL (Fin 2) (ZMod p))) : ∃ a : ZMod p, g.1 = a • 1 := by
  obtain ⟨a, ha⟩ := GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp hg
  exact ⟨a, by rw [← ha]; simp [Matrix.smul_one_eq_diagonal]⟩

lemma mem_center_of_scalar {g : GL (Fin 2) (ZMod p)} (a : ZMod p)
    (h : g.1 = a • 1) : g ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
  rw [Subgroup.mem_center_iff]
  intro x
  ext1
  simp [h]

lemma non_scalar_of_not_mem_center {g : GL (Fin 2) (ZMod p)}
    (hg : g ∉ Subgroup.center (GL (Fin 2) (ZMod p))) : IsNonScalar g.1 := by
  by_contra h
  simp only [IsNonScalar, not_or, not_not] at h
  obtain ⟨hFirst, hSecond, hd⟩ := h
  apply hg
  refine mem_center_of_scalar (g.1 0 0) ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hFirst, hSecond, hd]

lemma scalar_add_nilpotent_pow {s : ZMod p} {T : Matrix (Fin 2) (Fin 2) (ZMod p)} (hT : T * T = 0)
    (k : ℕ) : (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + T) ^ (k + 1) =
      s ^ (k + 1) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) +
        (((k + 1 : ℕ) : ZMod p) * s ^ k) • T := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one,
      hT, smul_zero, add_zero]
    push_cast
    module

lemma det_traceless_ne_zero (hp : p ≠ 2) {G : Subgroup (GL (Fin 2) (ZMod p))}
    (hG : ¬ p ∣ Nat.card G) {g : GL (Fin 2) (ZMod p)} (hgMem21 : g ∈ G)
    (hg : g ∉ Subgroup.center (GL (Fin 2) (ZMod p))) : (tracelessPart g.1).det ≠ 0 := by
  have h2 := two_ne_zero_of_ne_two2 hp
  intro hg2
  set T := tracelessPart g.1 with hTDef
  set s := g.1.trace / 2 with hs
  have hT : T * T = 0 := by
    rw [mul_self_eq_neg_det_of_trace_zero (trace_traceless_part h2 _), hg2]
    simp
  have hTNe : T ≠ 0 := by
    intro h0
    apply hg
    refine mem_center_of_scalar s ?_
    rw [eq_half_trace_smul_add_traceless g.1, ← hTDef, h0, add_zero]
  have hm := orderOf_pos g
  obtain ⟨k, hk⟩ : ∃ k, orderOf g = k + 1 := ⟨orderOf g - 1, by omega⟩
  have hKey := scalar_add_nilpotent_pow (s := s) hT k
  rw [← eq_half_trace_smul_add_traceless, ← hk] at hKey
  have h1 : g.1 ^ orderOf g = 1 := by rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one]; rfl
  rw [h1] at hKey
  have hTrace := congrArg Matrix.trace hKey
  rw [trace_add, trace_smul, trace_smul, trace_traceless_part h2, trace_one] at hTrace
  simp only [Fintype.card_fin, smul_eq_mul, mul_zero, add_zero] at hTrace
  have hs1 : s ^ orderOf g = 1 := by
    have h2' : ((2 : ℕ) : ZMod p) ≠ 0 := by exact_mod_cast h2
    exact mul_right_cancel₀ h2' (hTrace.symm.trans (one_mul _).symm)
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hs1
    exact zero_ne_one hs1
  rw [hs1, one_smul] at hKey
  have hz : ((orderOf g : ZMod p) * s ^ k) • T = 0 := by
    rw [← add_right_inj (1 : Matrix (Fin 2) (Fin 2) (ZMod p)), add_zero]
    exact hKey.symm
  rw [smul_eq_zero, mul_eq_zero] at hz
  rcases hz with (hKey | hKey) | hKey
  · rw [CharP.cast_eq_zero_iff (ZMod p) p] at hKey
    apply hG
    have hdvd := orderOf_dvd_natCard (⟨g, hgMem21⟩ : G)
    rw [Subgroup.orderOf_mk] at hdvd
    exact hKey.trans hdvd
  · exact pow_ne_zero k hs0 hKey
  · exact hTNe hKey

noncomputable scoped instance galoisFieldFintype : Fintype (GaloisField p 2) := Fintype.ofFinite _

lemma exists_sqrt_in_quadratic_ext (hp : p ≠ 2) (a : ZMod p) (ha : a ≠ 0) :
    ∃ c : GaloisField p 2, c * c = algebraMap (ZMod p) (GaloisField p 2) a := by
  have hchar : ringChar (GaloisField p 2) ≠ 2 := by
    rw [ringChar.eq (GaloisField p 2) p]
    exact hp
  have hANe : algebraMap (ZMod p) (GaloisField p 2) a ≠ 0 :=
    (map_ne_zero (algebraMap (ZMod p) (GaloisField p 2))).mpr ha
  have hcard : Fintype.card (GaloisField p 2) = p ^ 2 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p 2 (by norm_num)]
  obtain ⟨r, hr⟩ := ((Fact.out : p.Prime).odd_of_ne_two hp)
  have hHalfSq : p ^ 2 / 2 = (p - 1) * (r + 1) := by
    rw [hr, Nat.add_sub_cancel]
    have : (2 * r + 1) ^ 2 = 2 * (2 * r * (r + 1)) + 1 := by ring
    rw [this, Nat.mul_add_div (by norm_num)]
    norm_num
  have hsq : algebraMap (ZMod p) (GaloisField p 2) a ^ (Fintype.card (GaloisField p 2) / 2) =
      1 := by
    rw [hcard, hHalfSq, pow_mul, ← map_pow, ZMod.pow_card_sub_one_eq_one ha, map_one, one_pow]
  obtain ⟨c, hc⟩ := (FiniteField.isSquare_iff hchar hANe).mpr hsq
  exact ⟨c, hc.symm⟩

end Modular

section GapSets

variable {p : ℕ} [Fact p.Prime]

noncomputable def glMapQuadratic (p : ℕ) [Fact p.Prime] :
    GL (Fin 2) (ZMod p) →* GL (Fin 2) (GaloisField p 2) :=
  GeneralLinearGroup.map (algebraMap (ZMod p) (GaloisField p 2))

lemma gl_map_quadratic_val (g : GL (Fin 2) (ZMod p)) :
    (glMapQuadratic p g).1 = g.1.map (algebraMap (ZMod p) (GaloisField p 2)) := rfl

def IsCommutingInvolution (G : Subgroup (GL (Fin 2) (ZMod p)))
    (J : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) : Prop :=
  J * J = 1 ∧ J.trace = 0 ∧ ∃ h ∈ G, h ∉ Subgroup.center (GL (Fin 2) (ZMod p)) ∧
    (glMapQuadratic p h).1 * J = J * (glMapQuadratic p h).1

abbrev CommutingInvolution (G : Subgroup (GL (Fin 2) (ZMod p))) : Type :=
  {J : Matrix (Fin 2) (Fin 2) (GaloisField p 2) // IsCommutingInvolution G J}

lemma conj_is_commuting_involution {G : Subgroup (GL (Fin 2) (ZMod p))}
    {J : Matrix (Fin 2) (Fin 2) (GaloisField p 2)} (hIndexJ : IsCommutingInvolution G J) (g : G) :
    IsCommutingInvolution G ((glMapQuadratic p g).1 * J * (glMapQuadratic p g)⁻¹.1) := by
  obtain ⟨h1, h2, h, hG, hDataZ, hc⟩ := hIndexJ
  set A := glMapQuadratic p g
  have hAB : A.1 * A⁻¹.1 = 1 := A.mul_inv
  have hBA : A⁻¹.1 * A.1 = 1 := A.inv_mul
  refine ⟨?_, ?_, g * h * (g : GL (Fin 2) (ZMod p))⁻¹,
    G.mul_mem (G.mul_mem g.2 hG) (G.inv_mem g.2), ?_, ?_⟩
  · calc A.1 * J * A⁻¹.1 * (A.1 * J * A⁻¹.1) = A.1 * (J * (A⁻¹.1 * A.1) * J) * A⁻¹.1 := by
          simp only [mul_assoc]
      _ = 1 := by rw [hBA, mul_one, h1, mul_one, hAB]
  · rw [Matrix.trace_mul_cycle, hBA, Matrix.one_mul, h2]
  · intro hz
    apply hDataZ
    have := (inferInstance : (Subgroup.center (GL (Fin 2) (ZMod p))).Normal).conj_mem _ hz
      (g : GL (Fin 2) (ZMod p))⁻¹
    simpa [mul_assoc] using this
  · have hH : (glMapQuadratic p (g * h * (g : GL (Fin 2) (ZMod p))⁻¹)).1 =
        A.1 * (glMapQuadratic p h).1 * A⁻¹.1 := by
      simp [A, map_mul, map_inv]
    rw [hH]
    set H := (glMapQuadratic p h).1
    calc A.1 * H * A⁻¹.1 * (A.1 * J * A⁻¹.1) = A.1 * H * (A⁻¹.1 * A.1) * J * A⁻¹.1 := by
          simp only [mul_assoc]
      _ = A.1 * (H * J) * A⁻¹.1 := by rw [hBA, mul_one]; simp only [mul_assoc]
      _ = A.1 * (J * H) * A⁻¹.1 := by rw [hc]
      _ = A.1 * J * (A⁻¹.1 * A.1) * H * A⁻¹.1 := by rw [hBA, mul_one]; simp only [mul_assoc]
      _ = A.1 * J * A⁻¹.1 * (A.1 * H * A⁻¹.1) := by simp only [mul_assoc]

noncomputable scoped instance (G : Subgroup (GL (Fin 2) (ZMod p))) : MulAction G (CommutingInvolution G) where
  smul g J := ⟨(glMapQuadratic p g).1 * J.1 * (glMapQuadratic p g)⁻¹.1, conj_is_commuting_involution J.2 g⟩
  one_smul J := Subtype.ext (by
    change (glMapQuadratic p ((1 : G) : GL (Fin 2) (ZMod p))).1 * J.1 *
      (glMapQuadratic p ((1 : G) : GL (Fin 2) (ZMod p)))⁻¹.1 = J.1
    simp)
  mul_smul g h J := Subtype.ext (by
    change (glMapQuadratic p ((g * h : G) : GL (Fin 2) (ZMod p))).1 * J.1 *
      (glMapQuadratic p ((g * h : G) : GL (Fin 2) (ZMod p)))⁻¹.1 =
      (glMapQuadratic p g).1 * ((glMapQuadratic p h).1 * J.1 * (glMapQuadratic p h)⁻¹.1) * (glMapQuadratic p g)⁻¹.1
    simp [map_mul, mul_assoc])

lemma smul_val_eq_conj {G : Subgroup (GL (Fin 2) (ZMod p))} (g : G) (J : CommutingInvolution G) :
    (g • J).1 = (glMapQuadratic p g).1 * J.1 * (glMapQuadratic p g)⁻¹.1 := rfl

lemma smul_eq_self_iff_commute {G : Subgroup (GL (Fin 2) (ZMod p))} (g : G) (J : CommutingInvolution G) :
    g • J = J ↔ (glMapQuadratic p g).1 * J.1 = J.1 * (glMapQuadratic p g).1 := by
  have hAB : (glMapQuadratic p g).1 * (glMapQuadratic p g)⁻¹.1 = 1 := (glMapQuadratic p g).mul_inv
  have hBA : (glMapQuadratic p g)⁻¹.1 * (glMapQuadratic p g).1 = 1 := (glMapQuadratic p g).inv_mul
  rw [Subtype.ext_iff, smul_val_eq_conj]
  constructor
  · intro h
    calc (glMapQuadratic p g).1 * J.1 = (glMapQuadratic p g).1 * J.1 * (glMapQuadratic p g)⁻¹.1 * (glMapQuadratic p g).1 := by
          rw [mul_assoc _ (glMapQuadratic p g)⁻¹.1, hBA, mul_one]
      _ = J.1 * (glMapQuadratic p g).1 := by rw [h]
  · intro h
    rw [h, mul_assoc, hAB, mul_one]

lemma neg_is_commuting_involution {G : Subgroup (GL (Fin 2) (ZMod p))}
    {J : Matrix (Fin 2) (Fin 2) (GaloisField p 2)} (hIndexJ : IsCommutingInvolution G J) : IsCommutingInvolution G (-J) := by
  obtain ⟨h1, h2, h, hG, hDataZ, hc⟩ := hIndexJ
  exact ⟨by rw [neg_mul_neg, h1], by rw [trace_neg, h2, neg_zero], h, hG, hDataZ,
    by rw [Matrix.mul_neg, Matrix.neg_mul, hc]⟩

end GapSets

section Fixed

variable {p : ℕ} [Fact p.Prime] {G : Subgroup (GL (Fin 2) (ZMod p))}

lemma two_ne_zero_quadratic (hp : p ≠ 2) : (2 : GaloisField p 2) ≠ 0 := by
  have := (map_ne_zero (algebraMap (ZMod p) (GaloisField p 2))).mpr (two_ne_zero_of_ne_two2 hp)
  rwa [map_ofNat] at this

lemma map_traceless_part (hp : p ≠ 2) (g : GL (Fin 2) (ZMod p)) :
    (tracelessPart g.1).map (algebraMap (ZMod p) (GaloisField p 2)) =
      tracelessPart (glMapQuadratic p g).1 := by
  rw [traceless_part_eq_matrix (two_ne_zero_of_ne_two2 hp), traceless_part_eq_matrix (two_ne_zero_quadratic hp),
    gl_map_quadratic_val]
  ext i j
  have hMapTwo2 : algebraMap (ZMod p) (GaloisField p 2) 2 = 2 := map_ofNat _ 2
  fin_cases i <;> fin_cases j <;> simp [map_div₀, hMapTwo2]

lemma non_scalar_map {g : GL (Fin 2) (ZMod p)} (hg : IsNonScalar g.1) :
    IsNonScalar (glMapQuadratic p g).1 := by
  have hinj := (algebraMap (ZMod p) (GaloisField p 2)).injective
  simp only [IsNonScalar, gl_map_quadratic_val, Matrix.map_apply] at hg ⊢
  rcases hg with h | h | h
  · exact Or.inl ((map_ne_zero _).mpr h)
  · exact Or.inr (Or.inl ((map_ne_zero _).mpr h))
  · exact Or.inr (Or.inr fun e => h (hinj e))

lemma fixed_points_eq_plus_minus (hp : p ≠ 2) (hG : ¬ p ∣ Nat.card G) (h : G)
    (hh : (h : GL (Fin 2) (ZMod p)) ∉ Subgroup.center (GL (Fin 2) (ZMod p))) :
    ∃ c : GaloisField p 2, c ≠ 0 ∧ IsCommutingInvolution G (c • tracelessPart (glMapQuadratic p h).1) ∧
      ∀ J : CommutingInvolution G, h • J = J ↔ (J.1 = c • tracelessPart (glMapQuadratic p h).1 ∨
        J.1 = -(c • tracelessPart (glMapQuadratic p h).1)) := by
  set φ := algebraMap (ZMod p) (GaloisField p 2) with hφ
  set D := (tracelessPart (h : GL (Fin 2) (ZMod p)).1).det with hD
  have hD0 : D ≠ 0 := det_traceless_ne_zero hp hG h.2 hh
  obtain ⟨c, hc⟩ := exists_sqrt_in_quadratic_ext hp (-D⁻¹) (neg_ne_zero.mpr (inv_ne_zero hD0))
  set T := tracelessPart (glMapQuadratic p h).1 with hT
  have h2 := two_ne_zero_quadratic hp
  have hTraceT : T.trace = 0 := trace_traceless_part h2 _
  have hTDet : T.det = φ D := by
    rw [hT, ← map_traceless_part hp, hD, RingHom.map_det]
    rfl
  have hTSq : T * T = (-φ D) • (1 : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) := by
    rw [mul_self_eq_neg_det_of_trace_zero hTraceT, hTDet]
  have hPhiDNe : φ D ≠ 0 := (map_ne_zero φ).mpr hD0
  have hCSq : c * c * -φ D = 1 := by
    rw [hc, map_neg, map_inv₀, neg_mul_neg, inv_mul_cancel₀ hPhiDNe]
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hCSq
  have hsq : ∀ c' : GaloisField p 2, (c' • T) * (c' • T) =
      (c' * c' * -φ D) • (1 : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) := by
    intro c'
    rw [smul_mul_smul_comm, hTSq, smul_smul]
  have hcomm : (glMapQuadratic p h).1 * T = T * (glMapQuadratic p h).1 := commute_traceless_part _
  have hChart25 : IsCommutingInvolution G (c • T) :=
    ⟨by rw [hsq, hCSq, one_smul], by rw [trace_smul, hTraceT, smul_zero], h, h.2, hh,
      by rw [Matrix.mul_smul, hcomm, Matrix.smul_mul]⟩
  refine ⟨c, hc0, hChart25, fun J => ?_⟩
  rw [smul_eq_self_iff_commute]
  constructor
  · intro hIndexJ
    obtain ⟨c', hc'⟩ := eq_smul_traceless_of_commute h2
      (non_scalar_map (non_scalar_of_not_mem_center hh)) J.2.2.1 hIndexJ
    have hJProp := J.2.1
    rw [hc', hsq] at hJProp
    have e1 : c' * c' * -φ D = 1 := by
      have := congrFun (congrFun hJProp 0) 0
      simpa using this
    have hcc : c' * c' = c * c :=
      mul_right_cancel₀ (neg_ne_zero.mpr hPhiDNe) (e1.trans hCSq.symm)
    rcases mul_self_eq_mul_self_iff.mp hcc with e | e
    · left
      rw [hc', e]
    · right
      rw [hc', e, neg_smul]
  · rintro (hIndexJ | hIndexJ) <;> rw [hIndexJ]
    · rw [Matrix.mul_smul, hcomm, Matrix.smul_mul]
    · rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, hcomm, Matrix.smul_mul]

lemma card_fixedBy_eq_two (hp : p ≠ 2) (hG : ¬ p ∣ Nat.card G) (h : G)
    (hh : (h : GL (Fin 2) (ZMod p)) ∉ Subgroup.center (GL (Fin 2) (ZMod p))) :
    Fintype.card (fixedBy (CommutingInvolution G) h) = 2 := by
  obtain ⟨c, hc0, hChart25, hfix⟩ := fixed_points_eq_plus_minus hp hG h hh
  set P : CommutingInvolution G := ⟨_, hChart25⟩ with hP
  set Q : CommutingInvolution G := ⟨_, neg_is_commuting_involution hChart25⟩ with hQ
  have hPQ : P ≠ Q := by
    intro e
    have e' : c • tracelessPart (glMapQuadratic p h).1 = -(c • tracelessPart (glMapQuadratic p h).1) :=
      congrArg Subtype.val e
    have h0 : c • tracelessPart (glMapQuadratic p h).1 = 0 := by
      have h2 : (2 : GaloisField p 2) • (c • tracelessPart (glMapQuadratic p h).1) = 0 := by
        rw [two_smul]
        nth_rewrite 1 [e']
        exact neg_add_cancel _
      exact (smul_eq_zero.mp h2).resolve_left (two_ne_zero_quadratic hp)
    have h1 := hChart25.1
    rw [h0, Matrix.zero_mul] at h1
    exact zero_ne_one h1
  have hFixed : fixedBy (CommutingInvolution G) h = {P, Q} := by
    ext J
    rw [mem_fixedBy, hfix, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff,
      Subtype.ext_iff]
  rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, hFixed, Set.ncard_pair hPQ]

lemma central_smul_eq_self (g : G)
    (hg : (g : GL (Fin 2) (ZMod p)) ∈ Subgroup.center (GL (Fin 2) (ZMod p))) (J : CommutingInvolution G) :
    g • J = J := by
  rw [smul_eq_self_iff_commute]
  obtain ⟨a, ha⟩ := exists_scalar_of_mem_center hg
  have hMapG : (g : GL (Fin 2) (ZMod p)).1.map (algebraMap (ZMod p) (GaloisField p 2)) =
      algebraMap (ZMod p) (GaloisField p 2) a • (1 : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) := by
    rw [ha]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [gl_map_quadratic_val, hMapG, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

end Fixed

end ArithmeticResults.CommutingInvolutionAction
