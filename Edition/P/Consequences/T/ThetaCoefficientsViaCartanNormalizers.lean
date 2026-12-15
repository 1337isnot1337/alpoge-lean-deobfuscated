/- Reading edition
Bounds the normalizers in SL2(𝔽_p) of anisotropic traceless matrices by 4p, counts box
returns under them, and bounds squared Weil representation coefficients between unary
theta vectors by box counts.
-/

module
public import P.Consequences.G.GaussianThetaAndWeilEstimates

@[expose] public section

namespace ArithmeticResults

open Matrix Real UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

namespace CuspNonvanishingOfThetaEstimates

open ThetaSums

namespace NormalizerCounting

variable {p : ℕ} [Fact p.Prime]


private theorem offdiag_ne_zero_of_anisotropic {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (hIndexJ : IsAnisotropicTraceless J) :
    J 1 0 ≠ 0 ∧ J 0 1 ≠ 0 := by
  obtain ⟨hTrace16, hDetOne19⟩ := hIndexJ
  rw [Matrix.trace_fin_two] at hTrace16
  constructor
  · intro h
    apply hDetOne19 (J 0 0)
    rw [Matrix.det_fin_two, h]
    linear_combination (J 0 0) * hTrace16
  · intro h
    apply hDetOne19 (J 0 0)
    rw [Matrix.det_fin_two, h]
    linear_combination (J 0 0) * hTrace16

private theorem twistedForm_apply (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (v : Fin 2 → ZMod p) :
    detVectorAndImage J v = v 0 * (J 1 0 * v 0 + J 1 1 * v 1) - v 1 * (J 0 0 * v 0 + J 0 1 * v 1) := by
  simp [detVectorAndImage, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem eq_zero_of_twistedForm_eq_zero {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (hIndexJ : IsAnisotropicTraceless J) {v : Fin 2 → ZMod p}
    (h : detVectorAndImage J v = 0) : v = 0 := by
  have hLowerLeft2 := (offdiag_ne_zero_of_anisotropic hIndexJ).1
  obtain ⟨hTrace16, hDetOne19⟩ := hIndexJ
  rw [Matrix.trace_fin_two] at hTrace16
  rw [twistedForm_apply] at h
  by_cases hv1 : v 1 = 0
  · have hFirstZero : v 0 = 0 := by
      have : J 1 0 * v 0 ^ 2 = 0 := by rw [hv1] at h; linear_combination h
      simpa [hLowerLeft2] using this
    ext i; fin_cases i <;> simp [hFirstZero, hv1]
  · exfalso
    apply hDetOne19 ((J 1 0 * v 0 - J 0 0 * v 1) / v 1)
    rw [Matrix.det_fin_two]
    field_simp
    linear_combination (J 1 0) * h + (J 0 0 * v 1 ^ 2 - J 1 0 * v 0 * v 1) * hTrace16

private theorem twistedForm_mulVec_of_semicommute {J g : Matrix (Fin 2) (Fin 2) (ZMod p)} {ε : ZMod p} (hε : ε * ε = 1)
    (hg : g * J = ε • (J * g)) (hDetOne19 : g.det = 1) (v : Fin 2 → ZMod p) :
    detVectorAndImage J (g *ᵥ v) = ε * detVectorAndImage J v := by
  have hJMulG : J * g = ε • (g * J) := by rw [hg, smul_smul, hε, one_smul]
  have key : J *ᵥ (g *ᵥ v) = ε • (g *ᵥ (J *ᵥ v)) := by
    rw [Matrix.mulVec_mulVec, hJMulG, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
  simp only [detVectorAndImage, key]
  rw [Matrix.det_fin_two] at hDetOne19
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination ε * (v 0 * (J 1 0 * v 0 + J 1 1 * v 1) - v 1 * (J 0 0 * v 0 + J 0 1 * v 1)) * hDetOne19

private theorem eq_zero_of_semicommute_kills_vector {J h : Matrix (Fin 2) (Fin 2) (ZMod p)} (hIndexJ : IsAnisotropicTraceless J) {ε : ZMod p}
    (hh : h * J = ε • (J * h)) {v : Fin 2 → ZMod p} (hWitness : v ≠ 0) (hMulVecZero6 : h *ᵥ v = 0) : h = 0 := by
  have hu : h *ᵥ (J *ᵥ v) = 0 := by
    rw [Matrix.mulVec_mulVec, hh, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hMulVecZero6,
      Matrix.mulVec_zero, smul_zero]
  have hn : detVectorAndImage J v ≠ 0 := fun h0 => hWitness (eq_zero_of_twistedForm_eq_zero hIndexJ h0)
  rw [twistedForm_apply] at hn
  have e1 := congrFun hMulVecZero6 0
  have e2 := congrFun hMulVecZero6 1
  have huAtZero := congrFun hu 0
  have huAtOne := congrFun hu 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at e1 e2 huAtZero huAtOne
  set u0 := J 0 0 * v 0 + J 0 1 * v 1
  set u1 := J 1 0 * v 0 + J 1 1 * v 1
  have hEntryZeroZero : h 0 0 = 0 := (mul_eq_zero.mp (by linear_combination u1 * e1 - v 1 * huAtZero)).resolve_right hn
  have hEntryTopRight2 : h 0 1 = 0 := (mul_eq_zero.mp (by linear_combination v 0 * huAtZero - u0 * e1)).resolve_right hn
  have hLowerLeft2 : h 1 0 = 0 := (mul_eq_zero.mp (by linear_combination u1 * e2 - v 1 * huAtOne)).resolve_right hn
  have hEntryBottomRight : h 1 1 = 0 := (mul_eq_zero.mp (by linear_combination v 0 * huAtOne - u0 * e2)).resolve_right hn
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hEntryZeroZero, hEntryTopRight2, hLowerLeft2, hEntryBottomRight]

theorem twistedForm_normalizer_eq_or_neg {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)} (hg : g ∈ cartanNormalizer J)
    (v : Fin 2 → ZMod p) : detVectorAndImage J (g.1 *ᵥ v) = detVectorAndImage J v ∨ detVectorAndImage J (g.1 *ᵥ v) = -detVectorAndImage J v := by
  have hDetOne19 : g.1.det = 1 := g.2
  rcases (Finset.mem_filter.mp hg).2 with h | h
  · left
    simpa using twistedForm_mulVec_of_semicommute (ε := 1) (by norm_num) (by rw [one_smul]; exact h) hDetOne19 v
  · right
    simpa using twistedForm_mulVec_of_semicommute (ε := -1) (by norm_num) (by rw [neg_one_smul]; exact h) hDetOne19 v

theorem sq_diag_eq_neg_one_of_upper_triangular {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (hIndexJ : IsAnisotropicTraceless J) {g : SL(2, ZMod p)}
    (hg : g ∈ cartanNormalizer J) (hLowerLeft2 : g 1 0 = 0) (h1 : g ≠ 1) (h2 : g ≠ -1) : g 0 0 ^ 2 = -1 := by
  have hOffdiagNe := (offdiag_ne_zero_of_anisotropic hIndexJ).1
  have hDetOne19 : (g : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 := g.2
  rw [Matrix.det_fin_two, hLowerLeft2] at hDetOne19
  rcases (Finset.mem_filter.mp hg).2 with h | h
  · exfalso
    have hAtZeroZero := congrFun (congrFun h 0) 0
    have hEntryBottomLeft4 := congrFun (congrFun h 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hLowerLeft2] at hAtZeroZero hEntryBottomLeft4
    have hEntryBottomRight : g 1 1 = g 0 0 := by
      have : (g 1 1 - g 0 0) * J 1 0 = 0 := by linear_combination hEntryBottomLeft4
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hOffdiagNe)
    have hEntryTopRight2 : g 0 1 = 0 := by
      have : g 0 1 * J 1 0 = 0 := by linear_combination hAtZeroZero
      exact (mul_eq_zero.mp this).resolve_right hOffdiagNe
    have hsq : (g 0 0 - 1) * (g 0 0 + 1) = 0 := by rw [hEntryBottomRight] at hDetOne19; linear_combination hDetOne19
    rcases mul_eq_zero.mp hsq with h0 | h0
    · apply h1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hLowerLeft2, hEntryTopRight2, hEntryBottomRight] <;> linear_combination h0
    · apply h2
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hLowerLeft2, hEntryTopRight2, hEntryBottomRight] <;> linear_combination h0
  · have hEntryBottomLeft4 := congrFun (congrFun h 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hLowerLeft2, Matrix.neg_apply] at hEntryBottomLeft4
    have hEntryBottomRight : g 1 1 = -g 0 0 := by
      have : (g 1 1 + g 0 0) * J 1 0 = 0 := by linear_combination hEntryBottomLeft4
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp this).resolve_right hOffdiagNe)
    rw [hEntryBottomRight] at hDetOne19
    linear_combination -hDetOne19

private theorem normalizer_commute_or_anticommute {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (hg : g ∈ cartanNormalizer J) :
    g.1 * J = (1 : ZMod p) • (J * g.1) ∨ g.1 * J = (-1 : ZMod p) • (J * g.1) := by
  rcases (Finset.mem_filter.mp hg).2 with h | h
  · exact Or.inl (by rw [one_smul]; exact h)
  · exact Or.inr (by rw [neg_one_smul]; exact h)

private theorem eq_of_mul_vec_eq_of_twisted_commutation {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (hIndexJ : IsAnisotropicTraceless J) {ε : ZMod p}
    {a b : SL(2, ZMod p)} (ha : a.1 * J = ε • (J * a.1)) (hb : b.1 * J = ε • (J * b.1))
    {v : Fin 2 → ZMod p} (hWitness : v ≠ 0) (hab : a.1 *ᵥ v = b.1 *ᵥ v) : a = b := by
  have h0 : (a.1 - b.1) * J = ε • (J * (a.1 - b.1)) := by rw [sub_mul, mul_sub, smul_sub, ha, hb]
  have := eq_zero_of_semicommute_kills_vector hIndexJ h0 hWitness (by rw [Matrix.sub_mulVec, hab, sub_self])
  exact Subtype.ext (sub_eq_zero.mp this)

theorem normalizer_fiber_card_le_two {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (hIndexJ : IsAnisotropicTraceless J)
    {v : Fin 2 → ZMod p} (hWitness : v ≠ 0) (w : Fin 2 → ZMod p) :
    ((cartanNormalizer J).filter fun g => g.1 *ᵥ v = w).card ≤ 2 := by
  classical
  set s := (cartanNormalizer J).filter fun g => g.1 *ᵥ v = w
  have key : ∀ ε : ZMod p, (s.filter fun g => g.1 * J = ε • (J * g.1)).card ≤ 1 := by
    intro ε
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [s, Finset.mem_filter] at ha hb
    exact eq_of_mul_vec_eq_of_twisted_commutation hIndexJ ha.2 hb.2 hWitness (ha.1.2.trans hb.1.2.symm)
  calc s.card ≤ (s.filter (fun g => g.1 * J = (1 : ZMod p) • (J * g.1)) ∪
        s.filter (fun g => g.1 * J = (-1 : ZMod p) • (J * g.1))).card := by
        apply Finset.card_le_card
        intro g hg
        rcases normalizer_commute_or_anticommute (Finset.mem_filter.mp hg).1 with h | h
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hg, h⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hg, h⟩))
    _ ≤ 1 + 1 := (Finset.card_union_le _ _).trans (add_le_add (key 1) (key (-1)))

private theorem quadratic_roots_card_le_two2 {a b k : ZMod p} (ha : a ≠ 0) :
    (Finset.univ.filter fun x : ZMod p => a * x ^ 2 + b * x + k = 0).card ≤ 2 := by
  classical
  set P : Polynomial (ZMod p) := Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
    Polynomial.C k
  have hNatDegreeTwo : P.natDegree = 2 := Polynomial.natDegree_quadratic ha
  have hNonzero : P ≠ 0 := by intro h; rw [h] at hNatDegreeTwo; simp at hNatDegreeTwo
  calc _ ≤ P.roots.toFinset.card := by
        apply Finset.card_le_card
        intro x hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hNonzero]
        simpa [P] using (Finset.mem_filter.mp hx).2
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ 2 := hNatDegreeTwo ▸ Polynomial.card_roots' P

private theorem semicommuting_card_le_two_mul_p {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (hIndexJ : IsAnisotropicTraceless J) {ε : ZMod p}
    (hε : ε * ε = 1) :
    (Finset.univ.filter fun g : SL(2, ZMod p) => g.1 * J = ε • (J * g.1)).card ≤ 2 * p := by
  classical
  set S := Finset.univ.filter fun g : SL(2, ZMod p) => g.1 * J = ε • (J * g.1)
  have hOffdiagNe := (offdiag_ne_zero_of_anisotropic hIndexJ).1
  have he : (![1, 0] : Fin 2 → ZMod p) ≠ 0 := by
    intro h; have := congrFun h 0; simp at this
  have hcol : ∀ g : SL(2, ZMod p), g.1 *ᵥ ![1, 0] = ![g 0 0, g 1 0] := by
    intro g; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have fiber : ∀ c : ZMod p, (S.filter fun g => g 1 0 = c).card ≤ 2 := by
    intro c
    calc _ ≤ ((S.filter fun g => g 1 0 = c).image fun g => g 0 0).card := by
          rw [Finset.card_image_of_injOn]
          intro a ha b hb hab
          simp only [S, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          refine eq_of_mul_vec_eq_of_twisted_commutation hIndexJ ha.1 hb.1 he ?_
          rw [hcol, hcol]
          simp only at hab
          rw [hab, ha.2, hb.2]
      _ ≤ (Finset.univ.filter fun x : ZMod p =>
            J 1 0 * x ^ 2 + ((J 1 1 - J 0 0) * c) * x + (-(J 0 1 * c ^ 2) - ε * detVectorAndImage J ![1, 0]) = 0).card := by
          apply Finset.card_le_card
          intro x hx
          obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hg
          have := twistedForm_mulVec_of_semicommute hε hg.1 g.2 ![1, 0]
          rw [hcol, twistedForm_apply, hg.2] at this
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
          linear_combination this
      _ ≤ 2 := quadratic_roots_card_le_two2 hOffdiagNe
  calc S.card = ∑ c : ZMod p, (S.filter fun g => g 1 0 = c).card :=
        Finset.card_eq_sum_card_fiberwise (fun g _ => Finset.mem_univ _)
    _ ≤ ∑ _c : ZMod p, 2 := Finset.sum_le_sum fun c _ => fiber c
    _ = 2 * p := by simp [ZMod.card, mul_comm]

theorem cartanNormalizer_card_le_four_mul_p {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (hIndexJ : IsAnisotropicTraceless J) :
    (cartanNormalizer J).card ≤ 4 * p := by
  classical
  calc (cartanNormalizer J).card ≤
        ((Finset.univ.filter fun g : SL(2, ZMod p) => g.1 * J = (1 : ZMod p) • (J * g.1)) ∪
          (Finset.univ.filter fun g : SL(2, ZMod p) => g.1 * J = (-1 : ZMod p) • (J * g.1))).card := by
        apply Finset.card_le_card
        intro g hg
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        rcases normalizer_commute_or_anticommute hg with h | h
        · exact Or.inl ⟨Finset.mem_univ _, h⟩
        · exact Or.inr ⟨Finset.mem_univ _, h⟩
    _ ≤ 2 * p + 2 * p := (Finset.card_union_le _ _).trans
        (add_le_add (semicommuting_card_le_two_mul_p hIndexJ (by norm_num)) (semicommuting_card_le_two_mul_p hIndexJ (by norm_num)))
    _ = 4 * p := by ring

noncomputable def scaledTwistedQuadForm (J : Matrix (Fin 2) (Fin 2) (ZMod p)) : QuadraticForm (ZMod p) (Fin 2 → ZMod p) :=
  LinearMap.BilinMap.toQuadraticMap (LinearMap.mk₂ (ZMod p) (fun x y : Fin 2 → ZMod p =>
      (2⁻¹ * x 1) * (J 1 0 * (2⁻¹ * y 1) + J 1 1 * (48 * y 0)) -
        (48 * x 0) * (J 0 0 * (2⁻¹ * y 1) + J 0 1 * (48 * y 0)))
    (by intros; simp only [Pi.add_apply]; ring) (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (by intros; simp only [Pi.add_apply]; ring) (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring))

theorem scaledTwistedQuadForm_apply (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (a b : ZMod p) :
    scaledTwistedQuadForm J ![a, b] = detVectorAndImage J ![2⁻¹ * b, 48 * a] := by
  simp [scaledTwistedQuadForm, detVectorAndImage, LinearMap.BilinMap.toQuadraticMap_apply, mulVec, dotProduct, Fin.sum_univ_two]

theorem normalizer_box_return_sum_bound (hE : AnisotropicQuadraticBoxCount) {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (hIndexJ : IsAnisotropicTraceless J) (A B : ℕ)
    (hA : 1 ≤ A) (hAB : A ≤ B) (hB : 4 * B < p) (hA' : 48 * A < p) :
    ((∑ g ∈ cartanNormalizer J, ((scaledSwappedResidueBox p A B).filter fun v => g.1 *ᵥ v ∈ scaledSwappedResidueBox p A B).card : ℕ) : ℝ) ≤
      4 * p + 4 * (10 ^ 5 * (1 + A * B / p) * (A * B) * (1 + Real.log A) ^ 2) := by
  classical
  have hFortyEightNe : (48 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 48 p).1 (by exact_mod_cast h)
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
  set Z := Finset.Icc (-A : ℤ) A ×ˢ Finset.Icc (-B : ℤ) B with hDataZ
  set bandMap : ℤ × ℤ → Fin 2 → ZMod p := fun z => ![(2 : ZMod p)⁻¹ * (z.2 : ZMod p), 48 * (z.1 : ZMod p)] with hCoordZero7
  set N := cartanNormalizer J with hN
  set Q := scaledTwistedQuadForm J with hQDef
  have hBandImage : scaledSwappedResidueBox p A B = Z.image bandMap := rfl
  have hBandMapZero : ∀ z ∈ Z, bandMap z = 0 → z = 0 := by
    intro z hz h
    simp only [hDataZ, Finset.mem_product, Finset.mem_Icc] at hz
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    simp [hCoordZero7, hFortyEightNe, h2] at e0 e1
    have d1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 e1
    have d2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 e0
    have a1 : z.1 = 0 := Int.eq_zero_of_abs_lt_dvd d1 (by rw [abs_lt]; constructor <;> omega)
    have a2 : z.2 = 0 := Int.eq_zero_of_abs_lt_dvd d2 (by rw [abs_lt]; constructor <;> omega)
    exact Prod.ext a1 a2
  have hQBandMap : ∀ z : ℤ × ℤ, Q ![(z.1 : ZMod p), (z.2 : ZMod p)] = detVectorAndImage J (bandMap z) := fun z =>
    scaledTwistedQuadForm_apply J _ _
  have hQ : Q.Anisotropic := by
    intro x hx
    have hx' : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    rw [hx', hQDef, scaledTwistedQuadForm_apply] at hx
    have h0 := eq_zero_of_twistedForm_eq_zero hIndexJ hx
    have c0 := congrFun h0 0
    have c1 := congrFun h0 1
    simp [hFortyEightNe, h2] at c0 c1
    ext i; fin_cases i <;> simp [c0, c1]
  have hBandOverlapBound : ∀ g : SL(2, ZMod p), ((scaledSwappedResidueBox p A B).filter fun v => g.1 *ᵥ v ∈ scaledSwappedResidueBox p A B).card ≤
      ∑ z ∈ Z, ∑ z' ∈ Z, if g.1 *ᵥ bandMap z = bandMap z' then 1 else 0 := by
    intro g
    rw [hBandImage, Finset.filter_image]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_filter]
    refine Finset.sum_le_sum fun z _ => ?_
    split_ifs with h
    · obtain ⟨z', hz', e⟩ := Finset.mem_image.1 h
      refine le_trans ?_ (Finset.single_le_sum (f := fun z' => if g.1 *ᵥ bandMap z = bandMap z' then 1 else 0)
        (fun _ _ => Nat.zero_le _) hz')
      simp [e]
    · exact Nat.zero_le _
  set E : ℤˣ → ℕ := fun s => ((Z ×ˢ Z).filter fun w => Q ![(w.1.1 : ZMod p), (w.1.2 : ZMod p)] =
    ((s : ℤ) : ZMod p) * Q ![(w.2.1 : ZMod p), (w.2.2 : ZMod p)]).card with hEEq
  have step3 : ∀ z ∈ Z, ∀ z' ∈ Z, (N.filter fun g => g.1 *ᵥ bandMap z = bandMap z').card ≤
      (if z = 0 ∧ z' = 0 then N.card else 0) +
      2 * (if Q ![(z.1 : ZMod p), (z.2 : ZMod p)] = (((1 : ℤˣ) : ℤ) : ZMod p) * Q ![(z'.1 : ZMod p), (z'.2 : ZMod p)]
        then 1 else 0) +
      2 * (if Q ![(z.1 : ZMod p), (z.2 : ZMod p)] = (((-1 : ℤˣ) : ℤ) : ZMod p) * Q ![(z'.1 : ZMod p), (z'.2 : ZMod p)]
        then 1 else 0) := by
    intro z hz z' hz'
    by_cases h0 : z = 0
    · have hFirstZero : bandMap z = 0 := by subst h0; ext i; fin_cases i <;> simp [hCoordZero7]
      by_cases hNeCond : z' = 0
      · subst h0 hNeCond
        have : (N.filter fun g =>         g.1 *ᵥ bandMap 0 = bandMap 0).card ≤ N.card := Finset.card_filter_le _ _
        simp only [and_self, ↓reduceIte]
        omega
      · have hv' : bandMap z' ≠ 0 := fun  h => hNeCond (hBandMapZero z' hz' h)
        have : (N.filter fun g =>         g.1 *ᵥ bandMap z = bandMap z') = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro g _
          rw [hFirstZero, mulVec_zero]
          exact fun h => hv' h.symm
        rw [this, Finset.card_empty]
        exact Nat.zero_le _
    · have hWitness : bandMap z ≠ 0 := fun h => h0 (hBandMapZero z hz h)
      by_cases hNonzero : (N.filter fun g => g.1 *ᵥ bandMap z = bandMap z').Nonempty
      · obtain ⟨g, hg⟩ := hNonzero
        rw [Finset.mem_filter] at hg
        have key := twistedForm_normalizer_eq_or_neg hg.1 (bandMap z)
        rw [hg.2] at key
        have hc : (N.filter fun g => g.1 *ᵥ bandMap z = bandMap z').card ≤ 2 := normalizer_fiber_card_le_two hIndexJ hWitness (bandMap z')
        rcases key with k | k
        · have : Q ![(z.1 : ZMod p), (z.2 : ZMod p)] =
              (((1 : ℤˣ) : ℤ) : ZMod p) * Q ![(z'.1 : ZMod p), (z'.2 : ZMod p)] := by
            rw [hQBandMap, hQBandMap, k]; simp
          simp only [this, ↓reduceIte]
          omega
        · have : Q ![(z.1 : ZMod p), (z.2 : ZMod p)] =
              (((-1 : ℤˣ) : ℤ) : ZMod p) * Q ![(z'.1 : ZMod p), (z'.2 : ZMod p)] := by
            rw [hQBandMap, hQBandMap, k]; simp
          simp only [this, ↓reduceIte]
          omega
      · rw [Finset.not_nonempty_iff_eq_empty.1 hNonzero, Finset.card_empty]
        exact Nat.zero_le _
  have hZeroMemZ : (0 : ℤ × ℤ) ∈ Z := by simp [hDataZ]
  have hsum : (∑ g ∈ N, ((scaledSwappedResidueBox p A B).filter fun v => g.1 *ᵥ v ∈ scaledSwappedResidueBox p A B).card) ≤
      N.card + 2 * E 1 + 2 * E (-1) := by
    calc (∑ g ∈ N, ((scaledSwappedResidueBox p A B).filter fun v => g.1 *ᵥ v ∈ scaledSwappedResidueBox p A B).card)
        ≤ ∑ g ∈ N, ∑ z ∈ Z, ∑ z' ∈ Z, if g.1 *ᵥ bandMap z = bandMap z' then 1 else 0 :=
          Finset.sum_le_sum fun g _ => hBandOverlapBound g
      _ = ∑ z ∈ Z, ∑ z' ∈ Z, (N.filter fun g => g.1 *ᵥ bandMap z = bandMap z').card := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z' _ => ?_
          rw [Finset.card_filter]
      _ ≤ ∑ z ∈ Z, ∑ z' ∈ Z, ((if z = 0 ∧ z' = 0 then N.card else 0) +
          2 * (if Q ![(z.1 : ZMod p), (z.2 : ZMod p)] =
            (((1 : ℤˣ) : ℤ) : ZMod p) * Q ![(z'.1 : ZMod p), (z'.2 : ZMod p)] then 1 else 0) +
          2 * (if Q ![(z.1 : ZMod p), (z.2 : ZMod p)] =
            (((-1 : ℤˣ) : ℤ) : ZMod p) * Q ![(z'.1 : ZMod p), (z'.2 : ZMod p)] then 1 else 0)) :=
          Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun z' hz' => step3 z hz z' hz'
      _ = N.card + 2 * E 1 + 2 * E (-1) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hEEq, Finset.card_filter,
            Finset.sum_product]
          congr 2
          simp [ite_and, Finset.sum_ite_eq', hZeroMemZ]
  have e1 := hE p Q A B 1 hQ hA hAB hB
  have e2 := hE p Q A B (-1) hQ hA hAB hB
  have hNCardLe : (N.card : ℝ) ≤ 4 * p := by exact_mod_cast cartanNormalizer_card_le_four_mul_p hIndexJ
  have hcast : ((∑ g ∈ N, ((scaledSwappedResidueBox p A B).filter fun v => g.1 *ᵥ v ∈ scaledSwappedResidueBox p A B).card : ℕ) : ℝ) ≤
      (N.card : ℝ) + 2 * (E 1 : ℝ) + 2 * (E (-1) : ℝ) := by exact_mod_cast hsum
  simp only [hEEq] at hcast
  linarith


private theorem norm_ambiguity_le_energy (φ : ZMod p → ℂ) (a b : ZMod p) : ‖ambiguityFunction φ a b‖ ≤ squaredL2Norm φ := by
  unfold ambiguityFunction squaredL2Norm
  calc ‖∑ x, φ (x + a) * (starRingEnd ℂ) (φ x) * scaledAddChar (-(2 * x + a) * b)‖
      ≤ ∑ x, ‖φ (x + a) * (starRingEnd ℂ) (φ x) * scaledAddChar (-(2 * x + a) * b)‖ := norm_sum_le _ _
    _ ≤ ∑ x, (‖φ (x + a)‖ ^ 2 + ‖φ x‖ ^ 2) / 2 := by
        gcongr with x
        rw [norm_mul, norm_mul, Complex.norm_conj, scaledAddChar, AddChar.norm_apply, mul_one]
        nlinarith [sq_nonneg (‖φ (x + a)‖ - ‖φ x‖)]
    _ = ∑ x, ‖φ x‖ ^ 2 := by
        have hshift := Equiv.sum_comp (Equiv.addRight a) (fun x => ‖φ x‖ ^ 2)
        simp only [Equiv.coe_addRight] at hshift
        rw [← Finset.sum_div, Finset.sum_add_distrib, hshift]
        ring

private theorem mem_layerBand_of_bounded_lift {v : Fin 2 → ZMod p} {α β : ℝ} {a' b' : ℤ}
    (h1 : v 1 = 48 * (a' : ZMod p)) (h0 : 2 * v 0 = (b' : ZMod p)) (ha : |(a' : ℝ)| ≤ α)
    (hb : |(b' : ℝ)| ≤ β) (hp2 : (2 : ZMod p) ≠ 0) : v ∈ scaledSwappedResidueBox p ⌊α⌋₊ ⌊β⌋₊ := by
  have key : ∀ (z : ℤ) (r : ℝ), |(z : ℝ)| ≤ r → z ∈ Finset.Icc (-(⌊r⌋₊ : ℤ)) ⌊r⌋₊ := by
    intro z r hz
    have hle : z.natAbs ≤ ⌊r⌋₊ := Nat.le_floor (by rw [Nat.cast_natAbs, Int.cast_abs]; exact hz)
    have habs : |z| ≤ (⌊r⌋₊ : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hle
    exact Finset.mem_Icc.2 (abs_le.1 habs)
  unfold scaledSwappedResidueBox
  rw [Finset.mem_image]
  refine ⟨(a', b'), Finset.mem_product.2 ⟨key _ _ ha, key _ _ hb⟩, ?_⟩
  funext i
  fin_cases i
  · simp [← h0, hp2]
  · simp [h1]

private def powTwo (m : ℕ) : ℕ := 2 ^ m

private theorem five_le_powTwo (m : ℕ) (h : 3 ≤ m) : 5 ≤ powTwo m :=
  le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private theorem five_le_of_huge_threshold {p : ℕ} (hp : hugePrimeThreshold ≤ p) : 5 ≤ p :=
  (five_le_powTwo (2 ^ 160) (by norm_num)).trans hp

theorem theta_matrix_coeff_sq_bound (hW : MatrixCoefficientAmbiguityBound) (hU : UnaryThetaConcentrationBounds) (hp : hugePrimeThreshold ≤ p)
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : IsWeilRepresentation ρ) {τ : ℍ} (hτ : τ ∈ ModularGroup.fd)
    (hy : τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ)) (d d' : ZMod 48) (g : SL(2, ZMod p)) :
    p * ‖star (fun x : ZMod p => unaryThetaComponent d' τ x) ⬝ᵥ (ρ g *ᵥ fun x : ZMod p => unaryThetaComponent d τ x)‖ ^ 2 ≤
      squaredL2Norm (fun x : ZMod p => unaryThetaComponent d τ x) * squaredL2Norm (fun x : ZMod p => unaryThetaComponent d' τ x) *
        (2 * (p : ℝ) ^ 2 / (p : ℝ) ^ 9 + ((scaledSwappedResidueBox p ⌊Real.log p * √(p / τ.im)⌋₊ ⌊100 * Real.log p * √(p * τ.im)⌋₊).filter
          fun v => g.1 *ᵥ v ∈ scaledSwappedResidueBox p ⌊Real.log p * √(p / τ.im)⌋₊ ⌊100 * Real.log p * √(p * τ.im)⌋₊).card) := by
  set t : ZMod p → ℂ := fun x => unaryThetaComponent d τ x with ht
  set t' : ZMod p → ℂ := fun x => unaryThetaComponent d' τ x with ht'
  set band := scaledSwappedResidueBox p ⌊Real.log p * √(p / τ.im)⌋₊ ⌊100 * Real.log p * √(p * τ.im)⌋₊ with hbx
  have hprime : p.Prime := Fact.out
  have hFiveLeP : 5 ≤ p := five_le_of_huge_threshold hp
  have hp2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).1 h')
    omega
  have hP : (1 : ℝ) ≤ (p : ℝ) ^ 9 := one_le_pow₀ (by exact_mod_cast hprime.one_lt.le)
  have hWBound16 := hW p ρ hFiveLeP hρ g t t'
  have hUAtD := (hU p d τ hp hτ).2 hy
  have hUPrime4 := (hU p d' τ hp hτ).2 hy
  refine hWBound16.trans ?_
  have hs : 0 ≤ squaredL2Norm t := Finset.sum_nonneg fun _ _ => by positivity
  have hs' : 0 ≤ squaredL2Norm t' := Finset.sum_nonneg fun _ _ => by positivity
  have hss : 0 ≤ squaredL2Norm t * squaredL2Norm t' := mul_nonneg hs hs'
  have hinv : 0 ≤ 1 / (p : ℝ) ^ 9 := by positivity
  have term : ∀ v : Fin 2 → ZMod p, ‖ambiguityFunction t (v 1) (v 0)‖ * ‖ambiguityFunction t' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)‖ ≤
      squaredL2Norm t * squaredL2Norm t' * (2 * (1 / (p : ℝ) ^ 9) + if v ∈ band.filter (fun v => g.1 *ᵥ v ∈ band) then 1 else 0) := by
    intro v
    have hAmbiguityNormNonneg : 0 ≤ ‖ambiguityFunction t (v 1) (v 0)‖ := norm_nonneg _
    have hMovedNormNonneg : 0 ≤ ‖ambiguityFunction t' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)‖ := norm_nonneg _
    have hXs := norm_ambiguity_le_energy t (v 1) (v 0)
    have hMovedAmbiguityBound := norm_ambiguity_le_energy t' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)
    have hi : (0 : ℝ) ≤ if v ∈ band.filter (fun v => g.1 *ᵥ v ∈ band) then 1 else 0 := by
      split_ifs <;> norm_num
    have small : squaredL2Norm t * squaredL2Norm t' * (1 / (p : ℝ) ^ 9) ≤
        squaredL2Norm t * squaredL2Norm t' * (2 * (1 / (p : ℝ) ^ 9) + if v ∈ band.filter (fun v => g.1 *ᵥ v ∈ band) then 1 else 0) :=
      mul_le_mul_of_nonneg_left (by linarith) hss
    rcases hUAtD (v 1) (v 0) with hX | ⟨a', b', h1, h0, ha, hb⟩
    · refine le_trans ?_ small
      calc _ ≤ squaredL2Norm t / (p : ℝ) ^ 9 * squaredL2Norm t' := mul_le_mul hX hMovedAmbiguityBound hMovedNormNonneg (by positivity)
        _ = _ := by ring
    rcases hUPrime4 ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0) with hY | ⟨a'', b'', hFirstCoord5, hNeCond, ha', hb'⟩
    · refine le_trans ?_ small
      calc _ ≤ squaredL2Norm t * (squaredL2Norm t' / (p : ℝ) ^ 9) := mul_le_mul hXs hY hMovedNormNonneg hs
        _ = _ := by ring
    have hWitness : v ∈ band := mem_layerBand_of_bounded_lift h1 h0 ha hb hp2
    have hMulVecMemBox : g.1 *ᵥ v ∈ band := mem_layerBand_of_bounded_lift hFirstCoord5 hNeCond ha' hb' hp2
    simp only [Finset.mem_filter, hWitness, hMulVecMemBox, and_self, ↓reduceIte]
    calc _ ≤ squaredL2Norm t * squaredL2Norm t' := mul_le_mul hXs hMovedAmbiguityBound hMovedNormNonneg hs
      _ ≤ _ := le_mul_of_one_le_right hss (by linarith)
  calc _ ≤ ∑ v : Fin 2 → ZMod p, squaredL2Norm t * squaredL2Norm t' *
        (2 * (1 / (p : ℝ) ^ 9) + if v ∈ band.filter (fun v => g.1 *ᵥ v ∈ band) then 1 else 0) :=
        Finset.sum_le_sum fun v _ => term v
    _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fun, ZMod.card, Fintype.card_fin, Finset.sum_boole]
        congr 1
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        ring


end NormalizerCounting

end CuspNonvanishingOfThetaEstimates

end ArithmeticResults
