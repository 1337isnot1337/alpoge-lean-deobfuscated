/- Reading edition
Computes the determinant of an identity matrix with one updated row and shows how triple
forms change when one coordinate is replaced. Combines these to lift frame valuations
through Kummer extensions.
-/

module
public import P.AbelianHeights.K.KummerLiftStatements

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual.Lift
open Module
open scoped NNReal

private theorem det_update_row_one {F : Type} [Field F] {g : ℕ} (i : Fin g) (r : Fin g → F) :
    ((1 : Matrix (Fin g) (Fin g) F).updateRow i r).det = r i := by
  have h := Matrix.det_updateRow_sum (1 : Matrix (Fin g) (Fin g) F) i r
  rw [Matrix.det_one, smul_eq_mul, mul_one] at h
  rw [← h]
  congr 2
  ext j
  simp [Matrix.one_apply, Finset.sum_apply]

private theorem triple_form_neg {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ} (φ : F) (x : Fin g → F) :
    tripleForm L (-φ) x = -tripleForm L φ x := by
  simp [tripleForm, neg_smul]

private theorem triple_form_change_coordinate (hB : TopFormCoordinates) {L F : Type} [Field L] [Field F] [Algebra L F] [CharZero L] {g : ℕ}
    (T T' : Fin g → F) (i : Fin g) (r : Fin g → F) (ψ : F) (hk : ∀ k, k ≠ i → T k = T' k)
    (hi : KaehlerDifferential.D L F (T i) = ∑ j, r j • KaehlerDifferential.D L F (T' j)) :
    tripleForm L ψ T = tripleForm L (ψ * r i) T' := by
  have h := (hB L F g T').1 ψ T ((1 : Matrix (Fin g) (Fin g) F).updateRow i r) ?_
  · rwa [det_update_row_one] at h
  intro k
  by_cases h : k = i
  · subst h
    simpa [Matrix.updateRow_self] using hi
  · rw [Matrix.updateRow_ne h, hk k h]
    simp [Matrix.one_apply, ite_smul]

public theorem kummer_valuation_lift_holds : KummerValuationLift := by
  intro hB hM hC hV hVal hP hW E F _ _ _ _ _ _ s g v T x φ ψ f u σ z ζ c hp hT hRoot hζ hc hc1 hu hres hf hfu hz hσ
  classical
  have hp0 : s.p ≠ 0 := s.prime.ne_zero
  haveI : FiniteDimensional E F := Module.finite_of_finrank_pos (by rw [hp]; exact s.prime.pos)
  obtain ⟨w, hw⟩ := hV E F v
  have hcomap : w.comap (algebraMap E F) = v := by
    ext y
    rw [Valuation.comap_apply, hw]
  obtain ⟨i, hi⟩ := hP E s v g T u hT hu hres
  set T' := Function.update T i u with hTPrimeDef
  have hwc : ∀ a : AlgebraicNumbers3, w (algebraMap AlgebraicNumbers3 F a) = s.v a := by
    intro a
    rw [IsScalarTower.algebraMap_apply AlgebraicNumbers3 E F, hw]
    exact hT.place.const a
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have hwz : w z = 1 := by
    have h1 : w z ^ s.p = 1 := by rw [← map_pow, hz, hw, hf]
    exact (pow_eq_one_iff_of_nonneg zero_le hp0).1 h1
  set cF := algebraMap AlgebraicNumbers3 F c
  have hZPow : z ^ s.p = 1 + cF ^ s.p * algebraMap E F (T' i) := by
    rw [hTPrimeDef, Function.update_self, hz, hfu]
    simp [cF, IsScalarTower.algebraMap_apply AlgebraicNumbers3 E F]
  obtain ⟨hFrame, hfr, hRes⟩ := hW E F s w g T' i z ζ c σ hp (by rw [hcomap]; exact hT.place)
    (by rw [hcomap]; exact hi) (fun t => by rw [hw]; simpa [T'] using hres t) hζ hc hc1 hwz hZPow hσ
  obtain ⟨a, ha, haEq⟩ := hi.span (T i) (hT.frame.mem i)
  have hE : tripleForm AlgebraicNumbers3 ψ T = tripleForm AlgebraicNumbers3 (ψ * a i) T' :=
    triple_form_change_coordinate hB T T' i a ψ (fun k hk => (Function.update_of_ne hk u T).symm) haEq
  have hnorm : isFormNormAt s v (tripleForm AlgebraicNumbers3 ψ T) (v ψ) := ⟨hT.place, T, ψ, hT.frame, rfl, rfl⟩
  have hle : v ψ ≤ v (ψ * a i) := ((hVal E s v g).2 _ _ hnorm).2 T' (ψ * a i) hi.mem hE
  have hva : v (ψ * a i) = v ψ :=
    le_antisymm (by rw [map_mul]; exact mul_le_of_le_one_right zero_le (ha i)) hle
  have hF : tripleForm AlgebraicNumbers3 (algebraMap E F φ) (algebraMap E F ∘ x) =
      tripleForm AlgebraicNumbers3 (algebraMap E F (ψ * a i)) (algebraMap E F ∘ T') := by
    have h0 : ∑ j : Fin 2, tripleForm AlgebraicNumbers3 (![φ, -(ψ * a i)] j) (![x, T'] j) = 0 := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [triple_form_neg, hRoot, hE, add_neg_cancel]
    have h1 := (hM AlgebraicNumbers3 E AlgebraicNumbers3 F (RingHom.id AlgebraicNumbers3) (algebraMap E F) g 2 _ _
      (by rw [RingHom.comp_id, ← IsScalarTower.algebraMap_eq])).1 h0
    rw [Fin.sum_univ_two] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg] at h1
    rw [triple_form_neg] at h1
    exact add_neg_eq_zero.1 h1
  set y := (z - 1) / cF with hyDef2
  have hSquareNe : cF ≠ 0 := by simp [cF, hc0]
  have hzy : cF * y = z - 1 := by
    rw [hyDef2]
    field_simp
  set D := KaehlerDifferential.D AlgebraicNumbers3 F
  have hDerivConstant : D cF = 0 := Derivation.map_algebraMap _ _
  have hDz : D z = cF • D y := by
    have : z = 1 + cF * y := by rw [hzy]; ring
    conv_lhs => rw [this]
    rw [map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz, hDerivConstant, smul_zero, add_zero]
  have hu' : cF ^ s.p * algebraMap E F u = z ^ s.p - 1 := by
    rw [hz, hfu]
    simp [cF, IsScalarTower.algebraMap_apply AlgebraicNumbers3 E F]
  set m : F := (cF ^ s.p)⁻¹ * ((s.p : F) * z ^ (s.p - 1) * cF) with hmDef
  have hDu : D (algebraMap E F u) = m • D y := by
    have h1 := congrArg D hu'
    rw [Derivation.leibniz, Derivation.leibniz_pow, hDerivConstant] at h1
    simp only [smul_zero, add_zero] at h1
    rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow, hDz, ← Nat.cast_smul_eq_nsmul F,
      smul_smul, smul_smul] at h1
    rw [hmDef, ← smul_smul, ← h1, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hSquareNe), one_smul]
  set T'' := Function.update (algebraMap E F ∘ T') i y with hTDoublePrimeDef
  have hTripleEq : tripleForm AlgebraicNumbers3 (algebraMap E F (ψ * a i)) (algebraMap E F ∘ T') =
      tripleForm AlgebraicNumbers3 (algebraMap E F (ψ * a i) * (Pi.single i m : Fin g → F) i) T'' := by
    refine triple_form_change_coordinate hB (algebraMap E F ∘ T') T'' i (Pi.single i m : Fin g → F) _
      (fun k hk => (Function.update_of_ne hk _ _).symm) ?_
    simp only [Function.comp_apply, T', T'', Function.update_self, Pi.single_apply, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact hDu
  have hwp : w (s.p : F) = s.v (s.p : AlgebraicNumbers3) := by rw [← map_natCast (algebraMap AlgebraicNumbers3 F), hwc]
  have hwm : w m = (s.v (ζ - 1) / s.v c) ^ (s.p - 1) := by
    have hVcNe : s.v c ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hc)
    rw [hmDef, map_mul, map_inv₀, map_pow, map_mul, map_mul, map_pow, hwz, one_pow, mul_one, hwp, hwc,
      ← ((hC s).2.2.2 s.p ζ s.prime hζ).1]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp0
    rw [hk, Nat.succ_sub_one, div_pow, pow_succ]
    field_simp
  refine ⟨w, ⟨hFrame, T'', _, hfr, hF.trans hTripleEq, ?_⟩, hRes⟩
  rw [Pi.single_eq_same, map_mul, hw, hva, hwm]

end ArithmeticCore.AbelianHeights2.Dual.Lift
