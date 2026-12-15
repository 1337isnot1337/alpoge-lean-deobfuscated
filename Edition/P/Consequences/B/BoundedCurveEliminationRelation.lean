/- Reading edition
Uses bivariate product and determinant bounds to construct a nonzero polynomial of
controlled degree and height relating a transcendental represented function to the curve
parameter.
-/

module
public import P.Consequences.S.SylvesterCofactorHeightBounds

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2.CurveHeightComparison
open ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {G : ℕ → ℕ}

lemma ht_zero_and_one2 : ht (0 : F) = 0 ∧ ht (1 : F) = 0 := by
  constructor <;> refine le_antisymm ?_ (ht_nonneg4 _)
  · simpa using ht_nat_cast_le_log2 (F := F) 0
  · simpa using ht_nat_cast_le_log2 (F := F) 1

omit [NumberField F] in
lemma sylvester_entry_of_coeff_property {R : Type*} [CommRing R] (Q : R → Prop) (f g : R[X]) (m n : ℕ)
    (hf : ∀ k, Q (f.coeff k)) (hg : ∀ k, Q (g.coeff k)) (h0 : Q 0) (i j : Fin (m + n)) :
    Q (f.sylvester g m n i j) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact hg _
    · exact h0
  · simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact hf _
    · exact h0

lemma bivar_mul_degree_and_height_le {A B : F[X][X]} {a b : ℕ} {E₁ E₂ : ℝ} (hA : DegreeLe2 A a)
    (hB : DegreeLe2 B b) (hA' : ∀ i j, ht ((A.coeff i).coeff j) ≤ E₁)
    (hB' : ∀ i j, ht ((B.coeff i).coeff j) ≤ E₂) (h₁ : 0 ≤ E₁) (h₂ : 0 ≤ E₂) :
    DegreeLe2 (A * B) (a + b) ∧
      ∀ i j, ht (((A * B).coeff i).coeff j) ≤ 2 * ((a + b + 1 : ℕ) : ℝ) ^ 2 * (1 + E₁ + E₂) := by
  refine ⟨degree_le_mul hA hB, fun i j => ?_⟩
  have hN1 : (1 : ℝ) ≤ ((a + b + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hpos : 0 ≤ 2 * ((a + b + 1 : ℕ) : ℝ) ^ 2 * (1 + E₁ + E₂) := by positivity
  by_cases hij : i ≤ a + b ∧ j ≤ a + b
  · rw [coeff_coeff_mul_eq_double_sum]
    have h := ht_double_sum_le (Finset.HasAntidiagonal.antidiagonal i)
      (Finset.HasAntidiagonal.antidiagonal j)
      (fun x z => (A.coeff x.1).coeff z.1 * (B.coeff x.2).coeff z.2) (h := E₁ + E₂) hN1
      (by rw [Finset.Nat.card_antidiagonal]; exact_mod_cast (by omega : i + 1 ≤ a + b + 1))
      (by rw [Finset.Nat.card_antidiagonal]; exact_mod_cast (by omega : j + 1 ≤ a + b + 1))
      (fun x _ z _ => (ht_mul_le2 _ _).trans (add_le_add (hA' _ _) (hB' _ _))) (by linarith)
    refine h.trans ?_
    set N : ℝ := ((a + b + 1 : ℕ) : ℝ)
    have hLogBound28 : Real.log N ≤ N := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have e1 : N * Real.log N ≤ N * N := mul_le_mul_of_nonneg_left hLogBound28 (by linarith)
    have e2 : 0 ≤ N * N * (E₁ + E₂) := by positivity
    nlinarith
  · have hz : ((A * B).coeff i).coeff j = 0 := by
      have hd := degree_le_mul hA hB
      rcases not_and_or.mp hij with hi | hj
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd.1 (not_le.mp hi)), coeff_zero]
      · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hd.2 i) (not_le.mp hj))
    rw [hz, ht_zero9]; exact hpos

lemma bivar_prod_degree_and_height_le {ι : Type*} (s : Finset ι) (f : ι → F[X][X]) {d D : ℕ} {E : ℝ}
    (hd : ∀ i, DegreeLe2 (f i) d) (hE : ∀ i k l, ht (((f i).coeff k).coeff l) ≤ E) (h0 : 0 ≤ E)
    (hD : s.card * d ≤ D) :
    DegreeLe2 (∏ i ∈ s, f i) (s.card * d) ∧
      ∀ k l, ht (((∏ i ∈ s, f i).coeff k).coeff l) ≤ (4 * ((D : ℝ) + 1) ^ 2) ^ s.card * (1 + E) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⟨by simp, fun i => ?_⟩, fun k l => ?_⟩
    · rw [Finset.prod_empty, coeff_one]; split_ifs <;> simp
    · rw [Finset.prod_empty, coeff_one]
      have h1 : ht (1 : F) = 0 := ht_zero_and_one2.2
      have h2 : ht (0 : F) = 0 := ht_zero_and_one2.1
      split_ifs
      · rw [coeff_one]; split_ifs <;> simp [h1, h2] <;> linarith
      · simp [h2]; linarith
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha] at hD ⊢
    have hD' : s.card * d ≤ D := le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) hD
    obtain ⟨ih1, ih2⟩ := ih hD'
    rw [Finset.prod_insert ha]
    set x := (4 * ((D : ℝ) + 1) ^ 2) ^ s.card
    have hx : (1 : ℝ) ≤ x :=
      one_le_pow₀ (by nlinarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)])
    have hm := bivar_mul_degree_and_height_le (hd a) ih1 (hE a) ih2 h0 (by positivity)
    refine ⟨(show d + s.card * d = (s.card + 1) * d by ring) ▸ hm.1, fun k l => (hm.2 k l).trans ?_⟩
    have hCastDegreeLe : ((d + s.card * d + 1 : ℕ) : ℝ) ≤ D + 1 := by
      have : d + s.card * d ≤ D := by rw [Nat.succ_mul] at hD; omega
      exact_mod_cast Nat.add_le_add_right this 1
    rw [pow_succ]
    have hOneAddENonneg : 0 ≤ 1 + E := by linarith
    have h2 : 1 + E + x * (1 + E) ≤ 2 * x * (1 + E) := by nlinarith
    have hsq : ((d + s.card * d + 1 : ℕ) : ℝ) ^ 2 ≤ ((D : ℝ) + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hCastDegreeLe 2
    calc 2 * ((d + s.card * d + 1 : ℕ) : ℝ) ^ 2 * (1 + E + x * (1 + E))
        ≤ 2 * ((D : ℝ) + 1) ^ 2 * (2 * x * (1 + E)) := by gcongr
      _ = x * (4 * ((D : ℝ) + 1) ^ 2) * (1 + E) := by ring

lemma bivar_det_degree_and_height_le {N : ℕ} (M : Matrix (Fin N) (Fin N) F[X][X]) {d : ℕ} {E : ℝ}
    (hd : ∀ i j, DegreeLe2 (M i j) d) (hE : ∀ i j k l, ht (((M i j).coeff k).coeff l) ≤ E)
    (h0 : 0 ≤ E) :
    DegreeLe2 M.det (N * d) ∧ ∀ k l, ht ((M.det.coeff k).coeff l) ≤
      2 * N.factorial * (4 * (((N * d : ℕ) : ℝ) + 1) ^ 2) ^ N * (1 + E) := by
  classical
  have hPermProductBounds : ∀ σ : Equiv.Perm (Fin N), DegreeLe2 (∏ i, M (σ i) i) (N * d) ∧
      ∀ k l, ht (((∏ i, M (σ i) i).coeff k).coeff l) ≤
        (4 * (((N * d : ℕ) : ℝ) + 1) ^ 2) ^ N * (1 + E) :=
    fun σ => by
      simpa using bivar_prod_degree_and_height_le Finset.univ (fun i => M (σ i) i) (D := N * d)
        (fun i => hd _ _) (fun i k l => hE _ _ k l) h0 (by simp)
  have hSignSmul : ∀ σ : Equiv.Perm (Fin N), ∀ p : F[X][X],
      Equiv.Perm.sign σ • p = p ∨ Equiv.Perm.sign σ • p = -p := by
    intro σ p; rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hSignedProductDegree : ∀ σ : Equiv.Perm (Fin N),
      DegreeLe2 (Equiv.Perm.sign σ • ∏ i, M (σ i) i) (N * d) := by
    intro σ
    rcases hSignSmul σ (∏ i, M (σ i) i) with h | h <;> rw [h]
    · exact (hPermProductBounds σ).1
    · exact ⟨by rw [natDegree_neg]; exact (hPermProductBounds σ).1.1,
        fun i => by rw [coeff_neg, natDegree_neg]; exact (hPermProductBounds σ).1.2 i⟩
  rw [Matrix.det_apply]
  refine ⟨⟨natDegree_sum_le_of_forall_le _ _ fun σ _ => (hSignedProductDegree σ).1, fun i => ?_⟩, fun k l => ?_⟩
  · rw [finsetSum_coeff]
    exact natDegree_sum_le_of_forall_le _ _ fun σ _ => (hSignedProductDegree σ).2 i
  · rw [finsetSum_coeff, finsetSum_coeff]
    refine (ht_sum_le_log_card_add_sum3 _ _).trans ?_
    set x := (4 * (((N * d : ℕ) : ℝ) + 1) ^ 2) ^ N
    have hx : (1 : ℝ) ≤ x :=
      one_le_pow₀ (by nlinarith [(Nat.cast_nonneg (N * d) : (0 : ℝ) ≤ ((N * d : ℕ) : ℝ))])
    have hPermTermBound : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))),
        ht (((Equiv.Perm.sign σ • ∏ i, M (σ i) i).coeff k).coeff l) ≤ x * (1 + E) := by
      intro σ _
      rcases hSignSmul σ (∏ i, M (σ i) i) with h | h <;> rw [h]
      · exact (hPermProductBounds σ).2 k l
      · rw [coeff_neg, coeff_neg, ht_neg2]; exact (hPermProductBounds σ).2 k l
    have hsum := Finset.sum_le_sum hPermTermBound
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    have hLogBound28 : Real.log (N.factorial : ℝ) ≤ N.factorial := Real.log_le_self (by positivity)
    have hf : (1 : ℝ) ≤ N.factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)
    have hOneAddENonneg : 0 ≤ 1 + E := by linarith
    nlinarith [mul_le_mul hf hx zero_le_one (by positivity : (0:ℝ) ≤ N.factorial)]

lemma degree_and_factorial_bounds_le_iterate (hG : Good G) {N g : ℕ} (hg : 1 ≤ g) (hN : N ≤ 2 * g) :
    N * g ≤ G^[3] g ∧ 2 * N.factorial * (4 * (N * g + 1) ^ 2) ^ N ≤ G^[3] g := by
  have hb : ∀ b, b ≤ G b := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))
  have hsq : ∀ b, (b + 2) * (b + 2) ≤ G b := fun b => by
    rw [← pow_two]; exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)
  have hCubeLeG : (g + 2) ^ 3 ≤ G g := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)
  have h3 : G^[3] g = G (G (G g)) := rfl
  set u := G g with hu
  set w := G u with hw
  have hw1 := hsq u
  have hCubeExpansion : (g + 2) ^ 3 = g ^ 3 + 6 * g ^ 2 + 12 * g + 8 := by ring
  have hNgLe : N * g ≤ 2 * g * g := Nat.mul_le_mul_right g hN
  have hA : 2 * (N * g + 1) ≤ (g + 2) ^ 3 := by rw [hCubeExpansion]; nlinarith
  have hDoubleLeU : 2 * (N * g + 1) ≤ u := hA.trans hCubeLeG
  have hX : 4 * (N * g + 1) ^ 2 ≤ w := by
    have e : 4 * (N * g + 1) ^ 2 = (2 * (N * g + 1)) * (2 * (N * g + 1)) := by ring
    rw [e]
    exact (Nat.mul_le_mul hDoubleLeU hDoubleLeU).trans ((Nat.mul_le_mul (by omega) (by omega)).trans hw1)
  have huw : u ≤ w := hb u
  have hNLeW : N ≤ w := by nlinarith
  have hE : 2 * N.factorial * (4 * (N * g + 1) ^ 2) ^ N ≤ w ^ (2 * N + 1) := by
    have h1 : N.factorial ≤ w ^ N :=
      (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left hNLeW N)
    have h2 : (4 * (N * g + 1) ^ 2) ^ N ≤ w ^ N := Nat.pow_le_pow_left hX N
    have hTwoLeW : 2 ≤ w := by nlinarith
    calc 2 * N.factorial * (4 * (N * g + 1) ^ 2) ^ N ≤ w * w ^ N * w ^ N :=
          Nat.mul_le_mul (Nat.mul_le_mul hTwoLeW h1) h2
      _ = w ^ (2 * N + 1) := by ring
  have hExponentLe : 2 * N + 1 ≤ w + 2 := by nlinarith
  have hwG : w ^ (2 * N + 1) ≤ G w :=
    ((Nat.pow_le_pow_left (Nat.le_add_right w 2) _).trans
      (Nat.pow_le_pow_right (by omega) hExponentLe)).trans (hG.2 w)
  rw [h3]
  exact ⟨(by nlinarith : N * g ≤ w).trans (hb w), hE.trans hwG⟩

lemma size_bound_map_C {c : F[X]} {d : ℕ} {h : ℝ} (hc : c.natDegree ≤ d)
    (hh : ∀ j, ht (c.coeff j) ≤ h) (h0 : 0 ≤ h) : DegreeHeightBound2 (c.map (C : F →+* F[X])) d h := by
  refine ⟨⟨natDegree_map_le.trans hc, fun i => ?_⟩, fun i j => ?_⟩
  · rw [coeff_map]; simp
  · rw [coeff_map, coeff_C]
    split_ifs
    · exact hh i
    · rw [ht_zero9]; exact h0

lemma size_bound_elimination_coeff {A : F[X][X]} {B : F[X]} {g : ℕ} {H : ℝ}
    (hA : DegreeLe2 A g) (hBDeg3 : B.natDegree ≤ g) (hACoeffHeight2 : ∀ i j, ht ((A.coeff i).coeff j) ≤ H)
    (hBCoeffHeight2 : ∀ j, ht (B.coeff j) ≤ H) (hH : 0 ≤ H) (hg : 1 ≤ g) (k : ℕ) :
    DegreeHeightBound2 ((C (B.map (C : F →+* F[X]) * C X) - A.map (mapRingHom (C : F →+* F[X]))).coeff k)
      g H := by
  have hz : ht (0 : F) = 0 := ht_zero9
  have hm := size_bound_map_C (hA.2 k) (hACoeffHeight2 k) hH
  rw [coeff_sub, coeff_C, coeff_map, coe_mapRingHom]
  refine ⟨⟨(natDegree_sub_le _ _).trans (max_le ?_ hm.1.1), fun i => ?_⟩, fun i l => ?_⟩
  · split_ifs
    · exact (natDegree_mul_C_le _ _).trans (natDegree_map_le.trans hBDeg3)
    · simp
  · rw [coeff_sub]
    refine (natDegree_sub_le _ _).trans (max_le ?_ (hm.1.2 i))
    split_ifs
    · rw [coeff_mul_C, coeff_map]
      exact (natDegree_C_mul_le _ _).trans (natDegree_X_le.trans hg)
    · simp
  · rw [coeff_sub, coeff_sub]
    by_cases hl : l = 0
    · have : (((if k = 0 then B.map (C : F →+* F[X]) * C X else 0) : F[X][X]).coeff i).coeff l
          = 0 := by
        split_ifs
        · rw [coeff_mul_C, coeff_map, coeff_C_mul_X, if_neg (by omega)]
        · simp
      rw [this, zero_sub, ht_neg2]
      exact hm.2 i l
    · have hm0 : (((A.coeff k).map (C : F →+* F[X])).coeff i).coeff l = 0 := by
        rw [coeff_map, coeff_C, if_neg hl]
      rw [hm0, sub_zero]
      split_ifs
      · rw [coeff_mul_C, coeff_map, coeff_C_mul_X]
        split_ifs
        · exact hBCoeffHeight2 i
        · rw [hz]; exact hH
      · simp [hz, hH]
lemma exists_bounded_relation_with_parameter (hG : Good G) {P : F[X][X]} {t y : K} {g : ℕ} {H : ℝ}
    (hM : importedIsModel P t y) (hP : DegreeLe2 P g) (hHeightLe49 : height2 P ≤ H) {a : K} (ha : DegreeCompatible F t y g H a)
    (hTrans17 : Transcendental F a) :
    ∃ Ψ : F[X][X], Ψ ≠ 0 ∧ DegreeHeightBound2 Ψ (G^[3] g) (G^[3] g * (1 + H)) ∧ evalBivariate5 a t Ψ = 0 := by
  classical
  obtain ⟨A, B, hB0, hA, hBDeg3, hACoeffHeight2, hBCoeffHeight2, he⟩ := ha
  have hH : 0 ≤ H := (height_nonneg_and_coeff_ht_le P 0 0).1.trans hHeightLe49
  have hg : 1 ≤ g := le_trans hM.natDegree_pos hP.1
  set P' : (F[X][X])[X] := P.map (mapRingHom (C : F →+* F[X])) with hP'
  set e : F[X][X] := B.map (C : F →+* F[X]) * C X with hOneLeE4
  set W : (F[X][X])[X] := C e - A.map (mapRingHom (C : F →+* F[X])) with hW
  have hMapInj : Function.Injective (mapRingHom (C : F →+* F[X])) := fun p q h =>
    Polynomial.map_injective _ C_injective h
  have hMappedPDegree : P'.natDegree = P.natDegree := natDegree_map_eq_of_injective hMapInj _
  have hWDegree : W.natDegree = A.natDegree := by
    rw [hW, ← neg_sub, natDegree_neg, natDegree_sub_C, natDegree_map_eq_of_injective hMapInj]
  have hPc : ∀ k, DegreeHeightBound2 (P'.coeff k) g H := fun k => by
    rw [hP', coeff_map, coe_mapRingHom]
    exact size_bound_map_C (hP.2 k) (fun j => (height_nonneg_and_coeff_ht_le P k j).2.trans hHeightLe49) hH
  have hWCoeffSize : ∀ k, DegreeHeightBound2 (W.coeff k) g H := fun k => by
    rw [hW, hOneLeE4]
    exact size_bound_elimination_coeff hA hBDeg3 hACoeffHeight2 hBCoeffHeight2 hH hg k
  have h0 : DegreeHeightBound2 (0 : F[X][X]) g H := ⟨⟨by simp, fun i => by simp⟩, fun i j => by
    simp [ht_zero9, hH]⟩
  refine ⟨P'.resultant W, ?_, ?_, ?_⟩
  · intro hres
    let χ : F[X][X] →+* F[X] := mapRingHom (evalRingHom (0 : F))
    have hcomp : χ.comp (mapRingHom (C : F →+* F[X])) = RingHom.id F[X] := by
      ext <;> simp [χ]
    have hMapChiP : P'.map χ = P := by
      rw [hP', Polynomial.map_map, hcomp, Polynomial.map_id]
    have hChiE : χ e = 0 := by simp [χ, hOneLeE4]
    have hMapChiW : W.map χ = -A := by
      rw [hW, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_map, hcomp, Polynomial.map_id,
        hChiE, map_zero, zero_sub]
    have hResultantMap := resultant_map_map P' W P'.natDegree W.natDegree χ
    rw [hMapChiP, hMapChiW, hMappedPDegree, hWDegree] at hResultantMap
    have hBt : aeval t B ≠ 0 := fun h => hM.transcendental ⟨B, hB0, h⟩
    have ha0 : a ≠ 0 := fun h => hTrans17 (h ▸ isAlgebraic_zero)
    have hEvalNegANe : evalBivariate5 t y (-A) ≠ 0 := by
      simp only [evalBivariate5, eval₂_neg]
      rw [← he]
      exact neg_ne_zero.mpr (mul_ne_zero hBt ha0)
    have hResultantNe := resultant_ne_zero_of_eval_ne_zero hM hEvalNegANe
    rw [resultant, natDegree_neg] at hResultantNe
    apply hResultantNe
    rw [← resultant, hResultantMap, ← hMappedPDegree, ← hWDegree]
    exact (congrArg χ hres).trans (map_zero χ)
  · have hSylvesterEntrySize : ∀ i j, DegreeHeightBound2 (P'.sylvester W P'.natDegree W.natDegree i j) g H :=
      sylvester_entry_of_coeff_property (fun s => DegreeHeightBound2 s g H) P' W _ _ hPc hWCoeffSize h0
    have hSylvesterDetBound := bivar_det_degree_and_height_le (P'.sylvester W P'.natDegree W.natDegree) (d := g) (E := H)
      (fun i j => (hSylvesterEntrySize i j).1) (fun i j k l => (hSylvesterEntrySize i j).2 k l) hH
    have hN : P'.natDegree + W.natDegree ≤ 2 * g := by
      rw [hMappedPDegree, hWDegree]; have := hP.1; have := hA.1; omega
    obtain ⟨hb1, hb2⟩ := degree_and_factorial_bounds_le_iterate hG hg hN
    have hres : P'.resultant W = (P'.sylvester W P'.natDegree W.natDegree).det := rfl
    rw [hres]
    refine ⟨⟨hSylvesterDetBound.1.1.trans hb1, fun i => (hSylvesterDetBound.1.2 i).trans hb1⟩, fun k l => (hSylvesterDetBound.2 k l).trans ?_⟩
    have hb2' : (2 * ((P'.natDegree + W.natDegree).factorial : ℝ) *
        (4 * ((((P'.natDegree + W.natDegree) * g : ℕ) : ℝ) + 1) ^ 2) ^ (P'.natDegree + W.natDegree))
        ≤ (G^[3] g : ℝ) := by exact_mod_cast hb2
    exact mul_le_mul_of_nonneg_right hb2' (by linarith)
  · obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant P' W le_rfl le_rfl
      (Or.inl (by rw [hMappedPDegree]; exact hM.natDegree_pos.ne'))
    let φ : F[X][X] →+* K := eval₂RingHom (aeval a : F[X] →ₐ[F] K).toRingHom t
    have hCompEval : φ.comp (mapRingHom (C : F →+* F[X])) = (aeval t : F[X] →ₐ[F] K).toRingHom := by
      ext <;> simp [φ]
    have hEvalMapPhiP : (P'.map φ).eval y = 0 := by
      rw [hP', Polynomial.map_map, hCompEval, eval_map]
      exact hM.root
    have hPhiE : φ e = aeval t B * a := by
      simp only [φ, hOneLeE4, map_mul, coe_eval₂RingHom, eval₂_C]
      simp only [eval₂_map, aeval_def]
      congr 1
      · congr 1; exact RingHom.ext fun c => by simp
      · simp
    have hEvalMapPhiW : (W.map φ).eval y = 0 := by
      rw [hW, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_map, hCompEval, eval_sub, eval_C,
        eval_map, hPhiE, he]
      simp
    have key := congrArg (fun r => (r.map φ).eval y) hpq
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, eval_add, eval_mul,
      eval_C, hEvalMapPhiP, hEvalMapPhiW, zero_mul, add_zero] at key
    simpa [evalBivariate5, φ] using key.symm

end ArithmeticResults.Curves2.CurveHeightComparison
