/- Reading edition
Shows that embedding curve coordinates into the Witt polynomial ring preserves the
relevant evaluations and yields both weighted and uniform degree bounds.
-/

import P.ExplicitBounds.C.CurveWittCoordinateEmbeddings

noncomputable section
namespace ArithBounds.Curves2
open Polynomial AuxiliaryTheory.CoordinateModels.WittPolynomials

theorem weight_mapDomain {σ τ M : Type} [AddCommMonoid M] (f : σ → τ) (w : τ → M) (u : σ →₀ ℕ) :
    Finsupp.weight w (u.mapDomain f) = Finsupp.weight (w ∘ f) u := by
  simp only [Finsupp.weight_apply]
  exact Finsupp.sum_mapDomain_index (fun i => zero_smul ℕ (w i)) fun i c₁ c₂ => add_smul c₁ c₂ (w i)

theorem weighted_homogeneous_rename_binary {R : Type} [CommRing R] (a n : ℕ)
    {q : MvPolynomial (Fin 2) R}
    (hq : q.IsHomogeneous n) :
    (MvPolynomial.rename ![(0 : Fin 3), 2] q).IsWeightedHomogeneous (curveWeights a) n := by
  intro d hd
  obtain ⟨u, rfl, hu⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hd
  have hw : curveWeights a ∘ ![(0 : Fin 3), 2] = 1 := by
    funext i
    fin_cases i <;> rfl
  rw [weight_mapDomain, ← hq hu, hw]

theorem weighted_homogeneous_curve_embedding {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial
    (Fin 2) R)[X]}
    (hG : WeightedMonicFormOverRing a N G) : (threeVariableEmbedding G).IsWeightedHomogeneous (curveWeights a)
      (a * N) := by
  rw [threeVariableEmbedding, Polynomial.eval₂_eq_sum_range, hG.natDegree_eq]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  have hi : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h := (weighted_homogeneous_rename_binary a _ (hG.coeffHomogeneous i hi)).mul
    ((MvPolynomial.isWeightedHomogeneous_X R (curveWeights a) (1 : Fin 3)).pow i)
  convert h using 1
  change a * N = a * (N - i) + i * a
  rw [mul_comm i a, ← mul_add, Nat.sub_add_cancel hi]

theorem map_curve_embedding {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G :
    (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (threeVariableEmbedding G) = threeVariableEmbedding (G.map (MvPolynomial.map f)) := by
  rw [threeVariableEmbedding, threeVariableEmbedding, Polynomial.hom_eval₂, Polynomial.eval₂_map,
    MvPolynomial.map_X]
  congr 1
  exact RingHom.ext fun q => by simp [MvPolynomial.map_rename]

private theorem rename_curve_embedding {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.rename curveVariableEmbedding (threeVariableEmbedding G) = fiveVariableEmbedding G := by
  change (MvPolynomial.rename curveVariableEmbedding).toRingHom (G.eval₂ _ _) = G.eval₂ _ _
  rw [Polynomial.hom_eval₂]
  congr 1
  · refine RingHom.ext fun q => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.rename_rename]
    have hx : curveVariableEmbedding ∘ ![(0 : Fin 3), 2] = ![(0 : Fin 5), 2] := by
      funext i
      fin_cases i <;> rfl
    rw [hx]
  · simp [curveVariableEmbedding]

section PrimeField
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem witt_map_embedding_comp_constant :
    (WittVector.map (embedCurveWittCoordinates K).toRingHom).comp
        (WittVector.map (MvPolynomial.C : K →+* CurveWittPolynomial K)) =
      WittVector.map (p := p) (MvPolynomial.C : K →+* CoordPolynomial K fiveVariableWittDepth) :=
  RingHom.ext fun x => WittVector.ext fun n => by simp [WittVector.map_coeff, embedCurveWittCoordinates]

private theorem truncate_eval_eq2 {R ι : Type} [CommRing R] (n : ℕ)
    (F : MvPolynomial ι (WittVector p R)) (s t : ι → WittVector p R)
    (h : ∀ j, WittVector.truncate n (s j) = WittVector.truncate n (t j)) :
    WittVector.truncate n (MvPolynomial.eval s F) =
      WittVector.truncate n (MvPolynomial.eval t F) := by
  change WittVector.truncate n (MvPolynomial.eval₂ (RingHom.id _) s F) =
    WittVector.truncate n (MvPolynomial.eval₂ (RingHom.id _) t F)
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
  congr 1
  exact funext h

theorem witt_map_curve_variable (j : Fin 3) :
    WittVector.map (embedCurveWittCoordinates K).toRingHom (twoTermWittVariables p K j) = wittVariables p fiveVariableWittDepth K
      (curveVariableEmbedding j) := by
  refine WittVector.ext fun n => ?_
  rw [WittVector.map_coeff]
  match n with
  | 0 =>
    simp only [twoTermWittVariables, wittVariables, embedCurveWittCoordinates, WittVector.coeff_mk]
    exact MvPolynomial.rename_X _ _
  | 1 =>
    simp only [twoTermWittVariables, wittVariables, embedCurveWittCoordinates, WittVector.coeff_mk]
    exact MvPolynomial.rename_X _ _
  | n + 2 => simp [twoTermWittVariables, wittVariables]

theorem embed_curve_witt_coefficient (G : (MvPolynomial (Fin 2) (WittVector p K))[X])
    (m0 : WittVector p K) (i : ℕ) :
    embedCurveWittCoordinates K (curveWittCoefficient p K G i) = (wittSystemEvaluation p K G m0 0).coeff i := by
  have hu : WittVector.map (embedCurveWittCoordinates K).toRingHom ∘ twoTermWittVariables p K =
      wittVariables p fiveVariableWittDepth K ∘ curveVariableEmbedding :=
    funext witt_map_curve_variable
  have h : embedCurveWittCoordinates K (curveWittCoefficient p K G i) = (WittVector.map (embedCurveWittCoordinates K).toRingHom
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (twoTermWittVariables p K)
        (threeVariableEmbedding G))).coeff i := by
    rw [WittVector.map_coeff]
    rfl
  rw [h, MvPolynomial.eval₂_comp_left, witt_map_embedding_comp_constant, hu, wittSystemEvaluation,
    ← MvPolynomial.eval₂_rename, rename_curve_embedding]
  rfl

theorem witt_bezout_equation_coeff_zero (G : (MvPolynomial (Fin 2) (WittVector p K))[X])
    (m0 : WittVector p K) :
    (wittSystemEvaluation p K G m0 1).coeff 0 = MvPolynomial.C (wittReduction m0) -
      (MvPolynomial.X (wittCoordinateIndex 3 0) * MvPolynomial.X (wittCoordinateIndex 0 0) + MvPolynomial.X
        (wittCoordinateIndex 4 0) * MvPolynomial.X (wittCoordinateIndex 2 0)) := by
  have hc : ∀ x : WittVector p (CoordPolynomial K fiveVariableWittDepth), x.coeff 0 = WittVector.constantCoeff x :=
    fun _ => rfl
  have hr : curveRelations G m0 1 = MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 -
      MvPolynomial.X 4 * MvPolynomial.X 2 := rfl
  rw [wittSystemEvaluation, hr]
  simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
    MvPolynomial.eval₂_X]
  rw [hc]
  simp only [map_sub, map_mul]
  simp only [← hc, WittVector.map_coeff]
  rw [sub_sub]
  rfl

omit [Fact p.Prime] in
theorem eval_embed_curve_witt_coordinates (ζ : Fin 5 → WittVector p K) (P : CurveWittPolynomial K) :
    ev K fiveVariableWittDepth ζ (embedCurveWittCoordinates K P) = MvPolynomial.eval (curveWittCoordinateValues ζ) P := by
  rw [ev, embedCurveWittCoordinates, MvPolynomial.aeval_rename]
  rfl

theorem curve_witt_coeff_eval_eq_zero (G : (MvPolynomial (Fin 2) (WittVector p K))[X])
    (m0 : WittVector p K)
    (ζ : Fin 5 → WittVector p K) (hζ : MvPolynomial.eval ζ (curveRelations G m0 0) = 0) (i : ℕ)
      (hi : i < 2) :
    MvPolynomial.eval (curveWittCoordinateValues ζ) (curveWittCoefficient p K G i) = 0 := by
  have h1 : (WittVector.map (MvPolynomial.eval (curveWittCoordinateValues ζ))).comp
      (WittVector.map (MvPolynomial.C : K →+* CurveWittPolynomial K)) = RingHom.id (WittVector p K) :=
    RingHom.ext fun x => WittVector.ext fun n => by simp [WittVector.map_coeff]
  have e1 : MvPolynomial.eval (curveWittCoordinateValues ζ) (curveWittCoefficient p K G i) = (MvPolynomial.eval
      (fun j => WittVector.map (MvPolynomial.eval (curveWittCoordinateValues ζ)) (twoTermWittVariables p K j))
      (threeVariableEmbedding G)).coeff i := by
    rw [curveWittCoefficient, ← WittVector.map_coeff, MvPolynomial.eval₂_comp_left, h1]
    rfl
  have e2 : MvPolynomial.eval (ζ ∘ curveVariableEmbedding) (threeVariableEmbedding G) = 0 := by
    rw [← MvPolynomial.eval_rename, rename_curve_embedding]
    exact hζ
  have hWittMap := truncate_eval_eq2 2 (threeVariableEmbedding G)
    (fun j => WittVector.map (MvPolynomial.eval (curveWittCoordinateValues ζ)) (twoTermWittVariables p K j))
    (ζ ∘ curveVariableEmbedding) fun j => TruncatedWittVector.ext fun k => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
      fin_cases k <;> simp [twoTermWittVariables, curveWittCoordinateValues]
  rw [e1, ← WittVector.coeff_truncate _ ⟨i, hi⟩, hWittMap, e2, WittVector.coeff_truncate]
  exact WittVector.zero_coeff _ _ _

end PrimeField

private theorem curve_witt_weight_eq_div (a p : ℕ) (hp : (p : ℝ) ≠ 0) (v : Fin 3 × Fin 2) :
    fiveVariableWeights a (curveVariableEmbedding v.1) * coordWeight p (wittCoordinateIndex (curveVariableEmbedding v.1) v.2) =
      (curveWittWeights a p v : ℝ) / p := by
  obtain ⟨j, l⟩ := v
  fin_cases j <;> fin_cases l <;>
    simp [fiveVariableWeights, curveWeights, curveWittWeights, curveVariableEmbedding, wittCoordinateIndex, coordWeight] <;>
    field_simp

private theorem unit_witt_weight_le_div (a p : ℕ) (hp : (p : ℝ) ≠ 0) (ha : 1 ≤ a) (v : Fin 3 × Fin 2) :
    (1 : Fin 5 → ℝ) (curveVariableEmbedding v.1) * coordWeight p (wittCoordinateIndex (curveVariableEmbedding v.1) v.2) ≤
      (curveWittWeights a p v : ℝ) / p := by
  rw [← curve_witt_weight_eq_div a p hp v, Pi.one_apply]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold coordWeight; positivity)
  obtain ⟨j, l⟩ := v
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  fin_cases j <;> simp [fiveVariableWeights, curveVariableEmbedding, ha']

theorem embed_mem_weight_at_most {a p : ℕ} [Fact p.Prime] {K : Type} [Field K] (ω : Fin 5 → ℝ)
    (hω : ∀ v : Fin 3 × Fin 2,
      ω (curveVariableEmbedding v.1) * AuxiliaryTheory.CoordinateModels.WittPolynomials.coordWeight p (wittCoordinateIndex
        (curveVariableEmbedding v.1) v.2) ≤ (curveWittWeights a p v : ℝ) / p)
    {e : ℕ} {P : CurveWittPolynomial K} (hP : P.IsWeightedHomogeneous (curveWittWeights a p) e) :
    embedCurveWittCoordinates K P ∈ weightAtMost p fiveVariableWittDepth K ω ((e : ℝ) / p) := by
  rw [weightAtMost, MvPolynomial.mem_restrictSupport_iff]
  intro m hm
  obtain ⟨u, rfl, hu⟩ :=
    MvPolynomial.coeff_rename_ne_zero _ _ _ (MvPolynomial.mem_support_iff.mp hm)
  rw [Set.mem_ofPred_eq, indexWeight, weight_mapDomain, ← hP hu]
  simp only [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, smul_eq_mul, Nat.cast_mul,
    nsmul_eq_mul, Finset.sum_div, Function.comp_apply]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hω v) (Nat.cast_nonneg _)

theorem embed_mem_both_weight_bounds {a p : ℕ} [Fact p.Prime] {K : Type} [Field K] (ha : 1 ≤ a)
    {e : ℕ} {P : CurveWittPolynomial K} (hP : P.IsWeightedHomogeneous (curveWittWeights a p) e) :
    embedCurveWittCoordinates K P ∈ weightAtMost p fiveVariableWittDepth K (fiveVariableWeights a) ((e : ℝ) / p) ∧
      embedCurveWittCoordinates K P ∈ weightAtMost p fiveVariableWittDepth K 1 ((e : ℝ) / p) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact ⟨embed_mem_weight_at_most _ (fun v => (curve_witt_weight_eq_div a p hp v).le) hP,
    embed_mem_weight_at_most _ (unit_witt_weight_le_div a p hp ha) hP⟩

theorem frobeniusLift_X3 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] :
    wittFrobeniusSubstitution p fiveVariableWittDepth K (MvPolynomial.X 0) = embedCurveWittCoordinates K (MvPolynomial.X (0, 0)) ^ p := by
  rw [wittFrobeniusSubstitution, MvPolynomial.aeval_X, embedCurveWittCoordinates, MvPolynomial.rename_X]
  simp [wittVariables]
  rfl

end ArithBounds.Curves2
