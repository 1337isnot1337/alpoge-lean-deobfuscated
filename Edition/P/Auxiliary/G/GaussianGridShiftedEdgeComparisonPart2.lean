/- Reading edition
Builds grid tensor configurations from planar points and compares their exponential
quantities with versions extended by a shifted vertical edge, using support-integral
increments and explicit exp(δ·log|Ω|/G) factors.
-/

module

public import P.Auxiliary.P.ProductGridTensorsAndExponentEvaluationPart2
import P.Auxiliary.E.ExtensionExponentUpperAndLowerBoundsPart2
import P.Auxiliary.S.SupportFunctionsOfSpecialConfigurations

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.GaussianLimit
open Flat (halfSupportIntegral)

def integerLogHeight (δ : ℝ) : EuclideanPlane := !₂[-δ, 0]

def shiftedEdge (δ : ℝ) : Fin 2 → EuclideanPlane := ![integerLogHeight δ, integerLogHeight δ + !₂[0, 1]]

def unitEdge : Fin 2 → EuclideanPlane := ![0, 0 + !₂[0, 1]]

private theorem unitEdge_eq : unitEdge = ![0, !₂[0, 1]] := by
  simp [unitEdge]

private theorem shiftedEdge_eq (δ : ℝ) : shiftedEdge δ = ![!₂[-δ, 0], !₂[-δ, 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shiftedEdge, integerLogHeight]

private theorem integral_shiftedEdge_increment {δ : ℝ} (hδ : 0 ≤ δ) : halfSupportIntegral (Sum.elim unitEdge (shiftedEdge δ)) - halfSupportIntegral unitEdge = δ :=
    by
  have h : Set.range (Sum.elim unitEdge (shiftedEdge δ)) = Set.range ![!₂[-δ, 0], !₂[0, 0], !₂[-δ, 1], !₂[0,
      1]] := by
    rw [Set.Sum.elim_range, unitEdge_eq, shiftedEdge_eq]
    simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty]
    ext p; simp only [Set.mem_union, Set.mem_singleton_iff]
    have : (0 : EuclideanPlane) = !₂[0, 0] := by ext i; fin_cases i <;> simp
    rw [this]; tauto
  rw [halfSupport_congr_range _ _ h, halfSupport_trapezoid (by linarith) (by linarith) zero_le_one, unitEdge_eq, halfSupport_pair,
    dist_comm, dist_zero_right, SupportFunction.plane_norm_eq_sqrt]
  simp; ring

private theorem le_integral_increment {V : Type} [Fintype V] {δ : ℝ} (hδ : 0 ≤ δ) (y : V → EuclideanPlane) {u v : V} (hu
    : y u = 0)
    (hWitness : y v = 0 + !₂[0, 1]) (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ 1) :
    δ ≤ halfSupportIntegral (Sum.elim y (shiftedEdge δ)) - halfSupportIntegral y := by
  have : Nonempty V := ⟨u⟩
  have hb : ∀ {W : Type} [Fintype W] (f : W → EuclideanPlane), Bornology.IsBounded (Set.range f) :=
    fun f => (Set.finite_range f).isBounded
  refine (integral_shiftedEdge_increment hδ).symm.trans_le ?_
  rw [halfSupport_eq_halfPerimeter, halfSupport_eq_halfPerimeter, halfSupport_eq_halfPerimeter, halfSupport_eq_halfPerimeter]
  refine SupportFunction.half_support_sub_le_of_support_sub_le (hb _) (hb _) (hb _) (hb _) fun θ => ?_
  have hyL : ∀ w, directionalProjection θ (y w) ≤ supportFunction (Set.range (Sum.elim y (shiftedEdge δ))) θ :=
    fun w => SupportFunction.projection_le_range_support (Sum.elim y (shiftedEdge δ)) (Sum.inl w) θ
  rcases le_total 0 (Real.cos θ) with hc | hc
  ·
    have h1 : supportFunction (Set.range (Sum.elim unitEdge (shiftedEdge δ))) θ ≤ supportFunction (Set.range unitEdge) θ := by
      refine SupportFunction.range_support_le fun w => ?_
      rcases w with i | i
      · exact SupportFunction.projection_le_range_support _ i θ
      · refine le_trans ?_ (SupportFunction.projection_le_range_support _ i θ)
        rw [unitEdge_eq, shiftedEdge_eq]
        fin_cases i <;> simp [directionalProjection] <;> nlinarith [mul_nonneg hδ hc]
    linarith [SupportFunction.range_support_le hyL]
  ·
    have h1 : supportFunction (Set.range (Sum.elim unitEdge (shiftedEdge δ))) θ ≤
        supportFunction (Set.range (Sum.elim y (shiftedEdge δ))) θ := by
      refine SupportFunction.range_support_le fun w => ?_
      rcases w with i | i
      · rw [unitEdge_eq]
        fin_cases i
        · simpa [hu] using hyL u
        · simpa [hWitness] using hyL v
      · exact SupportFunction.projection_le_range_support (Sum.elim y (shiftedEdge δ)) (Sum.inr i) θ
    have h2 : supportFunction (Set.range y) θ ≤ supportFunction (Set.range unitEdge) θ := by
      refine SupportFunction.range_support_le fun w => ?_
      rw [unitEdge_eq, SupportFunction.support_pair]
      exact SupportFunction.projection_le_vertical_endpoints (mul_nonpos_of_nonneg_of_nonpos (hy w).1 hc) (hy w).2.1
        (hy w).2.2
    linarith

private theorem halfSupportIntegral_sub {δ : ℝ} (hδ : 0 ≤ δ) {t t' : EuclideanPlane} (h : t' = integerLogHeight δ + t) :
    halfSupportIntegral (Sum.elim (fun _ : Unit => t) fun _ : Unit => t') - halfSupportIntegral (fun _ : Unit => t) = δ := by
  have hr : Set.range (Sum.elim (fun _ : Unit => t) fun _ : Unit => t') = Set.range ![t, t'] := by
    simp [Set.Sum.elim_range, Matrix.range_cons, Set.union_comm]
  rw [halfSupport_congr_range _ _ hr, halfSupport_pair, halfSupport_const, h, add_comm, dist_self_add_right,
    SupportFunction.plane_norm_eq_sqrt]
  simp [integerLogHeight, Real.sqrt_sq hδ]

private theorem zero_mem_segment {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) :
    (0 : EuclideanPlane) ∈ segment ℝ (integerLogHeight δ) !₂[x, 0] := by
  have hp : 0 < x + δ := by linarith
  refine ⟨x / (x + δ), δ / (x + δ), by positivity, by positivity, by field_simp, ?_⟩
  ext i; fin_cases i
  · simp [integerLogHeight]; field_simp; ring
  · simp [integerLogHeight]

variable (F : Flat) {q : ℕ} {n : Fin q → ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix κ ι ℚ)

def horizontalPoints (x : Fin q → ℝ) (r : Fin q) : EuclideanPlane := !₂[x r, 0]

abbrev gridConfig (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (p₀ : EuclideanPlane) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι →
    Fin q → ℝ)
    (c : ι → ℝ) : WeightedTensor :=
  matrixPair 1 (fun k => tupleCompatibility n p₀ (horizontalPoints (z k)) (d k)) (fun i => tupleCompatibility n p₀ (horizontalPoints (x i)) (c i)) m

abbrev gridAssignment2 (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (p₀ : EuclideanPlane) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι
    → Fin q → ℝ)
    (c : ι → ℝ) : (κ × ι) × CoordinateIndex n → ∀ v, (gridConfig n m p₀ z d x c).X v :=
  matrixPairEncoding 1 m (fun k => tupleEncoding p₀ (horizontalPoints (z k)) (d k)) fun i => tupleEncoding p₀ (horizontalPoints (x i)) (c i)

variable (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ) (c : ι → ℝ)

theorem gridAssignment_spec (p₀ : EuclideanPlane) : HasWeightedRepresentation (gridConfig n m p₀ z d x c) (fun σ => m σ.1.1 σ.1.2) (gridAssignment2 n m p₀
    z d x c) :=
  matrix_pair_representation _ _ (fun _ => deterministic_tuple_compatibility _ _ _) fun _ => deterministic_tuple_compatibility _ _ _

theorem gridConfig_weight (p₀ : EuclideanPlane) (σ) : (gridConfig n m p₀ z d x c).UpperStack (gridAssignment2 n m p₀ z d x c σ) =
    d σ.1.1 + c σ.1.2 - 1 * Real.log (Fintype.card (CoordinateIndex n)) := by
  rw [matrix_pair_upper_stack, upper_stack_tuple_compatibility, upper_stack_tuple_compatibility]

private theorem embedCoord_congr {A : Type} {a : ι → Compatibility A} (ψ : ∀ i, A → ∀ l, (a i).X l) {i i' : ι} {ω
    ω' : A}
    (hi : i = i') (hω : ω = ω') (l) : blockEncoding a ψ (i, ω) l = blockEncoding a ψ (i', ω') l := by
  subst hi hω; rfl

private theorem grid_assignment_determines_endpoints (p₀ : EuclideanPlane) :
    DeterminesAt (gridConfig n m p₀ z d x c) (gridAssignment2 n m p₀ z d x c) p₀ (fun σ => (σ.1.2, σ.2)) ∧
      DeterminesAt (gridConfig n m p₀ z d x c) (gridAssignment2 n m p₀ z d x c) (p₀ + !₂[0, 1]) fun σ => (σ.1.1, σ.2)
          := by
  exact ⟨matrix_pair_determines_right (ψ := fun i => tupleEncoding p₀ (horizontalPoints (x i)) (c i)) (b := fun k => tupleCompatibility n p₀ (horizontalPoints (z k))
      (d k))
      1 m fun _ => ⟨none, rfl, fun _ _ => id⟩,
    matrix_pair_determines_shifted_left (χ := fun k => tupleEncoding p₀ (horizontalPoints (z k)) (d k)) (a := fun i => tupleCompatibility n p₀ (horizontalPoints (x i)) (c i))
      1 m fun _ => ⟨none, rfl, fun _ _ => id⟩⟩

abbrev extendedGridConfig (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (δ : ℝ) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι →
    Fin q → ℝ)
    (c : ι → ℝ) : WeightedTensor :=
  ext (gridConfig n m 0 z d x c) (fun σ => m σ.1.1 σ.1.2) (gridAssignment2 n m 0 z d x c) Prod.snd (shiftedEdge δ)

instance : MulAction.IsPretransitive (∀ r, Equiv.Perm (Fin (n r))) (CoordinateIndex n) :=
  ⟨fun ω ω' => ⟨fun r => Equiv.swap (ω r) (ω' r), funext fun _ => Equiv.swap_apply_left _ _⟩⟩

theorem grid_ex_mul_le_extended {δ : ℝ} (hδ : 0 ≤ δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r, 0 ≤ x i r) {G : ℝ}
    (hG : 0 < G) :
    (gridConfig n m 0 z d x c).ex F G * Real.exp (δ * Real.log (Fintype.card (CoordinateIndex n)) / G) ≤
      (extendedGridConfig n m δ z d x c).ex F G := by
  have hV := le_integral_increment hδ (gridConfig n m 0 z d x c).y (u := Sum.inr none) (v := Sum.inl none) rfl rfl
      ?_
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ ?_) (HasWeightedRepresentation.le_ex_extension_of_transitive_action (I := κ × ι) (M := CoordinateIndex n)
      (μ := fun p => m p.1 p.2) F (Γ := ∀ r, Equiv.Perm (Fin (n r))) (gridAssignment_spec m z d x c 0) ?_ ?_
          (Sum.inr none)
      ((grid_assignment_determines_endpoints (n := n) m z d x c 0).1.mono fun _ _ h => (Prod.ext_iff.1 h).2) (shiftedEdge δ) hG)
    · gcongr
    · unfold WeightedTensor.ex; split_ifs <;> positivity
    · rintro ((_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩)) g s s' h <;>
        simp only [gridAssignment2, matrixPairEncoding, blockEncoding, tupleEncoding] at h ⊢ <;> grind [Pi.smul_apply']
    · rintro ((_ | ⟨k, l⟩) | (_ | ⟨i, l⟩)) g s
      · rfl
      · by_cases hk : k = s.1.1 <;> simp [gridAssignment2, matrixPairEncoding, blockEncoding, hk]
        rfl
      · rfl
      · by_cases hi : i = s.1.2 <;> simp [gridAssignment2, matrixPairEncoding, blockEncoding, hi]
        rfl
  rintro ((_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩)) <;> simp [gridConfig, matrixPair, contract2, Compatibility.matrixBlock, tupleCompatibility, horizontalPoints,
      WeightedTensor.up, hz, hx]

theorem extended_ex_le_grid_mul [Nonempty (CoordinateIndex n)] {δ : ℝ} (hδ : 0 ≤ δ) {G : ℝ} (hG : 0 < G) :
    (extendedGridConfig n m δ z d x c).ex F G ≤
      (gridConfig n m 0 z d x c).ex F G * Real.exp (δ * Real.log (Fintype.card (CoordinateIndex n)) / G) := by
  have h := (gridAssignment_spec (n := n) m z d x c 0).ex_extension_le F Prod.snd unitEdge (fun u => ?_) (shiftedEdge δ) hG
  · rwa [integral_shiftedEdge_increment hδ] at h
  fin_cases u
  · exact (grid_assignment_determines_endpoints (n := n) m z d x c 0).1.mono fun _ _ h => (Prod.ext_iff.1 h).2
  · exact (grid_assignment_determines_endpoints (n := n) m z d x c 0).2.mono fun _ _ h => (Prod.ext_iff.1 h).2

abbrev projectedLift (n : Fin q → ℕ) (δ : ℝ) (x : Fin q → ℝ) (c : ℝ) : Compatibility (CoordinateIndex n) :=
  (tupleCompatibility n (integerLogHeight δ) (horizontalPoints x) c).extend_labels2 (fun r => Fin (n r)) (fun r ω => ω r) fun _ => 0

abbrev projectedLiftMap (n : Fin q → ℕ) (δ : ℝ) (x : Fin q → ℝ) (c : ℝ) : CoordinateIndex n → ∀ l, (projectedLift n δ x c).X l
    :=
  extendedEncoding (fun r => Fin (n r)) (fun r ω => ω r) (fun _ => 0) (tupleEncoding (integerLogHeight δ) (horizontalPoints x) c)

theorem projectedLift_spec [Nonempty (CoordinateIndex n)] {δ : ℝ} (hδ : 0 < δ) {x : Fin q → ℝ} (hx : ∀ r, 0 ≤ x r)
    (c : ℝ) :
    (projectedLift n δ x c).IsAttachRefinement (tupleCompatibility n (integerLogHeight δ) (horizontalPoints x) c) := by
  obtain ⟨inhabitant⟩ := ‹Nonempty (CoordinateIndex n)›
  refine ⟨Fin q, inferInstance, fun r => Fin (n r), inferInstance, fun r ω => ω r, fun _ => 0,
    Relation.ReflTransGen.refl, fun r => ⟨{none, some r}, fun l => match l with
      | none => fun y => y r
      | some i => fun y => Function.update inhabitant i y r, ?_, fun ω y hy l hl => ?_⟩⟩
  · refine segment_subset_convexHull ?_ ?_ (zero_mem_segment (x := x r) hδ (hx r))
    exacts [⟨none, Or.inl rfl, rfl⟩, ⟨some r, Or.inr rfl, rfl⟩]
  · obtain rfl := (deterministic_tuple_compatibility (integerLogHeight δ) (horizontalPoints x) c).eq hy
    obtain rfl | rfl := hl
    · rfl
    · simp [tupleEncoding]

theorem extended_ex_le_shifted [Nonempty (CoordinateIndex n)] {δ : ℝ} (hδ : 0 < δ) (hz : ∀ k r, 0 ≤ z k r) (hx :
    ∀ i r, 0 ≤ x i r)
    (e : ℝ) {G : ℝ} (hG : 0 < G) : (extendedGridConfig n m δ z d x c).ex F G ≤
      Real.exp (2 * e / G) * (gridConfig n m (integerLogHeight δ) z (fun k => d k - e) x fun i => c i - e).ex F G := by
  let shiftMap2 := fun k => projectedLiftMap n δ (z k) (d k - e)
  let columnVec := fun i => projectedLiftMap n δ (x i) (c i - e)
  have hcol : DeterminesAt _ (matrixPairEncoding 1 m shiftMap2 columnVec) 0 fun σ => (σ.1.2, σ.2) := fun s s' h =>
    Prod.ext (determines_coordinate (φ := matrixPairEncoding 1 m shiftMap2 columnVec) (Sum.inr none) s s' h) (funext fun r =>
      congrArg Prod.snd (matrix_pair_determines_right (χ := shiftMap2) (ψ := columnVec) (component2 := fun ω => ω r) 1 m
        (fun _ => ⟨Sum.inr r, rfl, fun _ _ => id⟩) s s' h))
  have hColDet : DeterminesAt _ (matrixPairEncoding 1 m shiftMap2 columnVec) (0 + !₂[0, 1]) fun σ => (σ.1.1, σ.2) := fun s s' h =>
    Prod.ext (determines_coordinate (φ := matrixPairEncoding 1 m shiftMap2 columnVec) (Sum.inl none) s s' h) (funext fun r =>
      congrArg Prod.snd (matrix_pair_determines_shifted_left (χ := shiftMap2) (ψ := columnVec) (component2 := fun ω => ω r) 1 m
        (fun _ => ⟨Sum.inr r, rfl, fun _ _ => id⟩) s s' h))
  have h1 := (extension_representation (μ := fun σ => m σ.1.1 σ.1.2) (φ := gridAssignment2 n m 0 z d x c)
    Prod.snd (shiftedEdge δ)).ex_le (matrix_pair_representation 1 m (χ := shiftMap2) (ψ := columnVec) (fun _ => (deterministic_tuple_compatibility _ _
        _).extend_labels2 _ _ _)
      fun _ => (deterministic_tuple_compatibility _ _ _).extend_labels2 _ _ _) ?_ (c := 2 * e) ?_ F hG
  · refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    exact ex_le_of_refines F hG (fun k => projectedLift_spec hδ (hz k) _) (fun i => projectedLift_spec hδ (hx
        i) _) m
  · rintro (((_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩)) | j)
    · exact hColDet.mono fun _ _ h => (Prod.ext_iff.1 h).1
    · exact hColDet.mono fun _ _ h => embedCoord_congr (a := fun k => tupleCompatibility n 0 (horizontalPoints (z k)) (d k))
        (fun k => tupleEncoding 0 (horizontalPoints (z k)) (d k)) (Prod.ext_iff.1 h).1 (Prod.ext_iff.1 h).2 (some ⟨k,
            none⟩)
    · exact (determines_coordinate (φ := matrixPairEncoding 1 m shiftMap2 columnVec) (Sum.inl (some ⟨k, Sum.inl (some r)⟩))).mono
        fun _ _ => id
    · exact hcol.mono fun _ _ h => (Prod.ext_iff.1 h).1
    · exact hcol.mono fun _ _ h => embedCoord_congr (a := fun i => tupleCompatibility n 0 (horizontalPoints (x i)) (c i))
        (fun i => tupleEncoding 0 (horizontalPoints (x i)) (c i)) (Prod.ext_iff.1 h).1 (Prod.ext_iff.1 h).2 (some ⟨i,
            none⟩)
    · exact (determines_coordinate (φ := matrixPairEncoding 1 m shiftMap2 columnVec) (Sum.inr (some ⟨i, Sum.inl (some r)⟩))).mono
        fun _ _ => id
    · fin_cases j
      · exact (matrix_pair_determines_right (χ := shiftMap2) (ψ := columnVec) (component2 := id) 1 m fun _ => ⟨Sum.inl none, rfl, fun _ _
          => id⟩).mono
          fun _ _ h => (Prod.ext_iff.1 h).2
      · exact (matrix_pair_determines_shifted_left (χ := shiftMap2) (ψ := columnVec) (component2 := id) 1 m fun _ => ⟨Sum.inl none, rfl, fun _ _
          => id⟩).mono
          fun _ _ h => (Prod.ext_iff.1 h).2
  · intro s
    simp only [shiftMap2, columnVec, upper_stack_extension_encoding, matrix_pair_upper_stack, upper_stack_extended_encoding, upper_stack_tuple_compatibility]
    linarith

theorem shifted_ex_le_extended {δ : ℝ} (hδ : 0 ≤ δ) (e : ℝ) {G : ℝ} (hG : 0 < G) :
    (gridConfig n m (integerLogHeight δ) z (fun k => d k - e) x fun i => c i - e).ex F G ≤
      Real.exp (-(2 * e) / G) * ((extendedGridConfig n m δ z d x c).ex F G *
        Real.exp (δ * Real.log (Fintype.card (Option ι)) / G) *
          Real.exp (δ * Real.log (Fintype.card (Option κ)) / G)) := by
  let μ : (κ × ι) × CoordinateIndex n → ℚ := fun σ => m σ.1.1 σ.1.2
  let φ₁ := extensionEncoding (gridConfig n m 0 z d x c) μ (gridAssignment2 n m 0 z d x c) Prod.snd (shiftedEdge δ)
  let a₂ := ext (extendedGridConfig n m δ z d x c) μ φ₁ (fun σ => some σ.1.2) fun _ : Unit => integerLogHeight δ
  let φ₂ := extensionEncoding (extendedGridConfig n m δ z d x c) μ φ₁ (fun σ => some σ.1.2) fun _ : Unit => integerLogHeight δ
  let φ₃ := extensionEncoding a₂ μ φ₂ (fun σ => some σ.1.1) fun _ : Unit => integerLogHeight δ + !₂[0, 1]
  have k₀ := grid_assignment_determines_endpoints (n := n) m z d x c 0
  have e₂ := (extension_representation (μ := μ) (φ := gridAssignment2 n m 0 z d x c) Prod.snd
    (shiftedEdge δ)).ex_extension_le F (fun σ => some σ.1.2) (fun _ : Unit => 0)
      (fun _ => (k₀.1.ext _ _).mono fun _ _ h => congrArg some (Prod.ext_iff.1 h).1) (fun _ : Unit
          => integerLogHeight δ) hG
  have e₃ := (extension_representation (μ := μ) (φ := φ₁) (fun σ => some σ.1.2)
    fun _ : Unit => integerLogHeight δ).ex_extension_le F (fun σ => some σ.1.1) (fun _ : Unit => 0 + !₂[0, 1])
      (fun _ => ((k₀.2.ext _ _).ext _ _).mono fun _ _ h => congrArg some (Prod.ext_iff.1 h).1)
      (fun _ : Unit => integerLogHeight δ + !₂[0, 1]) hG
  have hDetSnd : DeterminesAt _ φ₃ (integerLogHeight δ) Prod.snd := ((extension_determines_label _ _ 0).ext _ _).ext _ _
  have hA1 : DeterminesAt _ φ₃ (integerLogHeight δ + !₂[0, 1]) Prod.snd :=
    ((extension_determines_label _ _ 1).ext _ _).ext _ _
  have hB0 : DeterminesAt _ φ₃ (integerLogHeight δ) fun σ => some σ.1.2 := (extension_determines_label _ _ ()).ext _ _
  have hB1 : DeterminesAt _ φ₃ (integerLogHeight δ + !₂[0, 1]) fun σ => some σ.1.1 := extension_determines_label _ _ ()
  rw [halfSupportIntegral_sub hδ (add_zero _).symm] at e₂
  rw [halfSupportIntegral_sub hδ (congrArg (integerLogHeight δ + ·) (zero_add _).symm)] at e₃
  have e₄ := (gridAssignment_spec m z (fun k => d k - e) x (fun i => c i - e) (integerLogHeight δ)).ex_le
    (extension_representation (a := a₂) (μ := μ) (φ := φ₂) (fun σ => some σ.1.1) fun _ : Unit => integerLogHeight δ + !₂[0, 1])
        ?_ (c := -(2 * e)) ?_ F hG
  · exact e₄.trans (mul_le_mul_of_nonneg_left (e₃.trans (mul_le_mul_of_nonneg_right e₂
      (Real.exp_pos _).le))
      (Real.exp_pos _).le)
  · rintro ((_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩))
    · exact (((k₀.2.ext _ _).ext _ _).ext _ _).mono fun _ _ h => (Prod.ext_iff.1 h).1
    · exact fun s s' h => embedCoord_congr (a := fun k => tupleCompatibility n (integerLogHeight δ) (horizontalPoints (z k)) (d k - e))
        (fun k => tupleEncoding (integerLogHeight δ) (horizontalPoints (z k)) (d k - e)) (Option.some.inj (hB1 s s' h)) (hA1 s s' h)
            (some ⟨k, none⟩)
    · exact ((((determines_coordinate (φ := gridAssignment2 n m 0 z d x c) (Sum.inl (some ⟨k, some r⟩))).ext _ _).ext
        _ _).ext _ _).mono
        fun _ _ => id
    · exact (((k₀.1.ext _ _).ext _ _).ext _ _).mono fun _ _ h => (Prod.ext_iff.1 h).1
    · exact fun s s' h => embedCoord_congr (a := fun i => tupleCompatibility n (integerLogHeight δ) (horizontalPoints (x i)) (c i - e))
        (fun i => tupleEncoding (integerLogHeight δ) (horizontalPoints (x i)) (c i - e)) (Option.some.inj (hB0 s s' h)) (hDetSnd s s' h)
            (some ⟨i, none⟩)
    · exact ((((determines_coordinate (φ := gridAssignment2 n m 0 z d x c) (Sum.inr (some ⟨i, some r⟩))).ext _ _).ext
        _ _).ext _ _).mono
        fun _ _ => id
  · intro s
    simp only [a₂, φ₂, φ₁, μ, extendedGridConfig, upper_stack_extension_encoding, gridConfig_weight]
    linarith

theorem shifted_ex_comparison [Nonempty (CoordinateIndex n)] {δ : ℝ} (hδ : 0 < δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r,
    0 ≤ x i r) :
    let e := δ / 2 * Real.log (Fintype.card (CoordinateIndex n))
    let L := (gridConfig n m (integerLogHeight δ) z (fun k => d k - e) x fun i => c i - e).ex F 1
    let H := (gridConfig n m 0 z d x c).ex F 1
    H ≤ L ∧ L * Real.exp (-(δ * (Real.log (Fintype.card (Option ι)) + Real.log (Fintype.card
        (Option κ))))) ≤ H := by
  intro e L H
  have hΛ : 2 * e = δ * Real.log (Fintype.card (CoordinateIndex n)) := by simp only [e]; ring
  have h1 := grid_ex_mul_le_extended (n := n) F m z d x c hδ.le hz hx one_pos
  have h2 := extended_ex_le_shifted (n := n) F m z d x c hδ hz hx e one_pos
  have h3 := extended_ex_le_grid_mul (n := n) F m z d x c hδ.le one_pos
  have h4 := shifted_ex_le_extended (n := n) F m z d x c hδ.le e one_pos
  simp only [div_one, hΛ] at h1 h2 h3 h4
  refine ⟨le_of_mul_le_mul_right (h1.trans (h2.trans_eq (mul_comm _ _))) (Real.exp_pos _), ?_⟩
  have hL : L ≤ H * (Real.exp (δ * Real.log (Fintype.card (Option ι))) *
      Real.exp (δ * Real.log (Fintype.card (Option κ)))) := by
    refine h4.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h3
      (Real.exp_pos _).le) (Real.exp_pos _).le) (Real.exp_pos _).le).trans_eq ?_)
    rw [Real.exp_neg]
    field_simp
    rfl
  rwa [mul_add, neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, ← mul_inv, ← div_eq_mul_inv,
    div_le_iff₀ (by positivity)]

end AuxiliaryTheory.PlanarValuation.GaussianLimit
