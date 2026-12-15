/- Reading edition
Establishes basic membership facts for the local ring attached to a branch, such as
containing one and closure under subtraction, together with value bounds and unit-norm
properties of quadratic differentials.
-/

import P.SurfaceInequalities.L.LocalDropStatementInterfaces
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts
import P.SurfaceInequalities.N.NonarchimedeanMatrixAndOrthonormality

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.AdaptedBasisExistence

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F]
  {t : Ω} {X : Frame Ω F} {b : NormalizedPlace L t} {S : NodalConfiguration L} {M : GaussianRayAgreement Ω F S}

theorem regular_mul_gen_sq (k : ArithmeticCore.BogomolovMiyaokaYauTheory.GaloisBasis) (hB : FunctionFieldBase L t) (hM : IsAdaptedModel X b.1 M) {q : F} (hq : q ∈ X.R 2 0)
    {β : S.ComponentPlace} {x : Place5 Ω F} (hx : M.Over x β) : x.OrderAtLeast3 0 (q * M.gen X β ^ 2) := by
  by_cases hp : q * M.gen X β ^ 2 = 0
  · exact Or.inl hp
  have h0 : q ≠ 0 := fun h => hp (by rw [h, zero_mul])
  have hg := (k.form.realize L Ω F t hB X b S M hM.pre β 2 q).2.2.1 h0 x hx
  have hR := (k.saturated_of_lift_base.spaceMono Ω F ((2 : ℤ) • X.K + 0) q).1 hq x
  rw [x.upperTail_iff_of_ne_zero h0] at hR
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, add_zero] at hR
  rw [x.upperTail_iff_of_ne_zero hp]
  simp only [zpow_ofNat] at hg
  rw [hg]
  linarith

theorem mem_coordinateRing (k : ArithmeticCore.BogomolovMiyaokaYauTheory.GaloisBasis) (hB : FunctionFieldBase L t) (hM : IsAdaptedModel X b.1 M) {q : F} (hq : q ∈ X.R 2 0)
    (hn : gaussSupNorm X 2 b.1 q ≤ 1) (β : S.ComponentPlace) : q * M.gen X β ^ 2 ∈ M.CoordPolynomial β := by
  have hc := (k.form.gaussSupNorm L Ω F t hB X b S M hM.pre 2 (by norm_num) q hq).2
  have hg := k.form.realize L Ω F t hB X b S M hM.pre β 2 q
  simp only [zpow_ofNat] at hg
  rw [hc] at hn
  refine ⟨fun x hx => regular_mul_gen_sq k hB hM hq hx, ?_, ?_⟩
  · rw [hg.1]
    exact (Finset.le_sup (f := fun i => M.differentialNorm X 2 i q) (Finset.mem_univ _)).trans hn
  · rw [hg.2.1]
    exact (Finset.le_sup (f := fun i => M.differentialNorm X 2 i q) (Finset.mem_univ _)).trans hn

omit [Algebra L Ω] in
theorem one_mem_localRing (k : ArithmeticCore.BogomolovMiyaokaYauTheory.GaloisBasis) (β : S.ComponentPlace) : (1 : F) ∈ M.CoordPolynomial β := by
  refine ⟨fun x _ => ?_, by rw [map_one], by rw [map_one]⟩
  have := x.ordGe_zero_algebraMap k.saturated_of_lift_base.valZero (1 : Ω)
  rwa [map_one] at this

omit [Algebra L Ω] in
theorem sub_mem_localRing2 (k : ArithmeticCore.BogomolovMiyaokaYauTheory.GaloisBasis) {β : S.ComponentPlace} {a a' : F} (ha : a ∈ M.CoordPolynomial β) (ha' : a' ∈ M.CoordPolynomial β) :
    a - a' ∈ M.CoordPolynomial β :=
  ⟨fun x hx => x.bounded_sub8 k.saturated_of_lift_base.existence3 k.saturated_of_lift_base.dualSpan (ha.1 x hx) (ha'.1 x hx),
    (Valuation.map_sub _ _ _).trans (max_le ha.2.1 ha'.2.1),
    (Valuation.map_sub _ _ _).trans (max_le ha.2.2 ha'.2.2)⟩

omit [IsCurveFunctionField Ω F] in
theorem val_le_one_of_mem_local (hM : IsAdaptedModel X b.1 M) {β : S.ComponentPlace} {a : F} (ha : a ∈ M.CoordPolynomial β) {x : Place5 Ω F}
    (hx : M.Over x β) : b.1 (x.val a) ≤ 1 := by
  have h := (hM.value β a ha).2 x hx
  have e : x.val a = (x.val a - algebraMap L Ω (β.2.val (M.red β.1 a))) + algebraMap L Ω (β.2.val (M.red β.1 a)) := by
    ring
  rw [e]
  exact (b.1.map_add _ _).trans (max_le h.le (b.valuation_algebra_map_le_one12 _))

theorem val_sum_smul_mul_gen_sq (k : ArithmeticCore.BogomolovMiyaokaYauTheory.GaloisBasis) (hB : FunctionFieldBase L t) (hM : IsAdaptedModel X b.1 M) {β : S.ComponentPlace} {x : Place5 Ω F}
    (hx : M.Over x β) {ι : Type} (s : Finset ι) (a : ι → Ω) (q : ι → F) (hq : ∀ i, q i ∈ X.R 2 0) :
    x.val ((∑ i ∈ s, a i • q i) * M.gen X β ^ 2) = ∑ i ∈ s, a i * x.val (q i * M.gen X β ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, zero_mul, Finset.sum_empty]
    exact (x.val_eq_zero_iff k.saturated_of_lift_base (Or.inl rfl)).2 (Or.inl rfl)
  | insert j s hj ih =>
    have hs : ∑ i ∈ s, a i • q i ∈ X.R 2 0 := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hq i)
    rw [Finset.sum_insert hj, Finset.sum_insert hj, add_mul,
      x.val_add16 k.saturated_of_lift_base.existence3 k.saturated_of_lift_base.dualSpan k.saturated_of_lift_base.valZero k.saturated_of_lift_base.valMul
        (regular_mul_gen_sq k hB hM (Submodule.smul_mem _ _ (hq j)) hx) (regular_mul_gen_sq k hB hM hs hx), ih, smul_mul_assoc,
      x.val_smul2 k.saturated_of_lift_base _ (regular_mul_gen_sq k hB hM (hq j) hx)]

theorem unitSubmodule (k : ArithmeticCore.BogomolovMiyaokaYauTheory.GaloisBasis) (hB : FunctionFieldBase L t) (hM : IsAdaptedModel X b.1 M) {P : Finset S.ComponentPlace}
    (hP : ArithmeticCore.BogomolovMiyaokaYauTheory.FreeSplitConfiguration X b.1 M P) (hfin : Module.Finite Ω (X.R 2 0)) :
    ValuedFunctionFields.HasOrthogonalBasis b.1 (gaussSupNorm X 2 b.1) (X.R 2 0) := by
  obtain ⟨i₀⟩ := S.pos
  have := k.saturated_of_lift_base.liftExt L (S.K i₀)
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (Place5 L (S.K i₀)))
  have hD : X.D (M.z i₀) ≠ 0 := by
    intro hD
    obtain ⟨s₃, -, -, hGen⟩ := hP.gen ⟨i₀, P₀⟩
    have hg := (k.form.realize L Ω F t hB X b S M hM.pre ⟨i₀, P₀⟩ 3 s₃).1
    have h0 : M.differentialNorm X 3 i₀ s₃ = 0 := by simp [GaussianRayAgreement.differentialNorm, hD]
    simp only [zpow_ofNat] at hg
    rw [h0, Valuation.zero_iff] at hg
    apply hGen
    rw [hg, (hM.regularMem _ 0 (by simp)).2 (by simp)]
    exact (P₀.val_eq_zero_iff k.saturated_of_lift_base (Or.inl rfl)).2 (Or.inl rfl)
  have hs : (fun i => (X.D (M.z i) ^ (2 : ℤ))⁻¹) ≠ 0 := by
    intro h
    have := congrFun h i₀
    simp [hD] at this
  refine (hM.dim _ (X.R 2 0) hs hfin).congr fun q hq => ?_
  rw [(k.form.gaussSupNorm L Ω F t hB X b S M hM.pre 2 (by norm_num) q hq).2]
  simp [GaussianRayAgreement.differentialNorm, div_eq_mul_inv]

theorem val_mul_gen_sq_le_norm (k : ArithmeticCore.BogomolovMiyaokaYauTheory.GaloisBasis) (hB : FunctionFieldBase L t) (hM : IsAdaptedModel X b.1 M)
    (hSpan50 : ValuedFunctionFields.HasOrthogonalBasis b.1 (gaussSupNorm X 2 b.1) (X.R 2 0)) {q : F} (hq : q ∈ X.R 2 0) {β : S.ComponentPlace}
    {x : Place5 Ω F} (hx : M.Over x β) : b.1 (x.val (q * M.gen X β ^ 2)) ≤ gaussSupNorm X 2 b.1 q := by
  obtain ⟨r, f, hs, hf⟩ := hSpan50
  have hfR : ∀ i, f i ∈ X.R 2 0 := fun i => hs ▸ Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨a, rfl⟩ := IsOrthonormal2.mem_span_of q (hs ▸ hq)
  rw [val_sum_smul_mul_gen_sq k hB hM hx _ a f hfR, hf]
  refine b.1.map_sum_le fun i _ => ?_
  rw [map_mul]
  refine (mul_le_of_le_one_right zero_le ?_).trans (Finset.le_sup (f := fun j => b.1 (a j)) (Finset.mem_univ i))
  exact val_le_one_of_mem_local hM (mem_coordinateRing k hB hM (hfR i) (hf.apply i).le β) hx

theorem val_add_val_mul_gen_sq_le_norm (k : ArithmeticCore.BogomolovMiyaokaYauTheory.GaloisBasis) (hB : FunctionFieldBase L t) (hM : IsAdaptedModel X b.1 M)
    (hSpan50 : ValuedFunctionFields.HasOrthogonalBasis b.1 (gaussSupNorm X 2 b.1) (X.R 2 0)) {q : F} (hq : q ∈ X.R 2 0) {β : S.ComponentPlace}
    {x x' : Place5 Ω F} (hx : M.Over x β) (hx' : M.Over x' β) :
    b.1 (x.val (q * M.gen X β ^ 2) + x'.val (q * M.gen X β ^ 2)) ≤ gaussSupNorm X 2 b.1 q :=
  (b.1.map_add _ _).trans (max_le (val_mul_gen_sq_le_norm k hB hM hSpan50 hq hx) (val_mul_gen_sq_le_norm k hB hM hSpan50 hq hx'))

theorem involution_not_mem_of_mem (k : ArithmeticCore.BogomolovMiyaokaYauTheory.GaloisBasis) (hB : FunctionFieldBase L t) (hM : IsAdaptedModel X b.1 M) {P : Finset S.ComponentPlace}
    (hP : ArithmeticCore.BogomolovMiyaokaYauTheory.FreeSplitConfiguration X b.1 M P) : ∀ β ∈ P, S.other4 β ∉ P := by
  intro β hβ hβ'
  obtain ⟨φ, hφ, hn, hFree⟩ := hP.free β hβ
  have hBetaMem : β ∈ S.nodeSupport2 := hP.sub hβ
  have hMovesBeta : S.other4 β ≠ β := by
    unfold NodalConfiguration.nodeSupport2 at hBetaMem
    exact (Set.Finite.mem_toFinset _).1 hBetaMem
  have h1 := hFree β hβ
  have h2 := hFree (S.other4 β) hβ'
  simp only [↓reduceIte] at h1
  simp only [hMovesBeta, ↓reduceIte] at h2
  rw [(k.model.jetData L Ω F t hB X b S M hM.pre β hBetaMem).1, neg_sq] at h2
  have h3 := hM.node_values_agree b.2.1 (mem_coordinateRing k hB hM hφ hn β)
  rw [h1, h2] at h3
  exact one_ne_zero h3

theorem finrank_quadratic_sections_pos (k : ArithmeticCore.BogomolovMiyaokaYauTheory.GaloisBasis) (hg : 2 ≤ genus2 Ω F) : 0 < finrank Ω (X.R 2 0) := by
  have h0 : (0 : Divisor2 Ω F).indexWeight = 0 := by simp [Divisor2.indexWeight]
  have hK := k.saturated_of_lift_base.degreeAdd Ω F X
  have hd := k.saturated_of_lift_base.weightData Ω F ((2 : ℤ) • X.K + 0) (by
    rw [Divisor2.degree_add3, Divisor2.degree_zsmul, hK, h0]
    have : (2 : ℤ) ≤ genus2 Ω F := by exact_mod_cast hg
    linarith)
  have hR : (finrank Ω (X.R 2 0) : ℤ) = _ := hd
  rw [Divisor2.degree_add3, Divisor2.degree_zsmul, hK, h0] at hR
  have : (2 : ℤ) ≤ genus2 Ω F := by exact_mod_cast hg
  have : (0 : ℤ) < finrank Ω (X.R 2 0) := by rw [hR]; linarith
  exact_mod_cast this

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.AdaptedBasisExistence
