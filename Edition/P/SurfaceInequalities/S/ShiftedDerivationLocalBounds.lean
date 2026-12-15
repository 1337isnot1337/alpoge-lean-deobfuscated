/- Reading edition
Studies derivations shifted by multiples of the frame derivation, proving valuation bounds
on constants and local rings, nonvanishing derivatives of parameters, and existence of an
integral shift.
-/

import P.SurfaceInequalities.L.LocalDropStatementInterfaces
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

namespace DerivationCompatibility

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def shift (a : Derivation ℤ F F) (X : Frame Ω F) (θ : F) : Derivation ℤ F F :=
  a - θ • X.D.restrictScalars ℤ

theorem shift_apply (a : Derivation ℤ F F) (X : Frame Ω F) (θ f : F) :
    shift a X θ f = a f - θ * X.D f := by
  simp [shift]

def scaledDerivation (X : Frame Ω F) (e : F) : Derivation ℤ F F := e • X.D.restrictScalars ℤ

theorem scaledDerivation_apply (X : Frame Ω F) (e f : F) : scaledDerivation X e f = e * X.D f := by
  simp [scaledDerivation]

theorem scaledDerivation_algebraMap (X : Frame Ω F) (e : F) (c : Ω) : scaledDerivation X e (algebraMap Ω F c) = 0 := by
  simp [scaledDerivation_apply]

theorem shift_apply_algebraMap (a : Derivation ℤ F F) (X : Frame Ω F) (θ : F) (c : Ω) :
    shift a X θ (algebraMap Ω F c) = a (algebraMap Ω F c) := by
  simp [shift_apply]

theorem shift_self_eq_zero (a : Derivation ℤ F F) (X : Frame Ω F) {p : F} (hp : X.D p ≠ 0) :
    shift a X (a p / X.D p) p = 0 := by
  rw [shift_apply, div_mul_cancel₀ _ hp, sub_self]

theorem valuation_shift_algebraMap_le {d : Derivation ℤ Ω Ω} {a : Derivation ℤ F F} (hl : ExtendsDerivation d a) {b : Valuation Ω ℝ≥0}
    (hd : ∀ c, b (d c) ≤ b c) {w : Valuation F ℝ≥0} (hw : ∀ c, w (algebraMap Ω F c) = b c) (X : Frame Ω F)
    (θ : F) (c : Ω) : w (shift a X θ (algebraMap Ω F c)) ≤ b c := by
  rw [shift_apply_algebraMap, hl c, hw]
  exact hd c

theorem valuation_scaled_derivation_const_le {b : Valuation Ω ℝ≥0} {w : Valuation F ℝ≥0} (X : Frame Ω F) (e : F) (c : Ω) :
    w (scaledDerivation X e (algebraMap Ω F c)) ≤ b c := by
  rw [scaledDerivation_algebraMap, map_zero]
  exact zero_le

theorem derivation_bound_of_mul_const {b : Valuation Ω ℝ≥0} {w : Valuation F ℝ≥0} (hw : ∀ c, w (algebraMap Ω F c) = b c)
    {p q : F} {c : Ω} (hc0 : c ≠ 0) (hpq : p * q = algebraMap Ω F c) (δ : Derivation ℤ F F)
    (hc : w (δ (algebraMap Ω F c)) ≤ b c) (hp : w (δ p) ≤ w p) : w (δ q) ≤ w q := by
  have h0 : p * q ≠ 0 := by rw [hpq]; exact (map_ne_zero _).2 hc0
  have e : p * δ q = δ (algebraMap Ω F c) - q * δ p := by
    rw [← hpq, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have h1 : w p * w (δ q) ≤ w p * w q := by
    rw [← map_mul, e]
    refine (Valuation.map_sub _ _ _).trans (max_le (hc.trans ?_) ?_)
    · rw [← hw, ← hpq, map_mul]
    · rw [map_mul, mul_comm (w p)]
      exact mul_le_mul_right hp _
  exact le_of_mul_le_mul_left h1 (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (left_ne_zero_of_mul h0)))

theorem ne_const_of_order_one4 {K : Type} [Field K] [Algebra L K] [IsCurveFunctionField L K] (hC : FunctionFieldInputs) (P : Place5 L K) {g : K}
    (h : P.order3 g = 1) (c : L) : g ≠ algebraMap L K c := by
  rintro rfl
  by_cases hc : c = 0
  · rw [hc, map_zero, P.valuation_order_zero] at h
    exact absurd h (by norm_num)
  · rw [hC.valZero L K P c hc] at h
    exact absurd h (by norm_num)

theorem par_inv_eq_swap_mul_const {S : NodalConfiguration L} {M : GaussianRayAgreement Ω F S} {b : Valuation Ω ℝ≥0} (hM : IsPreModel b M) {β : S.ComponentPlace}
    (hn : β ∈ S.nodeSupport2) : ∃ c : Ω, M.par β ≠ 0 ∧ (M.par β)⁻¹ = M.par (S.other4 β) * algebraMap Ω F c := by
  obtain ⟨c, hc0, -, hpq⟩ := (hM.par β).2.2 hn
  have h0 : M.par β * M.par (S.other4 β) ≠ 0 := by rw [hpq]; exact (map_ne_zero _).2 hc0
  refine ⟨c⁻¹, left_ne_zero_of_mul h0, ?_⟩
  rw [map_inv₀, ← hpq, mul_inv, ← mul_assoc, mul_comm (M.par (S.other4 β)), mul_assoc,
    mul_inv_cancel₀ (right_ne_zero_of_mul h0), mul_one]

omit [Algebra L Ω] in
theorem shift_div_gen_eq {S : NodalConfiguration L} (M : GaussianRayAgreement Ω F S) (X : Frame Ω F) (a : Derivation ℤ F F) (β : S.ComponentPlace)
    (hD : X.D (M.par β) ≠ 0) (θ : F) :
    (a (M.par β) / X.D (M.par β) - θ) / M.gen X β =
      shift a X θ (M.par β) / (if β ∈ S.nodeSupport2 then M.par β else 1) := by
  rw [GaussianRayAgreement.gen, shift_apply, div_div_eq_mul_div, sub_mul, div_mul_cancel₀ _ hD]

variable [IsCurveFunctionField Ω F] {t : Ω}

theorem derivation_preserves_integrality (hC : FunctionFieldInputs) (y : Place5 Ω F) {z : F} (hz : y.order3 z = 1) (δ : Derivation ℤ F F)
    (e : Derivation ℤ Ω Ω) (he : ∀ c, δ (algebraMap Ω F c) = algebraMap Ω F (e c)) (h : y.OrderAtLeast3 0 (δ z))
    {o : F} (ho : y.OrderAtLeast3 0 o) : y.OrderAtLeast3 0 (δ o) := by
  have hk := (hC.latticeFrame Ω F y z δ e hz he).1.2 ((hC.hMemIff Ω F y _).2 h)
  exact (hC.hMemIff Ω F y _).1 (hk o ((hC.hMemIff Ω F y o).2 ho))

theorem valuation_derivation_le (k : GaloisBasis) (hB : FunctionFieldBase L t) (X : Frame Ω F) (b : NormalizedPlace L t) {S : NodalConfiguration L} {M : GaussianRayAgreement Ω F S}
    (hM : IsPreModel b.1 M) (β : S.ComponentPlace) (δ : Derivation ℤ F F) (hc : ∀ c, M.v β.1 (δ (algebraMap Ω F c)) ≤ b.1 c)
    (hp : M.v β.1 (δ (M.par β)) ≤ 1) (g : F) : M.v β.1 (δ g) ≤ M.v β.1 g := by
  have hG := ((k.model.vertex L Ω F t hB X b S M hM β.1).1 (M.par β) (hM.par β).1.2.1
    (fun c => ne_const_of_order_one4 k.saturated_of_lift_base β.2 (hM.par β).2.1 c)).1
  exact (k.taylorGaussNorm L Ω F t hB b (M.v β.1) (M.par β) hG).2.1 δ hc hp g

theorem derivation_bound_on_local_ring (k : GaloisBasis) (hB : FunctionFieldBase L t) (X : Frame Ω F) (b : NormalizedPlace L t) {S : NodalConfiguration L}
    {M : GaussianRayAgreement Ω F S} (hM : IsPreModel b.1 M) (β : S.ComponentPlace) (δ : Derivation ℤ F F)
    (hc : ∀ i c, M.v i (δ (algebraMap Ω F c)) ≤ b.1 c) (h1 : M.v β.1 (δ (M.par β)) ≤ 1)
    (h2 : β ∈ S.nodeSupport2 → M.v (S.other4 β).1 (δ (M.par β)) ≤ M.v (S.other4 β).1 (M.par β)) {o : F}
    (ho : o ∈ M.CoordPolynomial β) : M.v β.1 (δ o) ≤ 1 ∧ M.v (S.other4 β).1 (δ o) ≤ 1 := by
  refine ⟨(valuation_derivation_le k hB X b hM β δ (hc _) h1 o).trans ho.2.1, ?_⟩
  by_cases hn : β ∈ S.nodeSupport2
  · obtain ⟨c, hc0, -, hpq⟩ := (hM.par β).2.2 hn
    have hq : M.v (S.other4 β).1 (δ (M.par (S.other4 β))) ≤ 1 :=
      (derivation_bound_of_mul_const (hM.ext _) hc0 hpq δ (hc _ c) (h2 hn)).trans (hM.par (S.other4 β)).1.2.1
    exact (valuation_derivation_le k hB X b hM (S.other4 β) δ (hc _) hq o).trans ho.2.2
  · have e : S.other4 β = β := S.not_mem_branches_iff.1 hn
    rw [e]
    exact (valuation_derivation_le k hB X b hM β δ (hc _) h1 o).trans ho.2.1

theorem order_par_sub_value_eq_one (k : GaloisBasis) (hB : FunctionFieldBase L t) (X : Frame Ω F) (b : NormalizedPlace L t) {S : NodalConfiguration L}
    {M : GaussianRayAgreement Ω F S} (hM : IsPreModel b.1 M) (β : S.ComponentPlace) {x : Place5 Ω F} (hx : M.Over x β) :
    x.order3 (M.par β - algebraMap Ω F (x.val (M.par β))) = 1 :=
  ((k.model.coord L Ω F t hB X b S M hM β).1 x hx).2

theorem derivative_par_ne_zero (k : GaloisBasis) (hB : FunctionFieldBase L t) (X : Frame Ω F) (b : NormalizedPlace L t) {S : NodalConfiguration L}
    {M : GaussianRayAgreement Ω F S} (hM : IsPreModel b.1 M) (β : S.ComponentPlace) : X.D (M.par β) ≠ 0 := by
  obtain ⟨x, hx⟩ := (k.frame_property_of_model hB X hM).exists_gauss_norm_eq_weighted_coeff β
  have h := X.derivation_ne_zero_of_order_one3 k.saturated_of_lift_base.valZero k.saturated_of_lift_base.valMul2 k.saturated_of_lift_base.valInv x
    (order_par_sub_value_eq_one k hB X b hM β hx)
  simpa using h

theorem exists_shift_integral (k : GaloisBasis) (hB : FunctionFieldBase L t) (X : Frame Ω F) (b : NormalizedPlace L t) {S : NodalConfiguration L}
    {M : GaussianRayAgreement Ω F S} (hM : IsPreModel b.1 M) (a : Derivation ℤ F F) :
    ∃ f, ∀ i, M.v i (shift a X f (M.z i)) ≤ 1 := by
  have hz : ∀ i, X.D (M.z i) ≠ 0 := fun i => (k.model.vertex L Ω F t hB X b S M hM i).2.2
  have hw : ∀ i, M.v i (X.D (M.z i)) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (hz i)
  have := S.pos
  let s : ℝ≥0 := Finset.univ.inf' Finset.univ_nonempty fun i => (M.v i (X.D (M.z i)))⁻¹
  have hs : 0 < s := (Finset.lt_inf'_iff _).2 fun i _ => inv_pos.2 (zero_lt_iff.2 (hw i))
  have hM' := k.frame_property_of_model hB X hM
  obtain ⟨f, hf⟩ := k.approx L Ω F b.1 (k.valuation_property_of_scaled_point hB b) S.ι M.v hM.inj (fun i => ⟨hM.ext i, hM'.group i⟩)
    (fun i => a (M.z i) / X.D (M.z i)) s hs
  refine ⟨f, fun i => ?_⟩
  have e : shift a X f (M.z i) = X.D (M.z i) * (a (M.z i) / X.D (M.z i) - f) := by
    rw [shift_apply, mul_sub, mul_div_cancel₀ _ (hz i)]
    ring
  rw [e, map_mul, Valuation.map_sub_swap]
  calc M.v i (X.D (M.z i)) * M.v i (f - a (M.z i) / X.D (M.z i))
      ≤ M.v i (X.D (M.z i)) * s := mul_le_mul_right (hf i).le _
    _ ≤ M.v i (X.D (M.z i)) * (M.v i (X.D (M.z i)))⁻¹ :=
      mul_le_mul_right (Finset.inf'_le _ (Finset.mem_univ i)) _
    _ = 1 := mul_inv_cancel₀ (hw i)

end DerivationCompatibility

open DerivationCompatibility in
theorem shifted_derivation_holds : SetupStep := by
  intro k _ L Ω F _ _ _ _ _ _ t hB X b S M hM d a hl hd
  have hShiftBound : ∀ θ i c, M.v i (shift a X θ (algebraMap Ω F c)) ≤ b.1 c :=
    fun θ i c => valuation_shift_algebraMap_le hl hd (hM.ext i) X θ c
  have hTwistBound : ∀ e i c, M.v i (scaledDerivation X e (algebraMap Ω F c)) ≤ b.1 c := fun e i c => valuation_scaled_derivation_const_le X e c
  have hD : ∀ β, X.D (M.par β) ≠ 0 := derivative_par_ne_zero k hB X b hM
  refine ⟨?_, fun β => ⟨?_, ?_⟩⟩
  · obtain ⟨f, hf⟩ := exists_shift_integral k hB X b hM a
    have key : ∀ i g, M.v i (shift a X f g) ≤ M.v i g := fun i g =>
      (k.taylorGaussNorm L Ω F t hB b (M.v i) (M.z i) (k.model.vertex L Ω F t hB X b S M hM i).2.1).2.1 _
        (hShiftBound f i) (hf i) g
    refine ⟨f, fun β => ?_⟩
    rw [shift_div_gen_eq M X a β (hD β)]
    have fin : ∀ i, M.v i (M.par β) ≤ 1 →
        M.v i (shift a X f (M.par β) / (if β ∈ S.nodeSupport2 then M.par β else 1)) ≤ 1 := by
      intro i hi
      split_ifs with hn
      · obtain ⟨c, hp0, -⟩ := par_inv_eq_swap_mul_const hM hn
        rw [map_div₀]
        exact (div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hp0))).2 (key i _)
      · rw [div_one]
        exact (key i _).trans hi
    exact ⟨fin _ (hM.par β).1.2.1, fin _ (hM.par β).1.2.2⟩
  · intro y hy
    have hz : y.order3 y.uniformizer5 = 1 := y.order_uniformizer k.saturated_of_lift_base.valNeZero
    have hDz : X.D y.uniformizer5 ≠ 0 :=
      X.derivation_ne_zero_of_order_one3 k.saturated_of_lift_base.valZero k.saturated_of_lift_base.valMul2 k.saturated_of_lift_base.valInv y hz
    have hk : y.OrderAtLeast3 0 (shift a X (a y.uniformizer5 / X.D y.uniformizer5) (M.par β)) :=
      derivation_preserves_integrality k.saturated_of_lift_base y hz _ d (fun c => by rw [shift_apply_algebraMap, hl])
        (by rw [shift_self_eq_zero a X hDz]; exact y.upperTail_zero2 0) ((hM.par β).1.1 y hy)
    rw [← neg_sub, neg_div, shift_div_gen_eq M X a β (hD β)]
    apply y.bounded_neg7 k.saturated_of_lift_base.existence3
    split_ifs with hn
    · obtain ⟨c, -, hinv⟩ := par_inv_eq_swap_mul_const hM hn
      have hq : y.OrderAtLeast3 0 (M.par (S.other4 β)) := (hM.par (S.other4 β)).1.1 y (M.over_swap_iff.2 hy)
      rw [div_eq_mul_inv, hinv]
      simpa only [add_zero] using
        y.bounded_mul67 k.saturated_of_lift_base.existence3 hk (y.bounded_mul67 k.saturated_of_lift_base.existence3 hq (y.ordGe_zero_algebraMap k.saturated_of_lift_base.valZero c))
    · rwa [div_one]
  · intro o ho
    have hDBeta := hD β
    have hDerivCompat : ∀ (δ : Derivation ℤ F F) (e : Derivation ℤ Ω Ω),
        (∀ c, δ (algebraMap Ω F c) = algebraMap Ω F (e c)) →
        (∀ x, M.Over x β → x.OrderAtLeast3 0 (δ (M.par β))) → ∀ x, M.Over x β → x.OrderAtLeast3 0 (δ o) := by
      intro δ e he h x hx
      refine derivation_preserves_integrality k.saturated_of_lift_base x (order_par_sub_value_eq_one k hB X b hM β hx) δ e he ?_ (ho.1 x hx)
      rw [map_sub, he]
      exact x.bounded_sub8 k.saturated_of_lift_base.existence3 k.saturated_of_lift_base.dualSpan (h x hx) (x.ordGe_zero_algebraMap k.saturated_of_lift_base.valZero _)
    have hg : scaledDerivation X (M.gen X β) (M.par β) = if β ∈ S.nodeSupport2 then M.par β else 1 := by
      rw [scaledDerivation_apply, GaussianRayAgreement.gen, div_mul_cancel₀ _ hDBeta]
    rw [← shift_apply, ← scaledDerivation_apply]
    refine ⟨⟨hDerivCompat _ d (fun c => by rw [shift_apply_algebraMap, hl])
        (fun x _ => by rw [shift_self_eq_zero a X hDBeta]; exact x.upperTail_zero2 0),
      derivation_bound_on_local_ring k hB X b hM β _ (hShiftBound _) (by rw [shift_self_eq_zero a X hDBeta, map_zero]; exact zero_le_one)
        (fun _ => by rw [shift_self_eq_zero a X hDBeta, map_zero]; exact zero_le) ho⟩,
      ⟨hDerivCompat _ 0 (fun c => by rw [scaledDerivation_algebraMap]; simp) (fun x hx => ?_),
      derivation_bound_on_local_ring k hB X b hM β _ (hTwistBound _) ?_ (fun hn => by rw [hg]; simp [hn]) ho⟩⟩
    · rw [hg]
      split_ifs
      · exact (hM.par β).1.1 x hx
      · simpa using x.ordGe_zero_algebraMap k.saturated_of_lift_base.valZero (1 : Ω)
    · rw [hg]
      split_ifs
      · exact (hM.par β).1.2.1
      · simp

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
