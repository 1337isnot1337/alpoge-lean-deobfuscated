/- Reading edition
Combines local parameter estimates, the number field product formula, and a transcendental
ratio of differential coefficients to reduce a relative lower bound.
-/

module
public import P.Consequences.C.CurveSpecializationAndHeightReductions

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V StatementData Finset

namespace PointHeightBoundReduction

section Values
variable {K F : Type} [Field K] [Field F]

theorem val_one2 (z : RationalPoint2 K F) : z.val 1 = 1 := by
  simp only [RationalPoint2.val, z.A.one_mem, dite_true]
  exact map_one z.φ

theorem val_zero2 (z : RationalPoint2 K F) : z.val 0 = 0 := by
  simp only [RationalPoint2.val, z.A.zero_mem, dite_true]
  exact map_zero z.φ

theorem mem_and_val_mul (z : RationalPoint2 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  simp only [RationalPoint2.val, hx, hy, z.A.mul_mem hx hy, dite_true]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem val_inv_and_ne_zero (z : RationalPoint2 K F) {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) :
    z.val x⁻¹ = (z.val x)⁻¹ ∧ z.val x ≠ 0 := by
  have h : z.val x * z.val x⁻¹ = 1 := by rw [← mem_and_val_mul z hx hx', mul_inv_cancel₀ h0, val_one2]
  exact ⟨eq_inv_of_mul_eq_one_right h, left_ne_zero_of_mul_eq_one h⟩

theorem val_div_of_inv_mem (z : RationalPoint2 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) (hy' : y⁻¹ ∈ z.A) (h0 : y ≠ 0) :
    z.val (x / y) = z.val x / z.val y := by
  rw [div_eq_mul_inv, mem_and_val_mul z hx hy', (val_inv_and_ne_zero z hy hy' h0).1, div_eq_mul_inv]

end Values

section NumberFields2
variable {F : Type} [Field F] [NumberField F]

def finitePlaceSubring (w : FinitePlace F) : ValuationSubring F where
  carrier := {x | w x ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul] at *
    calc w a * w b ≤ 1 * 1 := mul_le_mul ha hb (by positivity) zero_le_one
      _ = 1 := one_mul 1
  one_mem' := by simp
  add_mem' {a b} ha hb := (FinitePlace.add_le w a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha
  mem_or_inv_mem' x := by
    rcases le_or_gt (w x) 1 with h | h
    · exact Or.inl h
    · right
      show w x⁻¹ ≤ 1
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ h.le

theorem mem_finite_place_subring {w : FinitePlace F} {x : F} : x ∈ finitePlaceSubring w ↔ w x ≤ 1 := Iff.rfl

theorem two_le_of_one_lt_finite_place {w : FinitePlace F} {x : F} (h : 1 < w x) : 2 ≤ w x := by
  rw [← FinitePlace.norm_embedding_eq] at h ⊢
  exact FinitePlace.two_le_norm_of_one_lt_norm F _ h

theorem finite_support_pos_log_finite_place (x : F) :
    (fun w : FinitePlace F => Real.posLog (w x)).HasFiniteSupport := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Function.HasFiniteSupport]
  · refine (FinitePlace.hasFiniteMulSupport hx).subset fun w hw => ?_
    intro h1
    exact hw (by simp [h1])

theorem finite_support_log_finite_place2 {x : F} (hx : x ≠ 0) :
    (fun w : FinitePlace F => Real.log (w x)).HasFiniteSupport := by
  refine (FinitePlace.hasFiniteMulSupport hx).subset fun w hw => ?_
  intro h1
  exact hw (by simp [h1])

theorem log_product_formula {x : F} (hx : x ≠ 0) :
    ∑ v : InfinitePlace F, v.mult * Real.log (v x) + ∑ᶠ w : FinitePlace F, Real.log (w x) = 0 := by
  have h := congrArg Real.log (prod_abs_eq_one hx)
  have hpos : ∀ w : FinitePlace F, 0 < w x := fun w => (FinitePlace.pos_iff).2 hx
  rw [Real.log_one, Real.log_mul, Real.log_prod, Real.log_finprod hpos] at h
  · simpa [Real.log_pow] using h
  · intro v _
    exact pow_ne_zero _ ((_root_.map_ne_zero _).2 hx)
  · exact Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ ((_root_.map_ne_zero _).2 hx)
  · exact (finprod_induction (fun y : ℝ => 0 < y) one_pos (fun _ _ => mul_pos) hpos).ne'


theorem log_max_eq_pos_log_div_add_log {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    Real.log (max a b) = Real.posLog (a / b) + Real.log b := by
  rcases le_or_gt a b with h | h
  · rw [max_eq_right h, (Real.posLog_eq_zero_iff _).2, zero_add]
    rw [abs_of_nonneg (div_nonneg ha hb.le)]
    exact (div_le_one hb).2 h
  · have ha' : 0 < a := hb.trans h
    rw [max_eq_left h.le, Real.posLog_eq_log, Real.log_div ha'.ne' hb.ne', sub_add_cancel]
    rw [abs_of_nonneg (div_nonneg ha hb.le)]
    exact (one_le_div hb).2 h.le

theorem finite_support_finset_sum {α β : Type} (T : Finset β) (f : β → α → ℝ)
    (h : ∀ c ∈ T, (f c).HasFiniteSupport) : (fun a => ∑ c ∈ T, f c a).HasFiniteSupport :=
  (T.finite_toSet.biUnion fun c hc => h c hc).subset fun a ha => by
    by_contra hn
    simp only [Set.mem_iUnion, Finset.mem_coe, Function.mem_support, not_exists, not_not] at hn
    exact ha (Finset.sum_eq_zero fun c hc => hn c hc)

theorem sum_local_pos_logs_eq_sum_heights {ι : Type} (T : Finset ι) (g : ι → F) :
    ∑ v : InfinitePlace F, v.mult * ∑ c ∈ T, Real.posLog (v (g c)) +
      ∑ᶠ w : FinitePlace F, ∑ c ∈ T, Real.posLog (w (g c)) = ∑ c ∈ T, Height.logHeight₁ (g c) := by
  rw [finsum_sum_comm T _ fun c _ => finite_support_pos_log_finite_place (g c)]
  simp_rw [Finset.mul_sum, logHeight₁_eq, Finset.sum_add_distrib]
  rw [Finset.sum_comm]

theorem log_height_ratio_le {ι : Type} {x₁ x₂ : F} (h₂ : x₂ ≠ 0) (T : Finset ι) (g : ι → F) (Q : Finset F) (hQ : 0 ∉ Q) (a : InfinitePlace F → F)
    (b : FinitePlace F → F) (hb : ∀ w, b w ∈ Q) {L B : ℝ}
    (hArchBound10 : ∀ v : InfinitePlace F, v x₁ ≤ Real.exp (L + B * ∑ c ∈ T, Real.posLog (v (g c))) * v (a v) ∧
      v x₂ ≤ Real.exp (L + B * ∑ c ∈ T, Real.posLog (v (g c))) * v (a v))
    (hfin : ∀ w : FinitePlace F, w x₁ ≤ Real.exp (B * ∑ c ∈ T, Real.posLog (w (g c))) * w (b w) ∧
      w x₂ ≤ Real.exp (B * ∑ c ∈ T, Real.posLog (w (g c))) * w (b w)) :
    Height.logHeight₁ (x₁ / x₂) ≤ finrank ℚ F * L + B * ∑ c ∈ T, Height.logHeight₁ (g c) +
      (∑ v : InfinitePlace F, v.mult * Real.log (v (a v)) + ∑ᶠ w : FinitePlace F, Real.log (w (b w))) := by
  have key : ∀ (u : AbsoluteValue F ℝ) (e q : ℝ), u x₁ ≤ Real.exp e * q → u x₂ ≤ Real.exp e * q →
      Real.posLog (u (x₁ / x₂)) + Real.log (u x₂) ≤ e + Real.log q := by
    intro u e q h1 h2
    have hu2 : 0 < u x₂ := u.pos h₂
    have hq : 0 < q := pos_of_mul_pos_right (hu2.trans_le h2) (Real.exp_pos e).le
    rw [map_div₀, ← log_max_eq_pos_log_div_add_log (u.nonneg _) hu2, ← Real.log_exp e, ← Real.log_mul (Real.exp_pos e).ne' hq.ne']
    exact Real.log_le_log (lt_max_of_lt_right hu2) (max_le h1 h2)
  have hXTwoProp := log_product_formula h₂
  have hPosLogFin : (fun w : FinitePlace F => Real.posLog (w (x₁ / x₂))).HasFiniteSupport :=
    finite_support_pos_log_finite_place _
  have hLogFinSupp2 : (fun w : FinitePlace F => Real.log (w x₂)).HasFiniteSupport := finite_support_log_finite_place2 h₂
  have hSumFinSupp : (fun w : FinitePlace F => B * ∑ c ∈ T, Real.posLog (w (g c))).HasFiniteSupport :=
    Function.HasFiniteSupport.mul_right (fun _ => B)
      (finite_support_finset_sum T (fun c (w : FinitePlace F) => Real.posLog (w (g c))) fun c _ =>
        finite_support_pos_log_finite_place (g c))
  have hLogBFin : (fun w : FinitePlace F => Real.log (w (b w))).HasFiniteSupport := by
    refine (Q.finite_toSet.biUnion fun q hq => finite_support_log_finite_place2 (fun h => hQ (h ▸ hq))).subset ?_
    intro w hw
    exact Set.mem_biUnion (hb w) hw
  have hFinSumLe : ∑ᶠ w : FinitePlace F, (Real.posLog (w (x₁ / x₂)) + Real.log (w x₂)) ≤
      ∑ᶠ w : FinitePlace F, (B * ∑ c ∈ T, Real.posLog (w (g c)) + Real.log (w (b w))) :=
    finsum_le_finsum (hPosLogFin.add hLogFinSupp2) (hSumFinSupp.add hLogBFin) fun w => key w.1 _ _ (hfin w).1 (hfin w).2
  have hInfSumLe : ∑ v : InfinitePlace F, v.mult * (Real.posLog (v (x₁ / x₂)) + Real.log (v x₂)) ≤
      ∑ v : InfinitePlace F, v.mult * (L + B * ∑ c ∈ T, Real.posLog (v (g c)) + Real.log (v (a v))) :=
    Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (key v.1 _ _ (hArchBound10 v).1 (hArchBound10 v).2) (by positivity)
  rw [finsum_add_distrib (hPosLogFin) (hLogFinSupp2)] at hFinSumLe
  rw [finsum_add_distrib hSumFinSupp hLogBFin, ← mul_finsum] at hFinSumLe
  simp only [mul_add, Finset.sum_add_distrib] at hInfSumLe
  have hd : ∑ v : InfinitePlace F, (v.mult : ℝ) * L = finrank ℚ F * L := by
    rw [← Finset.sum_mul]
    exact_mod_cast congrArg (fun n : ℕ => (n : ℝ) * L) InfinitePlace.sum_mult_eq
  have hΛ := sum_local_pos_logs_eq_sum_heights T g
  have hB : ∑ v : InfinitePlace F, (v.mult : ℝ) * (B * ∑ c ∈ T, Real.posLog (v (g c))) =
      B * ∑ v : InfinitePlace F, v.mult * ∑ c ∈ T, Real.posLog (v (g c)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [logHeight₁_eq, ← hΛ]
  nlinarith [hFinSumLe, hInfSumLe, hXTwoProp, hd, hB]

end NumberFields2


section Algebra
variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem exists_nonproportional_differentials [CharZero k] (hBasisProps2 : DifferentialBasisProperties) (𝓑 : IntegralBasisData k K) (hg : 2 ≤ genus2 k K) :
    ∃ s₁ s₂ : K, IsRegularDifferentialCoeff k 𝓑.t s₁ ∧ IsRegularDifferentialCoeff k 𝓑.t s₂ ∧ s₁ ≠ 0 ∧ s₂ ≠ 0 ∧
      ∀ c : k, s₁ ≠ algebraMap k K c * s₂ := by
  obtain ⟨-, -, -, -, hbij⟩ := hBasisProps2 k K 𝓑
  have hpos : 0 < finrank k (regularDifferentials k K) := lt_of_lt_of_le (by norm_num) hg
  have := Module.finite_of_finrank_pos hpos
  set bs := Module.finBasis k (regularDifferentials k K)
  have h1 : 1 < finrank k (regularDifferentials k K) := lt_of_lt_of_le (by norm_num) hg
  let i₀ : Fin (finrank k (regularDifferentials k K)) := ⟨0, hpos⟩
  let i₁ : Fin (finrank k (regularDifferentials k K)) := ⟨1, h1⟩
  have hi : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  obtain ⟨s₁, hs₁⟩ := hbij.2 (bs i₀)
  obtain ⟨s₂, hs₂⟩ := hbij.2 (bs i₁)
  simp only at hs₁ hs₂
  refine ⟨s₁, s₂, ?_, ?_, ?_, ?_, ?_⟩
  · show s₁ • _ ∈ regularDifferentials k K
    rw [hs₁]
    exact (bs i₀).2
  · show s₂ • _ ∈ regularDifferentials k K
    rw [hs₂]
    exact (bs i₁).2
  · rintro rfl
    exact bs.ne_zero i₀ (Subtype.ext (by rw [← hs₁, zero_smul]; rfl))
  · rintro rfl
    exact bs.ne_zero i₁ (Subtype.ext (by rw [← hs₂, zero_smul]; rfl))
  · intro c hc
    have heq : bs i₀ = c • bs i₁ := by
      apply Subtype.ext
      rw [Submodule.coe_smul, ← hs₁, ← hs₂, hc, mul_smul, algebraMap_smul]
    have := congrArg (fun x => bs.repr x i₀) heq
    simp [Basis.repr_self, hi] at this

theorem transcendental_div_of_nonproportional (hK : IsCurveFunctionField k K) {s₁ s₂ : K} (hs₂ : s₂ ≠ 0)
    (hc : ∀ c : k, s₁ ≠ algebraMap k K c * s₂) : Transcendental k (s₁ / s₂) := by
  intro halg
  obtain ⟨c, hc'⟩ := hK.2 _ halg
  exact hc c (by rw [hc', div_mul_cancel₀ _ hs₂])

theorem algebraic_over_adjoin_of_transcendental (hK : IsCurveFunctionField k K) {r : K} (hr : Transcendental k r) :
    Algebra.IsAlgebraic k⟮r⟯ K := by
  obtain ⟨⟨t₀, ht₀, hfin⟩, -⟩ := hK
  have halg : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fun _ : Unit => t₀)) K := by
    rw [Set.range_const]
    exact IntermediateField.isAlgebraic_adjoin_iff_top.1 (Algebra.IsAlgebraic.of_finite k⟮t₀⟯ K)
  have h₀ : IsTranscendenceBasis k fun _ : Unit => t₀ :=
    isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.2
      ⟨algebraicIndependent_unique_type_iff.2 ht₀, halg⟩
  have h₁ : IsTranscendenceBasis k fun _ : Unit => r :=
    (algebraicIndependent_unique_type_iff.2 hr).isTranscendenceBasis_of_trdeg_le_of_finite
      h₀.cardinalMk_eq_trdeg.symm.le
  have := h₁.isAlgebraic_field
  rwa [Set.range_const] at this

end Algebra

section Rational
variable {K : Type} [Field K] [CharZero K]

theorem is_algebraic_of_field_inclusion {k : Type} [Field k] [Algebra k K] {A : IntermediateField k K} {B : IntermediateField ℚ K}
    (h : ∀ x ∈ A, x ∈ B) {f : K} (hf : IsAlgebraic A f) : IsAlgebraic B f := by
  obtain ⟨p, hp, hpSpec⟩ := hf
  let φ : A →+* B :=
    { toFun := fun x => ⟨x.1, h x.1 x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  have hinj : Function.Injective φ := fun x y hxy => Subtype.ext (congrArg (fun u : B => (u : K)) hxy)
  refine ⟨p.map φ, (Polynomial.map_ne_zero_iff hinj).2 hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact hpSpec

theorem algebra_map_mem_adjoin_of_base_mem {σ : Type} (X : Base σ) [Algebra X.k K] {T : Set K}
    (hT : ∀ s, algebraMap X.k K (X.b s) ∈ T) (c : X.k) : algebraMap X.k K c ∈ IntermediateField.adjoin ℚ T := by
  set φ := (algebraMap X.k K).toRatAlgHom
  have hc : c ∈ IntermediateField.adjoin ℚ (Set.range X.b) := by rw [X.adjoin_eq]; trivial
  have hPhiMem : φ c ∈ (IntermediateField.adjoin ℚ (Set.range X.b)).map φ := ⟨c, hc, rfl⟩
  rw [IntermediateField.adjoin_map] at hPhiMem
  refine IntermediateField.adjoin.mono ℚ _ _ ?_ hPhiMem
  rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
  exact hT s

end Rational

section Choice
variable {k K F : Type} [Field k] [Field K] [Algebra k K] [Field F]

def localConstantLogSum (z : RationalPoint2 K F) (S : Finset k) (w : AbsoluteValue F ℝ) : ℝ :=
  ∑ c ∈ S, Real.posLog (w (z.val (algebraMap k K c)))

theorem local_constant_log_sum_nonneg (z : RationalPoint2 K F) (S : Finset k) (w : AbsoluteValue F ℝ) : 0 ≤ localConstantLogSum z S w :=
  Finset.sum_nonneg fun _ _ => Real.posLog_nonneg

theorem abs_value_le_exp_local_constant_sum (z : RationalPoint2 K F) (S : Finset k) (w : AbsoluteValue F ℝ) {c : k} (hc : c ∈ S) :
    w (z.val (algebraMap k K c)) ≤ Real.exp (localConstantLogSum z S w) := by
  set x := w (z.val (algebraMap k K c))
  have hx : x ≤ Real.exp (Real.posLog x) := by
    rcases le_or_gt x 0 with h | h
    · exact h.trans (Real.exp_pos _).le
    · calc x = Real.exp (Real.log x) := (Real.exp_log h).symm
        _ ≤ Real.exp (Real.posLog x) := Real.exp_le_exp.2 (by
          simp only [Real.posLog_def, Pi.sup_apply, Pi.zero_apply]; exact le_max_right _ _)
  exact hx.trans (Real.exp_le_exp.2 (Finset.single_le_sum (f := fun c => Real.posLog (w (z.val (algebraMap k K c))))
    (fun _ _ => Real.posLog_nonneg) hc))

theorem exists_local_log_derivative_bound [NumberField F] (D : Derivation k K K) {A : Type} (s : A → K) (Ξ : Finset K) (S : Finset k) (N : ℕ)
    (z : RationalPoint2 K F)
    (h₁ : ∀ (w : AbsoluteValue F ℝ) (ν : ℝ), 1 ≤ ν → (∀ c ∈ S, w (z.val (algebraMap k K c)) ≤ ν) →
      ∃ u ∈ Ξ, ∀ a, w (z.val (s a)) ≤ N * ν ^ N * w (z.val (D u / u)))
    (h₂ : ∀ O : ValuationSubring F, (∀ c ∈ S, z.val (algebraMap k K c) ∈ O) → ∃ u ∈ Ξ,
      O.valuation (z.val u) = 1 ∧ (∀ a, z.val (s a / D u) ∈ O) ∧
        ∀ a b, z.val ((s a * D (s b) - s b * D (s a)) / D u ^ 3) ∈ O)
    (hA : ∀ u ∈ Ξ, u ∈ z.A ∧ u⁻¹ ∈ z.A ∧ D u ∈ z.A ∧ (D u)⁻¹ ∈ z.A ∧ D u ≠ 0) (hs : ∀ a, s a ∈ z.A) :
    (∀ v : InfinitePlace F, ∃ u ∈ Ξ, ∀ a, v (z.val (s a)) ≤
      Real.exp (Real.log (N + 1) + (Real.log (N + 1) / Real.log 2 + (N + 1)) * localConstantLogSum z S v.1) *
        v (z.val (D u / u))) ∧
    ∀ w : FinitePlace F, ∃ u ∈ Ξ, (∀ a, w (z.val (s a)) ≤
      Real.exp ((Real.log (N + 1) / Real.log 2 + (N + 1)) * localConstantLogSum z S w.1) * w (z.val (D u / u))) ∧
        ((∀ c ∈ S, w (z.val (algebraMap k K c)) ≤ 1) → w (z.val u) = 1) := by
  set B := Real.log (N + 1) / Real.log 2 + (N + 1)
  have hLogTwoPos6 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hLogNonneg73 : 0 ≤ Real.log (N + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  have hNB : (N : ℝ) + 1 ≤ B := le_add_of_nonneg_left (div_nonneg hLogNonneg73 hLogTwoPos6.le)
  have hNNonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have first : ∀ (w : AbsoluteValue F ℝ), ∃ u ∈ Ξ, ∀ a, w (z.val (s a)) ≤
      Real.exp (Real.log (N + 1) + N * localConstantLogSum z S w) * w (z.val (D u / u)) := by
    intro w
    have hΛ := local_constant_log_sum_nonneg z S w
    obtain ⟨u, hu, hb⟩ := h₁ w (Real.exp (localConstantLogSum z S w)) (Real.one_le_exp hΛ)
      fun c hc => abs_value_le_exp_local_constant_sum z S w hc
    refine ⟨u, hu, fun a => (hb a).trans (mul_le_mul_of_nonneg_right ?_ (w.nonneg _))⟩
    rw [Real.exp_add, Real.exp_log (by linarith), ← Real.exp_nat_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  refine ⟨fun v => ?_, fun w => ?_⟩
  · obtain ⟨u, hu, hb⟩ := first v.1
    refine ⟨u, hu, fun a => (hb a).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (v.1.nonneg _))⟩
    have := local_constant_log_sum_nonneg z S v.1
    nlinarith
  · by_cases hAllLeOne2 : ∀ c ∈ S, w (z.val (algebraMap k K c)) ≤ 1
    · have hΛ : localConstantLogSum z S w.1 = 0 := Finset.sum_eq_zero fun c hc => (Real.posLog_eq_zero_iff _).2
        (by rw [abs_of_nonneg (w.1.nonneg _)]; exact hAllLeOne2 c hc)
      obtain ⟨u, hu, huMem, hLogLe71, -⟩ := h₂ (finitePlaceSubring w) fun c hc => mem_finite_place_subring.2 (hAllLeOne2 c hc)
      obtain ⟨hu₁, hu₂, hu₃, hu₄, hDuNe⟩ := hA u hu
      have hu0 : u ≠ 0 := by rintro rfl; exact hDuNe (map_zero D)
      have hValUNe : z.val u ≠ 0 := (val_inv_and_ne_zero z hu₁ hu₂ hu0).2
      have hzDuNe : z.val (D u) ≠ 0 := (val_inv_and_ne_zero z hu₃ hu₄ hDuNe).2
      have hunit : w (z.val u) = 1 := by
        have hm : z.val u ∈ finitePlaceSubring w := (ValuationSubring.valuation_le_one_iff _ _).1 huMem.le
        have hm' : (z.val u)⁻¹ ∈ finitePlaceSubring w :=
          (ValuationSubring.valuation_le_one_iff _ _).1 (by rw [map_inv₀, huMem, inv_one])
        rw [mem_finite_place_subring] at hm hm'
        rw [map_inv₀] at hm'
        exact le_antisymm hm ((inv_le_one₀ ((FinitePlace.pos_iff).2 hValUNe)).1 hm')
      refine ⟨u, hu, fun a => ?_, fun _ => hunit⟩
      have ha := mem_finite_place_subring.1 (hLogLe71 a)
      rw [val_div_of_inv_mem z (hs a) hu₃ hu₄ hDuNe, map_div₀, div_le_one ((FinitePlace.pos_iff).2 hzDuNe)] at ha
      rw [hΛ, mul_zero, Real.exp_zero, one_mul, val_div_of_inv_mem z hu₃ hu₁ hu₂ hu0, map_div₀, hunit, div_one]
      exact ha
    · push Not at hAllLeOne2
      obtain ⟨c, hc, hc1⟩ := hAllLeOne2
      have h2 : Real.log 2 ≤ localConstantLogSum z S w.1 := by
        have hx := two_le_of_one_lt_finite_place hc1
        calc Real.log 2 ≤ Real.log (w (z.val (algebraMap k K c))) := Real.log_le_log two_pos hx
          _ = Real.posLog (w (z.val (algebraMap k K c))) :=
              (Real.posLog_eq_log (le_abs.2 (Or.inl hc1.le))).symm
          _ ≤ localConstantLogSum z S w.1 := Finset.single_le_sum (f := fun c => Real.posLog (w (z.val (algebraMap k K c))))
              (fun _ _ => Real.posLog_nonneg) hc
      obtain ⟨u, hu, hb⟩ := first w.1
      refine ⟨u, hu, fun a => (hb a).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (w.1.nonneg _)),
        fun h => absurd (h c hc) (not_le.2 hc1)⟩
      have hLogLe71 : Real.log (N + 1) ≤ Real.log (N + 1) / Real.log 2 * localConstantLogSum z S w.1 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hLogTwoPos6]
        exact mul_le_mul_of_nonneg_left h2 hLogNonneg73
      have := local_constant_log_sum_nonneg z S w.1
      simp only [B]
      nlinarith

end Choice

end PointHeightBoundReduction

open PointHeightBoundReduction in
theorem pointHeightBound_reduction : PointHeightBoundReduction := by
  classical
  intro hBasisProps2 hcover hCoverAux σ _ X K _ _ 𝓑 y hK hg
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap X.k K).injective
  obtain ⟨s₁, s₂, hr₁, hr₂, hs₁, hs₂, hPairSpec⟩ := exists_nonproportional_differentials hBasisProps2 𝓑 hg
  have halg : Algebra.IsAlgebraic X.k⟮s₁ / s₂⟯ K := algebraic_over_adjoin_of_transcendental hK (transcendental_div_of_nonproportional hK hs₂ hPairSpec)
  let Y : Option σ → K := fun i => i.elim (s₁ / s₂) fun s => algebraMap X.k K (X.b s)
  let Y₀ : σ → K := fun s => algebraMap X.k K (X.b s)
  have hsub : ∀ x ∈ X.k⟮s₁ / s₂⟯, x ∈ IntermediateField.adjoin ℚ (Set.range Y) := by
    intro x hx
    have hx' : x ∈ (X.k⟮s₁ / s₂⟯).toSubfield := hx
    rw [IntermediateField.adjoin_toSubfield] at hx'
    have key : Set.range (algebraMap X.k K) ∪ {s₁ / s₂} ⊆
        ((IntermediateField.adjoin ℚ (Set.range Y)).toSubfield : Set K) := by
      rintro _ (⟨c, rfl⟩ | h)
      · exact algebra_map_mem_adjoin_of_base_mem X (T := Set.range Y)
          (fun s => Set.mem_range_self (some s)) c
      · rw [Set.mem_singleton_iff.1 h]
        exact subset_adjoin ℚ (Set.range Y) (Set.mem_range_self none)
    exact Subfield.closure_le.2 key hx'
  have hY : ∀ f : K, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range Y)) f :=
    fun f => is_algebraic_of_field_inclusion hsub (halg.isAlgebraic f)
  obtain ⟨hApprox30, tConst, hTConstLe, hbt⟩ := hCoverAux K (Option σ) Y 𝓑.t (hY _)
  obtain ⟨Target4, yGens, yConst, hby⟩ := hCoverAux K (Option σ) Y y (hY _)
  have hc : ∀ c : X.k, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range Y₀)) (algebraMap X.k K c) := fun c =>
    isAlgebraic_algebraMap (⟨_, algebra_map_mem_adjoin_of_base_mem X (T := Set.range Y₀)
      (fun s => Set.mem_range_self s) c⟩ : IntermediateField.adjoin ℚ (Set.range Y₀))
  choose supportSet4 coeffWeight hWeightNonneg21 hbc using fun c => hCoverAux K σ Y₀ (algebraMap X.k K c) (hc c)
  obtain ⟨Ξ, XSpace, S, N, hNBound2, hcov⟩ := hcover X.k K 𝓑.D 𝓑.t hK 𝓑.hTrans4 (Fin 2) ![s₁, s₂] (by
    intro a
    fin_cases a
    exacts [hr₁, hr₂])
  set B : ℝ := Real.log (N + 1) / Real.log 2 + (N + 1) with hBDef
  set P : ℝ := ∑ c ∈ S, coeffWeight c with hPEq
  have hLogTwoPos6 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hLogNonneg73 : 0 ≤ Real.log (N + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  have hB : 0 ≤ B := by positivity
  have hP : 0 ≤ P := Finset.sum_nonneg fun c _ => hWeightNonneg21 c
  refine ⟨Ξ, XSpace ∪ hApprox30 ∪ Target4 ∪ S.biUnion supportSet4 ∪ {s₁, s₂, s₂⁻¹} ∪
    Ξ.biUnion (fun u => {u, u⁻¹, 𝓑.D u, (𝓑.D u)⁻¹}), S.erase 0, (tConst + yGens) * (2 + Real.log (N + 1) + B * P), hNBound2,
    Finset.notMem_erase 0 S, by positivity, ?_⟩
  intro F _ _ z E S' hz hE hS' hGood2
  have hmem : ∀ g, g ∈ XSpace ∪ hApprox30 ∪ Target4 ∪ S.biUnion supportSet4 ∪ {s₁, s₂, s₂⁻¹} ∪
      Ξ.biUnion (fun u => {u, u⁻¹, 𝓑.D u, (𝓑.D u)⁻¹}) → g ∈ z.A := hz.1
  have hA : ∀ u ∈ Ξ, u ∈ z.A ∧ u⁻¹ ∈ z.A ∧ 𝓑.D u ∈ z.A ∧ (𝓑.D u)⁻¹ ∈ z.A ∧ 𝓑.D u ≠ 0 := by
    intro u hu
    refine ⟨hmem _ ?_, hmem _ ?_, hmem _ ?_, hmem _ ?_, hNBound2 u hu⟩ <;>
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨u, hu, by simp⟩)
  have hs1Mem : s₁ ∈ z.A := hmem _ (by simp)
  have hs2Mem : s₂ ∈ z.A := hmem _ (by simp)
  have hs2InvMem : s₂⁻¹ ∈ z.A := hmem _ (by simp)
  have hsA : ∀ a, ![s₁, s₂] a ∈ z.A := by
    intro a
    fin_cases a
    exacts [hs1Mem, hs2Mem]
  obtain ⟨h₁, h₂⟩ := hcov F z fun g hg => hmem g (by simp only [Finset.mem_union]; exact Or.inl (Or.inl (Or.inl
    (Or.inl (Or.inl hg)))))
  obtain ⟨hArchBound10, hfin⟩ := exists_local_log_derivative_bound 𝓑.D ![s₁, s₂] Ξ S N z h₁ h₂ hA hsA
  choose archChoice hArchChoiceMem hArchMem using hArchBound10
  choose finChoice3 huF hbF hunit using hfin
  have hUpperBound := hGood2 (fun _ v => archChoice v) (fun _ w => finChoice3 w) (fun _ v => hArchChoiceMem v) (fun _ w => huF w) (by
    intro w hw _
    apply hunit w
    intro c hc
    by_cases h0 : c = 0
    · subst h0
      rw [map_zero, val_zero2, map_zero]
      exact zero_le_one
    · exact (hw _ (hS' c (Finset.mem_erase.2 ⟨h0, hc⟩))).le)
  simp only [Finset.univ_unique, Finset.sum_singleton, normalizedPlaceLogSum] at hUpperBound
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [div_le_iff₀ hd] at hUpperBound
  have hz₂ : z.val s₂ ≠ 0 := (val_inv_and_ne_zero z hs2Mem hs2InvMem hs₂).2
  have hQ : (0 : F) ∉ Ξ.image fun u => z.val (𝓑.D u / u) := by
    rw [Finset.mem_image]
    rintro ⟨u, hu, h0⟩
    obtain ⟨hu₁, hu₂, hu₃, hu₄, hDuNe⟩ := hA u hu
    have hu0 : u ≠ 0 := by
      rintro rfl
      exact hDuNe (map_zero _)
    rw [val_div_of_inv_mem z hu₃ hu₁ hu₂ hu0] at h0
    exact div_ne_zero (val_inv_and_ne_zero z hu₃ hu₄ hDuNe).2 (val_inv_and_ne_zero z hu₁ hu₂ hu0).2 h0
  have hSumBound := log_height_ratio_le hz₂ S (fun c => z.val (algebraMap X.k K c)) _ hQ
    (fun v => z.val (𝓑.D (archChoice v) / archChoice v)) (fun w => z.val (𝓑.D (finChoice3 w) / finChoice3 w))
    (fun w => Finset.mem_image_of_mem _ (huF w)) (L := Real.log (N + 1)) (B := B)
    (fun v => ⟨hArchMem v 0, hArchMem v 1⟩) (fun w => ⟨hbF w 0, hbF w 1⟩)
  replace hSumBound : Height.logHeight₁ (z.val (s₁ / s₂)) ≤ finrank ℚ F * Real.log (N + 1) +
      B * ∑ c ∈ S, Height.logHeight₁ (z.val (algebraMap X.k K c)) +
      (∑ v : InfinitePlace F, v.mult * Real.log (v (z.val (𝓑.D (archChoice v) / archChoice v))) +
        ∑ᶠ w : FinitePlace F, Real.log (w (z.val (𝓑.D (finChoice3 w) / finChoice3 w)))) := by
    rw [val_div_of_inv_mem z hs1Mem hs2Mem hs2InvMem hs₂]
    exact hSumBound
  have hLogHeightEq : ∀ x : F, Height.logHeight₁ x = finrank ℚ F * ht x := by
    intro x
    simp only [ht]
    field_simp
  simp only [hLogHeightEq, ← Finset.mul_sum] at hSumBound
  have hR : ht (z.val (s₁ / s₂)) ≤ Real.log (N + 1) + B * ∑ c ∈ S, ht (z.val (algebraMap X.k K c)) + E := by
    refine le_of_mul_le_mul_left ?_ hd
    nlinarith [hSumBound, hUpperBound]
  have hHtNonneg : ∀ x : F, 0 ≤ ht x := fun x => div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  set H := ∑ s, ht (z.val (algebraMap X.k K (X.b s))) with hHDef
  have hH : 0 ≤ H := Finset.sum_nonneg fun s _ => hHtNonneg _
  have hSumHtLe : ∑ c ∈ S, ht (z.val (algebraMap X.k K c)) ≤ P * (1 + H) := by
    rw [hPEq, Finset.sum_mul]
    refine Finset.sum_le_sum fun c hc => hbc c F z ⟨fun g hg => hmem g ?_, hz.2⟩
    simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inr (Finset.mem_biUnion.2 ⟨c, hc, hg⟩)))
  have hHtSum3 : ∑ i, ht (z.val (Y i)) = ht (z.val (s₁ / s₂)) + H := by
    rw [Fintype.sum_option]
    rfl
  have hBtBound := hbt F z ⟨fun g hg => hmem g (by simp only [Finset.mem_union]; exact Or.inl (Or.inl (Or.inl
    (Or.inl (Or.inr hg))))), hz.2⟩
  have hYBound := hby F z ⟨fun g hg => hmem g (by simp only [Finset.mem_union]; exact Or.inl (Or.inl (Or.inl
    (Or.inr hg)))), hz.2⟩
  rw [hHtSum3] at hBtBound hYBound
  have hBPNonneg : 0 ≤ B * P := mul_nonneg hB hP
  have hRatioBound : 1 + (ht (z.val (s₁ / s₂)) + H) ≤ (2 + Real.log (N + 1) + B * P) * (1 + H + E) := by
    have h1 : B * ∑ c ∈ S, ht (z.val (algebraMap X.k K c)) ≤ B * (P * (1 + H)) := mul_le_mul_of_nonneg_left hSumHtLe hB
    nlinarith [mul_nonneg hLogNonneg73 (add_nonneg hH hE), mul_nonneg hBPNonneg hE]
  calc ht (z.val 𝓑.t) + ht (z.val y) ≤ (tConst + yGens) * (1 + (ht (z.val (s₁ / s₂)) + H)) := by nlinarith
    _ ≤ (tConst + yGens) * ((2 + Real.log (N + 1) + B * P) * (1 + H + E)) :=
        mul_le_mul_of_nonneg_left hRatioBound (add_nonneg hTConstLe yConst)
    _ = (tConst + yGens) * (2 + Real.log (N + 1) + B * P) * (1 + H + E) := by ring

end ArithmeticResults.Curves2
