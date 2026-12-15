/- Reading edition
Studies coordinates x generating a field over k and graded pieces B(j) cut out by
valuation bounds, proving lifting along equal vanishing ideals, scaling behaviour,
integrality, and finite generation with eventual multiplicativity.
-/

import P.AdditionalResults.P.ProjectiveDynamicsUniformityReduction
import P.AdditionalResults.H.HomogeneousDynamicsSchemeLift
import P.AdditionalResults.D.DivisorOrbitsAndApproximationFiniteness
set_option autoImplicit false

namespace DerivationHeights.MinpolyAux
open MvPolynomial IntermediateField BoundContext BoundContext.Generation2
noncomputable section
variable {k L L' ι ι' : Type} [Field k] [Field L] [Field L'] [Algebra k L] {x : ι → L}

def Top (k : Type) [Field k] [Algebra k L] (x : ι → L) : Prop :=
  ∀ b : L, ∃ G H : MvPolynomial ι k, aeval x H ≠ 0 ∧ b = aeval x G / aeval x H

theorem Top.lift (h : Top k x) (g : MvPolynomial ι k →+* L') (hg : ∀ P, g P = 0 ↔ aeval x P = 0) :
    ∃ ψ : L →+* L', ∀ P, ψ (aeval x P) = g P := by
  have inj : ∀ {K : Type} [Field K] (g : MvPolynomial ι k →+* K) (hg : ∀ P, g P = 0 ↔ aeval x P = 0),
      Function.Injective (Ideal.Quotient.lift (defectIdeal k x) g fun P h => (hg P).2 h) := fun g hg =>
    (injective_iff_map_eq_zero _).2 fun P hP => by
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective P
      exact Ideal.Quotient.eq_zero_iff_mem.2 ((hg P).1 hP)
  haveI : (defectIdeal k x).IsPrime := RingHom.ker_isPrime _
  letI : Algebra (MvPolynomial ι k ⧸ defectIdeal k x) L :=
    (Ideal.Quotient.lift (defectIdeal k x) (aeval x : MvPolynomial ι k →ₐ[k] L).toRingHom fun _ h => h).toAlgebra
  haveI : FaithfulSMul (MvPolynomial ι k ⧸ defectIdeal k x) L :=
    (faithfulSMul_iff_algebraMap_injective _ L).2 (inj (aeval x : MvPolynomial ι k →ₐ[k] L).toRingHom fun _ => Iff.rfl)
  haveI : IsFractionRing (MvPolynomial ι k ⧸ defectIdeal k x) L := IsFractionRing.of_field _ L fun b => by
    obtain ⟨G, H, -, rfl⟩ := h b
    exact ⟨Ideal.Quotient.mk _ G, Ideal.Quotient.mk _ H, rfl⟩
  exact ⟨IsFractionRing.lift (inj g hg), fun P => IsFractionRing.lift_algebraMap (inj g hg) (Ideal.Quotient.mk _ P)⟩

theorem Top.exists_algHom_of_ideal_eq [Algebra k L'] (h : Top k x) {y : ι → L'} (hy : defectIdeal k y = defectIdeal k x) :
    ∃ ψ : L →ₐ[k] L', ∀ i, ψ (x i) = y i := by
  obtain ⟨ψ, hψ⟩ := h.lift (aeval y : MvPolynomial ι k →ₐ[k] L').toRingHom fun P => by
    show P ∈ defectIdeal k y ↔ P ∈ defectIdeal k x
    rw [hy]
  exact ⟨⟨ψ, fun c => by simpa using hψ (C c)⟩, fun i => by simpa using hψ (X i)⟩

def up (k : Type) [Field k] [Algebra k L] (x : ι → L) : ι → adjoin k (Set.range x) :=
  fun i => ⟨x i, subset_adjoin _ _ ⟨i, rfl⟩⟩
theorem val_aeval_up (P : MvPolynomial ι k) : (adjoin k (Set.range x)).val (aeval (up k x) P) = aeval x P := by
  rw [comp_aeval_apply]; rfl
theorem vanishingIdeal_up_eq : defectIdeal k (up k x) = defectIdeal k x := Ideal.ext fun P => by
  rw [mem_defect_ideal_iff, mem_defect_ideal_iff, ← val_aeval_up (x := x), map_eq_zero (adjoin k (Set.range x)).val]
theorem top_up : Top k (up k x) := fun b => by
  obtain ⟨G, H, h⟩ := (mem_adjoin_range_iff k x b.1).1 b.2
  by_cases h0 : aeval x H = 0
  · refine ⟨0, 1, by simp, Subtype.ext ?_⟩
    rw [h, h0]; simp
  · refine ⟨G, H, fun e => h0 (by rw [← val_aeval_up, e, map_zero]), (adjoin k (Set.range x)).val.toRingHom.injective ?_⟩
    show _ = (adjoin k (Set.range x)).val _
    rw [map_div₀, val_aeval_up, val_aeval_up]; exact h

def upperRay (x : ι → L) (P : MvPolynomial ι k) : Polynomial L := aeval (fun i => Polynomial.C (x i) * Polynomial.X) P
theorem upperRay_eval (P : MvPolynomial ι k) (c : L) : (upperRay x P).eval c = aeval (fun i => c * x i) P := by
  unfold upperRay
  induction P using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X, Polynomial.eval_mul, hp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      mul_comm c]
theorem upperRay_coeff (P : MvPolynomial ι k) (m : ℕ) : (upperRay x P).coeff m = aeval x (homogeneousComponent m P) :=
  coeff_aeval_scaled_eq_component x P m
theorem upperRay_eq_of_infinite_agreement {S : Set L} (hS : S.Infinite) {G H : MvPolynomial ι k} {β : L}
    (h : ∀ c ∈ S, aeval (fun i => c * x i) G = β * aeval (fun i => c * x i) H) : upperRay x G = Polynomial.C β * upperRay x H :=
  Polynomial.eq_of_infinite_eval_eq _ _ (hS.mono fun c hc => by
    show _ = _
    rw [Polynomial.eval_mul, Polynomial.eval_C, upperRay_eval, upperRay_eval, h c hc])

theorem Top.scale_transfer_props (h : Top k x) (hh : Hom (defectIdeal k x)) {c : k} (hc : c ≠ 0) :
    ∃ s : L →ₐ[k] L, ∀ i, s (x i) = algebraMap k L c * x i :=
  h.exists_algHom_of_ideal_eq (le_antisymm (fun P hP => by
    have h1 : aeval x (bind₁ (fun i => C c * X i) P) = 0 := by rw [aeval_bind₁]; simpa using mem_defect_ideal_iff.1 hP
    have h2 := mem_defect_ideal_iff.1 (le_defect_ideal_smul_of_homogeneous hh (fun _ _ h _ => h) (algebraMap _ L c)⁻¹ h1)
    rw [aeval_bind₁] at h2
    simpa [hc, mem_defect_ideal_iff] using h2) (le_defect_ideal_smul_of_homogeneous hh (fun _ _ h _ => h) _))

theorem eq_on_approxClosure (f g : L →+* L') (h1 : ∀ c, f (algebraMap k L c) = g (algebraMap k L c))
    (h2 : ∀ i j, f (x i / x j) = g (x i / x j)) : ∀ b ∈ adjoin k (embed2 x), f b = g b := fun _ hb =>
  (adjoin_le_iff.2 (by rintro _ ⟨i, j, rfl⟩; exact h2 i j) :
    adjoin k (embed2 x) ≤ (f.eqLocusField g).toIntermediateField h1) hb

theorem scaling_fixes_ratio_adjoin (s : L →ₐ[k] L) {c : L} (hc : c ≠ 0) (hs : ∀ i, s (x i) = c * x i) : ∀ b ∈ adjoin k (embed2 x), s b = b :=
  eq_on_approxClosure s.toRingHom (RingHom.id L) s.commutes fun i j => by
    show s _ = x i / x j
    rw [map_div₀, hs, hs, mul_div_mul_left _ _ hc]

def down2 (k : Type) [Field k] [Algebra k L] (x : ι → L) (l : ι) : ι → adjoin k (embed2 x) :=
  fun i => ⟨x i / x l, subset_adjoin _ _ ⟨i, l, rfl⟩⟩
theorem mul_down_eq_self {l : ι} (hl : x l ≠ 0) : (fun i => x l * (adjoin k (embed2 x)).val (down2 k x l i)) = x :=
  funext fun _ => mul_div_cancel₀ _ hl

theorem Top.closure_subset2 [CharZero k] (h : Top k x) (hh : Hom (defectIdeal k x)) {l : ι} (hl : x l ≠ 0) {b : L}
    (hb : IsIntegral (adjoin k (embed2 x)) b) : b ∈ adjoin k (embed2 x) := by
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  choose s hs using fun n : ℕ => h.scale_transfer_props hh (c := ((n + 1 : ℕ) : k)) (Nat.cast_ne_zero.2 n.succ_ne_zero)
  simp only [map_natCast] at hs
  obtain ⟨p, hm, hp⟩ := hb
  have h1 : ∀ n, s n b ∈ p.rootSet L := fun n => by
    rw [hm.mem_rootSet, Polynomial.aeval_def]
    have := congrArg (s n).toRingHom hp
    rwa [Polynomial.hom_eval₂, map_zero, show (s n).toRingHom.comp (algebraMap (adjoin k (embed2 x)) L) = algebraMap _ L from
      RingHom.ext fun a => scaling_fixes_ratio_adjoin (s n) (Nat.cast_ne_zero.2 n.succ_ne_zero) (hs n) _ a.2] at this
  obtain ⟨β, hβ⟩ := Finite.exists_infinite_fiber fun n : ℕ => (⟨s n b, h1 n⟩ : p.rootSet L)
  obtain ⟨G, H, hH, e⟩ := h b
  have h2 : upperRay x G = Polynomial.C β.1 * upperRay x H := upperRay_eq_of_infinite_agreement ((Set.infinite_coe_iff.1 hβ).image
    (f := fun n : ℕ => ((n + 1 : ℕ) : L)) (Nat.cast_injective.comp Nat.succ_injective).injOn) (by
      rintro _ ⟨n, hn, rfl⟩
      have h3 : s n b = β.1 := congrArg Subtype.val hn
      rw [← funext (hs n), ← comp_aeval_apply, ← comp_aeval_apply, ← h3, e, ← map_mul, div_mul_cancel₀ _ hH])
  have h3 : b = β.1 := by
    have := congrArg (Polynomial.eval 1) h2
    simp only [Polynomial.eval_mul, Polynomial.eval_C, upperRay_eval, one_mul] at this
    rw [e, this, mul_div_cancel_right₀ _ hH]
  obtain ⟨m, hm⟩ : ∃ m, (upperRay x H).coeff m ≠ 0 := by_contra fun hn => hH (by
    have : upperRay x H = 0 := Polynomial.ext fun m => by_contra fun e => hn ⟨m, e⟩
    simpa [upperRay_eval] using congrArg (Polynomial.eval 1) this)
  have h4 := congrArg (·.coeff m) h2
  have h5 : ∀ P : MvPolynomial ι k, (upperRay x P).coeff m =
      x l ^ m * (adjoin k (embed2 x)).val (aeval (down2 k x l) (homogeneousComponent m P)) := fun P => by
    rw [upperRay_coeff, comp_aeval_apply, ← aeval_mul_of_is_homogeneous17 (homogeneousComponent_isHomogeneous m P), mul_down_eq_self hl]
  simp only [Polynomial.coeff_C_mul] at h4
  rw [h3, (eq_div_iff hm).2 h4.symm, h5, h5, mul_div_mul_left _ _ (pow_ne_zero _ hl)]
  exact div_mem (Subtype.property _) (Subtype.property _)

section
variable [Fintype ι] {j : ℕ} {s : L}
theorem exists_valuation_le_pow (hx : x ≠ 0) (h : s ∈ B k x j) (O : ValuationSubring L) (hO : Over k O) :
    ∃ l, O.valuation s ≤ O.valuation (x l ^ j) := by
  obtain ⟨l, -, hl⟩ := exists_ne_zero_attaining_max_valuation O hx
  exact ⟨l, by rw [map_pow, ← hl]; exact h O hO⟩
theorem map_mem_bounded_of_ringHom [Algebra k L'] (f : L →+* L') (hf : ∀ c : k, ∃ c' : k, f (algebraMap k L c) = algebraMap k L' c') (hx : x ≠ 0)
    (h : s ∈ B k x j) : f s ∈ B k (fun i => f (x i)) j := fun O hO => by
  obtain ⟨l, hl⟩ := exists_valuation_le_pow hx h (O.comap f) fun c => by
    obtain ⟨c', e⟩ := hf c
    show f _ ∈ O
    rw [e]; exact hO c'
  rw [preimage4.comap_valuation_le_iff16, map_pow f] at hl
  exact hl.trans (coordinate_pow_mem_graded_piece (a := fun i => f (x i)) l j O hO)
theorem mem_bounded_of_algHom_map [Algebra k L'] (f : L →ₐ[k] L') (hx : x ≠ 0) (h : f s ∈ B k (fun i => f (x i)) j) : s ∈ B k x j :=
  fun O hO => by
  obtain ⟨O', rfl⟩ := pairs.exists_lift_over_map f.toRingHom O
  obtain ⟨l, hl⟩ := exists_valuation_le_pow (fun e => hx (funext fun i => (map_eq_zero f).1 (congrFun e i))) h O' fun c =>
    f.commutes c ▸ (show f _ ∈ O' from hO c)
  rw [← map_pow f] at hl
  exact ((preimage4.comap_valuation_le_iff16 f.toRingHom _ _ _).2 hl).trans (coordinate_pow_mem_graded_piece l j _ hO)
theorem pow_mul_mem_scaled_iff {c : L} (hc : c ≠ 0) : c ^ j * s ∈ B k (fun i => c * x i) j ↔ s ∈ B k x j :=
  forall₂_congr fun O _ => by
    rw [max_valuation_mul_left, map_mul, map_pow, mul_pow, mul_le_mul_iff_right₀ (pow_pos ((Valuation.pos_iff _).2 hc) _)]
theorem B_le_mul [Fintype ι'] {w : ι' → L} {r : ℕ} (h : ∀ i, w i ∈ B k x r) : B k w j ≤ B k x (r * j) := fun _ hs O hO =>
  (hs O hO).trans (by rw [pow_mul]; exact pow_le_pow_left' (Finset.sup_le fun i _ => h i O hO) j)
theorem isIntegral_of_mem_bounded (h : s ∈ B k x j) : IsIntegral (Algebra.adjoin k (Set.range x)) s := integral_of_mem_all_valuation_rings _ fun O hO h' =>
  (O.valuation_le_one_iff _).1 ((h O hO).trans (pow_le_one' (Finset.sup_le fun i _ =>
    (O.valuation_le_one_iff _).2 (h' _ (Algebra.subset_adjoin ⟨i, rfl⟩))) j))

variable [CharZero k] (h : Top k x) (hh : Hom (defectIdeal k x)) {l : ι} (hl : x l ≠ 0)
include h hh hl
theorem Top.cone2 : s ∈ B k x j ↔ ∃ a ∈ B k (down2 k x l) j, s = x l ^ j * (adjoin k (embed2 x)).val a := by
  have h0 : down2 k x l ≠ 0 := Function.ne_iff.2 ⟨l, fun h => div_ne_zero hl hl (congrArg Subtype.val h)⟩
  constructor
  · intro hs
    obtain ⟨a, rfl⟩ : ∃ a, s = x l ^ j * a := ⟨s / x l ^ j, (mul_div_cancel₀ _ (pow_ne_zero _ hl)).symm⟩
    have h1 := (pow_mul_mem_scaled_iff hl).1 ((mul_down_eq_self (k := k) hl).symm ▸ hs :
      x l ^ j * a ∈ B k (fun i => x l * (adjoin k (embed2 x)).val (down2 k x l i)) j)
    have h2 : Algebra.adjoin k (Set.range fun i => (adjoin k (embed2 x)).val (down2 k x l i)) ≤ (adjoin k (embed2 x)).toSubalgebra :=
      Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact (down2 k x l i).2)
    exact ⟨⟨a, h.closure_subset2 hh hl ((isIntegral_of_mem_bounded h1).map_of_comp_eq (Subalgebra.inclusion h2).toRingHom (RingHom.id L) rfl)⟩,
      mem_bounded_of_algHom_map (adjoin k (embed2 x)).val h0 h1, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    have := (pow_mul_mem_scaled_iff hl).2 (map_mem_bounded_of_ringHom (k := k) (adjoin k (embed2 x)).val.toRingHom (fun c => ⟨c, rfl⟩) h0 ha)
    rwa [show (fun i => x l * (adjoin k (embed2 x)).val.toRingHom (down2 k x l i)) = x from mul_down_eq_self hl] at this
theorem Top.scaling_eq_pow_mul_of_mem_bounded (f : L →ₐ[k] L) {c : L} (hc : c ≠ 0) (hf : ∀ i, f (x i) = c * x i) (hs : s ∈ B k x j) :
    f s = c ^ j * s := by
  obtain ⟨a, -, rfl⟩ := (h.cone2 hh hl).1 hs
  rw [map_mul, map_pow, hf, show f ((adjoin k (embed2 x)).val a) = _ from scaling_fixes_ratio_adjoin f hc hf _ a.2, mul_pow, mul_assoc]
theorem Top.div_mem_ratio_adjoin {s' : L} (hs : s ∈ B k x j) (hs' : s' ∈ B k x j) : s / s' ∈ adjoin k (embed2 x) := by
  obtain ⟨a, -, rfl⟩ := (h.cone2 hh hl).1 hs
  obtain ⟨a', -, rfl⟩ := (h.cone2 hh hl).1 hs'
  rw [mul_div_mul_left _ _ (pow_ne_zero _ hl)]
  exact div_mem a.2 a'.2
theorem Top.gen : ∃ r₀, ∀ j, (B k x j).FG ∧ (r₀ ≤ j → ∀ n, B k x (j + n) ≤ B k x n * B k x j) := by
  have h0 : down2 k x l ≠ 0 := Function.ne_iff.2 ⟨l, fun h => div_ne_zero hl hl (congrArg Subtype.val h)⟩
  have h4 : adjoin k (embed2 (down2 k x l)) = ⊤ := by
    refine lift_injective (adjoin k (embed2 x)) (le_antisymm ((lift_le _).trans (lift_top k _).ge) ?_)
    rw [lift_top, lift_adjoin]
    refine adjoin.mono _ _ _ ?_
    rintro _ ⟨i, j, rfl⟩
    exact ⟨down2 k x l i / down2 k x l j, ⟨i, j, rfl⟩, div_div_div_cancel_right₀ hl _ _⟩
  haveI : FiniteDimensional (adjoin k (embed2 (down2 k x l))) (adjoin k (embed2 x)) := Module.Finite.of_surjective (Algebra.linearMap _ _)
    fun b => ⟨⟨b, h4.ge trivial⟩, rfl⟩
  obtain ⟨r, hr⟩ := Generation2.gen (k := k) h0
  have h1 : ∀ j, r ≤ j → B k x (j + 1) ≤ B k x 1 * B k x j := fun j hj s hs => by
    obtain ⟨a, ha, rfl⟩ := (h.cone2 hh hl).1 hs
    refine Submodule.mul_induction_on (C := fun a => x l ^ (j + 1) * (adjoin k (embed2 x)).val a ∈ B k x 1 * B k x j)
      ((hr j).2 hj ha) (fun m hm n hn => ?_) fun m n hm hn => ?_
    · convert Submodule.mul_mem_mul ((h.cone2 hh hl).2 ⟨m, span_range_le_degree_one hm, rfl⟩) ((h.cone2 hh hl).2 ⟨n, hn, rfl⟩) using 1
      rw [map_mul]; ring
    · rw [map_add, mul_add]; exact add_mem hm hn
  refine ⟨r, fun j => ⟨?_, fun hj n => ?_⟩⟩
  · convert (hr j).1.map (LinearMap.mulLeft k (x l ^ j) ∘ₗ (adjoin k (embed2 x)).val.toLinearMap)
    ext s
    rw [h.cone2 hh hl]
    exact exists_congr fun a => and_congr_right fun _ => eq_comm
  · induction n with
    | zero => exact fun s hs => one_mul s ▸ Submodule.mul_mem_mul (fun O _ => by simp) hs
    | succ n ih =>
      refine (h1 (j + n) (hj.trans (Nat.le_add_right _ _))).trans ((mul_le_mul' le_rfl ih).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul' (Submodule.mul_le.2 fun a ha b hb => add_comm 1 n ▸ mul_mem_graded_piece3 ha hb) le_rfl
end

end
end DerivationHeights.MinpolyAux
