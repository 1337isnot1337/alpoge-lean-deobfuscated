/- Reading edition
Proves denominator-clearing evaluation formulas and model nonvanishing facts, then
combines cone existence, model construction, normalization and certificates to derive the
projective lifting statement from the Jacobian minor property.
-/

module
public import P.AbelianHeights.C.ConesModelsAndCertificates

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.primalityImpliesLift

open MvPolynomial ArithmeticCore.V.Vojta

def clear {σ : Type} {m : ℕ} (f : MvPolynomial σ ℤ) (p : σ → Polynomial (MvPolynomial (Fin m) ℤ))
    (Δ : MvPolynomial (Fin m) ℤ) (d : ℕ) : Polynomial (MvPolynomial (Fin m) ℤ) :=
  ∑ a ∈ f.support, ((f.coeff a : ℤ) : Polynomial (MvPolynomial (Fin m) ℤ)) * (∏ i ∈ a.support, p i ^ a i) *
    Polynomial.C Δ ^ (d - a.sum fun _ e => e)

def clearSubst {m : ℕ} (Q g : Polynomial (MvPolynomial (Fin m) ℤ)) (Δ : MvPolynomial (Fin m) ℤ) (d : ℕ) :
    Polynomial (MvPolynomial (Fin m) ℤ) :=
  ∑ i ∈ Finset.range (Q.natDegree + 1), Polynomial.C (Q.coeff i) * g ^ i * Polynomial.C Δ ^ (d - i)

section Clear
variable {S : Type} [CommRing S] {m : ℕ}

theorem eval_clear {σ : Type} (f : MvPolynomial σ ℤ) (p : σ → Polynomial (MvPolynomial (Fin m) ℤ))
    (Δ : MvPolynomial (Fin m) ℤ) {d : ℕ} (hd : f.totalDegree ≤ d) (ψ : MvPolynomial (Fin m) ℤ →+* S) (y : S)
    (D : Sˣ) (hD : ψ Δ = D) :
    (clear f p Δ d).eval₂ ψ y = D ^ d * aeval (fun i => (D⁻¹ : Sˣ).1 * (p i).eval₂ ψ y) f := by
  rw [clear, Polynomial.eval₂_finset_sum, aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hk : (a.sum fun _ e => e) ≤ d := (le_totalDegree ha).trans hd
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hk
  have hu : ((D : S) * (D⁻¹ : Sˣ).1) ^ (a.sum fun _ e => e) = 1 := by rw [Units.mul_inv, one_pow]
  have hc : ∀ c : ℤ, (c : Polynomial (MvPolynomial (Fin m) ℤ)).eval₂ ψ y = c := fun c => by
    rw [← Polynomial.coe_eval₂RingHom, map_intCast]
  simp only [Polynomial.eval₂_mul, hc, Polynomial.eval₂_finset_prod, Polynomial.eval₂_pow,
    Polynomial.eval₂_C, hD, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, algebraMap_int_eq,
    eq_intCast]
  rw [he, Nat.add_sub_cancel_left, pow_add]
  change _ = _ * (_ * ((D⁻¹ : Sˣ).1 ^ (a.sum fun _ e => e) * _))
  linear_combination (-((f.coeff a : S) * (∏ i ∈ a.support, (p i).eval₂ ψ y ^ a i) * (D : S) ^ e)) * hu

theorem eval_clear_subst (Q g : Polynomial (MvPolynomial (Fin m) ℤ)) (Δ : MvPolynomial (Fin m) ℤ) {d : ℕ}
    (hd : Q.natDegree ≤ d) (ψ : MvPolynomial (Fin m) ℤ →+* S) (y : S) (D : Sˣ) (hD : ψ Δ = D) :
    (clearSubst Q g Δ d).eval₂ ψ y = D ^ d * Q.eval₂ ψ ((D⁻¹ : Sˣ).1 * g.eval₂ ψ y) := by
  rw [clearSubst, Polynomial.eval₂_finset_sum, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hk : i ≤ d := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hd
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hk
  have hu : ((D : S) * (D⁻¹ : Sˣ).1) ^ i = 1 := by rw [Units.mul_inv, one_pow]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, hD]
  rw [he, Nat.add_sub_cancel_left, pow_add, mul_pow]
  linear_combination (-(ψ (Q.coeff i) * g.eval₂ ψ y ^ i * (D : S) ^ e)) * hu

end Clear

theorem eval_cone_term {ι α β : Type} {m : ℕ} {S : Type} [CommRing S] (ρ : ℕ) (θ : α → ι) (u : β → ι)
    (p : Option ι → Polynomial (MvPolynomial (Fin m) ℤ)) (ψ : MvPolynomial (Fin m) ℤ →+* S) (y : S)
    (q : β × α × α) : (weightedTripleMonomial ρ θ u p q).eval₂ ψ y = weightedTripleMonomial ρ θ u (fun o => (p o).eval₂ ψ y) q := by
  simp [weightedTripleMonomial, Polynomial.eval₂_mul, Polynomial.eval₂_pow]

theorem cone_term_scale {ι α β : Type} {S : Type} [CommRing S] (ρ : ℕ) (θ : α → ι) (u : β → ι) (c : S)
    (x : Option ι → S) (q : β × α × α) : weightedTripleMonomial ρ θ u (fun o => c * x o) q = c ^ (ρ + 3) * weightedTripleMonomial ρ θ u x q := by
  simp only [weightedTripleMonomial]; ring

section Model
variable {ι α β γ K L : Type} [Fintype α] [Fintype β] [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L]
  {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι} {T : L}

theorem bounded_mono200 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (hg : g ≤ g') : Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem univariateCoefficientBound_mono14 {σ : Type} {g g' : ℕ} {P : Polynomial (MvPolynomial σ ℤ)} (h : UnivariateCoefficientBound g P)
    (hg : g ≤ g') : UnivariateCoefficientBound g' P :=
  ⟨h.1.trans hg, fun k => bounded_mono200 (h.2 k) hg⟩

theorem ImportedModel.model_delta_eval_ne_zero (M : ImportedModel s ρ w θ u v T n) : aeval (forms2 M.ℓ ρ θ u (transcendentalExtension T w)) M.Δ ≠ 0 := by
  intro h0
  apply M.ne_zero.2.2.1
  apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [map_zero]
  apply M.indep
  rw [map_zero, ← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap, h0]

theorem ImportedModel.model_eval_eq_zero_of_minimal (M : ImportedModel s ρ w θ u v T n) {P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)}
    (hP : P.eval₂ (aeval (forms2 M.ℓ ρ θ u (transcendentalExtension T w))).toRingHom M.y = 0) {S : Type} [CommRing S]
    (t : Fin (n + 2) → S) (y : S) (hF : M.F.eval₂ (aeval t).toRingHom y = 0) :
    P.eval₂ (aeval t).toRingHom y = 0 := by
  obtain ⟨Q, rfl⟩ := (M.minimal P).1 hP
  rw [Polynomial.eval₂_mul, hF, zero_mul]

theorem eval_int_cast {S : Type} [CommRing S] {m : ℕ} (ψ : MvPolynomial (Fin m) ℤ →+* S) (y : S) (c : ℤ) :
    (c : Polynomial (MvPolynomial (Fin m) ℤ)).eval₂ ψ y = c := by
  rw [← Polynomial.coe_eval₂RingHom, map_intCast]

theorem ImportedModel.projection_lift_of_certificate (M : ImportedModel s ρ w θ u v T n)
    (hΔ : M.Δ.coeff (Finsupp.single 0 M.Δ.totalDegree) ≠ 0) {s₁ s' : ℕ} (c : SmoothnessCertificate s₁ M) (hs : s ≤ s') (hs₁ : s₁ ≤ s') :
    Nonempty (WeightedAlgebraicPresentation s' ρ w θ u v n) := by
  classical
  let deltaUnit : Lˣ := Units.mk0 _ M.model_delta_eval_ne_zero
  have hDL : (aeval (forms2 M.ℓ ρ θ u (transcendentalExtension T w))).toRingHom M.Δ = deltaUnit := rfl
  have hinv : ∀ a : L, (deltaUnit⁻¹ : Lˣ).1 * (aeval (forms2 M.ℓ ρ θ u (transcendentalExtension T w)) M.Δ * a) = a := fun a => by
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel_left₀ M.model_delta_eval_ne_zero]
  have hInvMul : ∀ a : L, (deltaUnit⁻¹ : Lˣ).1 * a = a / aeval (forms2 M.ℓ ρ θ u (transcendentalExtension T w)) M.Δ := fun a => by
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, div_eq_inv_mul]
  have hnum : ∀ o, (deltaUnit⁻¹ : Lˣ).1 * (M.num o).eval₂ (aeval (forms2 M.ℓ ρ θ u (transcendentalExtension T w))).toRingHom M.y = transcendentalExtension T w o := fun o => by
    rw [M.hEval55, hinv]
  obtain ⟨hs1, hF, hSizeThird, hSizeFourth, hℓ, hoff, -, -, -, -⟩ := M.size
  refine ⟨{
    wt := M.wt
    F := M.F
    Δ := M.Δ
    num := M.num
    ℓ := M.ℓ
    lead := M.lead
    N := M.N
    polys4 := M.polys4
    eqn := M.eqn
    base := M.base
    product := M.product
    rel := c.rel
    res := c.res
    off := M.off
    size := ⟨hs1.trans hs, univariateCoefficientBound_mono14 hF hs, bounded_mono200 hSizeThird hs, fun o => univariateCoefficientBound_mono14 (hSizeFourth o) hs,
      fun j q => (hℓ j q).trans hs, bounded_mono200 c.size hs₁, bounded_mono200 hoff hs⟩
    ne_zero := ⟨M.ne_zero.1, M.ne_zero.2.1, hΔ, c.ne_zero, M.ne_zero.2.2.2⟩
    monic := M.monic
    homogeneous := M.homogeneous
    separable := M.separable
    point := ?_
    smooth := c.smooth
    jet_block_map_eq_top := M.jet_block_map_eq_top }⟩
  obtain ⟨i, j, a, k, ha⟩ := M.unit
  refine ⟨i, j, fun S _ t y D hD hDUnit => ?_⟩
  intro x z
  have hDEval : (aeval t).toRingHom M.Δ = D := hD
  have hu : (D : S) * (D⁻¹ : Sˣ).1 = 1 := Units.mul_inv D
  have hX : ∀ index10, (aeval t).toRingHom (X index10 : MvPolynomial (Fin (n + 2)) ℤ) = t index10 := fun index10 => aeval_X t index10
  have hAevalX : ∀ index10, (aeval (forms2 M.ℓ ρ θ u (transcendentalExtension T w))).toRingHom (X index10 : MvPolynomial (Fin (n + 2)) ℤ) = forms2 M.ℓ ρ θ u (transcendentalExtension T w) index10 := fun index10 => aeval_X _ index10
  have hToRingHom : (aeval (forms2 M.ℓ ρ θ u (transcendentalExtension T w))).toRingHom M.Δ = aeval (forms2 M.ℓ ρ θ u (transcendentalExtension T w)) M.Δ := rfl
  have tr : ∀ P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ), P.eval₂ (aeval (forms2 M.ℓ ρ θ u (transcendentalExtension T w))).toRingHom M.y = 0 →
      P.eval₂ (aeval t).toRingHom y = 0 := fun P hP => M.model_eval_eq_zero_of_minimal hP t y hDUnit
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    have hL := eval_clear f (fun i => M.num (some i)) M.Δ le_rfl (aeval (forms2 M.ℓ ρ θ u (transcendentalExtension T w))).toRingHom M.y deltaUnit hDL
    have hx : (fun i => (deltaUnit⁻¹ : Lˣ).1 * (M.num (some i)).eval₂ (aeval (forms2 M.ℓ ρ θ u (transcendentalExtension T w))).toRingHom M.y) =
        algebraMap K L ∘ w := funext fun i => hnum _
    rw [hx, MvPolynomial.aeval_algebraMap_apply, hf, map_zero, mul_zero] at hL
    have hS := eval_clear f (fun i => M.num (some i)) M.Δ le_rfl (aeval t).toRingHom y D hDEval
    rw [tr _ hL] at hS
    exact ((D.isUnit.pow _).mul_right_eq_zero).mp hS.symm
  · have hL : (a * M.num none * M.num (some (u i)) * M.num (some (v j)) -
        Polynomial.C M.Δ ^ (k + 3)).eval₂ (aeval (forms2 M.ℓ ρ θ u (transcendentalExtension T w))).toRingHom M.y = 0 := by
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, M.hEval55, hToRingHom]
      linear_combination (aeval (forms2 M.ℓ ρ θ u (transcendentalExtension T w)) M.Δ) ^ 3 * ha
    have hS := tr _ hL
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, hDEval] at hS
    have hu' : ((D : S) * (D⁻¹ : Sˣ).1) ^ (k + 3) = 1 := by rw [hu, one_pow]
    have h1 : x none * x (some (u i)) * x (some (v j)) * (a.eval₂ (aeval t).toRingHom y * (D⁻¹ : Sˣ).1 ^ k) = 1 := by
      simp only [x]
      linear_combination (D⁻¹ : Sˣ).1 ^ (k + 3) * hS + hu'
    exact ⟨⟨_, _, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  · intro index10
    have hL : ((∑ q, ((M.ℓ index10 q : ℤ) : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) * weightedTripleMonomial ρ θ u M.num q) -
        Polynomial.C (M.Δ ^ (ρ + 3) * X index10)).eval₂ (aeval (forms2 M.ℓ ρ θ u (transcendentalExtension T w))).toRingHom M.y = 0 := by
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, eval_int_cast,
        Polynomial.eval₂_C, eval_cone_term, M.hEval55, cone_term_scale]
      simp only [map_mul, map_pow, hToRingHom, hAevalX]
      simp only [forms2]
      rw [sub_eq_zero, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    have hS := tr _ hL
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, eval_int_cast,
      Polynomial.eval₂_C, Polynomial.eval₂_pow, eval_cone_term, map_mul, map_pow, hDEval, hX] at hS
    have hsum : (∑ q, (M.ℓ index10 q : S) * weightedTripleMonomial ρ θ u x q) = (D⁻¹ : Sˣ).1 ^ (ρ + 3) *
        ∑ q, (M.ℓ index10 q : S) * weightedTripleMonomial ρ θ u (fun o => (M.num o).eval₂ (aeval t).toRingHom y) q := by
      simp only [x, cone_term_scale, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    have h2 : (∑ q, (M.ℓ index10 q : S) * weightedTripleMonomial ρ θ u (fun o => (M.num o).eval₂ (aeval t).toRingHom y) q) =
        (D : S) ^ (ρ + 3) * t index10 := sub_eq_zero.mp hS
    rw [hsum, h2, ← mul_assoc, ← mul_pow, mul_comm ((D⁻¹ : Sˣ).1), hu, one_pow, one_mul]
  · funext index10
    have hL : (M.polys4 (M.base index10) - Polynomial.C (M.Δ * X index10)).eval₂ (aeval (forms2 M.ℓ ρ θ u (transcendentalExtension T w))).toRingHom M.y = 0 := by
      rw [Polynomial.eval₂_sub, M.baseEval.1 index10, Polynomial.eval₂_C]
      simp only [map_mul, hToRingHom, hAevalX, sub_self]
    have hS := tr _ hL
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, map_mul, hDEval, hX] at hS
    show (D⁻¹ : Sˣ).1 * _ = t index10
    linear_combination (D⁻¹ : Sˣ).1 * hS + t index10 * hu
  · intro q
    have hL : (Polynomial.C (M.Δ ^ (ρ + 2)) * M.polys4 (M.product q) -
        (M.lead : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) * weightedTripleMonomial ρ θ u M.num q).eval₂
          (aeval (forms2 M.ℓ ρ θ u (transcendentalExtension T w))).toRingHom M.y = 0 := by
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, M.baseEval.2 q,
        Polynomial.eval₂_natCast, eval_cone_term, M.hEval55, cone_term_scale]
      simp only [map_pow, hToRingHom]
      ring
    have hS := tr _ hL
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_natCast,
      Polynomial.eval₂_pow, eval_cone_term, map_pow, hDEval] at hS
    have hu' : ((D⁻¹ : Sˣ).1 * (D : S)) ^ (ρ + 2) = 1 := by rw [Units.inv_mul, one_pow]
    simp only [z, x, cone_term_scale]
    linear_combination (-((D⁻¹ : Sˣ).1 * (M.polys4 (M.product q)).eval₂ (aeval t).toRingHom y)) * hu' +
      (D⁻¹ : Sˣ).1 ^ (ρ + 3) * hS
  · intro r
    have hL := eval_clear (c.rel r) M.polys4 M.Δ le_rfl (aeval (forms2 M.ℓ ρ θ u (transcendentalExtension T w))).toRingHom M.y deltaUnit hDL
    have hWitness : (fun k => (deltaUnit⁻¹ : Lˣ).1 * (M.polys4 k).eval₂ (aeval (forms2 M.ℓ ρ θ u (transcendentalExtension T w))).toRingHom M.y) = M.value2 :=
      funext fun k => hInvMul _
    rw [hWitness, c.hRelEvalZero r, mul_zero] at hL
    have hS := eval_clear (c.rel r) M.polys4 M.Δ le_rfl (aeval t).toRingHom y D hDEval
    rw [tr _ hL] at hS
    exact ((D.isUnit.pow _).mul_right_eq_zero).mp hS.symm
  · intro hIdx
    have hL := eval_clear_subst (M.eqn hIdx) (M.polys4 hIdx) M.Δ le_rfl (aeval (forms2 M.ℓ ρ θ u (transcendentalExtension T w))).toRingHom M.y deltaUnit hDL
    rw [hInvMul, M.eqnEval hIdx, mul_zero] at hL
    have hS := eval_clear_subst (M.eqn hIdx) (M.polys4 hIdx) M.Δ le_rfl (aeval t).toRingHom y D hDEval
    rw [tr _ hL] at hS
    exact ((D.isUnit.pow _).mul_right_eq_zero).mp hS.symm

theorem gradedFamily_mono4 {E : IndependentParameterField} {ι : Type} [Fintype ι] {w : ι → E.K} {g g' : ℕ} (h : E.StructuralData g w) (hg : g ≤ g') :
    E.StructuralData g' w := by
  refine ⟨h.1.trans hg, h.2.1.trans hg, fun l => ?_⟩
  obtain ⟨H, hH, hb, hz⟩ := h.2.2 l
  exact ⟨H, hH, bounded_mono200 hb hg, hz⟩

theorem primality_implies_lift_of_parts (cone : ConeExists) (model : ModelFromCone) (shape : LeadingCoeffNormalization)
    (cert : SmoothResultantExists) : primalityImpliesLift := by
  intro hParams G G' hBound hT E s ρ ι α β γ _ _ _ _ w θ u v T hProdL hcard hy ha hu hWitness
  have hG : Good G := hBound.1
  obtain ⟨L, _, _, _, X, n, hX, ⟨C⟩⟩ := cone G hG hT E s ρ ι α β w θ u T hProdL hcard hy ha hu
  have hs₀ : s ≤ G^[99 ^ 2] s := hG.le_growth_iterate _ _
  obtain ⟨M⟩ := model G hG hT E (G^[99 ^ 2] s) ρ n ι α β γ L w θ u v X (gradedFamily_mono4 hProdL hs₀)
    (hcard.trans hs₀) hu hWitness hX C
  obtain ⟨M', hM⟩ := shape G hG _ ρ n ι α β γ E.K L w θ u v X M
  obtain ⟨c⟩ := cert hParams G hG hT _ ρ n ι α β γ E.K L w θ u v X M' hM
  have hb : ∀ m ≤ 4 * 99 ^ 2, G^[m] s ≤ G' s := fun m hm =>
    (hG.iterate_growth_le_tower hm le_rfl).trans ((hG.iterate_le_jump (le_trans (by norm_num)
      ((hG.billion_le_growth_iterate_three s).trans (hG.iterate_growth_le_tower (by norm_num) le_rfl)))).trans (by simpa using hBound.2 s))
  have h4 : G^[99 ^ 2] (G^[99 ^ 2] (G^[99 ^ 2] (G^[99 ^ 2] s))) = G^[4 * 99 ^ 2] s := by
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, ← Function.iterate_add_apply]
    ring_nf
  have h3 : G^[99 ^ 2] (G^[99 ^ 2] (G^[99 ^ 2] s)) = G^[3 * 99 ^ 2] s := by
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
    ring_nf
  exact ⟨n, M'.projection_lift_of_certificate hM c (h3.trans_le (hb _ (by norm_num))) (h4.trans_le (hb _ le_rfl))⟩

end Model

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.primalityImpliesLift
