/- Reading edition
Proves a correction identity for a Witt denominator: a weighted sum over monomials
vanishes. The proof uses that multiplying the denominator by its geometric factor agrees
through the first n coordinates with a Teichmüller power, even after further multiplication.
-/

import P.ExplicitBounds.W.WittWeightsAndTruncatedTaylorOperators

open scoped BigOperators
noncomputable section

namespace ArithBounds.WittRegularity

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem eval_teichmuller_mul_monomial {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S]
    [Algebra K S] (c : S) (y : CoordinateFamily p ι S) (I : WittMultiIndex dep) :
    ev K dep (fun l => WittVector.teichmuller p c * y l) (monomial I 1) =
      c ^ natIndexWeight p I * ev K dep y (monomial I 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, WittAuxiliary.teichmuller_mul_coeff2, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  rw [natIndexWeight, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  congr 1
  exact Finset.prod_congr rfl fun v _ => by rw [← pow_mul, smul_eq_mul, mul_comm]

private theorem witt_eval_map {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
    (φ : S →ₐ[K] S') {γ : Type} (z : γ → WittVector p S) (P : MvPolynomial γ (WittVector p K)) :
    Construction6.wittEval p K (fun a => WittVector.map (φ : S →+* S') (z a)) P =
      WittVector.map (φ : S →+* S') (Construction6.wittEval p K z P) := by
  have h : Construction6.wittEval p K (fun a => WittVector.map (φ : S →+* S') (z a)) =
      (WittVector.map (φ : S →+* S')).comp (Construction6.wittEval p K z) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · ext j
      simp [Construction6.wittEval, WittVector.map_coeff]
    · simp [Construction6.wittEval]
  exact RingHom.congr_fun h P

private theorem mul_geometric_factor_coeff_eq {S : Type} [CommRing S] [CharP S p] {n j : ℕ}
    (hj : j < n) (η D : WittVector p S) :
    (η * (D * teichmullerGeometricFactor n D)).coeff j =
      (η * WittVector.teichmuller p (D.coeff 0) ^ n).coeff j := by
  have h := congrArg (fun Z => (Z : TruncatedWittVector p n S).coeff ⟨j, hj⟩)
    (congrArg (WittVector.truncate n η * ·) (truncate_mul_geometric_factor n D))
  simpa only [← map_mul, WittVector.coeff_truncate] using h

variable [CharP K p] {n : ℕ} {α β : Type} [Finite α] [Finite β]

omit [CharP K p] in
private theorem correction_identity_after_embedding {S : Type} [Field S] [Algebra K S]
    [CharP S p] (φ : Construction6.TruncWittPoly K n (α ⊕ β) →ₐ[K] S) (hφ : Function.Injective φ)
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) {b : ℕ}
    {A : Construction6.TruncWittPoly K n (α ⊕ β)} (hn : 0 < n) (hDenPowerNeZero : Construction6.denominatorPower p K n
        (β := β) den ≠ 0)
    (hA : A ∈ weightAtMost p _ K 1 b) (hV : Construction6.vanishesOnGraph p K n den num A) :
    ∑ I ∈ indicesWeightAtMost2 p (fun _ : α ⊕ β => n) b, D p K I A *
      ((denominatorWittVector p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - natIndexWeight p I)) *
        ev K _ (denominatorCorrection p K n den num) (monomial I 1)) = 0 := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  set ψ : Construction6.TruncWittPoly K n (α ⊕ β) →+* S := (φ : Construction6.TruncWittPoly K n (α ⊕ β) →+* S)
  set denPoly := denominatorWittVector p K n (β := β) den
  set d₀ := φ (denPoly.coeff 0)
  have hd₀ : d₀ ≠ 0 := by
    refine fun h => hDenPowerNeZero ?_
    have h0 : denPoly.coeff 0 = 0 := hφ (by rw [map_zero]; exact h)
    change denPoly.coeff 0 ^ p ^ (n - 1) = 0
    rw [h0, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  have hU : IsUnit (WittVector.map ψ denPoly) :=
    WittVector.isUnit_of_coeff_zero_ne_zero _ (by rwa [WittVector.map_coeff])
  let X : CoordinateFamily p (α ⊕ β) S := CoordinateFamily.map ψ (wittVariables p _ K)
  let y : β → WittVector p S := fun l =>
    WittVector.map ψ (Construction6.wittEval p K (fun a => wittVariables p _ K (.inl a)) (num l)) * ↑hU.unit⁻¹
  have hy : ∀ l, WittVector.map ψ denPoly * y l =
      WittVector.map ψ (Construction6.wittEval p K (fun a => wittVariables p _ K (.inl a)) (num l)) := fun l => by
    rw [mul_left_comm, hU.mul_val_inv, mul_one]
  let η : CoordinateFamily p (α ⊕ β) S := Sum.elim 0 fun l => y l - X (.inr l)
  have hxl : (X + η) ∘ Sum.inl = fun a => WittVector.map ψ (wittVariables p _ K (.inl a)) := by
    funext a
    simp [η, X, CoordinateFamily.map]
  have hden : Construction6.wittEval p K ((X + η) ∘ Sum.inl) den = WittVector.map ψ denPoly := by
    rw [hxl, witt_eval_map]
    rfl
  have hEvalAddEqZero : ev K _ (X + η) A = 0 :=
    hV S (X + η) (by rwa [hden, WittVector.map_coeff]) fun l => by
      rw [hden, hxl, witt_eval_map, ← hy l]
      simp [η]
  have hEvalMonomial : ∀ I : WittMultiIndex fun _ : α ⊕ β => n, φ (ev K _ (denominatorCorrection p K n den num) (monomial I 1)) =
      (d₀ ^ n) ^ natIndexWeight p I * ev K _ η (monomial I 1) := fun I => by
    rw [ev_map_eq, ← eval_teichmuller_mul_monomial]
    congr 1
    refine ev_eq_of_truncate_eq fun l => TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    rcases l with a | l
    · simp [denominatorCorrection, CoordinateFamily.map, η]
    · have key : CoordinateFamily.map ψ (denominatorCorrection p K n den num) (.inr l) =
          (y l - X (.inr l)) * (WittVector.map ψ denPoly * teichmullerGeometricFactor n (WittVector.map ψ denPoly)) := by
        simp only [CoordinateFamily.map, denominatorCorrection, Sum.elim_inr, Construction6.clearedFractionVector, map_mul, map_neg,
            map_sub,
          map_teichmuller_geometric_factor, ← hy l, X, denPoly, denominatorWittVector]
        ring
      rw [key, mul_geometric_factor_coeff_eq i.2, ← map_pow, mul_comm, WittAuxiliary.teichmuller_mul_coeff2,
        WittVector.map_coeff, WittAuxiliary.teichmuller_mul_coeff2]
      rfl
  have hsupp : (wittAdditionPullback p _ K A).support ⊆ indicesWeightAtMost2 p (fun _ : α ⊕ β => n) b := by
    refine fun I hI => mem_indicesWeightAtMost_iff.2 ?_
    by_contra! hlt
    obtain ⟨a, ha⟩ := MvPolynomial.ne_zero_iff.mp (mem_support_iff.mp hI)
    have h1 := mem_weightAtMost_iff.1 (deriv_mem_weightedDegLe I hA) a (mem_support_iff.mpr ha)
    linarith [indexWeight_nonneg (p := p) (ω := (1 : α ⊕ β → ℝ)) (fun _ => zero_le_one) a]
  apply hφ
  rw [map_zero, map_sum]
  calc _ = ∑ I ∈ indicesWeightAtMost2 p (fun _ : α ⊕ β => n) b,
          d₀ ^ (n * (p ^ (n - 1) * b)) * (ev K _ X (D p K I A) * ev K _ η (monomial I 1)) := by
        refine Finset.sum_congr rfl fun I hI => ?_
        have hw := nat_weight_le_of_index_weight_le hn (mem_indicesWeightAtMost_iff.1 hI)
        rw [map_mul, map_mul, map_pow, hEvalMonomial I, show φ (D p K I A) = ev K _ X (D p K I A) by
          simpa only [ev_witt_variables] using ev_map_eq φ (wittVariables p (fun _ : α ⊕ β => n) K) (D p K I A)]
        rw [← Nat.sub_add_cancel hw, mul_add, pow_add, Nat.add_sub_cancel, ← pow_mul]
        ring
    _ = d₀ ^ (n * (p ^ (n - 1) * b)) * ev K _ (X + η) A := by
        rw [← Finset.mul_sum, ev_add_taylor X η A hsupp]
    _ = 0 := by rw [hEvalAddEqZero, mul_zero]

theorem correction_identity (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) {b : ℕ} {A : Construction6.TruncWittPoly K n (α ⊕ β)} (hn
        : 0 < n)
    (hDenPowerNeZero : Construction6.denominatorPower p K n (β := β) den ≠ 0) (hA : A ∈ weightAtMost p _ K 1 b)
    (hV : Construction6.vanishesOnGraph p K n den num A) :
    ∑ I ∈ indicesWeightAtMost2 p (fun _ : α ⊕ β => n) b, D p K I A *
      ((denominatorWittVector p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - natIndexWeight p I)) *
        ev K _ (denominatorCorrection p K n den num) (monomial I 1)) = 0 := by
  let S := FractionRing (Construction6.TruncWittPoly K n (α ⊕ β))
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  exact correction_identity_after_embedding (IsScalarTower.toAlgHom K _ S)
    (IsFractionRing.injective _ _) den num hn hDenPowerNeZero hA hV

end ArithBounds.WittRegularity
