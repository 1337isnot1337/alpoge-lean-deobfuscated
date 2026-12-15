/- Reading edition
Uses companion matrix traces, separable specializations and a power basis to clear the
denominator of an integral rational function by a power of the chart denominator.
-/

module
public import P.AbelianHeights.T.ThetaJacobianDescentCriteria

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

private def companionMatrix4 {R : Type*} [CommRing R] (F : Polynomial R) (N : ℕ) :
    Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j => if (j : ℕ) + 1 = N then -F.coeff i else if (i : ℕ) = j + 1 then 1 else 0

private theorem companion_matrix_map2 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (F : Polynomial R) (N : ℕ) : (companionMatrix4 F N).map φ = companionMatrix4 (F.map φ) N := by
  ext i j
  simp only [companionMatrix4, Matrix.map_apply, Matrix.of_apply, Polynomial.coeff_map]
  split_ifs <;> simp

private theorem trace_map_pow {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {N : ℕ}
    (M : Matrix (Fin N) (Fin N) R) (m : ℕ) : (M.map φ ^ m).trace = φ ((M ^ m).trace) := by
  rw [← RingHom.mapMatrix_apply, ← map_pow, RingHom.mapMatrix_apply, Matrix.trace, Matrix.trace,
    map_sum]
  rfl

private def companionTraceDet {R : Type*} [CommRing R] (F : Polynomial R) (N : ℕ) : R :=
  (Matrix.of fun i j : Fin N => (companionMatrix4 F N ^ ((i : ℕ) + j)).trace).det

private theorem map_companion_trace_det {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (F : Polynomial R) (N : ℕ) : φ (companionTraceDet F N) = companionTraceDet (F.map φ) N := by
  rw [companionTraceDet, RingHom.map_det, companionTraceDet]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply,
    ← companion_matrix_map2, trace_map_pow]

private theorem vandermonde_mul_companion {G : Polynomial ℂ} {N : ℕ} (hG : G.Monic)
    (hN : G.natDegree = N) (v : Fin N → ℂ) (hWitness : ∀ k, G.eval (v k) = 0) :
    Matrix.vandermonde v * companionMatrix4 G N = Matrix.diagonal v * Matrix.vandermonde v := by
  ext k j
  rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.vandermonde_apply]
  simp only [Matrix.vandermonde_apply, companionMatrix4, Matrix.of_apply]
  split_ifs with hj
  · have hvAt := hWitness k
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hG.coeff_natDegree, hN,
      ← Fin.sum_univ_eq_sum_range (fun i => G.coeff i * v k ^ i)] at hvAt
    have hs : ∑ i : Fin N, v k ^ (i : ℕ) * -G.coeff i =
        -∑ i : Fin N, G.coeff i * v k ^ (i : ℕ) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hs, ← pow_succ', hj]
    linear_combination -hvAt
  · have hjLe5 : (j : ℕ) + 1 < N := by omega
    rw [Finset.sum_eq_single ⟨(j : ℕ)     + 1, hjLe5⟩]
    · simp [pow_succ']
    · intro b _ hb
      have hb' : (b : ℕ) ≠ j + 1 := fun   h => hb (Fin.ext h)
      simp [hb']
    · intro h
      exact absurd (Finset.mem_univ _)    h

private theorem trace_companion_pow_eq_power_sum {G : Polynomial ℂ} {N : ℕ} (hG : G.Monic)
    (hN : G.natDegree = N) (v : Fin N → ℂ) (hWitness : ∀ k, G.eval (v k) = 0)
    (hinj : Function.Injective v) (m : ℕ) :
    (companionMatrix4 G N ^ m).trace = ∑ k, v k ^ m := by
  set V := Matrix.vandermonde v
  have hVDetUnit : IsUnit V.det := isUnit_iff_ne_zero.2 (Matrix.det_vandermonde_ne_zero_iff.2 hinj)
  have hPowEq23 : V * companionMatrix4 G N ^ m = Matrix.diagonal v ^ m * V := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, vandermonde_mul_companion hG hN v hWitness,
        ← mul_assoc, ← pow_succ]
  have hC : companionMatrix4 G N ^ m = V⁻¹ * (Matrix.diagonal v ^ m * V) := by
    rw [← hPowEq23, ← mul_assoc, Matrix.nonsing_inv_mul _ hVDetUnit, one_mul]
  rw [hC, Matrix.trace_mul_comm, mul_assoc, Matrix.mul_nonsing_inv _ hVDetUnit, mul_one,
    Matrix.diagonal_pow, Matrix.trace_diagonal]
  rfl

private theorem companion_trace_det_ne_zero {G : Polynomial ℂ} {N : ℕ} (hG : G.Monic)
    (hN : G.natDegree = N) (hsep : G.Separable) : companionTraceDet G N ≠ 0 := by
  classical
  have hcard : G.roots.toFinset.card = N := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep), ← hN]
    exact (IsAlgClosed.splits G).natDegree_eq_card_roots.symm
  let e := G.roots.toFinset.equivFin
  let v : Fin N → ℂ := fun k => (e.symm (Fin.cast hcard.symm k) : ℂ)
  have hinj : Function.Injective v := by
    intro a b hab
    have := Subtype.ext hab
    simpa using this
  have hWitness : ∀ k, G.eval (v k) = 0 := by
    intro k
    have hk := (e.symm (Fin.cast hcard.symm k)).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hG.ne_zero] at hk
    exact hk
  have hTraceMatrix : (Matrix.of fun i j : Fin N => (companionMatrix4 G N ^ ((i : ℕ) + j)).trace) =
      (Matrix.vandermonde v).transpose * Matrix.vandermonde v := by
    ext i j
    rw [Matrix.vandermonde_transpose_mul_vandermonde, Matrix.of_apply,
      trace_companion_pow_eq_power_sum hG hN v hWitness hinj]
  have hV := Matrix.det_vandermonde_ne_zero_iff.2 hinj
  rw [companionTraceDet, hTraceMatrix, Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero hV hV


section Represents

variable {ι : Type} {d : ℕ}

private theorem chart_pair_eval_eq_eval2 (H : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ)
    (y : ℂ) : nestedEval H s y = H.eval₂ (MvPolynomial.eval s) y := by
  rw [nestedEval, Polynomial.eval_map]

private theorem eval_aeval_chart_coordinates (𝒢 : PrimitiveElementPresentation ι d) (x : ι → ℂ) (c : MvPolynomial (Fin d) ℂ) :
    eval x (aeval 𝒢.coord c) = eval (𝒢.coordProjection2 x) c := by
  induction c using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p j hp =>
    rw [map_mul, map_mul, hp, aeval_X, map_mul, eval_X]
    rfl

private theorem eq_zero_of_vanishing_on_chart_fibers {F H : Polynomial (MvPolynomial (Fin d) ℂ)}
    {D : MvPolynomial (Fin d) ℂ} (hF : F.Monic) (hD : D ≠ 0)
    (hsep : ∀ s, eval s D ≠ 0 → (F.map (MvPolynomial.eval s)).Separable)
    (hNeOne4 : H.natDegree < F.natDegree)
    (hH : ∀ s, eval s D ≠ 0 → ∀ y, nestedEval F s y = 0 → nestedEval H s y = 0) : H = 0 := by
  classical
  refine Polynomial.ext fun j => ?_
  rw [Polynomial.coeff_zero]
  have hmul : D * H.coeff j = 0 := by
    apply MvPolynomial.funext
    intro s
    rw [map_mul, map_zero]
    by_cases hs : eval s D = 0
    · rw [hs, zero_mul]
    have hMonicEval : (F.map (MvPolynomial.eval s)).Monic := hF.map _
    have hcard : (F.map (MvPolynomial.eval s)).roots.toFinset.card = F.natDegree := by
      rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots (hsep s hs)),
        ← hF.natDegree_map (MvPolynomial.eval s)]
      exact (IsAlgClosed.splits _).natDegree_eq_card_roots.symm
    have hHEvalZero : H.map (MvPolynomial.eval s) = 0 := by
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
        (F.map (MvPolynomial.eval s)).roots.toFinset
      · intro y hy
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hMonicEval.ne_zero, Polynomial.IsRoot.def] at hy
        exact hH s hs y hy
      · rw [hcard]
        exact Polynomial.natDegree_map_le.trans_lt hNeOne4
    have := congrArg (fun p => Polynomial.coeff p j) hHEvalZero
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at this
    rw [this, mul_zero]
  exact (mul_eq_zero.1 hmul).resolve_left hD

variable {L : Type*} [Field L] [Algebra (MvPolynomial (Fin d) ℂ) L]

private def RepresentsFunction (P : Ideal (MvPolynomial ι ℂ)) (𝒢 : PrimitiveElementPresentation ι d) (ℓ z : L)
    (v : (ι → ℂ) → ℂ) : Prop :=
  ∃ (H : Polynomial (MvPolynomial (Fin d) ℂ)) (m : ℕ),
    z * algebraMap _ L 𝒢.additional_joint_input_proof ^ m = Polynomial.aeval ℓ H ∧
    ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof ≠ 0 →
      nestedEval H (𝒢.coordProjection2 x) (eval x 𝒢.sep) = eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof ^ m * v x

variable {P : Ideal (MvPolynomial ι ℂ)} {𝒢 : PrimitiveElementPresentation ι d} {ℓ : L}

private theorem RepresentsFunction.congr {z z' : L} {v v' : (ι → ℂ) → ℂ} (hz : RepresentsFunction P 𝒢 ℓ z v)
    (he : z = z') (hWitness : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof ≠ 0 → v x = v' x) :
    RepresentsFunction P 𝒢 ℓ z' v' := by
  obtain ⟨H, m, e, p⟩ := hz
  exact ⟨H, m, he ▸ e, fun x hx hD => by rw [p x hx hD, hWitness x hx hD]⟩

private theorem RepresentsFunction.add {z₁ z₂ : L} {v₁ v₂ : (ι → ℂ) → ℂ}
    (h₁ : RepresentsFunction P 𝒢 ℓ z₁ v₁) (h₂ : RepresentsFunction P 𝒢 ℓ z₂ v₂) :
    RepresentsFunction P 𝒢 ℓ (z₁ + z₂) (fun x => v₁ x + v₂ x) := by
  obtain ⟨H₁, m₁, e₁, p₁⟩ := h₁
  obtain ⟨H₂, m₂, e₂, p₂⟩ := h₂
  refine ⟨H₁ * Polynomial.C (𝒢.additional_joint_input_proof ^ m₂) + H₂ * Polynomial.C (𝒢.additional_joint_input_proof ^ m₁), m₁ + m₂, ?_, ?_⟩
  · simp only [map_add, map_mul, Polynomial.aeval_C, map_pow, ← e₁, ← e₂]
    ring
  · intro x hx hD
    have q₁ := p₁ x hx hD
    have q₂ := p₂ x hx hD
    simp only [chart_pair_eval_eq_eval2, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_C, map_pow] at q₁ q₂ ⊢
    rw [q₁, q₂]
    ring

private theorem RepresentsFunction.mul {z₁ z₂ : L} {v₁ v₂ : (ι → ℂ) → ℂ}
    (h₁ : RepresentsFunction P 𝒢 ℓ z₁ v₁) (h₂ : RepresentsFunction P 𝒢 ℓ z₂ v₂) :
    RepresentsFunction P 𝒢 ℓ (z₁ * z₂) (fun x => v₁ x * v₂ x) := by
  obtain ⟨H₁, m₁, e₁, p₁⟩ := h₁
  obtain ⟨H₂, m₂, e₂, p₂⟩ := h₂
  refine ⟨H₁ * H₂, m₁ + m₂, ?_, ?_⟩
  · rw [map_mul, ← e₁, ← e₂]
    ring
  · intro x hx hD
    have q₁ := p₁ x hx hD
    have q₂ := p₂ x hx hD
    simp only [chart_pair_eval_eq_eval2, Polynomial.eval₂_mul] at q₁ q₂ ⊢
    rw [q₁, q₂]
    ring

private theorem RepresentsFunction.neg2 {z : L} {v : (ι → ℂ) → ℂ} (h : RepresentsFunction P 𝒢 ℓ z v) :
    RepresentsFunction P 𝒢 ℓ (-z) (fun x => -v x) := by
  obtain ⟨H, m, e, p⟩ := h
  refine ⟨-H, m, by rw [map_neg, ← e]; ring, fun x hx hD => ?_⟩
  have q := p x hx hD
  simp only [chart_pair_eval_eq_eval2, Polynomial.eval₂_neg] at q ⊢
  rw [q]
  ring

private theorem RepresentsFunction.algebraMap3 (c : MvPolynomial (Fin d) ℂ) :
    RepresentsFunction P 𝒢 ℓ (algebraMap _ L c) (fun x => eval (𝒢.coordProjection2 x) c) :=
  ⟨Polynomial.C c, 0, by simp, fun x _ _ => by simp [chart_pair_eval_eq_eval2]⟩

private theorem RepresentsFunction.aeval {z : L} {v : (ι → ℂ) → ℂ} (hz : RepresentsFunction P 𝒢 ℓ z v)
    (E : Polynomial (MvPolynomial (Fin d) ℂ)) :
    RepresentsFunction P 𝒢 ℓ (Polynomial.aeval z E) (fun x => nestedEval E (𝒢.coordProjection2 x) (v x)) := by
  refine Polynomial.induction_on E (fun a => ?_) (fun p q hp hq => ?_) (fun n a ih => ?_)
  · exact (RepresentsFunction.algebraMap3 a).congr (by simp) (fun x _ _ => by simp [chart_pair_eval_eq_eval2])
  · exact (hp.add hq).congr (by simp) (fun x _ _ => by simp [chart_pair_eval_eq_eval2])
  · exact (ih.mul hz).congr (by simp [pow_succ, mul_assoc])
      (fun x _ _ => by simp [chart_pair_eval_eq_eval2, pow_succ, mul_assoc])

private theorem RepresentsFunction.eq_zero_of_values_zero {h : MvPolynomial ι ℂ} (hpres : 𝒢.IsGenericProjection P h)
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin d) ℂ) L))
    (hAevalZero18 : Polynomial.aeval ℓ 𝒢.eqn = 0) {z : L} {v : (ι → ℂ) → ℂ}
    (hz : RepresentsFunction P 𝒢 ℓ z v)
    (hWitness : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof ≠ 0 → v x = 0) : z = 0 := by
  obtain ⟨hPres3, hirr, hD0, -, -, hF, -, hlift, hsep⟩ := hpres
  obtain ⟨H, m, e, p⟩ := hz
  have hNeOne4 : 𝒢.eqn ≠ 1 := fun h1 => hirr.not_isUnit (by rw [h1]; exact isUnit_one)
  have hr : H %ₘ 𝒢.eqn = 0 := by
    refine eq_zero_of_vanishing_on_chart_fibers hPres3 hD0 hsep
      (Polynomial.natDegree_modByMonic_lt H hPres3 hNeOne4) fun s hs y hy => ?_
    obtain ⟨x, hx, hcx, hsx⟩ := hlift s y hs hy
    have hEvalNe29 : eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof ≠ 0 := hcx ▸ hs
    have hH := p x hx hEvalNe29
    rw [hWitness x hx hEvalNe29, mul_zero, hcx, hsx] at hH
    rw [Polynomial.modByMonic_eq_sub_mul_div H 𝒢.eqn]
    simp only [chart_pair_eval_eq_eval2, Polynomial.eval₂_sub, Polynomial.eval₂_mul] at hH hy ⊢
    rw [hH, hy]
    ring
  have hH : Polynomial.aeval ℓ H = 0 := by
    rw [← Polynomial.modByMonic_add_div H 𝒢.eqn, hr, map_add, map_mul, hAevalZero18]
    simp
  rw [hH] at e
  exact (mul_eq_zero.1 e).resolve_right (pow_ne_zero _ ((map_ne_zero_iff _ hinj).2 hD0))

private theorem RepresentsFunction.values_zero_of_eq_zero
    (hF : ∀ x ∈ zeroLocus ℂ P, nestedEval 𝒢.eqn (𝒢.coordProjection2 x) (eval x 𝒢.sep) = 0)
    (hDvd23 : ∀ H : Polynomial (MvPolynomial (Fin d) ℂ), Polynomial.aeval ℓ H = 0 → 𝒢.eqn ∣ H)
    {z : L} {v : (ι → ℂ) → ℂ} (hz : RepresentsFunction P 𝒢 ℓ z v) (h0 : z = 0) :
    ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof ≠ 0 → v x = 0 := by
  obtain ⟨H, m, e, p⟩ := hz
  rw [h0, zero_mul] at e
  obtain ⟨Q, rfl⟩ := hDvd23 H e.symm
  intro x hx hD
  have q := p x hx hD
  have hFx := hF x hx
  rw [chart_pair_eval_eq_eval2] at hFx
  rw [chart_pair_eval_eq_eval2, Polynomial.eval₂_mul, hFx, zero_mul] at q
  exact (mul_eq_zero.1 q.symm).resolve_left (pow_ne_zero _ hD)

private theorem RepresentsFunction.values_eq
    (hF : ∀ x ∈ zeroLocus ℂ P, nestedEval 𝒢.eqn (𝒢.coordProjection2 x) (eval x 𝒢.sep) = 0)
    (hDvd23 : ∀ H : Polynomial (MvPolynomial (Fin d) ℂ), Polynomial.aeval ℓ H = 0 → 𝒢.eqn ∣ H)
    {z : L} {v v' : (ι → ℂ) → ℂ} (hz : RepresentsFunction P 𝒢 ℓ z v) (hz' : RepresentsFunction P 𝒢 ℓ z v') :
    ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof ≠ 0 → v x = v' x := by
  intro x hx hD
  have := (hz.add hz'.neg2).values_zero_of_eq_zero hF hDvd23 (add_neg_cancel z) x hx hD
  exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact this)

private def chartFractionHom (𝒢 : PrimitiveElementPresentation ι d) (ℓ : L) : MvPolynomial ι ℂ →+* L :=
  eval₂Hom ((algebraMap (MvPolynomial (Fin d) ℂ) L).comp MvPolynomial.C)
    fun i => Polynomial.aeval ℓ (𝒢.polys i) * (algebraMap _ L 𝒢.additional_joint_input_proof)⁻¹

private theorem chart_hom_matches_eval (hD : algebraMap _ L 𝒢.additional_joint_input_proof ≠ 0)
    (hnum : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof ≠ 0 → ∀ i,
      eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof * x i = nestedEval (𝒢.polys i) (𝒢.coordProjection2 x) (eval x 𝒢.sep))
    (f : MvPolynomial ι ℂ) : RepresentsFunction P 𝒢 ℓ (chartFractionHom 𝒢 ℓ f) (fun x => eval x f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    exact (RepresentsFunction.algebraMap3 (MvPolynomial.C a)).congr (by simp [chartFractionHom])
      (fun x _ _ => by simp)
  | add p q hp hq => exact (hp.add hq).congr (by simp) (fun x _ _ => by simp)
  | mul_X p i hp =>
    have hX : RepresentsFunction P 𝒢 ℓ (chartFractionHom 𝒢 ℓ (X i)) (fun x => x i) :=
      ⟨𝒢.polys i, 1, by simp [chartFractionHom, hD], fun x hx hEvalNe29 => by
        rw [pow_one]; exact (hnum x hx hEvalNe29 i).symm⟩
    exact (hp.mul hX).congr (by simp) (fun x _ _ => by simp)

end Represents


private theorem eval_chart_substitution {ι : Type} {d : ℕ} (𝒢 : PrimitiveElementPresentation ι d) (x : ι → ℂ)
    (H : Polynomial (MvPolynomial (Fin d) ℂ)) :
    eval x (H.eval₂ (aeval 𝒢.coord).toRingHom 𝒢.sep) =
      nestedEval H (𝒢.coordProjection2 x) (eval x 𝒢.sep) := by
  have hc : (MvPolynomial.eval x).comp (aeval 𝒢.coord).toRingHom =
      MvPolynomial.eval (𝒢.coordProjection2 x) :=
    RingHom.ext fun c => eval_aeval_chart_coordinates 𝒢 x c
  rw [chart_pair_eval_eq_eval2, Polynomial.hom_eval₂, hc]

private theorem map_homogenized_sum_eq_pow_mul_eval {R k : Type*} [CommRing R] [Field k] (φ : R →+* k)
    (q : Polynomial R) (a b : R) (hb : φ b ≠ 0) :
    φ (∑ j ∈ Finset.range (q.natDegree + 1), q.coeff j * a ^ j * b ^ (q.natDegree - j)) =
      φ b ^ q.natDegree * (q.map φ).eval (φ a / φ b) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjLe5 : j ≤ q.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hPowEq23 : φ b ^ q.natDegree = φ b ^ (q.natDegree - j) * φ b ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hjLe5]
  rw [map_mul, map_mul, map_pow, map_pow, div_pow, hPowEq23]
  field_simp

private theorem clear_denominator_of_power_basis {ι : Type} [Fintype ι]
    {P : Ideal (MvPolynomial ι ℂ)} {h : MvPolynomial ι ℂ} {d : ℕ} {𝒢 : PrimitiveElementPresentation ι d}
    (hP : P.IsPrime) (hpres : 𝒢.IsGenericProjection P h)
    {K L : Type*} [Field K] [Algebra (MvPolynomial (Fin d) ℂ) K]
    [IsFractionRing (MvPolynomial (Fin d) ℂ) K] [Field L] [Algebra K L]
    [Algebra (MvPolynomial (Fin d) ℂ) L] [IsScalarTower (MvPolynomial (Fin d) ℂ) K L]
    [Algebra.IsSeparable K L] (pb : PowerBasis K L)
    (hMinpoly2 : minpoly K pb.gen = 𝒢.eqn.map (algebraMap (MvPolynomial (Fin d) ℂ) K))
    {q : Polynomial (MvPolynomial ι ℂ)} {w : (ι → ℂ) → ℂ} {A B : MvPolynomial ι ℂ}
    (hq : q.Monic)
    (hqw : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof ≠ 0 →
      (q.map (MvPolynomial.eval x)).eval (w x) = 0) (hB : B ∉ P)
    (hBA : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof ≠ 0 → eval x B * w x = eval x A) :
    ∃ (A' : MvPolynomial ι ℂ) (k : ℕ), ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof ≠ 0 →
      eval x B ≠ 0 → eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof ^ k * w x = eval x A' := by
  have : Module.Finite K L := pb.finite
  have hPres := hpres
  obtain ⟨hPres3, -, hD0, hind, hint, hF, hnum, -, hsep⟩ := hPres
  have hNonvanishing : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof ≠ 0 → ∀ i,
      eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof * x i = nestedEval (𝒢.polys i) (𝒢.coordProjection2 x) (eval x 𝒢.sep) :=
    fun x hx hD => (hnum x hx hD).2
  have hInjFrac := IsFractionRing.injective (MvPolynomial (Fin d) ℂ) K
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin d) ℂ) L) := by
    rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin d) ℂ) K L]
    exact (algebraMap K L).injective.comp hInjFrac
  have hDL : algebraMap (MvPolynomial (Fin d) ℂ) L 𝒢.additional_joint_input_proof ≠ 0 := (map_ne_zero_iff _ hinj).2 hD0
  have hAevalZero18 : Polynomial.aeval pb.gen 𝒢.eqn = 0 := by
    rw [← Polynomial.aeval_map_algebraMap K, ← hMinpoly2, minpoly.aeval]
  have hDvd23 : ∀ H : Polynomial (MvPolynomial (Fin d) ℂ),
      Polynomial.aeval pb.gen H = 0 → 𝒢.eqn ∣ H := by
    intro H hH
    have h1 : 𝒢.eqn.map (algebraMap _ K) ∣ H.map (algebraMap _ K) := by
      rw [← hMinpoly2]
      exact minpoly.dvd K pb.gen (by rw [Polynomial.aeval_map_algebraMap]; exact hH)
    have h2 : (H %ₘ 𝒢.eqn).map (algebraMap _ K) = 0 := by
      rw [Polynomial.map_modByMonic _ hPres3]
      exact (Polynomial.modByMonic_eq_zero_iff_dvd (hPres3.map _)).2 h1
    exact (Polynomial.modByMonic_eq_zero_iff_dvd hPres3).1
      (Polynomial.map_injective _ hInjFrac (by rw [h2, Polynomial.map_zero]))
  have rep : ∀ f, RepresentsFunction P 𝒢 pb.gen (chartFractionHom 𝒢 pb.gen f) (fun x => eval x f) :=
    chart_hom_matches_eval hDL hNonvanishing
  have hValNeZero : chartFractionHom 𝒢 pb.gen B ≠ 0 := by
    intro h0
    have hRep := (rep B).values_zero_of_eq_zero hF hDvd23 h0
    have := hP
    have hmem : B * aeval 𝒢.coord 𝒢.additional_joint_input_proof ∈ P := by
      rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) P,
        MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      show eval x (B * aeval 𝒢.coord 𝒢.additional_joint_input_proof) = 0
      rw [map_mul, eval_aeval_chart_coordinates]
      by_cases hD : eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof = 0
      · rw [hD, mul_zero]
      · rw [hRep x hx hD, zero_mul]
    rcases hP.mem_or_mem hmem with h1 | h1
    · exact hB h1
    · exact hind 𝒢.additional_joint_input_proof hD0 h1
  have hIntegral31 : ∀ f, IsIntegral (MvPolynomial (Fin d) ℂ) (chartFractionHom 𝒢 pb.gen f) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      have hC : chartFractionHom 𝒢 pb.gen (MvPolynomial.C a) =
          algebraMap (MvPolynomial (Fin d) ℂ) L (MvPolynomial.C a) := by
        simp [chartFractionHom]
      rw [hC]
      exact isIntegral_algebraMap
    | add p q hp hq =>
      rw [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul]
      refine hp.mul ?_
      obtain ⟨E, hEMem, hE⟩ := hint i
      refine ⟨E, hEMem, ?_⟩
      rw [← Polynomial.aeval_def]
      exact ((rep (X i)).aeval E).eq_zero_of_values_zero hpres hinj hAevalZero18 (fun x hx _ => by simpa using hE x hx)
  set z := chartFractionHom 𝒢 pb.gen A / chartFractionHom 𝒢 pb.gen B with hz
  have hzint : IsIntegral (MvPolynomial (Fin d) ℂ) z := by
    have hgB := (rep ((∑ j ∈ Finset.range (q.natDegree + 1),
        q.coeff j * A ^ j * B ^ (q.natDegree - j)) * B)).eq_zero_of_values_zero hpres hinj hAevalZero18
      fun x hx hD => by
        show eval x (_ * B) = 0
        by_cases hBZero3 : eval x B = 0
        · rw [map_mul, hBZero3, mul_zero]
        · rw [map_mul, map_homogenized_sum_eq_pow_mul_eval (MvPolynomial.eval x) q A B hBZero3]
          have hw : eval x A / eval x B = w x := by
            rw [← hBA x hx hD]
            field_simp
          rw [hw, hqw x hx hD, mul_zero, zero_mul]
    rw [map_mul] at hgB
    have hg := (mul_eq_zero.1 hgB).resolve_right hValNeZero
    rw [map_homogenized_sum_eq_pow_mul_eval (chartFractionHom 𝒢 pb.gen) q A B hValNeZero] at hg
    have hqz := (mul_eq_zero.1 hg).resolve_left (pow_ne_zero _ hValNeZero)
    let Φ' : MvPolynomial ι ℂ →+* integralClosure (MvPolynomial (Fin d) ℂ) L :=
      (chartFractionHom 𝒢 pb.gen).codRestrict (integralClosure (MvPolynomial (Fin d) ℂ) L) hIntegral31
    have hz' : IsIntegral (integralClosure (MvPolynomial (Fin d) ℂ) L) z := by
      refine ⟨q.map Φ', hq.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      rw [Polynomial.eval_map] at hqz
      exact hqz
    exact isIntegral_trans z hz'
  have hgen : IsIntegral (MvPolynomial (Fin d) ℂ) pb.gen :=
    ⟨𝒢.eqn, hPres3, by rw [← Polynomial.aeval_def]; exact hAevalZero18⟩
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin K (B := pb) hgen hzint
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨H₀, hH0Eval⟩ := hmem
  change Polynomial.aeval pb.gen H₀ = _ at hH0Eval
  have hdim : pb.dim = 𝒢.eqn.natDegree := by
    rw [← pb.natDegree_minpoly, hMinpoly2, hPres3.natDegree_map]
  have hleft : Algebra.leftMulMatrix pb.basis pb.gen =
      (companionMatrix4 𝒢.eqn pb.dim).map (algebraMap _ K) := by
    rw [PowerBasis.leftMulMatrix, pb.minpolyGen_eq, hMinpoly2]
    ext i j
    simp only [companionMatrix4, Matrix.map_apply, Matrix.of_apply, Polynomial.coeff_map]
    split_ifs <;> simp
  have hdisc : Algebra.discr K pb.basis = algebraMap _ K (companionTraceDet 𝒢.eqn pb.dim) := by
    rw [Algebra.discr_def, companionTraceDet, RingHom.map_det]
    congr 1
    ext i j
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, Matrix.of_apply, pb.basis_eq_pow i, pb.basis_eq_pow j, ← pow_add,
      Algebra.trace_eq_matrix_trace pb.basis, map_pow, hleft, trace_map_pow]
  have hδ : ∀ s, eval s 𝒢.additional_joint_input_proof ≠ 0 → eval s (companionTraceDet 𝒢.eqn pb.dim) ≠ 0 := by
    intro s hs
    rw [map_companion_trace_det]
    exact companion_trace_det_ne_zero (hPres3.map _) (by rw [hPres3.natDegree_map, hdim]) (hsep s hs)
  have hInRadical : 𝒢.additional_joint_input_proof ∈ (Ideal.span {companionTraceDet 𝒢.eqn pb.dim}).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ),
      MvPolynomial.mem_vanishingIdeal_iff]
    intro s hs
    rw [MvPolynomial.mem_zeroLocus_iff] at hs
    by_contra hDs
    exact hδ s hDs (hs _ (Ideal.mem_span_singleton_self _))
  obtain ⟨k, hk⟩ := hInRadical
  obtain ⟨E, hE⟩ := Ideal.mem_span_singleton'.1 hk
  have hz' : z * algebraMap (MvPolynomial (Fin d) ℂ) L 𝒢.additional_joint_input_proof ^ k =
      Polynomial.aeval pb.gen (Polynomial.C E * H₀) := by
    rw [map_mul, Polynomial.aeval_C, hH0Eval, hdisc, Algebra.smul_def,
      ← IsScalarTower.algebraMap_apply, ← map_pow, ← hE, map_mul]
    ring
  refine ⟨(Polynomial.C E * H₀).eval₂ (aeval 𝒢.coord).toRingHom 𝒢.sep, k,
    fun x hx hD hBZero3 => ?_⟩
  have r₁ := (rep B).mul (⟨Polynomial.C E * H₀, 0, by simp, fun x _ _ => by simp⟩ :
    RepresentsFunction P 𝒢 pb.gen (Polynomial.aeval pb.gen (Polynomial.C E * H₀))
      (fun x => nestedEval (Polynomial.C E * H₀) (𝒢.coordProjection2 x) (eval x 𝒢.sep)))
  have r₂ := (rep A).mul (RepresentsFunction.algebraMap3 (P := P) (ℓ := pb.gen) (𝒢.additional_joint_input_proof ^ k))
  have heq : chartFractionHom 𝒢 pb.gen B * Polynomial.aeval pb.gen (Polynomial.C E * H₀) =
      chartFractionHom 𝒢 pb.gen A * algebraMap (MvPolynomial (Fin d) ℂ) L (𝒢.additional_joint_input_proof ^ k) := by
    rw [← hz', map_pow, hz]
    field_simp
  have hxe := RepresentsFunction.values_eq hF hDvd23 r₁ (r₂.congr heq.symm (fun _ _ _ => rfl)) x hx hD
  rw [eval_chart_substitution]
  apply mul_left_cancel₀ hBZero3
  rw [hxe, map_pow, ← hBA x hx hD]
  ring

theorem clear_integral_root_denominator : clearIntegralRootDenominator := by
  intro ι _ P h d 𝒢 hP hpres q w A B hq hqw hB hBA
  have hIrred : Irreducible (𝒢.eqn.map (algebraMap (MvPolynomial (Fin d) ℂ)
      (FractionRing (MvPolynomial (Fin d) ℂ)))) :=
    (hpres.1.irreducible_iff_irreducible_map_fraction_map).1 hpres.2.1
  have := Fact.mk hIrred
  have : Module.Finite (FractionRing (MvPolynomial (Fin d) ℂ)) (AdjoinRoot (𝒢.eqn.map
      (algebraMap (MvPolynomial (Fin d) ℂ) (FractionRing (MvPolynomial (Fin d) ℂ))))) :=
    (AdjoinRoot.powerBasis hIrred.ne_zero).finite
  refine clear_denominator_of_power_basis hP hpres (AdjoinRoot.powerBasis hIrred.ne_zero) ?_
    hq hqw hB hBA
  rw [AdjoinRoot.powerBasis_gen, AdjoinRoot.minpoly_root hIrred.ne_zero,
    (hpres.1.map _).leadingCoeff]
  simp

end ArithmeticCore.AbelianHeights2
