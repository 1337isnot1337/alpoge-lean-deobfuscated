/- Reading edition
Studies pullbacks of plane forms under iterates of a homogeneous self-map, proving
squarefreeness, Jacobian square-divisibility and counting bounds, then combines them to
derive tail control from uniform hypotheses.
-/

import P.AdditionalResults.D.DynamicalPrimeReductionStatements
import P.AdditionalResults.P.PullbackSquarefreenessAndJacobianDivisors
import P.AdditionalResults.V.ValuationCentersAndReductionMaps
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupplementaryConditions.TraceForms.StableDivisorBound
open MvPolynomial ArithmeticBackground Matrix
variable {κ Ω : Type} [Field κ] [IsAlgClosed κ] [CharZero κ] [Field Ω] [Algebra κ Ω] {f : HomogeneousSelfMap κ 2}

variable (Ω) in
theorem exists_finite_preimage_bound {U : ArithmeticCompatibleForms κ 2} (hU : CoordDual U) : ∃ u : ℕ, ∀ (g₂ : HomogeneousSelfMap κ 2) (β : ArithmeticCompatibleForms κ 2) (n : ℕ), CoordDual β →
    g₂.d * U.totalDegree < (n + 1) * β.totalDegree →
    ∃ γ : ArithmeticCompatibleForms κ 2, CoordDual γ ∧ ¬ β ∣ γ ∧ ∀ p : Fin 3 → Ω, aeval p γ ≠ 0 → ∃ Z : Finset (Fin 3 → Ω), Z.card ≤ n * u ∧
      ∀ x : Fin 3 → Ω, x ≠ 0 → aeval x U = 0 → (∃ c : Ω, g₂.map_mem2 x = c • p) → ∃ z ∈ Z, ∃ c : Ω, x = c • z := by
  classical
  obtain ⟨q, hq⟩ : ∃ q : Fin 3 → κ, eval q (U * X 2) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact mul_ne_zero hU.1 (X_ne_zero 2) (MvPolynomial.funext fun x => by rw [hcon x, map_zero])
  rw [map_mul, eval_X] at hq
  obtain ⟨q', hq'⟩ : ∃ q' : Fin 3 → Ω, q' = algebraMap κ Ω ∘ q := ⟨_, rfl⟩
  have hQ2NeZero : q' 2 ≠ 0 := hq' ▸ (_root_.map_ne_zero _).2 (right_ne_zero_of_mul hq)
  have hUNonzero : aeval q' U ≠ 0 := by rw [hq', aeval_algebraMap_apply]; exact (_root_.map_ne_zero _).2 (left_ne_zero_of_mul hq)
  choose Z hDataZ hZ' using line_meets_curve_finitely (p := q') (CoordDual.of_homogeneous_ne_zero (hU.2.map (algebraMap κ Ω)) fun e => hUNonzero (by
    rw [aeval_def, ← eval_map, e, map_zero])).1 (by rwa [eval_map, ← aeval_def])
  refine ⟨(map (algebraMap κ Ω) U).totalDegree + 1, fun g₂ β n hβ hn => ?_⟩
  set b := β.totalDegree
  set m := U.totalDegree * (n + g₂.d * b + 2) + 1 with hm
  obtain ⟨B, hB, hind⟩ := exists_independent_forms_mod hβ m
  let ℓ : Fin 3 → ArithmeticCompatibleForms κ 2 := fun i => C (q 2) * X i - C (q i) * X 2
  have hℓ : ∀ i, (ℓ i).IsHomogeneous 1 := fun i => (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)
  obtain ⟨c, hc, hd⟩ := exists_dependence_mod_form hU (g₂.d * (m + b) + n)
    (fun p : Fin (n + 1) × Fin (b * m) => (g₂.pull (B p.2) * (ℓ 1 ^ (p.1 : ℕ) * ℓ 0 ^ (n - p.1))))
    (fun p => ((g₂.pull_is_homogeneous (hB _)).mul (by
      have := ((hℓ 1).pow p.1).mul ((hℓ 0).pow (n - p.1))
      rwa [one_mul, one_mul, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 p.1.2)] at this))) <| by
      simp only [Fintype.card_prod, Fintype.card_fin]
      have := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hn)
      calc _ = g₂.d * U.totalDegree * m + U.totalDegree * (n + g₂.d * b + 2) := by ring
        _ < (g₂.d * U.totalDegree).succ * m := by rw [Nat.succ_mul]; omega
        _ ≤ _ := by rwa [← mul_assoc]
  set γ : Fin (n + 1) → ArithmeticCompatibleForms κ 2 := fun i => ∑ j, c (i, j) • B j with hγ
  have hGammaHomog : ∀ i, (γ i).IsHomogeneous (m + b) := fun i =>
    IsHomogeneous.sum _ _ _ fun j _ => by rw [smul_eq_C_mul]; exact (hB j).C_mul _
  obtain ⟨⟨i₀, j₀⟩, hij⟩ := Function.ne_iff.1 hc
  have hnd : ¬ β ∣ γ i₀ := fun h => hij (congrFun (hind _ h) j₀)
  refine ⟨γ i₀, (CoordDual.of_homogeneous_ne_zero (hGammaHomog i₀) fun e => hnd (e ▸ dvd_zero β)).1, hnd, fun p hp => ?_⟩
  obtain ⟨Dir, hDirLe, hDirSpec⟩ := binary_form_roots_finite (fun i => aeval p (γ i)) fun e => hp (congrFun e i₀)
  refine ⟨Dir.biUnion fun δ => Z ![δ.1, δ.2, 0], (Finset.card_biUnion_le_card_mul _ _ _ fun δ _ => hDataZ _).trans
    (Nat.mul_le_mul_right _ hDirLe), fun z hZIn hZProp ⟨t, ht⟩ => ?_⟩
  have hTNeZero : t ≠ 0 := fun e => g₂.eval_ne_zero hZIn (by rw [ht, e, zero_smul])
  have hDivVanish : ∀ A, U ∣ A → aeval z A = 0 := by
    rintro _ ⟨A, rfl⟩
    rw [map_mul, hZProp, zero_mul]
  have hEllEval : ∀ i, aeval z (ℓ i) = q' 2 * z i - q' i * z 2 := fun i => by simp [ℓ, hq']
  have hProportional : ∀ (δ : Ω × Ω) (s : Ω), (aeval z (ℓ 0), aeval z (ℓ 1)) = s • δ →
      z = (z 2 / q' 2) • q' + (s / q' 2) • ![δ.1, δ.2, 0] := fun δ s h => funext fun i => by
    have e0 : q' 2 * z 0 - q' 0 * z 2 = s * δ.1 := (hEllEval 0).symm.trans (congrArg Prod.fst h)
    have e1 : q' 2 * z 1 - q' 1 * z 2 = s * δ.2 := (hEllEval 1).symm.trans (congrArg Prod.snd h)
    fin_cases i <;> simp <;> field_simp
    · linear_combination e0
    · linear_combination e1
  obtain ⟨δ, hδ, s, hs⟩ := hDirSpec (aeval z (ℓ 0), aeval z (ℓ 1)) (fun e => by
      have h1 := hProportional 0 0 (by rw [e, zero_smul])
      rw [zero_div, zero_smul, add_zero] at h1
      have h2 : z 2 / q' 2 ≠ 0 := fun e => hZIn (by rw [h1, e, zero_smul])
      rw [h1, aeval_smul_of_is_homogeneous hU.2] at hZProp
      exact mul_ne_zero (pow_ne_zero _ h2) hUNonzero hZProp) <| by
    refine mul_left_cancel₀ (pow_ne_zero (m + b) hTNeZero) ?_
    rw [mul_zero, ← hDivVanish _ hd, Finset.mul_sum, map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ← aeval_smul_of_is_homogeneous (hGammaHomog i), ← ht]
    simp only [hγ, map_sum, map_smul, HomogeneousSelfMap.aeval_pull, map_mul, map_pow, Finset.sum_mul, smul_mul_assoc]
  have h1 := hProportional δ s hs
  obtain ⟨y, hy, c', hc'⟩ := hZ' ![δ.1, δ.2, 0] _ _ (by rw [← h1, eval_map, ← aeval_def]; exact hZProp)
  exact ⟨y, Finset.mem_biUnion.2 ⟨δ, hδ, hy⟩, c', h1.trans hc'⟩

theorem sq_dvd_pull_of_dvd_jacobian {E A : ArithmeticCompatibleForms κ 2} (hE : Prime E) (hIndexJ : E ∣ f.base_scale_input) (h : E ∣ f.pull A) : E * E ∣ f.pull A := by
  obtain ⟨R, hR⟩ := h
  rw [hR]
  refine mul_dvd_mul_left _ (by_contra fun n => ?_)
  haveI := (Ideal.span_singleton_prime hE.ne_zero).2 hE
  haveI := charZero_of_injective_algebraMap (algebraMap κ (ArithmeticCompatibleForms κ 2 ⧸ Ideal.span {E})).injective
  obtain ⟨π, hs, z⟩ : ∃ π : ArithmeticCompatibleForms κ 2 →ₐ[κ] ArithmeticCompatibleForms κ 2 ⧸ Ideal.span {E}, Function.Surjective π ∧ ∀ a, π a = 0 ↔ E ∣ a :=
    ⟨Ideal.Quotient.mkₐ κ _, Ideal.Quotient.mkₐ_surjective κ _, fun _ => Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton⟩
  obtain ⟨w, hWNeZero, hw⟩ := exists_mulVec_eq_zero_iff.2 ((π.map_det _).symm.trans ((z _).2 hIndexJ))
  choose v hWitness using fun l => hs (w l)
  have e1 : ∀ P, mkDerivation κ v P = ∑ l, pderiv l P * v l := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add p q a b => simp only [map_add, a, b, add_mul, Finset.sum_add_distrib]
    | mul_X p i a => simp [a, Pi.single_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have e2 : ∀ a, π (mkDerivation κ v (f.pull a)) = 0 := fun a => by
    induction a using MvPolynomial.induction_on with
    | C c => simp
    | add p q a b => simp only [map_add, a, b, add_zero]
    | mul_X p i a =>
      have : π (mkDerivation κ v (f.F i)) = 0 := by
        rw [e1, map_sum]; simp only [map_mul, hWitness]; exact congrFun hw i
      simp only [map_mul, f.pull_X, Derivation.leibniz, smul_eq_mul, map_add, a, this, mul_zero, add_zero]
  have e0 := (z E).2 dvd_rfl
  have hDerivKill : π (mkDerivation κ v E) = 0 := by
    have := e2 A
    simp only [hR, Derivation.leibniz, smul_eq_mul, map_add, map_mul, e0, zero_mul, zero_add] at this
    exact (mul_eq_zero.1 this).resolve_left (mt (z R).1 n)
  have hd : ∀ x, π x = 0 → π (mkDerivation κ v x) = 0 := fun x hx => by
    obtain ⟨y, rfl⟩ := (z x).1 hx
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, e0, hDerivKill, zero_mul, mul_zero, zero_add]
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hWNeZero
  obtain ⟨p, p1, p2⟩ := f.pull_is_integral (X l)
  refine (p1.map (π.toRingHom.comp f.pull.toRingHom)).ne_zero (HomogeneousSelfMap.eq_zero_of_derivation_ne_zero (Derivation.liftOfSurjective hs hd) (x := π (X l))
    (by rwa [Derivation.liftOfSurjective_apply, mkDerivation_X, hWitness]) _ _ le_rfl (fun i => ?_) ?_)
  · rw [Polynomial.coeff_map]; exact (Derivation.liftOfSurjective_apply hs hd _).trans (e2 _)
  · rw [Polynomial.eval_map]; exact (Polynomial.hom_eval₂ p _ π.toRingHom _).symm.trans (by rw [p2, map_zero])
omit [IsAlgClosed κ] [CharZero κ] in
theorem pull_pow_add3 (m n : ℕ) (A : ArithmeticCompatibleForms κ 2) : (f.pow (m + n)).pull A = (f.pow m).pull ((f.pow n).pull A) := by
  rw [f.pow_add2, HomogeneousSelfMap.comp_pull]
omit [IsAlgClosed κ] [CharZero κ] in
theorem pull_pow_succ (n : ℕ) (A : ArithmeticCompatibleForms κ 2) : (f.pow (n + 1)).pull A = f.pull ((f.pow n).pull A) := by
  rw [add_comm n, pull_pow_add3, f.pow_succ2 0, HomogeneousSelfMap.comp_pull]; exact HomogeneousSelfMap.one_pull _
theorem squarefree_pull_pow {V : ArithmeticCompatibleForms κ 2} (h : Prime V) (t : ℕ) (hc : ∀ s ≤ t, ∀ Q, Prime Q → Q ∣ f.base_scale_input → ¬ Q ∣ (f.pow s).pull V) :
    Squarefree ((f.pow t).pull V) := by
  induction t with
  | zero => exact (HomogeneousSelfMap.one_pull V).symm ▸ h.squarefree
  | succ t ih =>
    rw [pull_pow_succ]
    exact f.squarefree_pull (ih fun s hs => hc s (by omega)) ((UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors
      f.jacobian_det_ne_zero2).2 fun Q a b q => hc _ le_rfl Q q a (by rwa [pull_pow_succ])).symm
omit [CharZero κ] in
theorem dvd_of_prime_dvd_pull {g : HomogeneousSelfMap κ 2} {Q H A : ArithmeticCompatibleForms κ 2} (hQ : Prime Q) (hH : Prime H) (h : Q ∣ g.pull H) (h' : Q ∣ g.pull A) : H ∣ A :=
  by_contra fun n => hQ.not_unit (g.isRelPrime_pull (hH.irreducible.isRelPrime_iff_not_dvd.2 n) h h')
omit [CharZero κ] in
theorem exists_pullback_divisor_index_bound {V : ℕ → ArithmeticCompatibleForms κ 2} (hV : ∀ i, Prime (V i)) (h : ∀ i r i', V i ∣ (f.pow r).pull (V i') → i' = i + r) {A : ArithmeticCompatibleForms κ 2}
    (h0 : A ≠ 0) : ∃ a, ∀ Q, Prime Q → Q ∣ A → ∀ i m, Q ∣ (f.pow m).pull (V i) → i < m + a ∧ m ≤ i + a := by
  induction A using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl h0
  | h₂ A hA => exact ⟨0, fun Q q d => (q.not_unit (isUnit_of_dvd_unit d hA)).elim⟩
  | h₃ A p hA hp ih =>
    obtain ⟨a, ha⟩ := ih hA
    have : ∃ b, ∀ i m, p ∣ (f.pow m).pull (V i) → i < m + b ∧ m ≤ i + b := by
      by_cases e : ∃ i m, p ∣ (f.pow m).pull (V i)
      · obtain ⟨i₀, m₀, e⟩ := e
        refine ⟨i₀ + m₀ + 1, fun i m e' => ?_⟩
        rcases le_total m m₀ with l | l <;> obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le l
        · have := h _ _ _ (dvd_of_prime_dvd_pull hp (hV _) e' (by rwa [← pull_pow_add3])); omega
        · have := h _ _ _ (dvd_of_prime_dvd_pull hp (hV _) e (by rwa [← pull_pow_add3])); omega
      · exact ⟨0, fun i m e' => (e ⟨i, m, e'⟩).elim⟩
    obtain ⟨b, hb⟩ := this
    refine ⟨a + b, fun Q q d i m e => ?_⟩
    rcases q.dvd_or_dvd d with d | d
    · have := hb i m ((q.associated_of_dvd hp d).symm.dvd.trans e); omega
    · have := ha Q q d i m e; omega

variable {P : Type} {p : ℤ → P → Fin 3 → Ω} {φ : ℤ → P → P} {e : ℤ → ℕ} {N : ℤ → Set P → Prop} {Z₂ : ℤ → ArithmeticCompatibleForms κ 2 → Set P}
  (h : OrbitFamilyData f p φ e N Z₂)
include h
omit [IsAlgClosed κ] [CharZero κ] in
theorem count_nonvanishing_points {Γ W : ArithmeticCompatibleForms κ 2} (j : ℤ) (hW : CoordDual W) (hs : Squarefree W)
    (hH : ∀ H, Prime H → H ∣ W → H ∣ Γ ∨ ∀ u, Squarefree ((f.pow u).pull H)) : N j {a ∈ Z₂ j W | aeval (p j a) Γ ≠ 0} := by
  obtain ⟨s, s0, -⟩ := h.pull j
  induction W using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hW.1
  | h₂ A hA => exact h.mono j _ _ (fun a ha => ((hA.map _).ne_zero (h.sub j A a ha.1)).elim) s0
  | h₃ A H hA hp ih =>
    have f1 := hW.of_dvd3 (dvd_mul_right H A)
    have f2 := hW.of_dvd3 (dvd_mul_left A H)
    have n1 : N j {a ∈ Z₂ j H | aeval (p j a) Γ ≠ 0} := (hH H hp (dvd_mul_right _ _)).elim (fun ⟨G, e⟩ => h.mono j _ _
      (fun a ha => (ha.2 (by rw [e, map_mul, h.sub j H a ha.1, zero_mul])).elim) s0) fun k => h.mono j _ _ (fun _ => And.left) (h.sq j H f1 k)
    exact h.mono j _ _ (fun a ha => ((h.mul j H A a f1 f2).1 ha.1).imp (⟨·, ha.2⟩) (Or.imp_left (⟨·, ha.2⟩))) (h.union j _ _ n1
      (h.union j _ _ (ih f2 hs.of_mul_right fun G g d => hH G g (d.mul_left _)) (h.wittAdditionPullback j H A f1 f2 (.of_squarefree_mul hs))))
omit [CharZero κ] in
theorem dropUnit {V : ArithmeticCompatibleForms κ 2} (hV : CoordDual V) (t : ℕ) : ∀ j, N (j + t) (Z₂ (j + t) V) → N j (Z₂ j ((f.pow t).pull V)) := by
  induction t with
  | zero => intro j k; rwa [Nat.cast_zero, add_zero, ← HomogeneousSelfMap.one_pull V] at k
  | succ t ih =>
    intro j k
    obtain ⟨s, s0, s1⟩ := h.pull j
    rw [Nat.cast_succ, ← add_assoc, add_right_comm] at k
    rw [pull_pow_succ]
    exact h.mono j _ _ (fun a ha => or_iff_not_imp_left.2 fun n => (s1 _ ((f.pow t).pull_form_and_total_degree hV).1 a n).1 ha)
      (h.union j _ _ s0 ((h.pre j _).1 (ih _ k)))
theorem eval2 {V : ArithmeticCompatibleForms κ 2} (hV : CoordDual V) (J : ℤ) (t : ℕ) (hc : ∀ s ≤ t, ∀ Q, Prime Q → Q ∣ f.base_scale_input → ¬ Q ∣ (f.pow s).pull V) :
    ∀ (j : ℕ) B, J = j + t → N j B → ∃ B', N J B' ∧ ∀ x ∈ Z₂ J V, x ∉ B' → ∃ F : Set P, F.Finite ∧
      F.ncard * ∏ l ∈ Finset.range j, e l = ∏ l ∈ Finset.range (j + t), e l ∧ ∀ y ∈ F, y ∉ B ∧ y ∈ Z₂ j ((f.pow t).pull V) ∧
        (∃ c : Ω, f.map_mem2^[t] (p j y) = c • p J x) ∧ ∀ y' ∈ F, (∃ c : Ω, p j y' = c • p j y) → y = y' := by
  induction t with
  | zero =>
    intro j B hIndexJ hB
    obtain rfl : J = j := by simpa using hIndexJ
    exact ⟨B, hB, fun x hx n => ⟨{x}, Set.finite_singleton x, by simp, fun y hy => by
      rw [show y = x from hy]; exact ⟨n, (HomogeneousSelfMap.one_pull V).symm ▸ hx, ⟨1, (one_smul _ _).symm⟩, fun _ k _ => k.symm⟩⟩⟩
  | succ t ih =>
    intro j B hIndexJ hB
    obtain ⟨s, s0, s1⟩ := h.pull j
    obtain ⟨B', b1, b2⟩ := ih (fun s hs => hc s (by omega)) (j + 1) _ (by omega) (h.union _ _ _ (h.card j) (h.commutant_bound_of_pow_sub j _
      (h.union j _ _ hB (h.union j _ _ s0 (h.wittAdditionPullback j _ _ (CoordDual.of_homogeneous_ne_zero f.jacobian_det_is_homogeneous f.jacobian_det_ne_zero2).1
        ((f.pow (t + 1)).pull_form_and_total_degree hV).1 ((UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors f.jacobian_det_ne_zero2).2
          fun Q a b q => hc _ le_rfl Q q a b))))))
    refine ⟨B', b1, fun x hx n => ?_⟩
    obtain ⟨F, f1, f2, hTagSpec3⟩ := b2 x hx n
    push_cast at hTagSpec3
    have cd : ∀ b ∈ F, (φ j ⁻¹' {b}).ncard = e j := fun b hb => not_not.1 fun k => (hTagSpec3 b hb).1 (Or.inl k)
    have fin := f1.preimage' fun b hb => Set.finite_of_ncard_pos ((h.deg.1 j).1.trans_eq (cd b hb).symm)
    have ap : ∀ y, ∃ c : Ω, c ≠ 0 ∧ p (j + 1) (φ j y) = c • f.map_mem2 (p j y) := fun y => (h.app j y).imp fun c k =>
      ⟨fun e => h.ne _ _ (by rw [k, e, zero_smul]), k⟩
    refine ⟨_, fin, ?_, fun y hy => ?_⟩
    · rw [BoundContext.exists_common_evaluation_bases.ncard_eq_mul_of_fiber_ncard fin f1 (φ j) (fun _ => id) (e j) fun b hb => (congrArg _ (Set.ext fun a =>
        and_iff_right_of_imp fun (k : φ j a = b) => show φ j a ∈ F from k ▸ hb)).trans (cd b hb), add_comm t, ← add_assoc, ← f2,
        Finset.prod_range_succ]
      ring
    obtain ⟨g1, g2, ⟨c, hCSpec⟩, hGSpec⟩ := hTagSpec3 _ hy
    obtain ⟨c', c0, k⟩ := ap y
    have m : y ∈ Z₂ j ((f.pow (t + 1)).pull V) := by
      rw [pull_pow_succ]
      exact (s1 _ ((f.pow t).pull_form_and_total_degree hV).1 y fun n => g1 (Or.inr ⟨y, Or.inr (Or.inl n), rfl⟩)).2 g2
    refine ⟨fun n => g1 (Or.inr ⟨y, Or.inl n, rfl⟩), m, ⟨(c' ^ (f.pow t).d)⁻¹ * c, ?_⟩, fun y' hy' ⟨d, k'⟩ => h.inj j y y'
      (hGSpec _ hy' ?_) ⟨d, k'⟩ fun n => g1 (Or.inr ⟨y, Or.inr (Or.inr ⟨n, h.sub _ _ _ m⟩), rfl⟩)⟩
    · rw [k, ← f.pow_eval_eq_iterate, HomogeneousSelfMap.eval_smul2, f.pow_eval_eq_iterate] at hCSpec
      rw [mul_smul, ← hCSpec, inv_smul_smul₀ (pow_ne_zero _ c0)]; rfl
    · obtain ⟨d', -, l⟩ := ap y'
      exact ⟨d' * d ^ f.d * c'⁻¹, by rw [l, k', f.eval_smul2, k, mul_smul, inv_smul_smul₀ c0, mul_smul]⟩

end SupplementaryConditions.TraceForms.StableDivisorBound

open MvPolynomial ArithmeticBackground SupplementaryConditions.TraceForms.StableDivisorBound in
theorem SupplementaryConditions.TraceForms.tail_control_of_uniform : SupplementaryConditions.TraceForms.BoundedOrbitFromPrimeFacts := by
  intro cp κ Ω _ _ _ _ _ _ f hd P p φ e N Z₂ E j h hE hIndexJ hP hn
  have hEProp : CoordDual E := (CoordDual.of_homogeneous_ne_zero f.jacobian_det_is_homogeneous f.jacobian_det_ne_zero2).1.of_dvd3 hIndexJ
  choose V v1 v2 v3 using fun i => (cp.1 κ 2 (f.pow i)).1 E hE
  have hDvdSelf := fun i => (v3 i _).2 dvd_rfl
  have hNotDvdLater : ∀ s t, s < t → ¬ E ∣ (f.pow t).pull (V s) := fun s t hl k => by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hl.le
    exact hP ⟨hEProp, fun E' a b => ⟨V s, s, ⟨v1 s, v2 s hEProp, r, by omega, (v3 s _).1 (by rwa [← pull_pow_add3])⟩, b.trans (hDvdSelf s)⟩⟩
  obtain ⟨a₀, ha⟩ := exists_pullback_divisor_index_bound (f := f) v1 (fun i r i' k => by
    have k' := (v3 i _).2 k
    rw [← pull_pow_add3] at k'
    exact (not_lt.1 fun l => hNotDvdLater _ _ l ((v3 _ _).2 ((v1 _).associated_of_dvd (v1 _) ((v3 _ _).1 k')).symm.dvd)).antisymm
      (not_lt.1 fun l => hNotDvdLater _ _ l k')) f.jacobian_det_ne_zero2
  obtain ⟨a, j', a1, a2⟩ : ∃ a j' : ℕ, a₀ < a ∧ (j' : ℤ) = j + a := ⟨a₀ + 1 + j.natAbs, (j + (a₀ + 1 + j.natAbs : ℕ)).toNat, by omega⟩
  choose U u1 hUBound18 using fun u => (f.pow u).exists_coord_dual_dvd_pull (CoordDual.of_homogeneous_ne_zero f.jacobian_det_is_homogeneous f.jacobian_det_ne_zero2).1
  obtain ⟨Γ, g1, g2⟩ : ∃ Γ, CoordDual Γ ∧ ∀ u ≤ 2 * a, U u ∣ Γ := ⟨∏ u ∈ Finset.range (2 * a + 1), U u, Finset.prod_induction_nonempty _ CoordDual
    (fun _ _ => CoordDual.mul) (by simp) fun u _ => u1 u, fun u hu => Finset.dvd_prod_of_mem _ (Finset.mem_range.2 (by omega))⟩
  obtain ⟨u, hu⟩ := exists_finite_preimage_bound Ω g1
  have key : ∀ t, (V (a + t)).totalDegree ≤ f.d * (Γ.totalDegree * u * ∏ l ∈ Finset.range j', e l) := fun t => by
    have hShiftedProp := v2 (a + t) hEProp
    have hc : ∀ s ≤ t, ∀ Q, Prime Q → Q ∣ f.base_scale_input → ¬ Q ∣ (f.pow s).pull (V (a + t)) := fun s hs Q q d k => by
      have := ha Q q d _ _ k; omega
    obtain ⟨B', b1, b2⟩ := eval2 h hShiftedProp (j + (a + t : ℕ)) t hc j' _ (by omega) (count_nonvanishing_points h (Γ := Γ) j' ((f.pow t).pull_form_and_total_degree hShiftedProp).1 (squarefree_pull_pow (v1 _) t hc)
      fun H hH d => or_iff_not_imp_left.2 fun n u => squarefree_pull_pow hH u fun s _ Q q hQDvd k => n ((dvd_of_prime_dvd_pull q hH k (hQDvd.trans (hUBound18 s))).trans
        (g2 s (by have := ha Q q hQDvd _ _ ((k.trans (map_dvd _ d)).trans (pull_pow_add3 s t _).symm.dvd); omega))))
    refine (Nat.eq_zero_or_pos _).elim (fun z => z.trans_le (Nat.zero_le _)) fun d0 => ?_
    obtain ⟨γ, c1, c2, hGammaSpec⟩ := hu (f.pow t) (V (a + t)) _ hShiftedProp ((Nat.div_lt_iff_lt_mul d0).1 (Nat.lt_succ_self _))
    obtain ⟨x, x1, hxNotMem⟩ := Set.not_subset.1 fun k => hn (h.mono j _ _ (fun y hy => by
      obtain ⟨r, hr⟩ : ∃ r, a + t = r + 1 := ⟨a + t - 1, by omega⟩
      obtain ⟨R, hR⟩ := sq_dvd_pull_of_dvd_jacobian hE hIndexJ ((hDvdSelf (r + 1)).trans (pull_pow_succ r _).dvd)
      have hPowProp := ((f.pow (r + 1)).pull_form_and_total_degree (v2 (r + 1) hEProp)).1
      rw [hr]
      rw [pull_pow_succ, hR, mul_assoc] at hPowProp ⊢
      exact (h.mul j _ _ y hEProp (hPowProp.of_dvd3 (dvd_mul_left _ _))).2 (Or.inr (Or.inr ⟨hy, by rw [map_mul, hy, zero_mul]⟩)))
      (dropUnit h hShiftedProp (a + t) j (h.mono _ _ _ k (h.union _ _ _ b1 (h.wittAdditionPullback _ _ _ hShiftedProp c1 ((v1 _).irreducible.isRelPrime_iff_not_dvd.2 c2))))))
    obtain ⟨F, -, f2, hTagSpec3⟩ := b2 x x1 fun k => hxNotMem (Or.inl k)
    obtain ⟨Z, hZFinite, hZBranch⟩ := hGammaSpec _ fun k => hxNotMem (Or.inr ⟨h.sub _ _ _ x1, k⟩)
    choose! z hZMapsTo c derivativeFourthPowerValue using fun y hy => hZBranch (p j' y) (h.ne _ _) (not_not.1 fun k => (hTagSpec3 y hy).1 ⟨(hTagSpec3 y hy).2.1, k⟩)
      (by rw [f.pow_eval_eq_iterate]; exact (hTagSpec3 y hy).2.2.1)
    have n1 := (Set.ncard_le_ncard_of_injOn (t := Z) z hZMapsTo fun y hy y' hy' k => (hTagSpec3 y hy).2.2.2 y' hy' ⟨c y' * (c y)⁻¹, by
      rw [derivativeFourthPowerValue y' hy', derivativeFourthPowerValue y hy, k, mul_smul, inv_smul_smul₀ fun e => h.ne _ _ (by rw [derivativeFourthPowerValue y hy, e, zero_smul])]⟩).trans
        ((Set.ncard_coe_finset Z).trans_le hZFinite)
    have hPowDegLe := (Nat.pow_le_pow_right f.d_pos (Nat.le_add_left t j')).trans (h.deg.2 (j' + t))
    have hDivMulLe := Nat.div_mul_le_self ((f.pow t).d * Γ.totalDegree) (V (a + t)).totalDegree
    rw [← f2] at hPowDegLe
    rw [f.pow_degree] at n1 hDivMulLe
    refine Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ (hPowDegLe.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ n1)))).trans ?_)
      (pow_pos f.d_pos t)
    convert Nat.mul_le_mul_right (f.d * u * ∏ l ∈ Finset.range j', e l) hDivMulLe using 1 <;> ring
  refine ⟨max ((Finset.range a).sup fun i => (V i).totalDegree) (f.d * (Γ.totalDegree * u * ∏ l ∈ Finset.range j', e l)), hE, hEProp,
    fun i => ⟨V i, v2 i hEProp, ?_, by simp only [up, Algebra.algebraMap_self, map_id]; exact hDvdSelf i⟩⟩
  rcases lt_or_ge i a with l | l
  · exact le_max_of_le_left (Finset.le_sup (f := fun i => (V i).totalDegree) (Finset.mem_range.2 l))
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le l
    exact le_max_of_le_right (key t)
