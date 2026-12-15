/- Reading edition
Studies correspondences between a scheme and a quotient scheme under iteration, proving
nonvanishing along progressions, transcendence degree of the coordinate ring, and
finiteness of normalized corresponding points along dense orbits.
-/

import P.AdditionalResults.P.PolarizedDynamicsDivisorsAndOrbits

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace BoundContext.QuadraticHeightLaws
open MvPolynomial IntermediateField
noncomputable section
variable {k : Type} [Field k]

theorem toFiltration_smul2 {σ : Type} {m : ℕ} {P : MvPolynomial σ k} (hP : P.IsHomogeneous m) (c : k) (z : σ → k) :
    aeval (c • z) P = c ^ m * aeval z P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : d.degree = m := by by_contra h; exact mem_support_iff.1 hd (hP.coeff_eq_zero h)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← this, mul_left_comm]; rfl

section rel
variable {A B : Type} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B] [Algebra A B] (h : Algebra.trdeg A B = 1)
include h
omit [IsDomain B] in
theorem exists_nonzero_relation_pair (u : Fin 2 → B) : ∃ R : MvPolynomial (Fin 2) A, R ≠ 0 ∧ aeval u R = 0 := by
  by_contra hn
  have := (algebraicIndependent_iff.2 fun R hR => not_not.1 fun h0 => hn ⟨R, h0, hR⟩).cardinalMk_le_trdeg
  rw [h, Cardinal.mk_fin] at this
  have : 2 ≤ 1 := by exact_mod_cast this
  omega
theorem exists_poly_dvd_aeval {g : B} (hg : g ≠ 0) (u : B) : ∃ p : Polynomial A, p ≠ 0 ∧ g ∣ Polynomial.aeval u p := by
  by_cases hu : IsAlgebraic A u
  · obtain ⟨p, h1, h2⟩ := hu
    exact ⟨p, h1, h2 ▸ dvd_zero g⟩
  have h1 : IsAlgebraic (Algebra.adjoin A (Set.range fun _ : Unit => u)) g := by
    by_contra hn
    have := (AlgebraicIndependent.option_iff.2 ⟨(algebraicIndependent_unique_type_iff (x := fun _ : Unit => u)).2 hu,
      hn⟩).cardinalMk_le_trdeg
    rw [h, Cardinal.mk_option, Cardinal.mk_unit] at this
    have : 1 + 1 ≤ 1 := by exact_mod_cast this
    omega
  obtain ⟨⟨r, hr⟩, h2, h3⟩ := h1.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hg)
  have hr' := hr
  rw [Set.range_const, Algebra.adjoin_singleton_eq_range_aeval] at hr'
  obtain ⟨p, rfl⟩ := hr'
  exact ⟨p, fun e => h2 (Subtype.ext (by subst e; exact map_zero _)), h3⟩
end rel

variable [IsAlgClosed k] {S : Scheme2 k}

theorem exists_nonvanishing_on_progression {x : S.ι → k} (hx : S.HasDenseRange x) (a b : ℕ) (hb : 0 < b) {P : S.R} (hP : P ∉ S.I) :
    ∃ (j : ℕ) (c : k), aeval (c • S.map_mem2^[a + b * j] x) P ≠ 0 := by
  obtain ⟨m, hm, h⟩ : ∃ m ∈ Finset.range (P.totalDegree + 1), homogeneousComponent m P ∉ S.I := by
    by_contra hn
    refine hP ?_
    rw [← sum_homogeneousComponent P]
    exact S.I.sum_mem fun m hm => not_not.1 fun h => hn ⟨m, hm, h⟩
  obtain ⟨j, hj⟩ := hx.2 a b m _ hb (homogeneousComponent_isHomogeneous m P) h
  by_contra hn
  refine hj ?_
  generalize hz : S.map_mem2^[a + b * j] x = z
  have : ∑ i ∈ Finset.range (P.totalDegree + 1), Polynomial.monomial i (aeval z (homogeneousComponent i P)) = 0 :=
    Polynomial.funext fun c => by
      have := not_not.1 fun h => hn ⟨j, c, h⟩
      rw [hz, ← sum_homogeneousComponent P, map_sum] at this
      rw [Polynomial.eval_zero, ← this, Polynomial.eval_finset_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Polynomial.eval_monomial, toFiltration_smul2 (homogeneousComponent_isHomogeneous i P), mul_comm]
  have := congrArg (fun p => Polynomial.coeff p m) this
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', if_pos hm] at this
  exact this

omit [IsAlgClosed k] in
theorem eval_smul2 (S : Scheme2 k) (j : ℕ) (c : k) (q : S.ι → k) : S.map_mem2^[j] (c • q) = c ^ S.d ^ j • S.map_mem2^[j] q := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, pow_succ S.d, pow_mul]
    generalize S.map_mem2^[j] q = z
    funext i
    rw [Pi.smul_apply, smul_eq_mul, PolarizedDynamicalSystem.map_mem2, PolarizedDynamicalSystem.map_mem2, toFiltration_smul2 (S.mapFilt i)]

theorem map_ne_zero_of_on {q : S.ι → k} (h : S.On2 q) (h0 : q ≠ 0) : S.map_mem2 q ≠ 0 := fun e => h0 (funext fun i => by
  have := (S.sup_norm_scheme_map h ⊤ fun _ => ValuationSubring.mem_top _).1
  rw [e, show maxValuation2 ⊤ (0 : S.ι → k) = 0 from le_antisymm (Finset.sup_le fun i _ => (map_zero _).le) zero_le] at this
  have h1 := (Finset.le_sup (f := fun i => (⊤ : ValuationSubring k).valuation (q i)) (Finset.mem_univ i)).trans_eq
    (pow_eq_zero_iff (by have := S.two_le; omega) |>.1 this.symm)
  exact (map_eq_zero _).1 (le_antisymm h1 zero_le))

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem trdeg_quotient_eq_dim (S : Scheme2 k) : Algebra.trdeg k (S.R ⧸ S.I) = S.n := by
  obtain ⟨L, _, _, w, hw, -⟩ := S.exists_restricted_action
  have h1 := trdeg_add_eq k (Algebra.adjoin k (Set.range w)) (A := adjoin k (Set.range w))
  rw [trdeg_eq_zero (A := adjoin k (Set.range w)), add_zero, Algebra.adjoin_range_eq_range_aeval] at h1
  rw [← show defectIdeal k w = S.I from hw]
  exact ((Ideal.quotientKerEquivRange (aeval w : S.R →ₐ[k] L)).trdeg_eq.trans h1).trans ((S.generalPosition_iff hw.ge).1 hw)

variable (Q : Quot S)
def CoordinateFamily (z : S.ι → k) (q : Q.T.ι → k) : Prop := Q.D ≤ defectIdeal k (Sum.elim z q)

theorem generic_fiber_polynomial_relations : (∀ i j, ∃ P ∉ S.I, ∀ z, aeval z P ≠ 0 → ∃ R : MvPolynomial (Fin 2) k, R ≠ 0 ∧
      ∀ q, CoordinateFamily Q z q → eval ![q i, q j] R = 0) ∧
    ∀ H ∉ Q.T.I, ∀ i, ∃ P ∉ S.I, ∀ z, aeval z P ≠ 0 → ∃ p : Polynomial k, p ≠ 0 ∧
      ∀ q, CoordinateFamily Q z q → aeval q H = 0 → p.eval (q i) = 0 := by
  haveI := S.prime
  haveI := Q.prime
  let φ := Ideal.quotientMapₐ Q.D (rename Sum.inl : S.R →ₐ[k] _) Q.left.ge
  letI := φ.toRingHom.toAlgebra
  haveI : IsScalarTower k (S.R ⧸ S.I) (_ ⧸ Q.D) := IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  haveI := (faithfulSMul_iff_algebraMap_injective (S.R ⧸ S.I) (_ ⧸ Q.D)).2
    (show Function.Injective φ from Ideal.quotientMap_injective' (H := Q.left.ge) Q.left.le)
  haveI := (faithfulSMul_iff_algebraMap_injective k (S.R ⧸ S.I)).2 (RingHom.injective _)
  have h := trdeg_add_eq k (S.R ⧸ S.I) (A := _ ⧸ Q.D)
  rw [trdeg_quotient_eq_dim, Q.trdeg, add_comm, add_comm _ 1, Cardinal.add_nat_inj] at h
  let ψ : ∀ z q, CoordinateFamily Q z q → (_ ⧸ Q.D →+* k) := fun z q hq =>
    Ideal.Quotient.lift Q.D (aeval (Sum.elim z q) : _ →ₐ[k] k).toRingHom hq
  have e1 : ∀ z q hq, (ψ z q hq).comp ((algebraMap _ _).comp (Ideal.Quotient.mk S.I)) =
      (aeval z : _ →ₐ[k] k).toRingHom := fun z q hq => RingHom.ext fun P => aeval_rename _ _ _
  have e2 : ∀ z q hq i, ψ z q hq (Ideal.Quotient.mk _ (X (.inr i))) = q i := fun z q hq i => aeval_X _ _
  refine ⟨fun i j => ?_, fun H hH i => ?_⟩
  · obtain ⟨R, h1, h2⟩ := exists_nonzero_relation_pair h ![Ideal.Quotient.mk _ (X (.inr i)), Ideal.Quotient.mk _ (X (.inr j))]
    obtain ⟨R, rfl⟩ := MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective R
    obtain ⟨α, hα⟩ := ne_zero_iff.1 h1
    rw [coeff_map] at hα
    refine ⟨_, fun e => hα (Ideal.Quotient.eq_zero_iff_mem.2 e), fun z hz =>
      ⟨MvPolynomial.map (aeval z : _ →ₐ[k] k).toRingHom R, ne_zero_iff.2 ⟨α, by rwa [coeff_map]⟩, fun q hq => ?_⟩⟩
    have := congrArg (ψ z q hq) h2
    rw [aeval_def, eval₂_map, MvPolynomial.hom_eval₂, e1, map_zero] at this
    rw [eval_map, ← this]
    congr 1
    funext a
    fin_cases a <;> exact (e2 z q hq _).symm
  · obtain ⟨p, h1, c, h2⟩ := exists_poly_dvd_aeval h (g := Ideal.Quotient.mk _ (rename Sum.inr H))
      (fun e => hH (Q.right.le (Ideal.mem_comap.2 (Ideal.Quotient.eq_zero_iff_mem.1 e)))) (Ideal.Quotient.mk _ (X (.inr i)))
    obtain ⟨p, rfl⟩ := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective p
    obtain ⟨n, hn⟩ : ∃ n, p.coeff n ∉ S.I := by
      by_contra hn
      exact h1 (Polynomial.ext fun n => by
        rw [Polynomial.coeff_map]; exact Ideal.Quotient.eq_zero_iff_mem.2 (not_not.1 fun h => hn ⟨n, h⟩))
    refine ⟨_, hn, fun z hz => ⟨p.map (aeval z : _ →ₐ[k] k).toRingHom, fun e => hz ?_, fun q hq h0 => ?_⟩⟩
    · have := congrArg (fun p => Polynomial.coeff p n) e
      simpa using this
    have := congrArg (ψ z q hq) h2
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂, e1, e2, map_mul,
      show ψ z q hq (Ideal.Quotient.mk _ (rename Sum.inr H)) = aeval q H from aeval_rename _ _ _, h0, zero_mul] at this
    rw [Polynomial.eval_map, this]

variable {Q}
omit [IsAlgClosed k] in
theorem CoordinateFamily.on {z q} (h : CoordinateFamily Q z q) : Q.T.On2 q := fun P hP => by
  have : aeval (Sum.elim z q) (rename Sum.inr P) = 0 := h (Q.right.ge hP)
  rwa [aeval_rename] at this

theorem CoordinateFamily.exists_power_series_correction {z q} (h : CoordinateFamily Q z q) : CoordinateFamily Q (S.map_mem2^[Q.b] z) (Q.T.map_mem2 q) := by
  haveI := Q.prime
  obtain ⟨G, hG, -⟩ := S.exists_iterate_polys2 Q.b Q.b_pos
  have e : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (q : Q.T.ι → Ω) (P : MvPolynomial (S.ι ⊕ Q.T.ι) k),
      aeval (Sum.elim (S.map_mem2^[Q.b] y) (Q.T.map_mem2 q)) P = aeval (Sum.elim y q)
        (bind₁ (Sum.elim (fun i => rename Sum.inl (G i)) fun i => rename Sum.inr (Q.T.F i)) P) := fun Ω _ _ y q P => by
    rw [aeval_bind₁, ← hG]
    refine congrArg (fun w => aeval w P) (funext fun a => ?_)
    rcases a with a | a
    · exact (aeval_rename Sum.inl (Sum.elim y q) (G a)).symm
    · exact (aeval_rename Sum.inr (Sum.elim y q) (Q.T.F a)).symm
  let f : MvPolynomial (S.ι ⊕ Q.T.ι) k →ₐ[k] FractionRing (_ ⧸ Q.D) :=
    (IsScalarTower.toAlgHom k _ _).comp (Ideal.Quotient.mkₐ k Q.D)
  have h1 : defectIdeal k (Sum.elim (fun i => f (X (.inl i))) fun i => f (X (.inr i))) = Q.D := by
    ext P
    rw [defectIdeal, show aeval (Sum.elim (fun i => f (X (.inl i))) fun i => f (X (.inr i))) = f from algHom_ext fun a => by
      rcases a with a | a <;> exact aeval_X _ _]
    exact (map_eq_zero_iff _ (IsFractionRing.injective (_ ⧸ Q.D) _)).trans Ideal.Quotient.eq_zero_iff_mem
  intro P hP
  exact (e k z q P).trans (h (h1.le ((e _ _ _ P).symm.trans ((Q.step _ _ _ h1).1.ge hP))))

theorem CoordinateFamily.ultrafilterProd {z q} (h : CoordinateFamily Q z q) (h0 : q ≠ 0) (j : ℕ) :
    CoordinateFamily Q (S.map_mem2^[Q.b * j] z) (Q.T.map_mem2^[j] q) ∧ Q.T.map_mem2^[j] q ≠ 0 := by
  induction j with
  | zero => exact ⟨h, h0⟩
  | succ j ih =>
    rw [mul_add, mul_one, add_comm (Q.b * j), Function.iterate_add_apply, Function.iterate_succ_apply']
    exact ⟨ih.1.exists_power_series_correction, map_ne_zero_of_on ih.1.on ih.2⟩

theorem on_iterate4 {z : S.ι → k} (h : S.On2 z) (j : ℕ) : S.On2 (S.map_mem2^[j] z) := by
  induction j with
  | zero => exact h
  | succ j ih => rw [Function.iterate_succ_apply']; exact ih.map_mem2

theorem CoordinateFamily.eq_of_comp_equiv_symm_eq {z} (hz : S.On2 z) (j : ℕ) {q} (h : CoordinateFamily Q (S.map_mem2^[Q.b * j] z) q) :
    ∃ q', CoordinateFamily Q z q' ∧ Q.T.map_mem2^[j] q' = q := by
  induction j generalizing q with
  | zero => exact ⟨q, h, rfl⟩
  | succ j ih =>
    rw [mul_add, mul_one, add_comm (Q.b * j), Function.iterate_add_apply] at h
    obtain ⟨q₁, h1, rfl⟩ := Q.jet_block_map_eq_top k _ q (on_iterate4 hz _) h
    obtain ⟨q', h2, rfl⟩ := ih h1
    exact ⟨q', h2, Function.iterate_succ_apply' _ _ _⟩

omit [IsAlgClosed k] in
theorem prod_not_mem_prime2 {α : Type} [Fintype α] {P : α → S.R} (h : ∀ a, P a ∉ S.I) : ∏ a, P a ∉ S.I := fun e => by
  haveI := S.prime
  obtain ⟨a, -, ha⟩ := Ideal.IsPrime.prod_mem_iff.1 e
  exact h a ha

theorem CoordinateFamily.has_dense_range_of_ne_zero {x : S.ι → k} (hx : S.HasDenseRange x) {n q} (h : CoordinateFamily Q (S.map_mem2^[n] x) q) (h0 : q ≠ 0) : Q.T.HasDenseRange q := by
  refine ⟨h.on, fun a b m H hb hH hI => ?_⟩
  choose P h1 h2 using (generic_fiber_polynomial_relations Q).2 H hI
  obtain ⟨j, c, hc⟩ := exists_nonvanishing_on_progression hx (Q.b * a + n) (Q.b * b) (Nat.mul_pos Q.b_pos hb) (prod_not_mem_prime2 h1)
  refine ⟨j, fun e => ?_⟩
  obtain ⟨h3, h4⟩ := h.ultrafilterProd h0 (a + b * j)
  rw [← Function.iterate_add_apply, show Q.b * (a + b * j) + n = Q.b * a + n + Q.b * b * j by ring] at h3
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h4
  rw [map_prod] at hc
  obtain ⟨p, p0, hp⟩ := h2 i _ (Finset.prod_ne_zero_iff.1 hc i (Finset.mem_univ i))
  refine p0 (Polynomial.funext fun t => ?_)
  have := hp _ (Q.scale k _ _ c (t / Q.T.map_mem2^[a + b * j] q i) h3) (by
    rw [toFiltration_smul2 hH]; exact mul_eq_zero_of_right _ e)
  rw [Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hi] at this
  rw [this, Polynomial.eval_zero]

variable (Q)
theorem exists_finite_normalized_fibers : ∃ P ∉ S.I, ∀ (z : S.ι → k) (c : k), aeval (c • z) P ≠ 0 → {q | CoordinateFamily Q z q ∧ ∃ j, q j = 1}.Finite := by
  choose P h1 h2 using (generic_fiber_polynomial_relations Q).1
  refine ⟨_, prod_not_mem_prime2 fun a : _ × _ => h1 a.1 a.2, fun z c hc => ?_⟩
  rw [map_prod] at hc
  choose R h3 h4 using fun i j => h2 i j _ (Finset.prod_ne_zero_iff.1 hc (i, j) (Finset.mem_univ _))
  have hf : ∀ i j, {r : k | ∀ t, eval ![t * r, t] (R i j) = 0}.Finite := fun i j => by
    by_contra hn
    have e : ∀ v : Fin 2 → k, eval v (bind₁ ![X 1 * X 0, X 1] (R i j)) = eval ![v 1 * v 0, v 1] (R i j) := fun v => by
      refine (eval₂Hom_bind₁ _ _ _ _).trans (congrArg (fun w => eval w (R i j)) (funext fun a => ?_))
      fin_cases a <;> simp
    have h5 : bind₁ ![X 1 * X 0, X 1] (R i j) = (0 : MvPolynomial (Fin 2) k) :=
      MvPolynomial.funext_set (fun _ => _) (fun _ => hn) fun v hWitness => (e v).trans (hWitness 0 trivial _)
    refine h3 i j (MvPolynomial.funext_set (fun _ => {0}ᶜ) (fun _ => (Set.finite_singleton _).infinite_compl)
      fun v hWitness => ?_)
    have := e ![v 0 / v 1, v 1]
    rw [h5, map_zero] at this
    rw [map_zero, this]
    congr 2
    funext a
    fin_cases a
    · exact (mul_div_cancel₀ _ (hWitness 1 trivial)).symm
    · rfl
  refine (Set.finite_iUnion fun j => Set.Finite.pi' fun i => hf i j).subset ?_
  rintro q ⟨hq, j, hj⟩
  refine Set.mem_iUnion.2 ⟨j, fun i t => ?_⟩
  simpa [hj] using h4 i j _ (Q.scale k _ _ c t hq)

theorem exists_finite_orbit_representatives2 {x : S.ι → k} (hx : S.HasDenseRange x) : ∃ (A : Finset (ℕ × (Q.T.ι → k))) (n₀ : ℕ), (∀ p ∈ A, Q.T.HasDenseRange p.2) ∧
    ∀ n ≥ n₀, ∀ q : Q.T.ι → k, q ≠ 0 → Q.D ≤ defectIdeal k (Sum.elim (S.map_mem2^[n] x) q) →
      ∃ p ∈ A, ∃ (j : ℕ) (c : k), n = p.1 + Q.b * j ∧ q = c • Q.T.map_mem2^[j] p.2 := by
  obtain ⟨P, h1, h2⟩ := exists_finite_normalized_fibers Q
  choose j c hc using fun a => exists_nonvanishing_on_progression hx a Q.b Q.b_pos h1
  have hf := (Set.finite_Iio Q.b).biUnion fun a _ => (h2 _ _ (hc a)).image (Prod.mk (a + Q.b * j a))
  refine ⟨hf.toFinset, Q.b * (Finset.range Q.b).sup j, fun p hp => ?_, fun n hn q h0 hq => ?_⟩
  · simp only [Set.Finite.mem_toFinset, Set.mem_iUnion] at hp
    obtain ⟨a, -, q, ⟨h3, i, hi⟩, rfl⟩ := hp
    exact h3.has_dense_range_of_ne_zero hx fun e => one_ne_zero (hi.symm.trans (congrFun e i))
  have ha := Nat.mod_lt n Q.b_pos
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le ((Finset.le_sup (f := j) (Finset.mem_range.2 ha)).trans
    ((Nat.le_div_iff_mul_le Q.b_pos).2 ((mul_comm _ _).trans_le hn)))
  have e : n = n % Q.b + Q.b * j (n % Q.b) + Q.b * t := by rw [add_assoc, ← mul_add, ← ht, Nat.mod_add_div]
  generalize n % Q.b = a at ha e
  subst e
  rw [add_comm, Function.iterate_add_apply] at hq
  obtain ⟨q', h3, rfl⟩ := CoordinateFamily.eq_of_comp_equiv_symm_eq (on_iterate4 hx.1 _) t hq
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (show q' ≠ 0 from fun e => h0 (by
    rw [e, ← zero_smul k (0 : Q.T.ι → k), eval_smul2, zero_pow (pow_pos (by have := Q.T.two_le; omega) _).ne', zero_smul,
      zero_smul]))
  refine ⟨(_, (q' i)⁻¹ • q'), hf.mem_toFinset.2 (Set.mem_biUnion ha ⟨_, ⟨?_, i, inv_mul_cancel₀ hi⟩, rfl⟩), t,
    q' i ^ Q.T.d ^ t, rfl, ?_⟩
  · have := Q.scale k _ _ 1 (q' i)⁻¹ h3
    rwa [one_smul] at this
  · rw [← eval_smul2, smul_inv_smul₀ hi]

end
end BoundContext.QuadraticHeightLaws
