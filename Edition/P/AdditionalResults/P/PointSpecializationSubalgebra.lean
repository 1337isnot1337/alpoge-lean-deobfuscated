/- Reading edition
Defines the subalgebra of pairs in L × k that specialize compatibly at a point p via
polynomial fractions, proving uniqueness of specializations, ideal containment, and
existence of points keeping a given element nonzero.
-/

import P.AdditionalResults.G.GradedValuativePiecesOfProjectiveCoordinates
set_option autoImplicit false

namespace DerivationHeights.MinpolyAux
open MvPolynomial IntermediateField BoundContext BoundContext.Generation2
noncomputable section
variable {k L L' ι ι' : Type} [Field k] [Field L] [Field L'] [Algebra k L] {x : ι → L} {p : ι → k}

def consistentBlockSum (x : ι → L) (p : ι → k) : Subalgebra k (L × k) where
  carrier := {b | ∃ G H : MvPolynomial ι k, aeval p H ≠ 0 ∧ aeval x H * b.1 = aeval x G ∧ aeval p H * b.2 = aeval p G}
  mul_mem' := by
    rintro a b ⟨G, H, h1, h2, h3⟩ ⟨G', H', hEval51, h2', hThird13⟩
    refine ⟨G * G', H * H', by rw [map_mul]; exact mul_ne_zero h1 hEval51, ?_, ?_⟩
    · rw [map_mul, map_mul, ← h2, ← h2', Prod.fst_mul]; ring
    · rw [map_mul, map_mul, ← h3, ← hThird13, Prod.snd_mul]; ring
  add_mem' := by
    rintro a b ⟨G, H, h1, h2, h3⟩ ⟨G', H', hEval51, h2', hThird13⟩
    refine ⟨G * H' + G' * H, H * H', by rw [map_mul]; exact mul_ne_zero h1 hEval51, ?_, ?_⟩
    · rw [map_add, map_mul, map_mul, map_mul, ← h2, ← h2', Prod.fst_add]; ring
    · rw [map_add, map_mul, map_mul, map_mul, ← h3, ← hThird13, Prod.snd_add]; ring
  algebraMap_mem' c := ⟨C c, 1, by simp, by simp, by simp⟩

theorem var_mem (i : ι) : (x i, p i) ∈ consistentBlockSum x p := ⟨X i, 1, by simp, by simp, by simp⟩
theorem specialization_unique (h : defectIdeal k x ≤ defectIdeal k p) {b : L} {c c' : k} (h1 : (b, c) ∈ consistentBlockSum x p) (h2 : (b, c') ∈ consistentBlockSum x p) : c = c' := by
  obtain ⟨G, H, a1, a2, a3⟩ := sub_mem h1 h2
  have : aeval p G = 0 := h (mem_defect_ideal_iff.2 (by rw [← a2]; simp))
  rw [this, mul_eq_zero, or_iff_right a1] at a3
  exact sub_eq_zero.1 a3
theorem aeval_mem6 {u : ι' → L} {z : ι' → k} (h : ∀ j, (u j, z j) ∈ consistentBlockSum x p) (P : MvPolynomial ι' k) :
    (aeval u P, aeval z P) ∈ consistentBlockSum x p := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C]; exact (consistentBlockSum x p).algebraMap_mem a
  | add P Q hP hQ => rw [map_add, map_add]; exact add_mem hP hQ
  | mul_X P i hP => rw [map_mul, map_mul, aeval_X, aeval_X]; exact mul_mem hP (h i)
theorem vanishingIdeal_le_of_specializes (h0 : defectIdeal k x ≤ defectIdeal k p) {u : ι' → L} {z : ι' → k} (h : ∀ j, (u j, z j) ∈ consistentBlockSum x p) : defectIdeal k u ≤ defectIdeal k z :=
  fun P hP => specialization_unique h0 (aeval_mem6 h P) (by rw [mem_defect_ideal_iff.1 hP]; exact zero_mem _)
theorem map_aeval_of_commutes2 [Algebra k L'] (τ : k →+* k) (ψ : L →+* L') (h : ∀ c, ψ (algebraMap k L c) = algebraMap k L' (τ c)) {y : ι → L'}
    (hy : ∀ i, ψ (x i) = y i) (P : MvPolynomial ι k) : ψ (aeval x P) = aeval y (MvPolynomial.map τ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [map_C, aeval_C, aeval_C, h]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP => simp only [map_mul, hP, map_X, aeval_X, hy]
theorem ev_map_algHom (τ : k →+* k) (ψ : L →+* L) (h : ∀ P, ψ (aeval x P) = aeval x (MvPolynomial.map τ P)) (hp : ∀ i, τ (p i) = p i)
    {b : L} {c : k} (hb : (b, c) ∈ consistentBlockSum x p) : (ψ b, τ c) ∈ consistentBlockSum x p := by
  obtain ⟨G, H, a1, a2, a3⟩ := hb
  have e := map_aeval_of_commutes2 τ τ (fun _ => rfl) hp
  refine ⟨MvPolynomial.map τ G, MvPolynomial.map τ H, ?_, ?_, ?_⟩
  · rw [← e]; exact (map_ne_zero τ).2 a1
  · rw [← h, ← h, ← a2, map_mul]
  · rw [← e, ← e, ← a3, map_mul]

section
variable (h : Top k x) {Y : Set (ι → k)} (hY : ∀ p ∈ Y, defectIdeal k x ≤ defectIdeal k p) (hd : ∀ G ∉ defectIdeal k x, ∃ p ∈ Y, aeval p G ≠ 0)
include h hY hd
theorem Top.exists_point_specializing_nonzero [Finite ι'] (u : ι' → L) {b : L} (hb : b ≠ 0) :
    ∃ p ∈ Y, ∃ z : ι' → k, (∀ j, (u j, z j) ∈ consistentBlockSum x p) ∧ ∀ c, (b, c) ∈ consistentBlockSum x p → c ≠ 0 := by
  haveI := Fintype.ofFinite ι'
  choose G H h1 h2 using fun o : Option ι' => h (o.elim b⁻¹ u)
  obtain ⟨p, hp, h3⟩ := hd (∏ o, H o) (by rw [mem_defect_ideal_iff, map_prod]; exact Finset.prod_ne_zero_iff.2 fun o _ => h1 o)
  rw [map_prod, Finset.prod_ne_zero_iff] at h3
  have h4 : ∀ o : Option ι', (o.elim b⁻¹ u, aeval p (G o) / aeval p (H o)) ∈ consistentBlockSum x p := fun o =>
    ⟨G o, H o, h3 o (Finset.mem_univ _), by rw [h2 o]; exact mul_div_cancel₀ _ (h1 o), mul_div_cancel₀ _ (h3 o (Finset.mem_univ _))⟩
  refine ⟨p, hp, _, fun j => h4 (some j), fun c hc h0 => ?_⟩
  have h5 : (b * b⁻¹, c * _) ∈ consistentBlockSum x p := mul_mem hc (h4 none)
  rw [mul_inv_cancel₀ hb, h0, zero_mul] at h5
  exact zero_ne_one (specialization_unique (hY p hp) h5 (one_mem _))

theorem Top.eventual_base_mem (V : Submodule k L) [Module.Finite k V] : ∃ (n : ℕ) (w : Module.Basis (Fin n) k V) (p : Fin n → ι → k),
    ∀ i, p i ∈ Y ∧ ∀ b : V, ((b : L), w.repr b i) ∈ consistentBlockSum x (p i) := by
  let S : Set (V →ₗ[k] k) := {f | ∃ p ∈ Y, ∀ b : V, ((b : L), f b) ∈ consistentBlockSum x p}
  have h1 : Submodule.span k S = ⊤ := Submodule.span_eq_top_of_ne_zero fun b hb => by
    let β := Module.finBasis k V
    obtain ⟨p, hp, z, a1, a2⟩ := h.exists_point_specializing_nonzero hY hd (fun j => (β j : L)) (b := b) fun e => hb (Subtype.ext e)
    have a3 : ∀ b : V, ((b : L), β.constr k z b) ∈ consistentBlockSum x p := fun b => by
      have : (⊤ : Submodule k V) ≤ (Subalgebra.toSubmodule (consistentBlockSum x p)).comap (V.subtype.prod (β.constr k z)) := by
        rw [← β.span_eq, Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        show ((β j : L), β.constr k z (β j)) ∈ consistentBlockSum x p
        rw [β.constr_basis]; exact a1 j
      exact this (Submodule.mem_top (x := b))
    exact ⟨β.constr k z, ⟨p, hp, a3⟩, a2 _ (a3 b)⟩
  obtain ⟨f, a1, a2, a3⟩ := Submodule.exists_fun_fin_finrank_span_eq k S
  choose p hp hp' using a1
  let β := Module.Basis.mk a3 (a2.trans h1).ge
  refine ⟨_, β.dualBasis.map (Module.evalEquiv k V).symm, p, fun i => ⟨hp i, fun b => ?_⟩⟩
  convert hp' i b using 2
  simp [β]
end

theorem forms2 [Fintype ι] {r : ℕ} (hr : ∀ j, r ≤ j → ∀ n, B k x (j + n) ≤ B k x n * B k x j) {w : ι' → L}
    (hw : B k x r ≤ Submodule.span k (Set.range w)) (m : ℕ) :
    B k x (r * (m + 1)) ≤ (homogeneousSubmodule ι' k (m + 1)).map (aeval w : MvPolynomial ι' k →ₐ[k] L).toLinearMap := by
  have h1 : B k x r ≤ (homogeneousSubmodule ι' k 1).map (aeval w : MvPolynomial ι' k →ₐ[k] L).toLinearMap :=
    hw.trans (Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact ⟨X j, isHomogeneous_X k j, aeval_X w j⟩))
  induction m with
  | zero => simpa using h1
  | succ m ih =>
    rw [Nat.mul_succ]
    refine (hr _ (Nat.le_mul_of_pos_right _ m.succ_pos) r).trans ((mul_le_mul' h1 ih).trans (Submodule.mul_le.2 ?_))
    rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩
    exact ⟨Q * P, IsHomogeneous.mul hQ hP, (map_mul (aeval w) Q P).trans (mul_comm _ _)⟩

theorem exists_prime_valuation_of_not_integral [IsAlgClosed k] [Fintype ι] (hh : Hom (defectIdeal k x)) (hx : x ≠ 0) {δ : ℕ} {F : ι → MvPolynomial ι k}
    (hF : ∀ j, (F j).IsHomogeneous δ) (nd : ∀ v : ι → k, defectIdeal k x ≤ defectIdeal k v → (fun j => aeval v (F j)) = 0 → v = 0) (i : ι) :
    x i ^ δ ∈ B k (fun j => aeval x (F j)) 1 := fun O hO => by
  obtain ⟨l, h1, h2⟩ := exists_ne_zero_attaining_max_valuation O hx
  have hu : ∀ i, (x l)⁻¹ * x i ∈ O := fun i => by
    rw [← O.valuation_le_one_iff, map_mul, map_inv₀, inv_mul_le_one₀ ((Valuation.pos_iff _).2 h1), ← h2]
    exact valuation_le_maxValuation O x i
  let ψ : MvPolynomial ι k →+* O :=
    (aeval (fun i => (x l)⁻¹ * x i) : MvPolynomial ι k →ₐ[k] L).toRingHom.codRestrict O (aeval_mem hO hu)
  let J := (IsLocalRing.maximalIdeal O).comap ψ
  have hMemJ : ∀ P, P ∈ J ↔ O.valuation (aeval (fun i => (x l)⁻¹ * x i) P) < 1 := fun P => O.valuation_lt_one_iff (ψ P)
  obtain ⟨j, hj⟩ : ∃ j, F j ∉ J := by_contra fun hn => by
    have h3 : (X l : MvPolynomial ι k) ∈ J := by
      rw [← IsPrime.vanishingIdeal_zeroLocus (K := k) J, mem_vanishingIdeal_iff]
      intro v hv
      rw [nd v (fun P hP => hv P ((hMemJ P).2 (by
        rw [mem_defect_ideal_iff.1 (le_defect_ideal_smul_of_homogeneous hh (fun _ _ h _ => h) _ hP), map_zero]; exact zero_lt_one)))
        (funext fun j => hv _ (by_contra fun e => hn ⟨j, e⟩))]
      simp
    rw [hMemJ, aeval_X, inv_mul_cancel₀ h1, map_one] at h3
    exact lt_irrefl _ h3
  rw [hMemJ, not_lt, aeval_mul_of_is_homogeneous17 (hF j), map_mul, inv_pow, map_inv₀,
    one_le_inv_mul₀ ((Valuation.pos_iff _).2 (pow_ne_zero _ h1)), map_pow, ← h2] at hj
  rw [pow_one]
  exact (coordinate_pow_mem_graded_piece i δ O hO).trans (hj.trans (valuation_le_maxValuation O (fun j => aeval x (F j)) j))

theorem trdeg_le_of_algebraic_dependence {y : ι' → L} (h : ∀ i, IsIntegral (Algebra.adjoin k (Set.range y)) (x i)) :
    Algebra.trdeg k (MvPolynomial ι k ⧸ defectIdeal k x) ≤ Algebra.trdeg k (MvPolynomial ι' k ⧸ defectIdeal k y) := by
  rw [(TranscDegree.trdeg_quotient_and_coordinate_algebra x).1, (TranscDegree.trdeg_quotient_and_coordinate_algebra x).2, (TranscDegree.trdeg_quotient_and_coordinate_algebra y).1, (TranscDegree.trdeg_quotient_and_coordinate_algebra y).2]
  exact TranscDegree.trdeg_le_of_algebraic_extension (by rintro _ ⟨i, rfl⟩; exact TranscDegree.algebraic_of_integral_over_coords (h i))

theorem ker_eq_of_centered {y : ι → L} (h : ∀ i, IsIntegral (Algebra.adjoin k (Set.range y)) (x i)) (h1 : defectIdeal k x ≤ defectIdeal k y) {n : ℕ}
    (hn : Algebra.trdeg k (MvPolynomial ι k ⧸ defectIdeal k x) = n) : defectIdeal k y = defectIdeal k x := le_antisymm (fun g hg => by_contra fun a => by
  haveI : (defectIdeal k x).IsPrime := RingHom.ker_isPrime _
  haveI : (defectIdeal k y).IsPrime := RingHom.ker_isPrime _
  have := (add_le_add (trdeg_le_of_algebraic_dependence h) le_rfl).trans (TranscDegree.trdeg_drop_of_surjective_noninjective (Ideal.Quotient.factorₐ k h1) (Ideal.Quotient.factor_surjective h1)
    (g := Ideal.Quotient.mk _ g) (fun h => a (Ideal.Quotient.eq_zero_iff_mem.1 h)) (Ideal.Quotient.eq_zero_iff_mem.2 hg))
  rw [hn] at this
  exact Nat.not_succ_le_self n (by exact_mod_cast this)) h1

theorem stableLead [Finite ι'] {w : ι' → L} (h : ∀ j, IsIntegral (Algebra.adjoin k (Set.range x)) (w j)) (v : ι → k) :
    {z : ι' → k | defectIdeal k (Sum.elim x w) ≤ defectIdeal k (Sum.elim v z)}.Finite := by
  have h1 : ∀ j, ∃ q : Polynomial (MvPolynomial ι k), q.Monic ∧ q.eval₂ (aeval x : MvPolynomial ι k →ₐ[k] L).toRingHom (w j) = 0 :=
    fun j => by
    obtain ⟨p, hm, hp⟩ := h j
    obtain ⟨q, a1, -, a2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := (aeval x : MvPolynomial ι k →ₐ[k] L).toRingHom)
      ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => by
        rw [Polynomial.coeff_map]; exact (Algebra.adjoin_range_eq_range_aeval k x).le (p.coeff n).2) (hm.map (algebraMap _ L))
    exact ⟨q, a2, by rw [← Polynomial.eval_map, a1, Polynomial.eval_map, hp]⟩
  choose q hm hq using h1
  have h2 : ∀ {K : Type} [Field K] [Algebra k K] (v : ι → K) (z : ι' → K) j, aeval (Sum.elim v z)
      ((q j).eval₂ (rename Sum.inl : MvPolynomial ι k →ₐ[k] MvPolynomial (ι ⊕ ι') k).toRingHom (X (.inr j))) =
      (q j).eval₂ (aeval v : MvPolynomial ι k →ₐ[k] K).toRingHom (z j) := fun {K} _ _ v z j => by
    refine (Polynomial.hom_eval₂ _ _ (aeval (Sum.elim v z) : MvPolynomial (ι ⊕ ι') k →ₐ[k] K).toRingHom _).trans ?_
    congr 1
    · exact MvPolynomial.ringHom_ext (by simp) (by simp)
    · simp
  refine (Set.Finite.pi' fun j => Polynomial.finite_setOf_isRoot
    ((hm j).map (aeval v : MvPolynomial ι k →ₐ[k] k).toRingHom).ne_zero).subset fun z hz j => ?_
  show Polynomial.eval _ _ = 0
  rw [Polynomial.eval_map, ← h2]
  exact hz (mem_defect_ideal_iff.2 ((h2 x w j).trans (hq j)))

end
end DerivationHeights.MinpolyAux
