/- Reading edition
Develops residue maps for places, frames of a uniformizer, residually independent
parameters and dual derivations, and uses them to bound derivative orders uniformly,
extend derivations, and find nonvanishing Wronskian-type determinants.
-/

import P.AdditionalResults.D.DerivationBoundsAndWronskianTransforms
import P.AdditionalResults.P.PlacesValuationsAndZeroDensity
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace BoundContext
open MvPolynomial ArithmeticBackground IntermediateField
noncomputable section
variable {k K ι : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {τ t : ℕ}

def CancelsOnSteps (v : IndexSet k K) (D : ι → Derivation k K K) : Prop := ∀ a g, v.OrderGE g 0 → v.OrderGE (D a g) 0
theorem CancelsOnSteps.radius2 {v : IndexSet k K} {D : ι → Derivation k K K} (h : CancelsOnSteps v D) {g : K} (hg : v.OrderGE g 0) : HasLinearDerivativeOrderBound v D 0 0 g := by
  intro l
  have hl : v.OrderGE (shiftDerivation D l g) 0 := by
    induction l with
    | nil => simpa [shiftDerivation] using hg
    | cons a l ih => exact h a _ ih
  rcases v.ordGe_iff.1 hl with h0 | h0
  · exact Or.inl h0
  · right
    have h1 : (0 : ℝ) ≤ (v.ord2 (shiftDerivation D l g) : ℝ) := by exact_mod_cast h0
    simpa using h1
structure Frame2 (v : IndexSet k K) (u : K) (p : Fin t → K) (D : Fin (t + 1) → Derivation k K K) : Prop where
  ord : v.ord2 u = 1
  ge : ∀ a, v.OrderGE (p a) 0
  ind : AlgebraicIndependent k fun a => reduce2 v (p a)
  dual : ∀ a b, D a ((Fin.cons u p : Fin (t + 1) → K) b) = if a = b then 1 else 0
theorem residueMap_eq_residue (v : IndexSet k K) (x : K) (hx : x ∈ placeRing v) : reduce2 v x = IsLocalRing.residue _ ⟨x, hx⟩ := by
  unfold reduce2
  split_ifs
  rfl

theorem residueMap_add3 (v : IndexSet k K) (x y : K) (hx : x ∈ placeRing v) (hy : y ∈ placeRing v) :
    reduce2 v (x + y) = reduce2 v x + reduce2 v y := by
  rw [residueMap_eq_residue v x hx, residueMap_eq_residue v y hy, residueMap_eq_residue v _ (add_mem hx hy), ← map_add]
  rfl

theorem residueMap_mul3 (v : IndexSet k K) (x y : K) (hx : x ∈ placeRing v) (hy : y ∈ placeRing v) :
    reduce2 v (x * y) = reduce2 v x * reduce2 v y := by
  rw [residueMap_eq_residue v x hx, residueMap_eq_residue v y hy, residueMap_eq_residue v _ (mul_mem hx hy), ← map_mul]
  rfl

theorem ne_zero_and_ord_eq_zero_of_residue_ne_zero (v : IndexSet k K) (x : K) (hx : v.OrderGE x 0) (h : reduce2 v x ≠ 0) : x ≠ 0 ∧ v.ord2 x = 0 := by
  have hm : x ∈ placeRing v := (v.ordGe_zero_iff).1 hx
  rw [residueMap_eq_residue v x hm] at h
  have hu : IsUnit (⟨x, hm⟩ : placeRing v) := by
    by_contra hn
    exact h ((IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 hn))
  obtain ⟨w, hw⟩ := hu
  have hwx : ((w : placeRing v) : K) = x := by rw [hw]
  have h1 : x * (((w⁻¹ : (placeRing v)ˣ) : placeRing v) : K) = 1 := by
    rw [← hwx]; exact congrArg Subtype.val w.mul_inv
  have hy : v.val (((w⁻¹ : (placeRing v)ˣ) : placeRing v) : K) ≤ 1 := (((w⁻¹ : (placeRing v)ˣ) : placeRing v)).2
  have hx1 : v.val x ≤ 1 := hm
  have hValEq14 : v.val x * v.val (((w⁻¹ : (placeRing v)ˣ) : placeRing v) : K) = 1 := by rw [← map_mul, h1, map_one]
  have hv1 : v.val x = 1 := by
    apply le_antisymm hx1
    calc (1 : _) = v.val x * v.val (((w⁻¹ : (placeRing v)ˣ) : placeRing v) : K) := hValEq14.symm
      _ ≤ v.val x * 1 := by gcongr
      _ = v.val x := mul_one _
  refine ⟨fun e => by rw [e, map_zero] at hv1; exact zero_ne_one hv1, ?_⟩
  simp [IndexSet.ord2, hv1]

theorem aeval_mem_and_residue_aeval2 (v : IndexSet k K) (p : Fin t → K) (hp : ∀ a, v.OrderGE (p a) 0) (F : MvPolynomial (Fin t) k) :
    aeval p F ∈ placeRing v ∧ reduce2 v (aeval p F) = aeval (fun a => reduce2 v (p a)) F := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    refine ⟨by simpa using algebra_map_mem_place_ring v c, ?_⟩
    rw [aeval_C, aeval_C, residueMap_eq_residue v _ (algebra_map_mem_place_ring v c)]; rfl
  | add f g hf hg =>
    simp only [map_add]
    exact ⟨add_mem hf.1 hg.1, by rw [residueMap_add3 v _ _ hf.1 hg.1, hf.2, hg.2]⟩
  | mul_X f a hf =>
    have hpa : p a ∈ placeRing v := (v.ordGe_zero_iff).1 (hp a)
    simp only [map_mul, aeval_X]
    exact ⟨mul_mem hf.1 hpa, by rw [residueMap_mul3 v _ _ hf.1 hpa, hf.2]⟩

theorem aeval_cons_eq_eval_finSuccEquiv2 (u : K) (p : Fin t → K) (F : MvPolynomial (Fin (t + 1)) k) :
    aeval (Fin.cons u p : Fin (t + 1) → K) F = Polynomial.eval₂ (aeval p).toRingHom u (finSuccEquiv k t F) := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, ← MvPolynomial.algebraMap_eq, (finSuccEquiv k t).commutes, Polynomial.algebraMap_apply,
      Polynomial.eval₂_C]
    simp
  | add f g hf hg => simp only [map_add, Polynomial.eval₂_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hf, aeval_X]
    congr 1
    induction i using Fin.cases with
    | zero => rw [finSuccEquiv_X_zero, Polynomial.eval₂_X]; rfl
    | succ j => rw [finSuccEquiv_X_succ, Polynomial.eval₂_C]; simp

theorem sum_unit_mul_pow_ne_zero (v : IndexSet k K) (u : K) (hu : v.ord2 u ≠ 0) (s : Finset ℕ) (hs : s.Nonempty) (a : ℕ → K)
    (ha : ∀ j ∈ s, a j ≠ 0 ∧ v.ord2 (a j) = 0) : ∑ j ∈ s, a j * u ^ j ≠ 0 := by
  have hu0 : u ≠ 0 := fun e => hu (by rw [e]; simp)
  have hValEq14 : ∀ j ∈ s, v.val (a j * u ^ j) = WithZero.exp (-((j : ℤ) * v.ord2 u)) := by
    intro j hj
    rw [v.val_eq_measure (mul_ne_zero (ha j hj).1 (pow_ne_zero _ hu0)), v.order_mul6 (ha j hj).1 (pow_ne_zero _ hu0),
      (ha j hj).2, IndexSet.order_pow_mul, zero_add]
  obtain ⟨m, hm, hmMin⟩ := Finset.exists_min_image s (fun j : ℕ => (j : ℤ) * v.ord2 u) hs
  have hlt : ∀ j ∈ s.erase m, v.val (a j * u ^ j) < v.val (a m * u ^ m) := by
    intro j hj
    obtain ⟨hjm, hjs⟩ := Finset.mem_erase.1 hj
    rw [hValEq14 j hjs, hValEq14 m hm, WithZero.exp_lt_exp]
    have h1 := hmMin j hjs
    have h2 : (m : ℤ) * v.ord2 u ≠ (j : ℤ) * v.ord2 u := by
      intro e
      exact hjm (by exact_mod_cast (mul_right_cancel₀ hu e).symm)
    omega
  have hNonzero : v.val (a m * u ^ m) ≠ 0 := by rw [hValEq14 m hm]; exact WithZero.exp_ne_zero
  rw [← Finset.add_sum_erase s _ hm]
  intro e
  have := Valuation.map_add_eq_of_lt_left v.val (Valuation.map_sum_lt v.val hNonzero hlt)
  rw [e, map_zero] at this
  exact hNonzero this.symm

theorem isTranscendenceBasis_cons_of_residue_indep (ht : Algebra.trdeg k K = (t + 1 : ℕ)) {v : IndexSet k K} {u : K} {p : Fin t → K} (hu : v.ord2 u ≠ 0)
    (hp : ∀ a, v.OrderGE (p a) 0) (hi : AlgebraicIndependent k fun a => reduce2 v (p a)) :
    IsTranscendenceBasis k (Fin.cons u p : Fin (t + 1) → K) := by
  have hind : AlgebraicIndependent k (Fin.cons u p : Fin (t + 1) → K) := by
    rw [algebraicIndependent_iff]
    intro F hF
    by_contra hNonzero
    have hG : finSuccEquiv k t F ≠ 0 := by
      intro e; exact hNonzero ((finSuccEquiv k t).injective (by rw [e, map_zero]))
    rw [aeval_cons_eq_eval_finSuccEquiv2 u p F, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at hF
    refine sum_unit_mul_pow_ne_zero v u hu _ (Polynomial.support_nonempty.2 hG) _ (fun j hj => ?_) hF
    have hc : (finSuccEquiv k t F).coeff j ≠ 0 := Polynomial.mem_support_iff.1 hj
    obtain ⟨hm, hr⟩ := aeval_mem_and_residue_aeval2 v p hp ((finSuccEquiv k t F).coeff j)
    refine ne_zero_and_ord_eq_zero_of_residue_ne_zero v _ ((v.ordGe_zero_iff).2 hm) ?_
    show reduce2 v (aeval p ((finSuccEquiv k t F).coeff j)) ≠ 0
    rw [hr]
    intro e
    exact hc ((algebraicIndependent_iff.1 hi) _ e)
  refine hind.isTranscendenceBasis_of_trdeg_le (by rw [ht]; exact Cardinal.natCast_lt_aleph0) ?_
  rw [ht]; simp
theorem derivation_polynomial_eval2 (D : Derivation k K K) (f : Polynomial K) (x : K) :
    D (f.eval x) = (f.sum fun i a => x ^ i * D a) + f.derivative.eval x * D x := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [Polynomial.eval_add, map_add, hf, hg, Polynomial.sum_add_index _ _ _ (fun i => by simp)
      (fun i a b => by rw [map_add, mul_add]), Polynomial.derivative_add, Polynomial.eval_add]
    ring
  | monomial n a =>
    rw [Polynomial.eval_monomial, Polynomial.sum_monomial_index _ _ (by simp), Polynomial.derivative_monomial,
      Polynomial.eval_monomial, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    ring

theorem nonneg_and_derivation_nonneg_on_adjoin (v : IndexSet k K) (u : K) (p : Fin t → K) (D : Fin (t + 1) → Derivation k K K)
    (h : Frame2 v u p D) (x : K) (hx : x ∈ Algebra.adjoin k (Set.range (Fin.cons u p : Fin (t + 1) → K))) :
    v.OrderGE x 0 ∧ ∀ a, v.OrderGE (D a x) 0 := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    refine ⟨?_, fun a => ?_⟩
    · cases b using Fin.cases with
      | zero => exact v.ordGe_iff.2 (Or.inr (by rw [Fin.cons_zero, h.ord]; norm_num))
      | succ i => rw [Fin.cons_succ]; exact h.ge i
    · rw [h.dual a b]
      split_ifs
      · exact v.ordGe_zero_one
      · exact v.order_ge_zero_left 0
  | algebraMap r => exact ⟨v.ordGe_zero_algebraMap r, fun a => by rw [Derivation.map_algebraMap]; exact v.order_ge_zero_left 0⟩
  | add x y _ _ hx hy => exact ⟨hx.1.add hy.1, fun a => by rw [map_add]; exact (hx.2 a).add (hy.2 a)⟩
  | mul x y _ _ hx hy =>
    refine ⟨by simpa using hx.1.mul hy.1, fun a => ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact (by simpa using hx.1.mul (hy.2 a) : v.OrderGE (x * D a y) 0).add (by simpa using hy.1.mul (hx.2 a))

theorem residue_eq_zero_iff_val_lt_one2 (v : IndexSet k K) (y : K) (hy : y ∈ placeRing v) :
    IsLocalRing.residue (placeRing v) ⟨y, hy⟩ = 0 ↔ v.val y < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  exact ((Valuation.isEquiv_valuation_valuationSubring v.val).lt_one_iff_lt_one).symm

theorem mem_placeRing_of_ordGe_zero2 (v : IndexSet k K) (y : K) (hy : v.OrderGE y 0) : y ∈ placeRing v :=
  (Valuation.mem_valuationSubring_iff _ _).2 (v.ordGe_zero_iff.1 hy)

theorem residueMap_add_of_nonneg (v : IndexSet k K) (a b : K) (ha : v.OrderGE a 0) (hb : v.OrderGE b 0) :
    reduce2 v (a + b) = reduce2 v a + reduce2 v b := by
  have ha' := mem_placeRing_of_ordGe_zero2 v a ha
  have hb' := mem_placeRing_of_ordGe_zero2 v b hb
  simp only [reduce2, ha', hb', add_mem ha' hb', ↓reduceDIte]
  rw [← map_add]; rfl

theorem residueMap_mul_of_nonneg (v : IndexSet k K) (a b : K) (ha : v.OrderGE a 0) (hb : v.OrderGE b 0) :
    reduce2 v (a * b) = reduce2 v a * reduce2 v b := by
  have ha' := mem_placeRing_of_ordGe_zero2 v a ha
  have hb' := mem_placeRing_of_ordGe_zero2 v b hb
  simp only [reduce2, ha', hb', mul_mem ha' hb', ↓reduceDIte]
  rw [← map_mul]; rfl

theorem residueMap_algebraMap2 (v : IndexSet k K) (c : k) : reduce2 v (algebraMap k K c) = algebraMap k (ControlData v) c := by
  simp only [reduce2, algebra_map_mem_place_ring v c, ↓reduceDIte]; rfl

theorem aeval_nonneg_and_residue_aeval (v : IndexSet k K) (p : Fin t → K) (hp : ∀ a, v.OrderGE (p a) 0)
    (c : MvPolynomial (Fin t) k) :
    v.OrderGE (MvPolynomial.aeval p c) 0 ∧ reduce2 v (MvPolynomial.aeval p c) = MvPolynomial.aeval (fun a => reduce2 v (p a)) c := by
  induction c using MvPolynomial.induction_on with
  | C a => exact ⟨by simpa using v.ordGe_zero_algebraMap a, by simpa using residueMap_algebraMap2 v a⟩
  | add f g hf hg =>
    refine ⟨by simpa using hf.1.add hg.1, ?_⟩
    simp only [map_add]
    rw [residueMap_add_of_nonneg v _ _ hf.1 hg.1, hf.2, hg.2]
  | mul_X f i hf =>
    refine ⟨by simpa using hf.1.mul (hp i), ?_⟩
    simp only [map_mul, MvPolynomial.aeval_X]
    rw [residueMap_mul_of_nonneg v _ _ hf.1 (hp i), hf.2]

theorem ordGe_one_iff_residue_eq_zero (v : IndexSet k K) (y : K) (hy : v.OrderGE y 0) : v.OrderGE y 1 ↔ reduce2 v y = 0 := by
  have hy' := mem_placeRing_of_ordGe_zero2 v y hy
  rw [v.ordGe_one_iff]
  simp only [reduce2, hy', ↓reduceDIte]
  rw [residue_eq_zero_iff_val_lt_one2]

theorem eval_map_nonneg_and_residue_eval (v : IndexSet k K) (p : Fin t → K) (hp : ∀ a, v.OrderGE (p a) 0)
    (G : Polynomial (MvPolynomial (Fin t) k)) (x : K) (hx : v.OrderGE x 0) :
    v.OrderGE ((G.map (MvPolynomial.aeval p).toRingHom).eval x) 0 ∧
      reduce2 v ((G.map (MvPolynomial.aeval p).toRingHom).eval x) =
        G.eval₂ (MvPolynomial.aeval fun a => reduce2 v (p a)).toRingHom (reduce2 v x) := by
  induction G using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [Polynomial.map_add, Polynomial.eval_add, Polynomial.eval₂_add]
    refine ⟨hf.1.add hg.1, ?_⟩
    rw [residueMap_add_of_nonneg v _ _ hf.1 hg.1, hf.2, hg.2]
  | monomial n c =>
    have hc := aeval_nonneg_and_residue_aeval v p hp c
    simp only [Polynomial.map_monomial, Polynomial.eval_monomial, Polynomial.eval₂_monomial]
    have hxn : v.OrderGE (x ^ n) 0 := by simpa using hx.pow n
    refine ⟨by simpa using hc.1.mul hxn, ?_⟩
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [residueMap_mul_of_nonneg v _ _ hc.1 hxn]
    rw [hc.2]
    congr 1
    induction n with
    | zero => simpa using (residueMap_algebraMap2 v 1)
    | succ m ih =>
      have hm : v.OrderGE (x ^ m) 0 := by simpa using hx.pow m
      rw [pow_succ, residueMap_mul_of_nonneg v _ _ hm hx, ih hm, pow_succ]

theorem exists_poly_root_derivative_ne_zero {A L : Type} [CommRing A] [IsDomain A] [CharZero A] [Field L] (ψ : A →+* L)
    (hψ : Function.Injective ψ) (y : L) (G : Polynomial A) (hG : G ≠ 0) (h0 : G.eval₂ ψ y = 0) :
    ∃ G' : Polynomial A, G'.eval₂ ψ y = 0 ∧ G'.derivative.eval₂ ψ y ≠ 0 := by
  classical
  have hex : ∃ n, ∃ F : Polynomial A, F ≠ 0 ∧ F.eval₂ ψ y = 0 ∧ F.natDegree = n := ⟨_, G, hG, h0, rfl⟩
  obtain ⟨F, hF0, hFSpec, hFn⟩ := Nat.find_spec hex
  refine ⟨F, hFSpec, fun hd => ?_⟩
  by_cases hn : F.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hn, Polynomial.eval₂_C] at hFSpec
    apply hF0
    rw [Polynomial.eq_C_of_natDegree_eq_zero hn, hψ (hFSpec.trans (map_zero ψ).symm), map_zero]
  · have hDerivNe : Polynomial.derivative F ≠ 0 := fun e => hn (Polynomial.derivative_eq_zero.1 e)
    have hlt := Polynomial.natDegree_derivative_lt hn
    have := Nat.find_min' hex ⟨_, hDerivNe, hd, rfl⟩
    omega

theorem trdeg_adjoin_of_algebraicIndependent {L : Type} [Field L] [Algebra k L] (y : Fin t → L) (hy : AlgebraicIndependent k y) :
    Algebra.trdeg k (adjoin k (Set.range y)) = t := by
  rw [← hy.aevalEquivField.trdeg_eq]
  rw [← trdeg_add_eq k (MvPolynomial (Fin t) k) (A := FractionRing (MvPolynomial (Fin t) k))]
  have : Algebra.IsAlgebraic (MvPolynomial (Fin t) k) (FractionRing (MvPolynomial (Fin t) k)) :=
    IsLocalization.isAlgebraic (S := FractionRing (MvPolynomial (Fin t) k)) (nonZeroDivisors _)
  rw [trdeg_eq_zero (R := MvPolynomial (Fin t) k) (A := FractionRing (MvPolynomial (Fin t) k))]
  simp

theorem finiteDimensional_over_transcendenceBasis [Fintype ι] [Algebra.EssFiniteType k K] (x : ι → K) (hx : IsTranscendenceBasis k x) :
    FiniteDimensional (adjoin k (Set.range x)) K := by
  set E := adjoin k (Set.range x)
  have halg : Algebra.IsAlgebraic E K := hx.isAlgebraic_field
  obtain ⟨S, hS⟩ := IntermediateField.fg_top k K
  have hfin : FiniteDimensional E (IntermediateField.adjoin E (S : Set K)) :=
    IntermediateField.finiteDimensional_adjoin fun y _ => (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  have htop : IntermediateField.adjoin E (S : Set K) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : y ∈ (⊤ : IntermediateField k K) := trivial
    rw [← hS] at hy
    have hle : IntermediateField.adjoin k (S : Set K) ≤
        (IntermediateField.adjoin E (S : Set K)).restrictScalars k := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      exact IntermediateField.subset_adjoin E _ hz
    exact hle hy
  have h2 : FiniteDimensional E (⊤ : IntermediateField E K) := htop ▸ hfin
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem isDivisorialOver_of_frame (ht : Algebra.trdeg k K = (t + 1 : ℕ)) (v : IndexSet k K) (u : K) (p : Fin t → K)
    (D : Fin (t + 1) → Derivation k K K) (h : Frame2 v u p D) : isDivisorialOver (Fin.cons u p : Fin (t + 1) → K) v := by
  have hu0 : v.OrderGE u 0 := v.ordGe_iff.2 (Or.inr (by rw [h.ord]; norm_num))
  have hu1 : v.OrderGE u 1 := v.ordGe_iff.2 (Or.inr (by rw [h.ord]))
  have hOrdZero : reduce2 v u = 0 := (ordGe_one_iff_residue_eq_zero v u hu0).1 hu1
  refine ⟨?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun a => ?_) i
    · simpa using hu0
    · simpa using h.ge a
  · have hrange : Set.range (fun i => reduce2 v ((Fin.cons u p : Fin (t + 1) → K) i)) =
        insert 0 (Set.range fun a => reduce2 v (p a)) := by
      ext z
      simp [Fin.exists_fin_succ, hOrdZero, eq_comm]
    have hadj : adjoin k (insert (0 : ControlData v) (Set.range fun a => reduce2 v (p a))) =
        adjoin k (Set.range fun a => reduce2 v (p a)) := by
      apply le_antisymm
      · rw [adjoin_le_iff]
        intro z hz
        rcases hz with rfl | hz
        · exact zero_mem _
        · exact subset_adjoin _ _ hz
      · exact adjoin.mono _ _ _ (Set.subset_insert _ _)
    unfold translateWitt
    rw [hrange, hadj, trdeg_adjoin_of_algebraicIndependent _ h.ind, ht]
    norm_cast

theorem exists_uniform_derivative_bound [Algebra.EssFiniteType k K] (ht : Algebra.trdeg k K = (t + 1 : ℕ)) (v : IndexSet k K)
    (u : K) (p : Fin t → K) (D : Fin (t + 1) → Derivation k K K) (h : Frame2 v u p D) :
    ∃ c : ℕ, ∀ a g, v.OrderGE g 0 → v.OrderGE (D a g) (-(c : ℤ)) := by
  have hb := isTranscendenceBasis_cons_of_residue_indep ht (v := v) (by rw [h.ord]; exact one_ne_zero) h.ge h.ind
  have := finiteDimensional_over_transcendenceBasis (Fin.cons u p : Fin (t + 1) → K) hb
  have hH := isDivisorialOver_of_frame ht v u p D h
  obtain ⟨Z, hZSpec⟩ := exists_finset_integral_generators (k := k) (Fin.cons u p : Fin (t + 1) → K)
  set c : ℕ := Z.sup fun z => (v.ord2 z).natAbs + Finset.univ.sup fun a => (v.ord2 (D a z)).natAbs with hcDef7
  have hz : ∀ z ∈ Z, v.OrderGE z (-(c : ℤ)) ∧ ∀ a, v.OrderGE (D a z) (-(c : ℤ)) := by
    intro z hzMem17
    have h1 : (v.ord2 z).natAbs + (Finset.univ.sup fun a => (v.ord2 (D a z)).natAbs) ≤ c :=
      Finset.le_sup (f := fun z => (v.ord2 z).natAbs + Finset.univ.sup fun a => (v.ord2 (D a z)).natAbs) hzMem17
    refine ⟨(v.ordGe_ord_self z).mono ?_, fun a => (v.ordGe_ord_self (D a z)).mono ?_⟩
    · have := @Int.le_natAbs (-(v.ord2 z)); rw [Int.natAbs_neg] at this
      omega
    · have h2 : (v.ord2 (D a z)).natAbs ≤ Finset.univ.sup fun a => (v.ord2 (D a z)).natAbs :=
        Finset.le_sup (f := fun a => (v.ord2 (D a z)).natAbs) (Finset.mem_univ a)
      have := @Int.le_natAbs (-(v.ord2 (D a z))); rw [Int.natAbs_neg] at this
      omega
  have hint : ∀ g, IsIntegral (Algebra.adjoin k (Set.range (Fin.cons u p : Fin (t + 1) → K))) g →
      ∀ a, v.OrderGE (D a g) (-(c : ℤ)) := by
    intro g hg a
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 ((hZSpec g).1 hg)
    rw [← hf, map_sum]
    refine IndexSet.OrderGE.sum2 fun z hzMem17 => ?_
    have hr := nonneg_and_derivation_nonneg_on_adjoin v u p D h (f z : K) (f z).2
    rw [Subalgebra.smul_def, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have e1 := hr.1.mul ((hz z hzMem17).2 a)
    have e2 := (hz z hzMem17).1.mul (hr.2 a)
    simp only [zero_add, add_zero] at e1 e2
    exact e1.add e2
  refine ⟨c, fun a g hg => ?_⟩
  obtain ⟨s, hs1, hsi, hsDer⟩ := exists_uniformizing_element (Fin.cons u p : Fin (t + 1) → K) hH hg
  have hs0 : s ≠ 0 := by
    intro e; rw [e, map_zero] at hs1; exact zero_ne_one hs1
  have hsg := hint _ hsDer a
  have hIntegral := hint _ hsi a
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hsg
  have hMulLe63 : v.OrderGE (s * D a g) (0 + -(c : ℤ)) := by
    have : s * D a g = (s * D a g + g * D a s) - g * D a s := by ring
    rw [this, zero_add]
    have hComp35 := hg.mul hIntegral
    rw [zero_add] at hComp35
    exact hsg.sub2 hComp35
  refine IndexSet.OrderGE.of_const_mul_error hMulLe63 ?_
  rw [zero_add, v.ordGe_one_iff, hs1]
  exact lt_irrefl 1

theorem mem_placeRing_of_nonneg (v : IndexSet k K) (x : K) (hx : v.OrderGE x 0) : x ∈ placeRing v := by
  rw [IndexSet.ordGe_zero_iff] at hx
  exact (Valuation.mem_valuationSubring_iff _ _).2 hx

theorem residueMap_eq_residue_of_mem (v : IndexSet k K) (x : K) (hx : x ∈ placeRing v) :
    reduce2 v x = IsLocalRing.residue (placeRing v) ⟨x, hx⟩ := by
  simp [reduce2, hx]

theorem exists_poly_residue_vanishes [Algebra.EssFiniteType k K] (ht : Algebra.trdeg k K = (t + 1 : ℕ)) (v : IndexSet k K)
    (u : K) (p : Fin t → K) (D : Fin (t + 1) → Derivation k K K) (h : Frame2 v u p D) (x : K) (hx : v.OrderGE x 0) :
    ∃ G : Polynomial (MvPolynomial (Fin t) k), G ≠ 0 ∧
      G.eval₂ (MvPolynomial.aeval fun a => reduce2 v (p a)).toRingHom (reduce2 v x) = 0 := by
  set T : Fin (t + 1) → K := Fin.cons u p with hT
  have hu1 : v.OrderGE u 1 := (v.ordGe_iff.2 (Or.inr (by rw [h.ord])))
  have hb : IsTranscendenceBasis k T := isTranscendenceBasis_cons_of_residue_indep ht (by rw [h.ord]; exact one_ne_zero) h.ge h.ind
  have := finiteDimensional_over_transcendenceBasis T hb
  have hH := isDivisorialOver_of_frame ht v u p D h
  set ψ : MvPolynomial (Fin t) k →ₐ[k] ControlData v := MvPolynomial.aeval fun a => reduce2 v (p a) with hψ
  have hinj : Function.Injective ψ := (algebraicIndependent_iff_injective_aeval).1 h.ind
  set A := Algebra.adjoin k (Set.range T) with hA
  have hDomA : ∀ a ∈ A, v.OrderGE a 0 := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [hT] using hu1.mono (by norm_num)
      · simpa [hT] using h.ge j
    | algebraMap c => exact v.ordGe_zero_algebraMap c
    | add a b _ _ ha hb => exact ha.add hb
    | mul a b _ _ ha hb => simpa using ha.mul hb

  have hmem : ∀ a : A, (a : K) ∈ placeRing v := fun a => mem_placeRing_of_nonneg v a (hDomA a a.2)
  let f : A →+* placeRing v := (A.val.toRingHom).codRestrict (placeRing v) hmem
  let ρ : A →+* ControlData v := (IsLocalRing.residue (placeRing v)).comp f
  have hρ : ∀ a : A, ρ a = reduce2 v a := fun a => (residueMap_eq_residue_of_mem v a (hmem a)).symm
  have hrange : ∀ a : A, ρ a ∈ ψ.range := by
    rintro ⟨a, ha⟩
    rw [hρ]
    induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      refine Fin.cases ?_ (fun j => ?_) i
      · have : reduce2 v u = 0 := (ordGe_one_iff_residue_eq_zero v u (hu1.mono (by norm_num))).1 hu1
        simp [hT, this]
      · exact ⟨MvPolynomial.X j, by simp [hψ, hT]⟩
    | algebraMap c =>
      refine ⟨MvPolynomial.C c, ?_⟩
      rw [residueMap_eq_residue_of_mem v _ (algebra_map_mem_place_ring v c)]
      simp [hψ]
      rfl
    | add a b ha' hb' ha hb =>
      have e : reduce2 v (a + b) = reduce2 v a + reduce2 v b := by
        rw [residueMap_eq_residue_of_mem v _ (mem_placeRing_of_nonneg v _ (hDomA _ (A.add_mem ha' hb'))),
          residueMap_eq_residue_of_mem v a (mem_placeRing_of_nonneg v _ (hDomA _ ha')),
          residueMap_eq_residue_of_mem v b (mem_placeRing_of_nonneg v _ (hDomA _ hb')), ← map_add]
        rfl
      rw [e]; exact ψ.range.add_mem ha hb
    | mul a b ha' hb' ha hb =>
      have e : reduce2 v (a * b) = reduce2 v a * reduce2 v b := by
        rw [residueMap_eq_residue_of_mem v _ (mem_placeRing_of_nonneg v _ (hDomA _ (A.mul_mem ha' hb'))),
          residueMap_eq_residue_of_mem v a (mem_placeRing_of_nonneg v _ (hDomA _ ha')),
          residueMap_eq_residue_of_mem v b (mem_placeRing_of_nonneg v _ (hDomA _ hb')), ← map_mul]
        rfl
      rw [e]; exact ψ.range.mul_mem ha hb

  let ρ' : A →+* ψ.range := ρ.codRestrict ψ.range hrange
  have hint : ∀ z, v.OrderGE z 0 → IsIntegral A z → IsIntegral ψ.range (reduce2 v z) := by
    intro z hz ⟨P, hPMonic, hP⟩
    have hzMem := mem_placeRing_of_nonneg v z hz
    refine ⟨P.map ρ', hPMonic.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have e1 : (algebraMap ψ.range (ControlData v)).comp ρ' = (IsLocalRing.residue (placeRing v)).comp f := by
      ext a; rfl
    have e2 : P.eval₂ f ⟨z, hzMem⟩ = 0 := by
      apply Subtype.ext
      have := Polynomial.hom_eval₂ P f (SubringClass.subtype (placeRing v)) ⟨z, hzMem⟩
      simp only [SubringClass.coe_subtype] at this
      have hMulLe63 : (SubringClass.subtype (placeRing v)).comp f = algebraMap A K := by ext a; rfl
      rw [this, hMulLe63, hP]
      rfl
    rw [e1, residueMap_eq_residue_of_mem v z hzMem, ← Polynomial.hom_eval₂, e2, map_zero]
  obtain ⟨s, hs1, hsi, hsDer2⟩ := exists_uniformizing_element T hH hx
  have hs0 : v.OrderGE s 0 := v.ordGe_zero_iff.2 (le_of_eq hs1)
  have hsxDom : v.OrderGE (s * x) 0 := by simpa using hs0.mul hx
  have hrs : reduce2 v s ≠ 0 := by
    intro e
    have h1 := (ordGe_one_iff_residue_eq_zero v s hs0).2 e
    rw [v.ordGe_one_iff, hs1] at h1
    exact lt_irrefl _ h1
  have hmul : reduce2 v (s * x) = reduce2 v s * reduce2 v x := by
    rw [residueMap_eq_residue_of_mem v _ (mem_placeRing_of_nonneg v _ hsxDom), residueMap_eq_residue_of_mem v s (mem_placeRing_of_nonneg v _ hs0),
      residueMap_eq_residue_of_mem v x (mem_placeRing_of_nonneg v _ hx), ← map_mul]
    rfl
  have halg : IsAlgebraic ψ.range (reduce2 v x) :=
    IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hrs) (hint s hs0 hsi).isAlgebraic
      (hmul ▸ (hint _ hsxDom hsDer2).isAlgebraic)
  obtain ⟨G, hAlgIndep22, hGRoot⟩ := halg
  let e := AlgEquiv.ofInjective ψ hinj
  refine ⟨G.map e.symm.toAlgHom.toRingHom, (Polynomial.map_ne_zero_iff e.symm.injective).2 hAlgIndep22, ?_⟩
  rw [Polynomial.eval₂_map]
  have hComp35 : ψ.toRingHom.comp e.symm.toAlgHom.toRingHom = algebraMap ψ.range (ControlData v) := by
    ext w
    show ψ (e.symm w) = (w : ControlData v)
    rw [← AlgEquiv.ofInjective_apply ψ hinj, AlgEquiv.apply_symm_apply]
  rw [hComp35, ← Polynomial.aeval_def, hGRoot]

theorem exists_simple_residue_poly [Algebra.EssFiniteType k K] (ht : Algebra.trdeg k K = (t + 1 : ℕ)) (v : IndexSet k K)
    (u : K) (p : Fin t → K) (D : Fin (t + 1) → Derivation k K K) (h : Frame2 v u p D) (x : K) (hx : v.OrderGE x 0) :
    ∃ f : Polynomial K, (∀ i, f.coeff i ∈ Algebra.adjoin k (Set.range p)) ∧ v.OrderGE (f.eval x) 1 ∧
      ¬ v.OrderGE (f.derivative.eval x) 1 := by
  obtain ⟨G, hG, hAlgIndep22⟩ := exists_poly_residue_vanishes ht v u p D h x hx
  have hinj : Function.Injective (MvPolynomial.aeval fun a => reduce2 v (p a) : MvPolynomial (Fin t) k →ₐ[k] ControlData v) :=
    algebraicIndependent_iff_injective_aeval.1 h.ind
  obtain ⟨G', h1, h2⟩ := exists_poly_root_derivative_ne_zero (MvPolynomial.aeval fun a => reduce2 v (p a)).toRingHom hinj _ G hG hAlgIndep22
  refine ⟨G'.map (MvPolynomial.aeval p).toRingHom, fun i => ?_, ?_, ?_⟩
  · rw [Polynomial.coeff_map, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨_, rfl⟩
  · obtain ⟨e1, e2⟩ := eval_map_nonneg_and_residue_eval v p h.ge G' x hx
    exact (ordGe_one_iff_residue_eq_zero v _ e1).2 (e2.trans h1)
  · rw [Polynomial.derivative_map]
    obtain ⟨e1, e2⟩ := eval_map_nonneg_and_residue_eval v p h.ge (Polynomial.derivative G') x hx
    rw [ordGe_one_iff_residue_eq_zero v _ e1, e2]
    exact h2

theorem derivative_bound_step_down (v : IndexSet k K) (u : K) (p : Fin t → K) (D : Fin (t + 1) → Derivation k K K)
    (h : Frame2 v u p D) (hres : ∀ x, v.OrderGE x 0 → ∃ f : Polynomial K, (∀ i, f.coeff i ∈ Algebra.adjoin k (Set.range p)) ∧
      v.OrderGE (f.eval x) 1 ∧ ¬ v.OrderGE (f.derivative.eval x) 1) (c : ℕ)
    (hc : ∀ a g, v.OrderGE g 0 → v.OrderGE (D a g) (-((c + 1 : ℕ) : ℤ))) : ∀ a g, v.OrderGE g 0 → v.OrderGE (D a g) (-(c : ℤ)) := by
  intro a x hx
  obtain ⟨f, hfMonic, h1, h2⟩ := hres x hx
  have hu0 : u ≠ 0 := fun e => by have := h.ord; rw [e, v.order_zero4] at this; exact zero_ne_one this
  have hCoeffDom : ∀ i, v.OrderGE (D a (f.coeff i)) 0 := fun i =>
    (nonneg_and_derivation_nonneg_on_adjoin v u p D h _ (Algebra.adjoin_mono (by
      rintro _ ⟨j, rfl⟩; exact ⟨j.succ, Fin.cons_succ _ _ _⟩) (hfMonic i))).2 a
  set y := f.eval x / u with hy
  have hfy : f.eval x = u * y := by rw [hy, mul_div_cancel₀ _ hu0]
  have hy0 : v.OrderGE y 0 := by
    refine IndexSet.OrderGE.of_const_mul_error (m := 1) (n := 0) (by rw [← hfy]; simpa using h1) ?_
    rw [v.ordGe_iff_le_ord hu0, h.ord]; norm_num
  have hS : v.OrderGE (f.sum fun i b => x ^ i * D a b) 0 := by
    refine IndexSet.OrderGE.sum2 fun i _ => ?_
    simpa using (by simpa using hx.pow i : v.OrderGE (x ^ i) 0).mul (hCoeffDom i)
  have hDuDom : v.OrderGE (D a u) 0 := by
    have := h.dual a 0
    rw [Fin.cons_zero] at this
    rw [this]; split_ifs
    · exact v.ordGe_zero_one
    · exact v.order_ge_zero_left 0
  have hDf : v.OrderGE (D a (f.eval x)) (-(c : ℤ)) := by
    rw [hfy, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    refine IndexSet.OrderGE.add ?_ ((by simpa using hy0.mul hDuDom : v.OrderGE (y * D a u) 0).mono (by omega))
    have := (v.ordGe_ord_self u).mul (hc a y hy0)
    rw [h.ord] at this
    exact this.mono (by push_cast; omega)
  have hDerivDom : v.OrderGE (f.derivative.eval x * D a x) (0 + -(c : ℤ)) := by
    have e : f.derivative.eval x * D a x = D a (f.eval x) - f.sum fun i b => x ^ i * D a b := by
      rw [derivation_polynomial_eval2]; ring
    rw [e, zero_add]
    exact hDf.sub2 (hS.mono (by omega))
  exact IndexSet.OrderGE.of_const_mul_error hDerivDom (by simpa using h2)

theorem Frame2.derivation_control_of_frame [Algebra.EssFiniteType k K] (ht : Algebra.trdeg k K = (t + 1 : ℕ)) {v : IndexSet k K} {u : K}
    {p : Fin t → K} {D} (h : Frame2 v u p D) : CancelsOnSteps v D := by
  obtain ⟨c, hc⟩ := exists_uniform_derivative_bound ht v u p D h
  have hres := exists_simple_residue_poly ht v u p D h
  have key : ∀ n : ℕ, (∀ a g, v.OrderGE g 0 → v.OrderGE (D a g) (-(n : ℤ))) → CancelsOnSteps v D := by
    intro n
    induction n with
    | zero => intro hn a g hg; simpa using hn a g hg
    | succ n ih => intro hn; exact ih (derivative_bound_step_down v u p D h hres n hn)
  exact key c hc
theorem derivation_zpow_of_eq_one (V : Derivation k K K) (u : K) (hu : u ≠ 0) (hVu : V u = 1) (n : ℤ) :
    V (u ^ n) = (n : K) * u ^ (n - 1) := by
  cases n with
  | ofNat m =>
    cases m with
    | zero => simp
    | succ m =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, Derivation.leibniz_pow, hVu]
      have : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℕ) := by omega
      rw [this, zpow_natCast]
      simp [nsmul_eq_mul]
  | negSucc m =>
    have : Int.negSucc m - 1 = Int.negSucc (m + 1) := by omega
    rw [this, zpow_negSucc, zpow_negSucc, Derivation.leibniz_inv, Derivation.leibniz_pow, hVu]
    simp only [smul_eq_mul, nsmul_eq_mul, mul_one, Int.cast_negSucc]
    have hm : u ^ (m + 1) ≠ 0 := pow_ne_zero _ hu
    field_simp
    push_cast
    ring

theorem unit_add_small_ne_zero (v : IndexSet k K) (a b : K) (ha : a ≠ 0) (ha0 : v.ord2 a = 0) (hb : v.OrderGE b 1) :
    a + b ≠ 0 ∧ v.ord2 (a + b) = 0 := by
  have h1 : ¬ v.OrderGE (a + b) 1 := by
    intro h
    have := h.sub2 hb
    rw [add_sub_cancel_right, v.ordGe_iff_le_ord ha] at this
    omega
  have hNonzero : a + b ≠ 0 := fun e => h1 (by rw [e]; exact v.order_ge_zero_left 1)
  have h0 : v.OrderGE (a + b) 0 := ((v.ordGe_iff_le_ord ha).2 (by omega)).add (hb.mono (by omega))
  refine ⟨hNonzero, ?_⟩
  rw [v.ordGe_iff_le_ord hNonzero] at h0 h1
  omega
theorem derivation_ne_zero_and_ord_sub_one {v : IndexSet k K} {V : Derivation k K K} (hV : ∀ g, v.OrderGE g 0 → v.OrderGE (V g) 0) {u g : K} (hu : v.ord2 u = 1)
    (hVu : V u = 1) (hg : v.ord2 g ≠ 0) : V g ≠ 0 ∧ v.ord2 (V g) = v.ord2 g - 1 := by
  have : CharZero K := (RingHom.charZero_iff (algebraMap k K).injective).1 inferInstance
  have hu0 : u ≠ 0 := fun e => by rw [e, v.order_zero4] at hu; exact absurd hu (by norm_num)
  have hg0 : g ≠ 0 := fun e => hg (by rw [e, v.order_zero4])
  set n := v.ord2 g with hn
  have hUnPowNe : u ^ n ≠ 0 := zpow_ne_zero _ hu0
  set w := g / u ^ n with hw
  have hw0 : w ≠ 0 := div_ne_zero hg0 hUnPowNe
  have hwo : v.ord2 w = 0 := by
    rw [hw, v.order_div2 hg0 hUnPowNe, v.order_zpow2, hu]; ring
  have hgEq : g = u ^ n * w := by rw [hw]; field_simp
  have hVg : V g = u ^ (n - 1) * (n * w + u * V w) := by
    rw [hgEq, Derivation.leibniz, derivation_zpow_of_eq_one V u hu0 hVu n, smul_eq_mul, smul_eq_mul]
    have : u ^ n = u ^ (n - 1) * u := by
      rw [← zpow_add_one₀ hu0]; ring_nf
    rw [this]; ring
  have hnNe : (n : K) ≠ 0 := Int.cast_ne_zero.2 hg
  have hnwNe : (n : K) * w ≠ 0 := mul_ne_zero hnNe hw0
  have hnwOrd : v.ord2 ((n : K) * w) = 0 := by
    rw [v.order_mul6 hnNe hw0, hwo]
    have : (n : K) = algebraMap k K (n : k) := by simp
    rw [this, v.order_algebra_map]; simp
  have hb : v.OrderGE (u * V w) 1 := by
    have h1 : v.OrderGE u 1 := by have := v.ordGe_ord_self u; rwa [hu] at this
    have h2 : v.OrderGE (V w) 0 := hV w ((v.ordGe_iff_le_ord hw0).2 (by omega))
    simpa using h1.mul h2
  obtain ⟨hc0, hcOrd⟩ := unit_add_small_ne_zero v _ _ hnwNe hnwOrd hb
  have hp : u ^ (n - 1) ≠ 0 := zpow_ne_zero _ hu0
  refine ⟨by rw [hVg]; exact mul_ne_zero hp hc0, ?_⟩
  rw [hVg, v.order_mul6 hp hc0, hcOrd, v.order_zpow2, hu]; ring
theorem jacobianDet_chain_rule {D D' : Fin τ → Derivation k K K} {s : Fin τ → K} (h : ∀ a x, D a x = ∑ b, D a (s b) * D' b x)
    (y : Fin τ → K) : base_scale_input D y = base_scale_input D s * base_scale_input D' y := by
  unfold base_scale_input
  rw [← Matrix.det_mul]
  congr 1
  ext a b
  simp only [Matrix.of_apply, Matrix.mul_apply, h a (y b)]
open Polynomial in
theorem derivation_aeval_of_kills_subalgebra (A : Subalgebra k K) (E : Derivation k K K) (hE : ∀ a : A, E (a : K) = 0) (x : K)
    (p : A[X]) : E (aeval x p) = aeval x (derivative p) * E x := by
  induction p using Polynomial.induction_on with
  | C a => simp [hE]
  | add p q hp hq => simp [hp, hq, add_mul]
  | monomial n a h =>
    have e1 : aeval x (Polynomial.C a * Polynomial.X ^ (n + 1)) = (a : K) * x ^ (n + 1) := by simp
    rw [e1, Derivation.leibniz, Derivation.leibniz_pow, hE]
    simp [derivative_C_mul_X_pow]
    ring

open Polynomial in
theorem derivation_eq_zero_of_isAlgebraic5 (A : Subalgebra k K) (E : Derivation k K K) (hE : ∀ a : A, E (a : K) = 0) {x : K}
    (hx : IsAlgebraic A x) : E x = 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨p, hp0, hpx⟩ := hx
  suffices H : ∀ n, ∀ q : A[X], q.natDegree = n → q ≠ 0 → aeval x q = 0 → E x = 0 from H _ p rfl hp0 hpx
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro q hqMonic hqRoot hqBound
    by_cases hd : aeval x (derivative q) = 0
    · by_cases hq' : derivative q = 0
      · exfalso
        have h0 : q.natDegree = 0 := Polynomial.derivative_eq_zero.mp hq'
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hqBound hqRoot
        simp only [Polynomial.aeval_C] at hqBound
        apply hqRoot
        have hc : q.coeff 0 = 0 := (FaithfulSMul.algebraMap_injective A K) (by rw [hqBound, map_zero])
        rw [hc, Polynomial.C_0]
      · have hlt : (derivative q).natDegree < n := by
          rw [← hqMonic]
          apply natDegree_derivative_lt
          intro h0
          exact hq' (derivative_of_natDegree_zero h0)
        exact ih _ hlt _ rfl hq' hd
    · have := derivation_aeval_of_kills_subalgebra A E hE x q
      rw [hqBound, map_zero] at this
      exact (mul_eq_zero.mp this.symm).resolve_left hd
theorem jacobian_ne_zero_of_transcendence_basis2 {D : Fin τ → Derivation k K K} {s s' : Fin τ → K} (h : ∀ a b, D a (s b) = if a = b then 1 else 0)
    (hs' : IsTranscendenceBasis k s') : base_scale_input D s' ≠ 0 := by
  classical
  intro h0
  unfold base_scale_input at h0
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  have hE : ∀ x, (∑ a, c a • D a) x = ∑ a, c a * D a x := by
    intro x
    have key : ∀ S : Finset (Fin τ), (∑ a ∈ S, c a • D a) x = ∑ a ∈ S, c a * D a x := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert i S hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, Derivation.smul_apply, ih, smul_eq_mul]
    exact key Finset.univ
  have hSumZero5 : ∀ b, (∑ a, c a • D a) (s' b) = 0 := by
    intro b
    rw [hE]
    have := congrFun hc b
    simpa [Matrix.vecMul, dotProduct] using this
  have hA : ∀ a : Algebra.adjoin k (Set.range s'), (∑ a, c a • D a) (a : K) = 0 := by
    intro a
    have := Derivation.eqOn_adjoin (D1 := ∑ a, c a • D a) (D2 := 0) (s := Set.range s')
      (by rintro _ ⟨b, rfl⟩; simp only [Derivation.zero_apply]; exact hSumZero5 b) a.2
    simpa using this
  have halg := hs'.isAlgebraic
  apply hc0
  funext b
  have := derivation_eq_zero_of_isAlgebraic5 _ _ hA (halg.isAlgebraic (s b))
  rw [hE] at this
  simpa [h] using this
theorem Frame2.jacobianDet_cons_eq_first {v : IndexSet k K} {u : K} {p : Fin t → K} {D} (h : Frame2 v u p D) (x : K) :
    base_scale_input D (Fin.cons x p) = D 0 x := by
  have h0 : ∀ j : Fin t, D 0 (p j) = 0 := by
    intro j
    have hd := h.dual 0 j.succ
    simpa [(Fin.succ_ne_zero j).symm] using hd
  have hSubmatrix : (Matrix.of fun a b => D a ((Fin.cons x p : Fin (t + 1) → K) b)).submatrix Fin.succ
      (Fin.succAbove 0) = 1 := by
    ext a b
    have hd := h.dual a.succ b.succ
    simp only [Fin.cons_succ, Fin.succ_inj] at hd
    simp [Matrix.one_apply, hd]
  unfold base_scale_input
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, hSubmatrix]
  simp [h0]
theorem det_nonneg_of_entries_nonneg {v : IndexSet k K} {n : ℕ} (M : Matrix (Fin n) (Fin n) K)
    (hM : ∀ a b, v.OrderGE (M a b) 0) : v.OrderGE M.det 0 := by
  let M' : Matrix (Fin n) (Fin n) (placeRing v) := fun a b =>
    ⟨M a b, (Valuation.mem_valuationSubring_iff _ _).2 (v.ordGe_zero_iff.1 (hM a b))⟩
  have h1 : ((placeRing v).subtype).mapMatrix M' = M := by
    ext a b; rfl
  have h2 := RingHom.map_det (placeRing v).subtype M'
  rw [h1] at h2
  rw [v.ordGe_zero_iff, ← h2]
  exact (Valuation.mem_valuationSubring_iff _ _).1 (M'.det).2
theorem Frame2.jacobianDet_ne_zero_and_ord [Algebra.EssFiniteType k K] (ht : Algebra.trdeg k K = (t + 1 : ℕ)) {v : IndexSet k K} {u u' : K}
    {p p' : Fin t → K} {D} (h : Frame2 v u p D) (hu : v.ord2 u' ≠ 0) (hp : ∀ a, v.OrderGE (p' a) 0)
    (hi : AlgebraicIndependent k fun a => reduce2 v (p' a)) :
    base_scale_input D (Fin.cons u' p') ≠ 0 ∧ v.ord2 (base_scale_input D (Fin.cons u' p')) = v.ord2 u' - 1 := by
  classical
  have hu1 : v.ord2 u ≠ 0 := by rw [h.ord]; norm_num
  have hs' : IsTranscendenceBasis k (Fin.cons u p' : Fin (t + 1) → K) := isTranscendenceBasis_cons_of_residue_indep ht hu1 hp hi
  have hs : IsTranscendenceBasis k (Fin.cons u p : Fin (t + 1) → K) := isTranscendenceBasis_cons_of_residue_indep ht hu1 h.ge h.ind
  obtain ⟨D', hD'⟩ := exists_dual_derivations hs'
  have h' : Frame2 v u p' D' := ⟨h.ord, hp, hi, hD'⟩
  have hK : CancelsOnSteps v D := Frame2.derivation_control_of_frame ht h
  have hK' : CancelsOnSteps v D' := Frame2.derivation_control_of_frame ht h'
  have e1 : base_scale_input D (Fin.cons u' p') = base_scale_input D (Fin.cons u p') * D' 0 u' := by
    rw [← Frame2.jacobianDet_cons_eq_first h' u']
    exact jacobianDet_chain_rule (fun a x => (dual_derivations_commute2 hs' hD').2 (D a) x) _
  have e2 : base_scale_input D' (Fin.cons u p') = base_scale_input D' (Fin.cons u p) * base_scale_input D (Fin.cons u p') :=
    jacobianDet_chain_rule (fun a x => (dual_derivations_commute2 hs h.dual).2 (D' a) x) _
  have hMulLe63 : base_scale_input D' (Fin.cons u p') = 1 := by
    rw [Frame2.jacobianDet_cons_eq_first h' u]; simpa using hD' 0 0
  have hu0 : v.OrderGE u 0 := v.ordGe_iff.2 (Or.inr (by rw [h.ord]; norm_num))
  have hy : ∀ b, v.OrderGE ((Fin.cons u p' : Fin (t + 1) → K) b) 0 := fun b => by
    refine Fin.cases ?_ ?_ b <;> simp [hu0, hp]
  have hy2 : ∀ b, v.OrderGE ((Fin.cons u p : Fin (t + 1) → K) b) 0 := fun b => by
    refine Fin.cases ?_ ?_ b <;> simp [hu0, h.ge]
  have g1 : v.OrderGE (base_scale_input D (Fin.cons u p')) 0 := by
    unfold base_scale_input
    exact det_nonneg_of_entries_nonneg _ fun a b => by simpa using hK a _ (hy b)
  have g2 : v.OrderGE (base_scale_input D' (Fin.cons u p)) 0 := by
    unfold base_scale_input
    exact det_nonneg_of_entries_nonneg _ fun a b => by simpa using hK' a _ (hy2 b)
  have hComp35 : base_scale_input D' (Fin.cons u p) * base_scale_input D (Fin.cons u p') = 1 := e2.symm.trans hMulLe63
  have hm0 : base_scale_input D (Fin.cons u p') ≠ 0 := right_ne_zero_of_mul_eq_one hComp35
  have hDetNe : base_scale_input D' (Fin.cons u p) ≠ 0 := left_ne_zero_of_mul_eq_one hComp35
  have hOrdEq := congrArg v.ord2 hComp35
  rw [v.order_mul6 hDetNe hm0, v.order_one6] at hOrdEq
  have hOrdGe := (v.ordGe_iff_le_ord hm0).1 g1
  have hOrdGeP := (v.ordGe_iff_le_ord hDetNe).1 g2
  have hm : v.ord2 (base_scale_input D (Fin.cons u p')) = 0 := by omega
  have hd := derivation_ne_zero_and_ord_sub_one (V := D' 0) (fun g hg => hK' 0 g hg) h.ord (by simpa using hD' 0 0) hu
  refine ⟨?_, ?_⟩
  · rw [e1]; exact mul_ne_zero hm0 hd.1
  · rw [e1, v.order_mul6 hm0 hd.1, hm, hd.2]; ring
theorem mem_and_derivation_mem_of_adjoin (E : IntermediateField k K) (s : Set K) (hs : s ⊆ E)
    (V : Derivation k K K) (hV : ∀ x ∈ s, V x ∈ E) (y : K) (hy : y ∈ adjoin k s) :
    y ∈ E ∧ V y ∈ E := by
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx => exact ⟨hs hx, hV x hx⟩
  | algebraMap c => exact ⟨E.algebraMap_mem c, by rw [V.map_algebraMap]; exact zero_mem _⟩
  | add x y _ _ h1 h2 => exact ⟨add_mem h1.1 h2.1, by rw [map_add]; exact add_mem h1.2 h2.2⟩
  | inv x _ h1 =>
    refine ⟨inv_mem h1.1, ?_⟩
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem h1.1) 2)) h1.2
  | mul x y _ _ h1 h2 =>
    refine ⟨mul_mem h1.1 h2.1, ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem h1.1 h2.2) (mul_mem h2.1 h1.2)

theorem aeval_mem_and_derivation_aeval_sub_mem (E : IntermediateField k K) (s : Set K) (hs : s ⊆ E)
    (V : Derivation k K K) (hV : ∀ x ∈ s, V x ∈ E) (x : K) (hx : x ∈ E)
    (q : Polynomial (adjoin k s)) :
    Polynomial.aeval x q ∈ E ∧
      V (Polynomial.aeval x q) - Polynomial.aeval x (Polynomial.derivative q) * V x ∈ E := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    refine ⟨by rw [map_add]; exact add_mem hp.1 hq.1, ?_⟩
    have : V (Polynomial.aeval x (p + q)) - Polynomial.aeval x (Polynomial.derivative (p + q)) * V x
        = (V (Polynomial.aeval x p) - Polynomial.aeval x (Polynomial.derivative p) * V x)
          + (V (Polynomial.aeval x q) - Polynomial.aeval x (Polynomial.derivative q) * V x) := by
      simp only [map_add]; ring
    rw [this]; exact add_mem hp.2 hq.2
  | monomial n a =>
    have ha := mem_and_derivation_mem_of_adjoin E s hs V hV (a : K) a.2
    have e1 : Polynomial.aeval x (Polynomial.monomial n a) = (a : K) * x ^ n := by
      rw [Polynomial.aeval_monomial]; rfl
    have e2 : Polynomial.aeval x (Polynomial.derivative (Polynomial.monomial n a))
        = (a : K) * (n : K) * x ^ (n - 1) := by
      rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial, map_mul, map_natCast]; rfl
    refine ⟨by rw [e1]; exact mul_mem ha.1 (pow_mem hx n), ?_⟩
    have hMulLe63 : V (Polynomial.aeval x (Polynomial.monomial n a))
        - Polynomial.aeval x (Polynomial.derivative (Polynomial.monomial n a)) * V x
        = x ^ n * V (a : K) := by
      rw [e1, e2, Derivation.leibniz, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul]; ring
    rw [hMulLe63]; exact mul_mem (pow_mem hx n) ha.2

theorem derivation_mem_of_algebraic3 (E : IntermediateField k K) (s : Set K) (hs : s ⊆ E)
    (hE : ∀ x ∈ E, IsAlgebraic (adjoin k s) x)
    (V : Derivation k K K) (hV : ∀ x ∈ s, V x ∈ E) (x : K) (hx : x ∈ E) : V x ∈ E := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : CharZero (adjoin k s) := charZero_of_injective_algebraMap (algebraMap k (adjoin k s)).injective
  have hint : IsIntegral (adjoin k s) x := (hE x hx).isIntegral
  set p := minpoly (adjoin k s) x
  have hsep : p.Separable := (minpoly.irreducible hint).separable
  have h0 : Polynomial.aeval x p = 0 := minpoly.aeval _ _
  have hd := hsep.aeval_derivative_ne_zero h0
  have hP := aeval_mem_and_derivation_aeval_sub_mem E s hs V hV x hx p
  have hQ := (aeval_mem_and_derivation_aeval_sub_mem E s hs V hV x hx (Polynomial.derivative p)).1
  rw [h0, V.map_zero, zero_sub] at hP
  have : V x = -(-(Polynomial.aeval x (Polynomial.derivative p) * V x)) / Polynomial.aeval x (Polynomial.derivative p) := by
    field_simp
  rw [this]
  exact div_mem (neg_mem hP.2) hQ

theorem exists_restrict_derivation3 (E : IntermediateField k K) (s : Set K) (hs : s ⊆ E) (hE : ∀ x ∈ E, IsAlgebraic (adjoin k s) x)
    (V : Derivation k K K) (hV : ∀ x ∈ s, V x ∈ E) : ∃ V' : Derivation k E E, ∀ x, (V' x : K) = V x := by
  have key : ∀ x : E, V x ∈ E := fun x => derivation_mem_of_algebraic3 E s hs hE V hV x x.2
  refine ⟨{
      toFun := fun x => ⟨V x, key x⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun c x => by ext; simp
      map_one_eq_zero' := by ext; simp
      leibniz' := fun a b => by ext; simp [Derivation.leibniz] }, fun x => rfl⟩
theorem derivation_eq_zero_on_adjoin3 (s : Set K) (V : Derivation k K K) (hV : ∀ x ∈ s, V x = 0) {y : K}
    (hy : y ∈ adjoin k s) : V y = 0 := by
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx => exact hV x hx
  | algebraMap x => exact V.map_algebraMap x
  | add x y _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
  | inv x _ h => rw [Derivation.leibniz_inv, h, smul_zero]
  | mul x y _ _ h1 h2 => rw [Derivation.leibniz, h1, h2, smul_zero, smul_zero, add_zero]

theorem derivation_aeval_of_kills_field (F : IntermediateField k K) (V : Derivation k K K) (hF : ∀ y ∈ F, V y = 0)
    (x : K) (q : Polynomial F) :
    V (Polynomial.aeval x q) = Polynomial.aeval x (Polynomial.derivative q) * V x := by
  induction q using Polynomial.induction_on' with
  | add p q h1 h2 => simp only [map_add, h1, h2, add_mul]
  | monomial n a =>
    have ha : V (algebraMap F K a) = 0 := hF _ a.2
    rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      Derivation.leibniz, Derivation.leibniz_pow, ha, smul_zero, add_zero]
    simp only [IntermediateField.algebraMap_apply, smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

theorem derivation_eq_zero_of_algebraic_over_adjoin (s : Set K) (V : Derivation k K K) (hV : ∀ x ∈ s, V x = 0) {x : K} (hx : IsAlgebraic (adjoin k s) x) :
    V x = 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  set F := adjoin k s
  have hF : ∀ y ∈ F, V y = 0 := fun y hy => derivation_eq_zero_on_adjoin3 s V hV hy
  have hint : IsIntegral F x := hx.isIntegral
  have hsep : (minpoly F x).Separable := (minpoly.irreducible hint).separable
  have h0 : Polynomial.aeval x (minpoly F x) = 0 := minpoly.aeval F x
  have hd := hsep.aeval_derivative_ne_zero h0
  have := derivation_aeval_of_kills_field F V hF x (minpoly F x)
  rw [h0, map_zero] at this
  exact (mul_eq_zero.mp this.symm).resolve_left hd
theorem pow_mul_derivation_identity (D : Derivation k K K) (Δ x : K) (m : ℕ) :
    Δ ^ (m + 2) * D x = Δ * (Δ * D (Δ ^ m * x)) - (m : K) * (Δ * D Δ) * (Δ ^ m * x) := by
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  rcases m with _ | m
  · simp
    ring
  · simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast
    ring

theorem pow_mul_shiftDerivation_mem (B : Subalgebra k K) (D : ι → Derivation k K K) {Δ : K} (hΔ : Δ ∈ B) (h : ∀ a, ∀ g ∈ B, Δ * D a g ∈ B)
    (l : List ι) {g : K} (hg : g ∈ B) : Δ ^ (2 * l.length) * shiftDerivation D l g ∈ B := by
  induction l with
  | nil => simpa [shiftDerivation] using hg
  | cons a l ih =>
    have e : shiftDerivation D (a :: l) g = D a (shiftDerivation D l g) := rfl
    rw [e, List.length_cons, show 2 * (l.length + 1) = 2 * l.length + 2 by ring, pow_mul_derivation_identity]
    exact B.sub_mem (B.mul_mem hΔ (h a _ ih)) (B.mul_mem (B.mul_mem (Subalgebra.natCast_mem B _) (h a Δ hΔ)) ih)
theorem span_iteratedDerivatives_eq_top {i : ℕ} (D : Fin t → Derivation k K K) (V : Set K) (h : ∀ a : (Fin t →₀ ℕ) →₀ K,
    (∀ α ∈ a.support, α.degree ≤ i) → (∀ g ∈ V, (a.sum fun α r => r * shiftDerivation D α.toMultiset.toList g) = 0) → a = 0) :
    Submodule.span K ((fun g : K => fun α : BoundedMultiIndex t i => shiftDerivation D α.1.toMultiset.toList g) '' V) = ⊤ := by
  classical
  set Φ : K → BoundedMultiIndex t i → K := fun g α => shiftDerivation D α.1.toMultiset.toList g with hΦ
  by_contra hNonzero
  obtain ⟨x, hx⟩ : ∃ x : BoundedMultiIndex t i → K, x ∉ Submodule.span K (Φ '' V) := by
    by_contra hc
    push Not at hc
    exact hNonzero (Submodule.eq_top_iff'.2 hc)
  obtain ⟨f, hfx, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  set c : BoundedMultiIndex t i → K := fun α => f (Pi.single α 1) with hc
  have hfc : ∀ y : BoundedMultiIndex t i → K, f y = ∑ α, c α * y α := by
    intro y
    rw [LinearMap.pi_apply_eq_sum_univ f y]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [smul_eq_mul, mul_comm, hc]
    congr 2
    ext β
    simp [Pi.single_apply, eq_comm]
  let e : BoundedMultiIndex t i → (Fin t →₀ ℕ) := fun α => α.1
  have he : Function.Injective e := fun α β hαβ => Subtype.ext hαβ
  let c' : BoundedMultiIndex t i →₀ K := Finsupp.equivFunOnFinite.symm c
  have hc' : ∀ α, c' α = c α := fun α => rfl
  set a : (Fin t →₀ ℕ) →₀ K := Finsupp.mapDomain e c' with ha
  have hsum : ∀ g, (a.sum fun α r => r * shiftDerivation D α.toMultiset.toList g) = f (Φ g) := by
    intro g
    rw [ha, Finsupp.sum_mapDomain_index_inj he, Finsupp.sum_fintype _ _ (by simp), hfc]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hc']
  have hsupp : ∀ α ∈ a.support, α.degree ≤ i := by
    intro α hα
    have := Finsupp.mapDomain_support hα
    simp only [Finset.mem_image] at this
    obtain ⟨β, -, rfl⟩ := this
    exact β.2
  have hV : ∀ g ∈ V, (a.sum fun α r => r * shiftDerivation D α.toMultiset.toList g) = 0 := by
    intro g hg
    rw [hsum]
    have : f (Φ g) ∈ Submodule.map f (Submodule.span K (Φ '' V)) :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨g, hg, rfl⟩)
    rw [hf] at this
    exact (Submodule.mem_bot K).1 this
  have h0 := h a hsupp hV
  have hc0 : c = 0 := by
    have h1 : c' = 0 := by
      apply Finsupp.mapDomain_injective he
      rw [← ha, h0, Finsupp.mapDomain_zero]
    funext α
    rw [← hc', h1]
    rfl
  apply hfx
  rw [hfc]
  simp [hc0]

theorem exists_wronskian_ne_zero2 {i : ℕ} (D : Fin t → Derivation k K K) (V : Set K) (h : ∀ a : (Fin t →₀ ℕ) →₀ K,
    (∀ α ∈ a.support, α.degree ≤ i) → (∀ g ∈ V, (a.sum fun α r => r * shiftDerivation D α.toMultiset.toList g) = 0) → a = 0) :
    ∃ g : BoundedMultiIndex t i → K, (∀ β, g β ∈ V) ∧ multivariateWronskian D g ≠ 0 := by
  classical
  have hDerivSpan := span_iteratedDerivatives_eq_top D V h
  set Φ : K → BoundedMultiIndex t i → K := fun g α => shiftDerivation D α.1.toMultiset.toList g with hΦ
  obtain ⟨b, hbs, hSpanEq, hli⟩ := exists_linearIndependent K (Φ '' V)
  have htop : ⊤ ≤ Submodule.span K (Set.range ((↑) : b → BoundedMultiIndex t i → K)) := by
    rw [Subtype.range_coe, hSpanEq, hDerivSpan]
  let B := Module.Basis.mk hli htop
  let e : b ≃ BoundedMultiIndex t i := B.indexEquiv (Pi.basisFun K (BoundedMultiIndex t i))
  have hmem : ∀ β : BoundedMultiIndex t i, ∃ g ∈ V, Φ g = (e.symm β).1 := fun β => hbs (e.symm β).2
  choose g hgV hLocal29 using hmem
  refine ⟨g, hgV, ?_⟩
  have hcols : LinearIndependent K fun β => Φ (g β) := by
    have : (fun β => Φ (g β)) = (fun w : b => (w : BoundedMultiIndex t i → K)) ∘ e.symm := by
      funext β
      exact hLocal29 β
    rw [this]
    exact hli.comp _ e.symm.injective
  unfold multivariateWronskian
  have hu : IsUnit (Matrix.of fun α β : BoundedMultiIndex t i => shiftDerivation D α.1.toMultiset.toList (g β)) := by
    rw [← Matrix.linearIndependent_cols_iff_isUnit]
    convert hcols using 1
    funext β α
    rfl
  exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero

end
end BoundContext
