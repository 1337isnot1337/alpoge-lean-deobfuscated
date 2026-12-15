/- Reading edition
Proves coefficient norm inequalities and explicit polynomial size bounds for arithmetic,
renaming, differentiation and determinants, and extracts vanishing relations with a
nonzero partial derivative.
-/

module
public import P.Vojta.E.EffectiveGrowthAndPolynomialPredicates
public import P.Consequences.C.ControlledPolynomialDifferentiation

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta
open MvPolynomial

section Norm
variable {σ : Type}

def coeffL1Norm (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem coeff_l1_norm_eq_sum_of_support_subset2 {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)} (h : P.support ⊆ s) :
    coeffL1Norm P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [notMem_support_iff.mp ha, Int.natAbs_zero]

theorem coeff_l1_norm_add_le (P Q : MvPolynomial σ ℤ) : coeffL1Norm (P + Q) ≤ coeffL1Norm P + coeffL1Norm Q := by
  classical
  rw [coeff_l1_norm_eq_sum_of_support_subset2 (s := P.support ∪ Q.support) support_add,
    coeff_l1_norm_eq_sum_of_support_subset2 (P := P) Finset.subset_union_left,
    coeff_l1_norm_eq_sum_of_support_subset2 (P := Q) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem coeff_l1_norm_neg (P : MvPolynomial σ ℤ) : coeffL1Norm (-P) = coeffL1Norm P := by
  simp [coeffL1Norm, support_neg, Int.natAbs_neg]

theorem coeff_l1_norm_sum_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffL1Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffL1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffL1Norm]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coeff_l1_norm_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem coeff_l1_norm_monomial (d : σ →₀ ℕ) (c : ℤ) : coeffL1Norm (monomial d c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [coeffL1Norm, hc]
  · simp [coeffL1Norm, support_monomial, hc]

theorem coeff_l1_norm_monomial_mul_le (a : σ →₀ ℕ) (c : ℤ) (Q : MvPolynomial σ ℤ) :
    coeffL1Norm (monomial a c * Q) ≤ c.natAbs * coeffL1Norm Q := by
  classical
  have hs : (monomial a c * Q).support ⊆ Q.support.image (a + ·) := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, coeff_monomial_mul'] at hm
    split_ifs at hm with ham
    · refine Finset.mem_image.2 ⟨m - a, ?_, add_tsub_cancel_of_le ham⟩
      rw [MvPolynomial.mem_support_iff]
      exact right_ne_zero_of_mul hm
    · exact absurd rfl hm
  rw [coeff_l1_norm_eq_sum_of_support_subset2 hs, Finset.sum_image fun x _ y _ h => add_left_cancel h, coeffL1Norm,
    Finset.mul_sum]
  exact (Finset.sum_congr rfl fun b _ => by rw [coeff_monomial_mul, Int.natAbs_mul]).le

theorem coeff_l1_norm_mul_le (P Q : MvPolynomial σ ℤ) : coeffL1Norm (P * Q) ≤ coeffL1Norm P * coeffL1Norm Q := by
  calc coeffL1Norm (P * Q) = coeffL1Norm (∑ a ∈ P.support, monomial a (P.coeff a) * Q) := by
        rw [← Finset.sum_mul, ← as_sum]
    _ ≤ ∑ a ∈ P.support, coeffL1Norm (monomial a (P.coeff a) * Q) := coeff_l1_norm_sum_le _ _
    _ ≤ ∑ a ∈ P.support, (P.coeff a).natAbs * coeffL1Norm Q :=
        Finset.sum_le_sum fun a _ => coeff_l1_norm_monomial_mul_le _ _ _
    _ = coeffL1Norm P * coeffL1Norm Q := by rw [← Finset.sum_mul]; rfl

theorem coeff_l1_norm_rename_le2 {τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) :
    coeffL1Norm (rename f P) ≤ coeffL1Norm P := by
  calc coeffL1Norm (rename f P) = coeffL1Norm (∑ a ∈ P.support, monomial (a.mapDomain f) (P.coeff a)) := by
        conv_lhs => rw [as_sum P]
        rw [map_sum]
        simp only [rename_monomial]
    _ ≤ ∑ a ∈ P.support, coeffL1Norm (monomial (a.mapDomain f) (P.coeff a)) := coeff_l1_norm_sum_le _ _
    _ = coeffL1Norm P := Finset.sum_congr rfl fun a _ => coeff_l1_norm_monomial _ _

end Norm

section Bounded
variable {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

theorem bounded_iff : Bounded2 g P ↔ P.totalDegree ≤ g ∧ coeffL1Norm P ≤ 2 ^ g := Iff.rfl

theorem Bounded2.mono (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem bounded_zero (g : ℕ) : Bounded2 g (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩

theorem bounded_C (c : ℤ) (hc : c.natAbs ≤ 2 ^ g) : Bounded2 g (C c : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_C c).le.trans (Nat.zero_le g), ?_⟩
  change coeffL1Norm _ ≤ _
  rw [C_apply, coeff_l1_norm_monomial]
  exact hc

theorem bounded_one (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  rw [← C_1]
  exact bounded_C 1 (by simpa using Nat.one_le_two_pow)

theorem bounded_X_pow (i : σ) (N : ℕ) : Bounded2 N (X i ^ N : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X_pow], ?_⟩
  change coeffL1Norm _ ≤ _
  rw [X_pow_eq_monomial, coeff_l1_norm_monomial]
  exact Nat.one_le_two_pow

theorem bounded_X (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) := by
  simpa using bounded_X_pow i 1

theorem Bounded2.neg2 (hP : Bounded2 g P) : Bounded2 g (-P) := by
  rw [bounded_iff] at hP ⊢
  rwa [totalDegree_neg, coeff_l1_norm_neg]

theorem Bounded2.add (hP : Bounded2 g P) (hQ : Bounded2 g Q) : Bounded2 (g + 1) (P + Q) := by
  rw [bounded_iff] at hP hQ ⊢
  refine ⟨(totalDegree_add P Q).trans
    (max_le (hP.1.trans (Nat.le_succ g)) (hQ.1.trans (Nat.le_succ g))), ?_⟩
  calc coeffL1Norm (P + Q) ≤ coeffL1Norm P + coeffL1Norm Q := coeff_l1_norm_add_le P Q
    _ ≤ 2 ^ g + 2 ^ g := Nat.add_le_add hP.2 hQ.2
    _ = 2 ^ (g + 1) := by rw [pow_succ, mul_two]

theorem Bounded2.sub2 (hP : Bounded2 g P) (hQ : Bounded2 g Q) : Bounded2 (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact hP.add hQ.neg2

theorem Bounded2.mul (hP : Bounded2 g P) (hQ : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) := by
  rw [bounded_iff] at hP hQ ⊢
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  calc coeffL1Norm (P * Q) ≤ coeffL1Norm P * coeffL1Norm Q := coeff_l1_norm_mul_le P Q
    _ ≤ 2 ^ g * 2 ^ g' := Nat.mul_le_mul hP.2 hQ.2
    _ = 2 ^ (g + g') := (pow_add 2 g g').symm

theorem Bounded2.sum2 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, Bounded2 g (f i)) : Bounded2 (g + s.card) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bounded_zero g
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, ← add_assoc]
    exact ((h i (Finset.mem_insert_self i s)).mono (Nat.le_add_right g s.card)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Bounded2.abelianProd {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, Bounded2 g (f i)) : Bounded2 (s.card * g) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bounded_one 0
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul,
      Nat.add_comm (s.card * g) g]
    exact (h i (Finset.mem_insert_self i s)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Bounded2.rename {τ : Type} (f : σ → τ) (hP : Bounded2 g P) :
    Bounded2 g (MvPolynomial.rename f P) := by
  rw [bounded_iff] at hP ⊢
  exact ⟨(totalDegree_rename_le f P).trans hP.1, (coeff_l1_norm_rename_le2 f P).trans hP.2⟩

theorem Bounded2.pderiv2 (i : σ) (hP : Bounded2 g P) :
    Bounded2 (2 * g) (MvPolynomial.pderiv i P) := by
  classical
  obtain ⟨hdeg, hsum⟩ := hP
  have hExpansion23 : MvPolynomial.pderiv i P =
      ∑ a ∈ P.support, monomial (a - Finsupp.single i 1) (P.coeff a * a i) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    simp only [pderiv_monomial]
  have hSupportDegree2 : ∀ a ∈ P.support, Finsupp.degree a ≤ g :=
    fun a ha => (le_totalDegree ha).trans hdeg
  rw [hExpansion23]
  refine ⟨totalDegree_finsetSum_le fun a ha => ?_, ?_⟩
  · refine (totalDegree_monomial_le _ _).trans ((Finsupp.degree_mono tsub_le_self).trans ?_)
    exact (hSupportDegree2 a ha).trans (Nat.le_mul_of_pos_left g two_pos)
  · refine (coeff_l1_norm_sum_le _ _).trans ?_
    simp only [coeff_l1_norm_monomial, Int.natAbs_mul, Int.natAbs_natCast]
    calc ∑ a ∈ P.support, (P.coeff a).natAbs * a i ≤ ∑ a ∈ P.support, (P.coeff a).natAbs * g :=
          Finset.sum_le_sum fun a ha =>
            Nat.mul_le_mul_left _ ((Finsupp.le_degree i a).trans (hSupportDegree2 a ha))
      _ = coeffL1Norm P * g := by rw [coeffL1Norm, Finset.sum_mul]
      _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul hsum Nat.lt_two_pow_self.le
      _ = 2 ^ (2 * g) := by rw [← pow_add, two_mul]

theorem Bounded2.det {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n (MvPolynomial σ ℤ))
    (h : ∀ i j, Bounded2 g (M i j)) : Bounded2 (Fintype.card n * (g + Fintype.card n)) M.det := by
  classical
  set N := Fintype.card n with hN
  have hProdBound : ∀ τ : Equiv.Perm n, Bounded2 (N * g) (∏ i, M (τ i) i) := fun τ => by
    simpa using Bounded2.abelianProd Finset.univ (fun i => M (τ i) i) fun i _ => h _ _
  have hPointwise : ∀ τ : Equiv.Perm n,
      Bounded2 (N * g) (Equiv.Perm.sign τ • ∏ i, M (τ i) i) := fun τ => by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> rw [hs]
    · simpa using hProdBound τ
    · simpa [Units.neg_smul] using (hProdBound τ).neg2
  have hfac : N.factorial ≤ 2 ^ (N * N) :=
    calc N.factorial ≤ N ^ N := Nat.factorial_le_pow _
      _ ≤ (2 ^ N) ^ N := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (N * N) := by rw [← pow_mul]
  rw [Matrix.det_apply]
  refine ⟨totalDegree_finsetSum_le fun τ _ => ?_, ?_⟩
  · exact (hPointwise τ).1.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  · refine (coeff_l1_norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ tau3 : Equiv.Perm n, 2 ^ (N * g) := Finset.sum_le_sum fun τ _ => (hPointwise τ).2
      _ = N.factorial * 2 ^ (N * g) := by simp [hN, Fintype.card_perm]
      _ ≤ 2 ^ (N * N) * 2 ^ (N * g) := Nat.mul_le_mul_right _ hfac
      _ = 2 ^ (N * (g + N)) := by rw [← pow_add, mul_add, add_comm]

theorem Bounded2.coeff_option_equiv_left {R : MvPolynomial (Option σ) ℤ} (hR : Bounded2 g R)
    (k : ℕ) : Bounded2 g ((optionEquivLeft ℤ σ R).coeff k) := by
  classical
  refine ⟨(totalDegree_coeff_optionEquivLeft_le (p := R) (i := k)).trans hR.1, ?_⟩
  set TaggedMatrixRank := (optionEquivLeft ℤ σ R).coeff k
  have hinj : Function.Injective fun d : σ →₀ ℕ => d.optionElim k :=
    Function.LeftInverse.injective (g := Finsupp.some) fun d => Finsupp.some_optionElim k d
  calc ∑ d ∈ TaggedMatrixRank.support, (TaggedMatrixRank.coeff d).natAbs
        = ∑ d ∈ TaggedMatrixRank.support, (R.coeff (d.optionElim k)).natAbs :=
          Finset.sum_congr rfl fun d _ => by rw [optionEquivLeft_coeff_coeff]
    _ = ∑ e ∈ TaggedMatrixRank.support.image fun d => d.optionElim k, (R.coeff e).natAbs :=
          (Finset.sum_image (f := fun e => (R.coeff e).natAbs) fun a _ b _ hab => hinj hab).symm
    _ ≤ ∑ e ∈ R.support, (R.coeff e).natAbs := by
          refine Finset.sum_le_sum_of_subset fun e he => ?_
          obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
          rw [MvPolynomial.mem_support_iff, ← optionEquivLeft_coeff_coeff]
          exact MvPolynomial.mem_support_iff.mp hd
    _ ≤ 2 ^ g := hR.2

theorem Bounded2.exists_bounded_simple_relation {F : Type} [Field F] [CharZero F] {x : σ → F}
    (hP : Bounded2 g P) (h0 : P ≠ 0) (hx : aeval x P = 0) (hg : g * (g + 1) ≤ g') :
    ∃ (H : MvPolynomial σ ℤ) (s : σ), Bounded2 g' H ∧ aeval x H = 0 ∧
      aeval x (MvPolynomial.pderiv s H) ≠ 0 := by
  obtain ⟨H, s, hd, hc, hH, hs⟩ :=
    ArithmeticResults.GeneratedCotangent2.Vojta.PolynomialDifferentiation.exists_bounded_simple_relation x h0 hP.1 hP.2 hx
  refine ⟨H, s, ⟨hd.trans ((Nat.le_mul_of_pos_right g g.succ_pos).trans hg), hc.trans ?_⟩, hH,
    hs⟩
  calc 2 ^ g * g ^ g ≤ 2 ^ g * 2 ^ (g * g) := by
        rw [pow_mul]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le g)
    _ = 2 ^ (g * (g + 1)) := by rw [← pow_add]; congr 1; ring
    _ ≤ 2 ^ g' := Nat.pow_le_pow_right two_pos hg

end Bounded

section Mono
variable {g g' : ℕ}

theorem Exceptional2.mono {σ F : Type} [CommRing F] {t : σ → F} (h : g ≤ g')
    (ht : Exceptional2 g t) : Exceptional2 g' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, hb.mono h, hz⟩

theorem AlgOfSize2.mono {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x :=
  Exceptional2.mono h hx

theorem QuotOfSize2.mono {τ K : Type} [CommRing K] {w : τ → K} {x : K} (h : g ≤ g')
    (hx : QuotOfSize2 g w x) : QuotOfSize2 g' w x := by
  obtain ⟨p, q, hp, hq, hNonzero, heq⟩ := hx
  exact ⟨p, q, hp.mono h, hq.mono h, hNonzero, heq⟩

end Mono

end ArithmeticCore.V.Vojta
