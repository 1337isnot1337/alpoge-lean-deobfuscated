/- Reading edition
Relates Witt variable coordinates, Frobenius iterates and branch selector polynomials to
character series, computing selected coefficients and proving slot degree additivity and
weighted coefficient bounds for selector products.
-/

module
public import P.CoordinateModels.W.WittExponentialCharacterFactorization
public import P.CoordinateModels.W.WittCharacterSeriesBasicIdentities
public import P.CoordinateModels.G.GradedFamiliesAndWeightedBounds

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.GradedFamilies
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {A : Type} [CommRing A]

def coordIdx (l : ι) (k : ℕ) (h : k < dep l) : CoordIndex dep := ⟨(l, k), h⟩

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem witt_variables_coeff (l : ι) {k : ℕ} (h : k < dep l) : (wittVariables p dep A l).coeff k = X (coordIdx l k h) := by
  simp [wittVariables, coordIdx, h]

omit [Fintype ι] [DecidableEq ι] in
theorem is_witt_exponential_prod {α : Type} (s : Finset α) {T : α → CoordPolynomial A dep} (h : ∀ i ∈ s, IsWittExponential p (T i)) :
    IsWittExponential p (∏ i ∈ s, T i) := by
  refine ⟨by rw [map_prod]; exact Finset.prod_eq_one fun i hi => (h i hi).zero, fun S _ _ x y => ?_⟩
  rw [map_prod, map_prod, map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i hi => (h i hi).add S x y

omit [Fact p.Prime] in
theorem wittCharacterSeries_congr_coeff {n : ℕ} {ξ η : WittVector p A} (h : ∀ k < n, ξ.coeff k = η.coeff k) (ν : A) :
    wittCharacterSeries c n ξ ν = wittCharacterSeries c n η ν := by
  unfold wittCharacterSeries; exact Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.mp hk)]

omit [Fintype ι] [DecidableEq ι] in
private theorem natCast_prime_eq_zero_mvPolynomial (hp : (p : A) = 0) : (p : CoordPolynomial A dep) = 0 := by
  simpa only [map_natCast, map_zero] using congrArg (C : A →+* CoordPolynomial A dep) hp

omit [Fintype ι] [DecidableEq ι] in
theorem iterFrob_wittVars_coeff (hp : (p : A) = 0) (l : ι) (i : ℕ) {k : ℕ} (hk : k < dep l) :
    (CoordinateFamily.iterateFrobenius2 (fun _ => i) (wittVariables p dep A) l).coeff k = X (coordIdx l k hk) ^ p ^ i := by
  simp only [CoordinateFamily.iterateFrobenius2]; rw [iterate_frobenius_coeff3 (natCast_prime_eq_zero_mvPolynomial hp), witt_variables_coeff l hk]

omit [Fintype ι] [DecidableEq ι] in
theorem algHom_branchSelector {S : Type} [CommRing S] [Algebra A S] (φ : CoordPolynomial A dep →ₐ[A] S) (l : ι) (i : ℕ)
    (ν : A) : φ (branchSelector p dep c l i ν) = wittCharacterSeries c (dep l)
      (WittVector.map (φ : CoordPolynomial A dep →+* S) (CoordinateFamily.iterateFrobenius2 (fun _ => i) (wittVariables p dep A) l))
      (algebraMap A S ν) := by
  unfold branchSelector; rw [← algHom_C φ ν]; exact map_witt_character_series c (dep l) (φ : CoordPolynomial A dep →+* S) _ (C ν)

omit [Fintype ι] [DecidableEq ι] in
theorem ev_integer_branchSelector (hp : (p : A) = 0) (z : ι → ℤ) (l : ι) (i : ℕ) (ν : A) :
    ev A dep (integerWittPoint p A z) (branchSelector p dep c l i ν) = wittCharacterSeries c (dep l) (z l : WittVector p A) ν := by
  rw [algHom_branchSelector, Algebra.algebraMap_self, RingHom.id_apply]
  refine wittCharacterSeries_congr_coeff (fun k hk => ?_) ν
  have hz := congrArg (·.coeff k) (iterate_frobenius_intCast (p := p) (S := A) (z l) i)
  simp only [iterate_frobenius_coeff3 hp] at hz
  rwa [WittVector.map_coeff, iterFrob_wittVars_coeff hp l i hk, RingHom.coe_coe, map_pow, ev_X]

theorem coeff_aeval_single_var {σ : Type} [DecidableEq σ] (v : σ) (e : ℕ) (Q : MvPolynomial σ A) :
    (aeval (fun u => if u = v then (Polynomial.X : Polynomial A) else 0) Q).coeff e =
      Q.coeff (Finsupp.single v e) := by
  induction Q using MvPolynomial.induction_on' with
  | add Q Q' h h' => simp [h, h']
  | monomial a r =>
    rw [aeval_monomial, coeff_monomial, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
    by_cases ha : ∀ u, u ≠ v → a u = 0
    · obtain ⟨n, rfl⟩ : ∃ n, a = Finsupp.single v n := ⟨a v, Finsupp.ext fun u => if hu : u = v
        then by rw [hu, Finsupp.single_eq_same] else by rw [ha u hu, Finsupp.single_eq_of_ne hu]⟩
      rw [Finsupp.prod_single_index (by simp), if_pos rfl, Polynomial.coeff_X_pow]
      simp only [(Finsupp.single_injective v).eq_iff, eq_comm (a := e)]; split_ifs <;> simp
    push_neg at ha; obtain ⟨u, hu, hau⟩ := ha
    have h0 : (a.prod fun w k => (if w = v then (Polynomial.X : Polynomial A) else 0) ^ k) = 0 :=
      Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hau)
        (by beta_reduce; rw [if_neg hu, zero_pow hau])
    rw [h0, Polynomial.coeff_zero, mul_zero,
      if_neg fun h => hau (by rw [h, Finsupp.single_eq_of_ne hu])]

omit [Fintype ι] in
theorem branchSelector_linear_coeff (hc : IsWittCharacterSequence p c) (hp : (p : A) = 0) {l : ι} (hl : 0 < dep l) (i : ℕ)
    (ν : A) : (branchSelector p dep c l i ν).coeff (Finsupp.single (coordIdx l 0 hl) (p ^ i)) = ν := by
  rw [← coeff_aeval_single_var, algHom_branchSelector, truncExp_of_single_coord hc.zero hl]
  · rw [WittVector.map_coeff, iterFrob_wittVars_coeff hp l i hl, RingHom.coe_coe, map_pow (aeval _),
      aeval_X, if_pos rfl, pow_zero, pow_one, Polynomial.algebraMap_eq, Polynomial.finsetSum_coeff,
      Finset.sum_eq_single 1]
    · rw [hc.one, Nat.cast_one, one_mul, pow_one, mul_comm, Polynomial.coeff_C_mul_X_pow,
        if_pos rfl]
    · refine fun s _ hs => ?_
      rw [mul_pow, ← pow_mul, ← Polynomial.C_pow, mul_comm (Polynomial.X ^ (p ^ i * s)),
        Polynomial.coeff_natCast_mul, Polynomial.coeff_C_mul_X_pow, if_neg fun h => hs ?_, mul_zero]
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (prime_pow_ne_zero i))
        (h.symm.trans (mul_one _).symm)
    · simp [Nat.one_lt_pow hl.ne' (Fact.out : p.Prime).one_lt]
  intro k hk; rw [WittVector.map_coeff]
  rcases lt_or_ge k (dep l) with hk' | hk'
  · rw [iterFrob_wittVars_coeff hp l i hk', RingHom.coe_coe, map_pow (aeval _), aeval_X,
      if_neg fun e => hk (congrArg (fun v : CoordIndex dep => v.1.2) e), zero_pow (prime_pow_ne_zero i)]
  have h0 : (wittVariables p dep A l).coeff k = 0 := by simp [wittVariables, not_lt.2 hk']
  simp only [CoordinateFamily.iterateFrobenius2]
  rw [iterate_frobenius_coeff3 (natCast_prime_eq_zero_mvPolynomial hp), h0, zero_pow (prime_pow_ne_zero i), map_zero]

omit [Fact p.Prime] [Fintype ι] in
theorem slot_degree_add (I J : WittMultiIndex dep) : slotDegree p (I + J) = slotDegree p I + slotDegree p J := funext fun l => by simp [slotDegree]

omit [Fact p.Prime] [Fintype ι] in
theorem slot_degree_zero : slotDegree p (0 : WittMultiIndex dep) = 0 := funext fun l => by simp [slotDegree]

omit [Fact p.Prime] [Fintype ι] in
theorem slot_degree_single (v : CoordIndex dep) (e : ℕ) :
    slotDegree p (Finsupp.single v e) = Pi.single v.1.1 (p ^ v.1.2 * e) := by
  ext l; rw [slotDegree, Finsupp.weight_single, smul_eq_mul]
  by_cases h : v.1.1 = l
  · subst h; rw [if_pos rfl, Pi.single_eq_same, mul_comm]
  · rw [if_neg h, mul_zero, Pi.single_eq_of_ne' h]

omit [Fact p.Prime] [Fintype ι] in
theorem slotDegree_single_zero {l : ι} (hl : 0 < dep l) (e : ℕ) :
    slotDegree p (Finsupp.single (coordIdx l 0 hl) e) = Pi.single l e := by
  rw [slot_degree_single]; exact congrArg (Pi.single l) (by simp [coordIdx])

omit [Fintype ι] in
theorem slotDegree_ne_zero {I : WittMultiIndex dep} (hI : I ≠ 0) : slotDegree p I ≠ 0 := by
  obtain ⟨v, hVMemSupport⟩ := Finsupp.support_nonempty_iff.2 hI; intro h
  have key := congrFun (slot_degree_add (p := p) (Finsupp.single v (I v)) (I.erase v)) v.1.1
  rw [Finsupp.single_add_erase, h, slot_degree_single, Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at key
  exact Finsupp.mem_support_iff.1 hVMemSupport
    ((mul_eq_zero.1 (add_eq_zero.1 key.symm).1).resolve_left (prime_pow_ne_zero _))

omit [Fintype ι] in
private theorem pi_single_ne_zero_of_ne_zero {l : ι} {n : ℕ} (hn : n ≠ 0) : (Pi.single l n : ι → ℕ) ≠ 0 :=
  fun e => hn (by simpa using congrFun e l)

section blockOfSubmodules
variable {K W : Type} [CommRing K] [Algebra K A] [AddCommMonoid W] {F : StructuralData K A W}
  {R R' : (ι → ℕ) → W → Prop}

omit [Fact p.Prime] [Fintype ι] in
theorem additive_comp_slotDegree (hR : IsAdditiveRelation R) : IsAdditiveRelation fun I : WittMultiIndex dep => R (slotDegree p I) :=
  ⟨by simpa only [slot_degree_zero] using hR.zero,
    fun a b w w' h h' => by simpa only [slot_degree_add] using hR.add _ _ _ _ h h'⟩

theorem weightedCoeffBound_branchSelector (hp : (p : A) = 0) (hR : IsAdditiveRelation R) {l : ι} {i : ℕ} {ν : A}
    (hν : ν ∈ F.G (R (Pi.single l (p ^ i)))) :
    F.weightedCoeffBound (fun I => R (slotDegree p I)) (branchSelector p dep c l i ν) := by
  intro I
  by_cases h0 : (branchSelector p dep c l i ν).coeff I = 0
  · rw [h0]; exact zero_mem _
  obtain ⟨s, z, hs, hz⟩ := branch_selector_coeff_form c hp l i ν I h0; show _ ∈ F.G (R (slotDegree p I))
  rw [hz, hs, mul_comm (p ^ i), ← smul_eq_mul s, Pi.single_smul]
  exact F.natCast_mul_mem (F.pow_mem_scaled_span hR hν s) z

theorem branchSelector_coeff_sub_mem (hc : IsWittCharacterSequence p c) (hp : (p : A) = 0) (hR : IsAdditiveRelation R)
    (hR' : ∀ u u' w w', u ≠ 0 → u' ≠ 0 → R u w → R u' w' → R' (u + u') (w + w'))
    {l l' : ι} (hl : 0 < dep l) (i : ℕ) {i' : ℕ} {ν : A}
    (hν : ν ∈ F.G (R (Pi.single l' (p ^ i')))) :
    (branchSelector p dep c l' i' ν).coeff (Finsupp.single (coordIdx l 0 hl) (p ^ i)) -
      (if l' = l ∧ i' = i then ν else 0) ∈ F.G (R' (Pi.single l (p ^ i))) := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; rw [branchSelector_linear_coeff hc hp, sub_self]; exact zero_mem _
  rw [sub_zero]
  by_cases h0 : (branchSelector p dep c l' i' ν).coeff (Finsupp.single (coordIdx l 0 hl) (p ^ i)) = 0
  · rw [h0]; exact zero_mem _
  obtain ⟨s, z, hs, hz⟩ := branch_selector_coeff_form c hp l' i' ν _ h0; rw [slotDegree_single_zero] at hs
  have hll : l' = l := by
    by_contra hNonzero; have h1 := congrFun hs l
    rw [Pi.single_eq_same, Pi.single_eq_of_ne' hNonzero] at h1; exact prime_pow_ne_zero i h1
  subst hll
  have hi : p ^ i = p ^ i' * s := by
    have h1 := congrFun hs l'; rwa [Pi.single_eq_same, Pi.single_eq_same] at h1
  rw [hz]; rcases s with _ | _ | t
  · exact absurd (hi.trans (mul_zero _)) (prime_pow_ne_zero i)
  · exact (h ⟨rfl, (Nat.pow_right_injective (Fact.out : p.Prime).two_le
      (hi.trans (mul_one _))).symm⟩).elim
  have hNuPowMem : ν ^ (t + 1) ∈ F.G (R (Pi.single l' (p ^ i' * (t + 1)))) := by
    have h1 := F.pow_mem_scaled_span hR hν (t + 1); rwa [← Pi.single_smul, smul_eq_mul, mul_comm] at h1
  rw [hi, mul_add, mul_one, Pi.single_add, pow_succ]
  exact F.natCast_mul_mem (F.mul (fun w w' => hR' _ _ w w' (pi_single_ne_zero_of_ne_zero (mul_ne_zero
    (prime_pow_ne_zero _) t.succ_ne_zero)) (pi_single_ne_zero_of_ne_zero (prime_pow_ne_zero _))) hNuPowMem hν) z

theorem prod_branchSelector_coeff_sub_mem (hc : IsWittCharacterSequence p c) (hp : (p : A) = 0) (hR : IsAdditiveRelation R)
    (hR' : ∀ u u' w w', u ≠ 0 → u' ≠ 0 → R u w → R u' w' → R' (u + u') (w + w'))
    {α : Type} (s : Finset α) {L : α → ι} {e : α → ℕ} {ν : α → A}
    (hν : ∀ a ∈ s, ν a ∈ F.G (R (Pi.single (L a) (p ^ e a))))
    (hn : ∀ a ∈ s, ν a ^ p ^ dep (L a) = 0) {l : ι} (hl : 0 < dep l) (i : ℕ) :
    (∏ a ∈ s, branchSelector p dep c (L a) (e a) (ν a)).coeff (Finsupp.single (coordIdx l 0 hl) (p ^ i)) -
      ∑ a ∈ s, (if L a = l ∧ e a = i then ν a else 0) ∈ F.G (R' (Pi.single l (p ^ i))) := by
  have hSumMem := Submodule.sum_mem _ fun a (ha : a ∈ s) => branchSelector_coeff_sub_mem hc hp hR hR' hl i (hν a ha)
  rw [Finset.sum_sub_distrib] at hSumMem
  have hGradedSlotDegree := StructuralData.weightedCoeffBound.coeff_prod_sub_sum_mem (P' := fun I => R' (slotDegree p I)) (additive_comp_slotDegree hR)
    (fun _ _ _ _ hI hJ => by rw [slot_degree_add]; exact hR' _ _ _ _ (slotDegree_ne_zero hI) (slotDegree_ne_zero hJ))
    s (fun a ha => weightedCoeffBound_branchSelector (c := c) hp hR (hν a ha))
    (fun a ha => (is_witt_exponential_branch_selector hc hp _ _ (hn a ha)).zero)
    (I := Finsupp.single (coordIdx l 0 hl) (p ^ i)) (Finsupp.single_ne_zero.2 (prime_pow_ne_zero i))
  rw [slotDegree_single_zero] at hGradedSlotDegree
  convert add_mem hGradedSlotDegree hSumMem using 1; ring
end blockOfSubmodules

end AuxiliaryTheory.CoordinateModels.WittPolynomials.GradedFamilies
