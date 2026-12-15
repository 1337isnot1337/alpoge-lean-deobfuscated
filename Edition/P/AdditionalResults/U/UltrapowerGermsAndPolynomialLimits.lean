/- Reading edition
Develops ultrapower germs over the hyperfilter, characterizing equality and vanishing
eventually, and defines coefficientwise limits of polynomial sequences preserving
supports, homogeneity, units, divisibility, primality and substitution.
-/

import P.AdditionalResults.D.DynamicalPrimeReductionStatements
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupplementaryConditions.TraceForms.PairConsistency
open MvPolynomial Filter ArithmeticBackground
noncomputable section
variable {L τ τ' : Type} [Field L]

abbrev hyperNat : Filter ℕ := hyperfilter ℕ
abbrev Ultrapower2 (L : Type) : Type := Germ hyperNat L
def π : (ℕ → L) →+* Ultrapower2 L := Germ.coeRingHom hyperNat
abbrev ev (L : Type) [Field L] (n : ℕ) : (ℕ → L) →+* L := Pi.evalRingHom (fun _ => L) n
theorem germ_eq_iff {a b : ℕ → L} : π a = π b ↔ ∀ᶠ n in hyperNat, a n = b n := Germ.coe_eq
theorem germ_eq_zero_iff {a : ℕ → L} : π a = 0 ↔ ∀ᶠ n in hyperNat, a n = 0 := by rw [← map_zero π, germ_eq_iff]; rfl
theorem germ_ne_zero_iff {a : ℕ → L} : π a ≠ 0 ↔ ∀ᶠ n in hyperNat, a n ≠ 0 := germ_eq_zero_iff.not.trans Ultrafilter.eventually_not.symm
theorem eventually_eq_zero_iff_germ (a : ℕ → L) : ∀ᶠ n in hyperNat, a n = 0 ↔ π a = 0 := by
  by_cases h : π a = 0
  · exact (germ_eq_zero_iff.1 h).mono fun _ e => iff_of_true e h
  · exact (germ_ne_zero_iff.1 h).mono fun _ e => iff_of_false e h
theorem germ_surjective : Function.Surjective (π (L := L)) := Quot.mk_surjective
theorem exists_coordinate_representatives (z : τ → Ultrapower2 L) : ∃ y : ℕ → τ → L, z = fun i => π fun n => y n i := by
  choose y hy using fun i => germ_surjective (z i)
  exact ⟨fun n i => y i n, funext fun i => (hy i).symm⟩
theorem germ_eq_zero_iff_eventually2 [Finite τ] {y : ℕ → τ → L} : (fun i => π fun n => y n i) = 0 ↔ ∀ᶠ n in hyperNat, y n = 0 := by
  simp only [funext_iff, Pi.zero_apply, germ_eq_zero_iff, eventually_all]
theorem eventually_forall_of_forall_eventually2 {X : Type} {Φ : ℕ → X → Prop} (h : ∀ x : ℕ → X, ∀ᶠ n in hyperNat, Φ n (x n)) : ∀ᶠ n in hyperNat, ∀ x, Φ n x := by
  by_contra c
  replace c := (Ultrafilter.eventually_not.2 c).mono fun _ => not_forall.1
  obtain ⟨_, x₀, -⟩ := c.exists
  have : Nonempty X := ⟨x₀⟩
  obtain ⟨x, hx⟩ := c.choice
  obtain ⟨_, a, b⟩ := (hx.and (h x)).exists
  exact a b
theorem exists_eventually_eq_of_eventually_le {m : ℕ → ℕ} {b : ℕ} (h : ∀ᶠ n in hyperNat, m n ≤ b) : ∃ k ≤ b, ∀ᶠ n in hyperNat, m n = k :=
  (Ultrafilter.eventually_exists_mem_iff (Set.finite_Iic b)).1 (h.mono fun n e => ⟨m n, e, rfl⟩)
theorem isAlgClosed_germ [IsAlgClosed L] : IsAlgClosed (Ultrapower2 L) := .of_exists_root _ fun p hm hi => by
  obtain ⟨P, rfl, h1, h2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (Polynomial.mem_lifts_of_surjective germ_surjective p) hm
  choose x hx using fun i => IsAlgClosed.exists_root (P.map (ev L i))
    (Polynomial.natDegree_pos_iff_degree_pos.1 (by rw [h2.natDegree_map, h1]; exact hi.natDegree_pos)).ne'
  refine ⟨π x, ?_⟩
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, show P.eval x = 0 from funext fun i =>
    (Polynomial.eval₂_at_apply (ev L i) x).symm.trans ((Polynomial.eval_map _ _).symm.trans (hx i)), map_zero]

def IsUltraLimit (A : ℕ → MvPolynomial τ L) (B : MvPolynomial τ (Ultrapower2 L)) : Prop :=
  ∃ P : MvPolynomial τ (ℕ → L), map π P = B ∧ ∀ᶠ n in hyperNat, map (ev L n) P = A n
theorem exists_limit_of_bounded_degree [Finite τ] {A : ℕ → MvPolynomial τ L} {b : ℕ} (h : ∀ᶠ n in hyperNat, (A n).totalDegree ≤ b) : ∃ B, IsUltraLimit A B := by
  classical
  refine ⟨_, ∑ α ∈ (Finsupp.finite_of_degree_le (σ := τ) b).toFinset, monomial α fun n => (A n).coeff α, rfl,
    h.mono fun n e => MvPolynomial.ext _ _ fun α => ?_⟩
  simp only [coeff_map, coeff_sum, coeff_monomial, Finset.sum_ite_eq', Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  split_ifs with c
  · rfl
  · exact (coeff_eq_zero_of_totalDegree_lt (e.trans_lt (not_le.1 c))).symm
theorem exists_ultraLimit_preimage (B : MvPolynomial τ (Ultrapower2 L)) : ∃ A, IsUltraLimit A B := by
  obtain ⟨P, rfl⟩ := map_surjective π germ_surjective B
  exact ⟨_, P, rfl, .of_forall fun _ => rfl⟩
theorem isUnit_iff_ne_zero_and_totalDegree_eq_zero {K : Type} [Field K] {P : MvPolynomial τ K} : IsUnit P ↔ P ≠ 0 ∧ P.totalDegree = 0 :=
  ⟨fun h => ⟨h.ne_zero, (isUnit_iff_totalDegree_of_isReduced.1 h).2⟩, fun h => isUnit_iff_totalDegree_of_isReduced.2
    ⟨Ne.isUnit fun e => h.1 (by rw [totalDegree_eq_zero_iff_eq_C.1 h.2, e, map_zero]), h.2⟩⟩
namespace IsUltraLimit
variable {A A' : ℕ → MvPolynomial τ L} {B B' : MvPolynomial τ (Ultrapower2 L)}
theorem congr (h : IsUltraLimit A B) (e : ∀ᶠ n in hyperNat, A n = A' n) : IsUltraLimit A' B :=
  h.imp fun _ p => ⟨p.1, (p.2.and e).mono fun _ a => a.1.trans a.2⟩
theorem coeff (h : IsUltraLimit A B) (α) : B.coeff α = π fun n => (A n).coeff α := by
  obtain ⟨P, rfl, e⟩ := h
  rw [coeff_map, germ_eq_iff]
  exact e.mono fun n e => by rw [← e, coeff_map]; rfl
theorem eventually_support_eq (h : IsUltraLimit A B) : ∀ᶠ n in hyperNat, (A n).support = B.support := by
  obtain ⟨P, rfl, e⟩ := h
  filter_upwards [e, (eventually_all_finset P.support).2 fun α _ => eventually_eq_zero_iff_germ (P.coeff α)] with n e u
  ext α
  rw [← e, mem_support_iff, mem_support_iff, coeff_map, coeff_map]
  by_cases c : P.coeff α = 0
  · rw [c, map_zero, map_zero]; exact iff_of_false (fun e => e rfl) fun e => e rfl
  · exact (u α (mem_support_iff.2 c)).not
theorem iff (h : IsUltraLimit A B) (p : Finset (τ →₀ ℕ) → Prop) : p B.support ↔ ∀ᶠ n in hyperNat, p (A n).support :=
  ⟨fun a => h.eventually_support_eq.mono fun _ e => e ▸ a, fun a => let ⟨_, u, v⟩ := (a.and h.eventually_support_eq).exists; v ▸ u⟩
theorem topPath (h : IsUltraLimit A B) : B = 0 ↔ ∀ᶠ n in hyperNat, A n = 0 := by simpa only [support_eq_empty] using h.iff (· = ∅)
theorem isWeightedHomogeneous_iff (h : IsUltraLimit A B) {M : Type} [AddCommMonoid M] (w : τ → M) (e : M) :
    B.IsWeightedHomogeneous w e ↔ ∀ᶠ n in hyperNat, (A n).IsWeightedHomogeneous w e := by
  simpa only [mem_support_iff, IsWeightedHomogeneous] using h.iff fun s => ∀ ⦃d⦄, d ∈ s → Finsupp.weight w d = e
theorem hom (h : IsUltraLimit A B) (e : ℕ) : B.IsHomogeneous e ↔ ∀ᶠ n in hyperNat, (A n).IsHomogeneous e := h.isWeightedHomogeneous_iff 1 e
theorem indexWeight (h : IsUltraLimit A B) : ∀ᶠ n in hyperNat, (A n).totalDegree = B.totalDegree :=
  h.eventually_support_eq.mono fun _ e => by rw [totalDegree, totalDegree, e]
theorem isUnit_iff2 (h : IsUltraLimit A B) : IsUnit B ↔ ∀ᶠ n in hyperNat, IsUnit (A n) := by
  simpa only [isUnit_iff_ne_zero_and_totalDegree_eq_zero, totalDegree, ne_eq, support_eq_empty] using
    h.iff fun s => s ≠ ∅ ∧ (s.sup fun d => d.sum fun _ e => e) = 0
theorem mul (h : IsUltraLimit A B) (h' : IsUltraLimit A' B') : IsUltraLimit (fun n => A n * A' n) (B * B') := by
  obtain ⟨P, rfl, e⟩ := h
  obtain ⟨P', rfl, e'⟩ := h'
  exact ⟨P * P', map_mul _ _ _, (e.and e').mono fun n a => by rw [map_mul, a.1, a.2]⟩
theorem sub2 (h : IsUltraLimit A B) (h' : IsUltraLimit A' B') : IsUltraLimit (fun n => A n - A' n) (B - B') := by
  obtain ⟨P, rfl, e⟩ := h
  obtain ⟨P', rfl, e'⟩ := h'
  exact ⟨P - P', map_sub _ _ _, (e.and e').mono fun n a => by rw [map_sub, a.1, a.2]⟩
theorem eq (h : IsUltraLimit A B) (h' : IsUltraLimit A' B') : B = B' ↔ ∀ᶠ n in hyperNat, A n = A' n := by
  simpa only [sub_eq_zero] using (h.sub2 h').topPath
theorem C (c : ℕ → L) : IsUltraLimit (fun n => (C (c n) : MvPolynomial τ L)) (C (π c)) :=
  ⟨MvPolynomial.C c, map_C _ _, .of_forall fun _ => map_C _ _⟩
theorem const (G : MvPolynomial τ L) : IsUltraLimit (fun _ => G) (map (π.comp (Pi.constRingHom ℕ L)) G) :=
  ⟨map (Pi.constRingHom ℕ L) G, map_map _ _ _, .of_forall fun _ => (map_map _ _ _).trans (map_id G)⟩
theorem bind2 [Finite τ] {g : ℕ → τ → MvPolynomial τ' L} {g' : τ → MvPolynomial τ' (Ultrapower2 L)} (hg : ∀ i, IsUltraLimit (fun n => g n i) (g' i))
    (h : IsUltraLimit A B) : IsUltraLimit (fun n => bind₁ (g n) (A n)) (bind₁ g' B) := by
  obtain ⟨P, rfl, e⟩ := h
  choose Q quotOfSize_one hDvd28 using hg
  exact ⟨bind₁ Q P, by rw [map_bind₁, funext quotOfSize_one], (e.and (eventually_all.2 hDvd28)).mono fun n a => by
    rw [map_bind₁, funext a.2, a.1]⟩
theorem eval (h : IsUltraLimit A B) (y : ℕ → τ → L) : eval (fun i => π fun n => y n i) B = π fun n => eval (y n) (A n) := by
  obtain ⟨P, rfl, e⟩ := h
  rw [show (fun i => π fun n => y n i) = π ∘ fun i n => y n i from rfl, ← map_eval, germ_eq_iff]
  refine e.mono fun n e => ?_
  rw [← e, show y n = ev L n ∘ fun i n => y n i from rfl, ← map_eval, Pi.evalRingHom_apply]
theorem eventually_dvd (h : IsUltraLimit A B) (h' : IsUltraLimit A' B') (d : B ∣ B') : ∀ᶠ n in hyperNat, A n ∣ A' n := by
  obtain ⟨c, rfl⟩ := d
  obtain ⟨c', hc⟩ := exists_ultraLimit_preimage c
  exact ((h'.eq (h.mul hc)).1 rfl).mono fun n e => ⟨_, e⟩
theorem prime3 [Finite τ] (h : IsUltraLimit A B) (p : ∀ᶠ n in hyperNat, Prime (A n)) : Prime B := by
  refine Irreducible.prime ⟨fun u => ?_, fun a b e => ?_⟩
  · obtain ⟨_, x, y⟩ := (p.and (h.isUnit_iff2.1 u)).exists
    exact x.not_unit y
  · obtain ⟨a', ha⟩ := exists_ultraLimit_preimage a
    obtain ⟨b', hb⟩ := exists_ultraLimit_preimage b
    rw [ha.isUnit_iff2, hb.isUnit_iff2, ← Ultrafilter.eventually_or]
    exact (p.and ((h.eq (ha.mul hb)).1 e)).mono fun n x => x.1.irreducible.isUnit_or_isUnit x.2
end IsUltraLimit
theorem trivial_common_zero_iff_eventually [Finite τ] [Finite τ'] {g : ℕ → τ → MvPolynomial τ' L} {g' : τ → MvPolynomial τ' (Ultrapower2 L)}
    (hg : ∀ i, IsUltraLimit (fun n => g n i) (g' i)) :
    (∀ t, (∀ i, eval t (g' i) = 0) → t = 0) ↔ ∀ᶠ n in hyperNat, ∀ t, (∀ i, eval t (g n i) = 0) → t = 0 := by
  have k : ∀ y : ℕ → τ' → L, (∀ i, eval (fun i => π fun n => y n i) (g' i) = 0) ↔ ∀ᶠ n in hyperNat, ∀ i, eval (y n) (g n i) = 0 :=
    fun y => by simp only [fun i => (hg i).eval y, germ_eq_zero_iff, eventually_all]
  refine ⟨fun h => eventually_forall_of_forall_eventually2 fun y => Ultrafilter.eventually_imp.2 fun a => germ_eq_zero_iff_eventually2.1 (h _ ((k y).2 a)), fun h t a => ?_⟩
  obtain ⟨y, rfl⟩ := exists_coordinate_representatives t
  exact germ_eq_zero_iff_eventually2.2 ((h.and ((k y).1 a)).mono fun n e => e.1 _ e.2)
theorem exists_limit_of_eventually_pairConsistent {m : ℕ} {ι : ℕ → Fin 3 → ArithmeticCompatibleForms L 1} {q : ℕ → ArithmeticCompatibleForms L 2} (h : ∀ᶠ n in hyperNat, pairConsistencyIndicator m (ι n) (q n)) :
    ∃ ι' q', pairConsistencyIndicator m ι' q' ∧ (∀ i, IsUltraLimit (fun n => ι n i) (ι' i)) ∧ IsUltraLimit q q' := by
  choose ι' a using fun i => exists_limit_of_bounded_degree (h.mono fun n e => (e.hom.1 i).totalDegree_le)
  obtain ⟨q', b⟩ := exists_limit_of_bounded_degree (h.mono fun n e => e.hom.2.totalDegree_le)
  exact ⟨ι', q', ⟨⟨fun i => ((a i).hom m).2 (h.mono fun n e => e.hom.1 i), (b.hom m).2 (h.mono fun n e => e.hom.2)⟩,
    (trivial_common_zero_iff_eventually a).2 (h.mono fun n e => e.nz), b.prime3 (h.mono fun n e => e.prime),
    (IsUltraLimit.bind2 a b).topPath.2 (h.mono fun n e => e.on)⟩, a, b⟩
theorem finite_prime_divisors_of_ne_zero {R I : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] {q : I → R} (p : ∀ n, Prime (q n))
    (ne : ∀ i j, q i ∣ q j → i = j) {G : R} (h : G ≠ 0) : {n | q n ∣ G}.Finite := by
  classical
  refine ((UniqueFactorizationMonoid.factors G).toFinset.finite_toSet.biUnion (t := fun r => {n | Associated (q n) r})
    fun r _ => Set.Subsingleton.finite fun i a j b => ne i j (a.trans b.symm).dvd).subset fun n d => ?_
  obtain ⟨r, a, b⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd h (p n).irreducible d
  exact Set.mem_biUnion (Finset.mem_coe.2 (Multiset.mem_toFinset.2 a)) b
theorem isHomogeneous_bind_of_weighted {K M : Type} [CommRing K] [AddCommMonoid M] {w : τ → M} {e : M} {R : MvPolynomial τ K}
    (h : R.IsWeightedHomogeneous w e) (l : M →+ ℕ) {g : τ → MvPolynomial τ' K} (hg : ∀ i, (g i).IsHomogeneous (l (w i))) :
    (bind₁ g R).IsHomogeneous (l e) := by
  rw [R.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  rw [bind₁_monomial, ← h (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum, map_sum]
  refine (IsHomogeneous.prod _ _ _ fun i _ => ?_).C_mul _
  rw [map_nsmul, smul_eq_mul, mul_comm]
  exact (hg i).pow _
theorem eval_compose {K : Type} [CommRing K] (y : τ' → K) (g : τ → MvPolynomial τ' K) (R : MvPolynomial τ K) :
    eval y (bind₁ g R) = eval (fun i => eval y (g i)) R := aeval_bind₁ y g R

end
end SupplementaryConditions.TraceForms.PairConsistency
