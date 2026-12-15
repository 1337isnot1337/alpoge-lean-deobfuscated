/- Reading edition
Embeds Witt coordinates of smaller depth into larger depth with Frobenius power exponents,
shows weights are preserved, and transports D operators, derivative ideals and exact
weight polynomials along this substitution.
-/

module
public import P.CoordinateModels.D.DerivativeIdealsAndExactWeightComponents
public import P.CoordinateModels.S.ScaledExponentPushforward

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.PolynomialElimination
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep depPrime : ι → ℕ} {K : Type} [Field K]

def genericFiberProjection (h : ∀ l, depPrime l ≤ dep l) (v : CoordIndex depPrime) : CoordIndex dep := ⟨v.1, lt_of_lt_of_le v.2 (h _)⟩

theorem embedCoord_injective (h : ∀ l, depPrime l ≤ dep l) : Function.Injective (genericFiberProjection h) :=
  fun _ _ huv => Subtype.ext (Subtype.mk.inj huv)

variable (p) in
def liftExponent (h : ∀ l, depPrime l ≤ dep l) : WittMultiIndex depPrime →+ WittMultiIndex dep :=
  up (genericFiberProjection h) fun v => p ^ (dep v.1.1 - depPrime v.1.1)

theorem liftExponent_injective (h : ∀ l, depPrime l ≤ dep l) : Function.Injective (liftExponent p h) :=
  up_injective (embedCoord_injective h) fun _ => (pow_pos (Fact.out : p.Prime).pos _).ne'

theorem indexWeight_liftExponent (h : ∀ l, depPrime l ≤ dep l) (a : WittMultiIndex depPrime) : indexWeight p 1 (liftExponent p h a) = indexWeight p 1 a := by
  refine weight_up (fun ⟨⟨l, j⟩, hj⟩ => ?_) a
  have e : (p : ℝ) ^ dep l = (p : ℝ) ^ (dep l - depPrime l) * (p : ℝ) ^ depPrime l := by
    rw [← pow_add, Nat.sub_add_cancel (h l)]
  simp only [genericFiberProjection, coordWeight, Pi.one_apply, one_mul, Nat.cast_pow]
  rw [e, mul_div_assoc', mul_div_mul_left _ _ (pow_ne_zero _ (by exact_mod_cast
    (Fact.out : p.Prime).ne_zero))]

def map_const_bot (h0 : ∀ l, 1 ≤ dep l) (l : ι) : CoordIndex dep := ⟨(l, 0), h0 l⟩

theorem indexWeight_up_base (h0 : ∀ l, 1 ≤ dep l) (a : ι →₀ ℕ) :
    indexWeight p 1 (up (map_const_bot h0) (fun l => p ^ (dep l - 1)) a) =
      (Finsupp.weight (1 : ι → ℕ) a : ℕ) := by
  rw [indexWeight, weight_up (w := fun _ : ι => (1 : ℝ)) fun l => ?_]
  · rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
    simp
  · simp only [map_const_bot, coordWeight, Pi.one_apply, one_mul, Nat.cast_pow, zero_add, pow_one]
    rw [mul_div_assoc', ← pow_succ, Nat.sub_add_cancel (h0 l),
      div_self (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))]

omit [Fact p.Prime] in
theorem decrement_depth_props [Fintype ι] [DecidableEq ι] (h0 : ∀ l, 1 ≤ dep l) {l : ι} (hl : 2 ≤ dep l)
    {S : ℕ} (hS : ∑ k, (dep k - 1) ≤ S + 1) :
    (∀ k, Function.update dep l (dep l - 1) k ≤ dep k) ∧
      (∀ k, 1 ≤ Function.update dep l (dep l - 1) k) ∧
      ∑ k, (Function.update dep l (dep l - 1) k - 1) ≤ S := by
  have hle : Function.update dep l (dep l - 1) ≤ dep :=
    update_le_iff.2 ⟨Nat.sub_le _ _, fun _ _ => le_rfl⟩
  refine ⟨hle, (le_update_iff (x := fun _ => 1)).2 ⟨by omega, fun j _ => h0 j⟩, ?_⟩
  have hlt : ∑ k, (Function.update dep l (dep l - 1) k - 1) < ∑ k, (dep k - 1) := by
    refine Finset.sum_lt_sum (fun k _ => Nat.sub_le_sub_right (hle k) 1) ⟨l, Finset.mem_univ _, ?_⟩
    rw [Function.update_self]; omega
  omega

theorem iterateFrobenius_add {S : Type} [CommRing S] (i : ι → ℕ) (x y : CoordinateFamily p ι S) :
    CoordinateFamily.iterateFrobenius2 i (x + y) = CoordinateFamily.iterateFrobenius2 i x + CoordinateFamily.iterateFrobenius2 i y := by
  funext l
  change (⇑(WittVector.frobenius (p := p) (R := S)))^[i l] (x l + y l) = _
  rw [iterate_map_add]; rfl

omit [Fact p.Prime] in
theorem witt_variable_coeff_of_lt {A : Type} [CommRing A] (v : CoordIndex dep) :
    (wittVariables p dep A v.1.1).coeff v.1.2 = X v := by
  obtain ⟨⟨l, j⟩, hj⟩ := v
  simp [wittVariables, hj]

variable {h : ∀ l, depPrime l ≤ dep l} {φ : CoordPolynomial K depPrime →ₐ[K] CoordPolynomial K dep}

theorem ev_map_algHom (hφ : ∀ v, φ (X v) = X (genericFiberProjection h v) ^ p ^ (dep v.1.1 - depPrime v.1.1))
    {S : Type} [CommRing S] [Algebra K S] [CharP S p] (z : CoordinateFamily p ι S) (Q : CoordPolynomial K depPrime) :
    ev K dep z (φ Q) = ev K depPrime (CoordinateFamily.iterateFrobenius2 (fun l => dep l - depPrime l) z) Q := by
  suffices H : (ev K dep z).comp φ = ev K depPrime (CoordinateFamily.iterateFrobenius2 (fun l => dep l - depPrime l) z) from
    DFunLike.congr_fun H Q
  refine algHom_ext fun v => ?_
  simp only [AlgHom.comp_apply, hφ, map_pow, ev_X, CoordinateFamily.iterateFrobenius2, WittVector.iterate_frobenius_coeff]
  rfl

theorem ev_C_wittVariables (R : CoordPolynomial K dep) :
    ev K dep (CoordinateFamily.map (C : CoordPolynomial K dep →+* CoordPolynomial (CoordPolynomial K dep) dep) (wittVariables p dep K)) R = C R :=
  calc _ = IsScalarTower.toAlgHom K (CoordPolynomial K dep) (CoordPolynomial (CoordPolynomial K dep) dep) (ev K dep (wittVariables p dep K) R) :=
        (ev_map_eq _ _ R).symm
    _ = C R := by rw [ev_witt_variables]; rfl

theorem additionPullback_map_eq_sum [CharP K p] (hφ : ∀ v, φ (X v) = X (genericFiberProjection h v) ^ p ^ (dep v.1.1 - depPrime v.1.1))
    (Q : CoordPolynomial K depPrime) {s : Finset (WittMultiIndex depPrime)} (hs : (wittAdditionPullback p depPrime K Q).support ⊆ s) :
    wittAdditionPullback p dep K (φ Q) = ∑ I ∈ s, monomial (liftExponent p h I) (φ (D p K I Q)) := by
  have hu : ∀ v : CoordIndex depPrime, ev K depPrime (CoordinateFamily.iterateFrobenius2 (fun l => dep l - depPrime l) (wittVariables p dep (CoordPolynomial K dep)))
      (X v) = X (genericFiberProjection h v) ^ p ^ (dep v.1.1 - depPrime v.1.1) := fun v => by
    rw [ev_X, CoordinateFamily.iterateFrobenius2, WittVector.iterate_frobenius_coeff,
      ← witt_variable_coeff_of_lt (p := p) (A := CoordPolynomial K dep) (genericFiberProjection h v)]
    rfl
  rw [wittAdditionPullback, ev_map_algHom hφ, iterateFrobenius_add, ev_add_taylor _ _ Q hs]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [map_monomial_one_of_map_X_pow hu, ← ev_map_algHom hφ, ev_C_wittVariables, C_mul_monomial, mul_one]; rfl

theorem map_D_comm [CharP K p] (hφ : ∀ v, φ (X v) = X (genericFiberProjection h v) ^ p ^ (dep v.1.1 - depPrime v.1.1))
    (I : WittMultiIndex depPrime) (Q : CoordPolynomial K depPrime) : φ (D p K I Q) = D p K (liftExponent p h I) (φ Q) := by
  classical
  rw [diff_eq_coeff_addition_pullback (liftExponent p h I), additionPullback_map_eq_sum hφ Q (Finset.subset_insert I _), coeff_sum]
  simp only [coeff_monomial, (liftExponent_injective h).eq_iff, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_insert_self, if_true]

theorem map_mem_eliminationSpace [CharP K p] (hφ : ∀ v, φ (X v) = X (genericFiberProjection h v) ^ p ^ (dep v.1.1 - depPrime v.1.1))
    {c : ℝ} {Q R : CoordPolynomial K depPrime} (hR : R ∈ derivativeIdeal p c Q) : φ R ∈ derivativeIdeal p c (φ Q) := by
  have key : derivativeIdeal p c Q ≤ (derivativeIdeal p c (φ Q)).comap φ := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨I, hI, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, map_D_comm hφ]
    exact D_mem_eliminationSpace ((indexWeight_liftExponent h I).trans_le hI) _
  exact key hR

theorem exists_preimage_exactWeight [Finite ι] (hφ : ∀ v, φ (X v) = X (genericFiberProjection h v) ^ p ^ (dep v.1.1 - depPrime v.1.1))
    {R : CoordPolynomial K dep} {γ : ℝ} (hγ : R ∈ exactWeight p dep K 1 γ)
    (h0 : ∀ b ∈ R.support, ∀ w : CoordIndex dep, depPrime w.1.1 ≤ w.1.2 → b w = 0)
    (hd : ∀ b ∈ R.support, ∀ w : CoordIndex dep, p ^ (dep w.1.1 - depPrime w.1.1) ∣ b w) :
    ∃ Q ∈ exactWeight p depPrime K 1 γ, φ Q = R := by
  have hpre : ∀ b ∈ R.support,
      ∃ a, up (genericFiberProjection h) (fun v : CoordIndex depPrime => p ^ (dep v.1.1 - depPrime v.1.1)) a = b := fun b hb =>
    exists_up_of_ne_zero (embedCoord_injective h) (fun w hw => h0 b hb w (not_lt.1 fun hlt => hw ⟨⟨w.1, hlt⟩, rfl⟩))
      fun v => hd b hb (genericFiberProjection h v)
  obtain ⟨Q, hQ, hs⟩ := exists_preimage_of_support_in_range hφ hpre
  exact ⟨Q, mem_exactWeight_iff.2 fun a ha => (indexWeight_liftExponent h a).symm.trans (mem_exactWeight_iff.1 hγ _ (hs a ha)), hQ⟩

end AuxiliaryTheory.CoordinateModels.WittPolynomials.PolynomialElimination
