/- Reading edition
Introduces filtered Laurent subrings and slot degree Witt vectors, proving that the degree
bound predicate is closed under addition, negation, multiplication, powers, sums,
Teichmüller lifts and matrix actions.
-/

module
public import Q.SpecialSubvarieties.W.WeightedDegreeOrderAndWeightFiltrations

@[expose] public section

noncomputable section
namespace WittAuxiliary
open MvPolynomial
open scoped Polynomial ENNReal

namespace EquivariantBasisChanges
variable {p : ℕ} [Fact p.Prime]

def teichScale {S : Type*} [CommRing S] (x : S) (a : WittVector p S) : WittVector p S :=
  WittVector.mk p fun j => x ^ p ^ j * a.coeff j

theorem map_teichScale {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R)
    (a : WittVector p R) : WittVector.map f (teichScale x a) = teichScale (f x) (WittVector.map f a) := by
  ext j
  simp only [teichScale, WittVector.map_coeff, WittVector.coeff_mk, map_mul, map_pow]
theorem teichmuller_mul_eq_teichScale_rat {σ : Type*} (x : MvPolynomial σ ℚ) (a : WittVector p (MvPolynomial σ ℚ)) :
    WittVector.teichmuller p x * a = teichScale x a := by
  apply (WittVector.ghostMap.bijective_of_invertible p (MvPolynomial σ ℚ)).1
  rw [map_mul]
  funext n
  simp only [Pi.mul_apply, WittVector.ghostMap_apply]
  rw [WittVector.ghostComponent_teichmuller, WittVector.ghostComponent_apply,
    WittVector.ghostComponent_apply, aeval_wittPolynomial, aeval_wittPolynomial, Finset.mul_sum]
  simp only [teichScale, WittVector.coeff_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  have e : p ^ i * p ^ (n - i) = p ^ n := by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
  rw [mul_pow, ← pow_mul, e]
  ring
theorem teichmuller_mul_eq_teichScale_int {σ : Type*} (x : MvPolynomial σ ℤ) (a : WittVector p (MvPolynomial σ ℤ)) :
    WittVector.teichmuller p x * a = teichScale x a := by
  refine WittVector.map_injective (MvPolynomial.map (Int.castRingHom ℚ))
    (MvPolynomial.map_injective _ Int.cast_injective) ?_
  rw [map_mul, WittVector.map_teichmuller, map_teichScale, teichmuller_mul_eq_teichScale_rat]
theorem teichmuller_mul_eq_teichScale {S : Type*} [CommRing S] (x : S) (a : WittVector p S) :
    WittVector.teichmuller p x * a = teichScale x a := by
  let f : MvPolynomial (Option ℕ) ℤ →+* S :=
    MvPolynomial.eval₂Hom (Int.castRingHom S) fun o => o.elim x a.coeff
  have hA : WittVector.map f (WittVector.mk p fun j => MvPolynomial.X (some j)) = a := by
    ext j
    simp [f, WittVector.map_coeff, WittVector.coeff_mk]
  have key := congrArg (WittVector.map f)
    (teichmuller_mul_eq_teichScale_int (p := p) (MvPolynomial.X none) (WittVector.mk p fun j => MvPolynomial.X (some j)))
  rw [map_mul, WittVector.map_teichmuller, map_teichScale, hA] at key
  simpa [f] using key
end EquivariantBasisChanges

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : Filtration2 S} {γ δ : ℤ} {m : ℕ}
  {a b : WittVector p S}

theorem teichmuller_mul_coeff2 (x : S) (a : WittVector p S) (j : ℕ) :
    (WittVector.teichmuller p x * a).coeff j = x ^ p ^ j * a.coeff j := by
  rw [EquivariantBasisChanges.teichmuller_mul_eq_teichScale]
  rfl
namespace EquivariantBasisChanges
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S]

def filteredLaurent (Φ : Filtration2 S) : Subring (LaurentPolynomial S) where
  carrier := {f | ∀ x, f.coeff x ∈ Φ.F x}
  mul_mem' {f g} hf hg x := by
    rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
    refine AddSubgroup.sum_mem _ fun h _ => ?_
    have := Φ.mul (hf h) (hg (-h + x))
    rwa [add_neg_cancel_left] at this
  one_mem' x := by
    have e : (1 : LaurentPolynomial S) = AddMonoidAlgebra.single 0 1 := rfl
    rw [e, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · subst h; exact Φ.one
    · exact zero_mem _
  add_mem' {f g} hf hg x := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact add_mem (hf x) (hg x)
  zero_mem' x := by simp
  neg_mem' {f} hf x := by
    rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]; exact neg_mem (hf x)

private theorem mem_filteredLaurent_iff {Φ : Filtration2 S} {f : LaurentPolynomial S} :
    f ∈ filteredLaurent Φ ↔ ∀ x, f.coeff x ∈ Φ.F x :=
  Iff.rfl

theorem single_mem_filteredLaurent_iff {Φ : Filtration2 S} (x : ℤ) (s : S) :
    AddMonoidAlgebra.single x s ∈ filteredLaurent Φ ↔ s ∈ Φ.F x := by
  rw [mem_filteredLaurent_iff]
  refine ⟨fun h => by
    simpa only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] using h x, fun h y => ?_⟩
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with e
  · exact e ▸ h
  · exact zero_mem _
def wittSubring (A : Subring S) : Subring (WittVector p S) := (WittVector.map A.subtype).range

theorem mem_wittSubring_iff {A : Subring S} {w : WittVector p S} : w ∈ wittSubring A ↔ ∀ j, w.coeff j ∈ A := by
  rw [wittSubring, RingHom.mem_range]
  constructor
  · rintro ⟨v, rfl⟩ j
    rw [WittVector.map_coeff]
    exact (v.coeff j).2
  · intro h
    exact ⟨WittVector.mk p fun j => ⟨w.coeff j, h j⟩, by ext j; simp [WittVector.map_coeff]⟩
def slotDegree (γ : ℤ) (c : WittVector p S) : WittVector p (LaurentPolynomial S) :=
  WittVector.teichmuller p (LaurentPolynomial.T γ) * WittVector.map LaurentPolynomial.C c

theorem slotDegree_mem_iff {Φ : Filtration2 S} {γ : ℤ} {c : WittVector p S} :
    slotDegree γ c ∈ wittSubring (filteredLaurent Φ) ↔ ∀ j, c.coeff j ∈ Φ.F (γ * (p : ℤ) ^ j) := by
  rw [mem_wittSubring_iff]
  refine forall_congr' fun j => ?_
  have e : ((p ^ j : ℕ) : ℤ) * γ = γ * (p : ℤ) ^ j := by push_cast; ring
  rw [slotDegree, teichmuller_mul_coeff2, WittVector.map_coeff, LaurentPolynomial.T_pow, e,
    mul_comm (LaurentPolynomial.T _), ← LaurentPolynomial.single_eq_C_mul_T, single_mem_filteredLaurent_iff]
theorem slot_degree_add (γ : ℤ) (c d : WittVector p S) : slotDegree γ (c + d) = slotDegree γ c + slotDegree γ d := by
  simp only [slotDegree, map_add, mul_add]
theorem slot_degree_neg (γ : ℤ) (c : WittVector p S) : slotDegree γ (-c) = -slotDegree γ c := by
  simp only [slotDegree, map_neg, mul_neg]
theorem slot_degree_mul (γ δ : ℤ) (c d : WittVector p S) : slotDegree (γ + δ) (c * d) = slotDegree γ c * slotDegree δ d := by
  simp only [slotDegree, LaurentPolynomial.T_add, map_mul]
  ring
def translateWitt (m : ℕ) (a : WittVector p S) : WittVector p S :=
  WittVector.mk p fun j => if j ≤ m then a.coeff j else 0

theorem truncWitt_coeff_of_le {m j : ℕ} (a : WittVector p S) (h : j ≤ m) : (translateWitt m a).coeff j = a.coeff j := by
  rw [translateWitt, WittVector.coeff_mk, if_pos h]
theorem slot_degree_of_mem_translate_support {Φ : Filtration2 S} {γ : ℤ} {m : ℕ} {a : WittVector p S} (h : HasWittDegreeBound Φ γ m a) :
    slotDegree γ (translateWitt m a) ∈ wittSubring (filteredLaurent Φ) := by
  rw [slotDegree_mem_iff]
  intro j
  rw [translateWitt, WittVector.coeff_mk]
  split_ifs with hj
  exacts [h j hj, zero_mem _]
theorem witt_filtered_of_slot_mem {Φ : Filtration2 S} {γ : ℤ} {m : ℕ} {c a : WittVector p S} (h : slotDegree γ c ∈ wittSubring (filteredLaurent Φ))
    (e : ∀ j ≤ m, a.coeff j = c.coeff j) : HasWittDegreeBound Φ γ m a := by
  intro j hj
  rw [e j hj]
  exact slotDegree_mem_iff.1 h j
end EquivariantBasisChanges

open EquivariantBasisChanges

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : Filtration2 S} {γ δ : ℤ} {m : ℕ}
  {a b : WittVector p S}

theorem truncate_eq_iff_coeff : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b ↔
    ∀ j ≤ m, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have := congrArg (fun t => t.coeff ⟨j, Nat.lt_succ_of_le hj⟩) h
    simpa only [WittVector.coeff_truncate] using this
  · intro h
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact h i (Nat.lt_succ_iff.1 i.2)
namespace EquivariantBasisChanges
theorem truncate_eq_of_coeff_eq {m : ℕ} {a b : WittVector p S} (h : ∀ j ≤ m, a.coeff j = b.coeff j) :
    WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b :=
  truncate_eq_iff_coeff.2 h
theorem truncate_truncWitt (m : ℕ) (a : WittVector p S) :
    WittVector.truncate (m + 1) (translateWitt m a) = WittVector.truncate (m + 1) a :=
  truncate_eq_of_coeff_eq fun _ hj => truncWitt_coeff_of_le a hj
end EquivariantBasisChanges

set_option linter.unusedSectionVars false
theorem HasWittDegreeBound.topPath : HasWittDegreeBound Φ γ m (0 : WittVector p S) := by
  intro j _
  rw [WittVector.zero_coeff]
  exact zero_mem _
theorem HasWittDegreeBound.one2 : HasWittDegreeBound Φ 0 m (1 : WittVector p S) := by
  intro j _
  rw [zero_mul]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [WittVector.one_coeff_zero]
    exact Φ.one
  · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj]
    exact zero_mem _
theorem HasWittDegreeBound.of_eq2 (ha : HasWittDegreeBound Φ γ m a) (e : γ = δ) : HasWittDegreeBound Φ δ m a :=
  e ▸ ha
theorem HasWittDegreeBound.add (ha : HasWittDegreeBound Φ γ m a) (hb : HasWittDegreeBound Φ γ m b) : HasWittDegreeBound Φ γ m (a + b) := by
  refine witt_filtered_of_slot_mem (c := translateWitt m a + translateWitt m b) ?_ (truncate_eq_iff_coeff.1 ?_)
  · rw [slot_degree_add]
    exact add_mem (slot_degree_of_mem_translate_support ha) (slot_degree_of_mem_translate_support hb)
  · rw [map_add, map_add, truncate_truncWitt, truncate_truncWitt]
theorem HasWittDegreeBound.neg2 (ha : HasWittDegreeBound Φ γ m a) : HasWittDegreeBound Φ γ m (-a) := by
  refine witt_filtered_of_slot_mem (c := -translateWitt m a) ?_ (truncate_eq_iff_coeff.1 ?_)
  · rw [slot_degree_neg]
    exact neg_mem (slot_degree_of_mem_translate_support ha)
  · rw [map_neg, map_neg, truncate_truncWitt]
theorem HasWittDegreeBound.mul (ha : HasWittDegreeBound Φ γ m a) (hb : HasWittDegreeBound Φ δ m b) : HasWittDegreeBound Φ (γ + δ) m (a * b) := by
  refine witt_filtered_of_slot_mem (c := translateWitt m a * translateWitt m b) ?_ (truncate_eq_iff_coeff.1 ?_)
  · rw [slot_degree_mul]
    exact mul_mem (slot_degree_of_mem_translate_support ha) (slot_degree_of_mem_translate_support hb)
  · rw [map_mul, map_mul, truncate_truncWitt, truncate_truncWitt]
theorem HasWittDegreeBound.pow (ha : HasWittDegreeBound Φ γ m a) (r : ℕ) : HasWittDegreeBound Φ (r * γ) m (a ^ r) := by
  induction r with
  | zero =>
    rw [pow_zero]
    exact HasWittDegreeBound.one2.of_eq2 (by simp)
  | succ r ih =>
    rw [pow_succ]
    exact (ih.mul ha).of_eq2 (by push_cast; ring)
theorem HasWittDegreeBound.sum2 {ι : Type*} {t : Finset ι} {c : ι → WittVector p S} (h : ∀ i ∈ t, HasWittDegreeBound Φ γ m (c i)) :
    HasWittDegreeBound Φ γ m (∑ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact HasWittDegreeBound.topPath
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem HasWittDegreeBound.teichmuller2 {x : S} (hx : x ∈ Φ.F γ) : HasWittDegreeBound Φ γ m (WittVector.teichmuller p x) := by
  intro j _
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simpa using hx
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hj]
    exact zero_mem _
theorem HasWittDegreeBound.mono (hm : Monotone Φ.F) (ha : HasWittDegreeBound Φ γ m a) (h : γ ≤ δ) : HasWittDegreeBound Φ δ m a :=
  fun j hj => hm (mul_le_mul_of_nonneg_right h (by positivity)) (ha j hj)
theorem HasWittDegreeBound.constantLift {k : Type*} [CommRing k] [Algebra k S] (hk : ∀ c : k, algebraMap k S c ∈ Φ.F 0)
    (c : WittVector p k) : HasWittDegreeBound Φ 0 m (constantLift p k S c) := by
  intro j _
  rw [WittAuxiliary.constantLift, WittVector.map_coeff, zero_mul]
  exact hk _
theorem HasWittDegreeBound.act2 {n : ℕ} {k : Type*} [CommRing k] [Algebra k S]
    (hk : ∀ c : k, algebraMap k S c ∈ Φ.F 0) (B : Matrix (Fin n) (Fin n) (WittVector p k))
    {z : Fin n → WittVector p S} (hz : ∀ i, HasWittDegreeBound Φ γ m (z i)) (i : Fin n) :
    HasWittDegreeBound Φ γ m (act2 B z i) := by
  simp only [WittAuxiliary.act2, Matrix.mulVec, dotProduct, Matrix.map_apply]
  exact HasWittDegreeBound.sum2 fun j _ => ((HasWittDegreeBound.constantLift hk _).mul (hz j)).of_eq2 (zero_add γ)
namespace EquivariantBasisChanges
theorem add_coeff_of_low_zero {x y : WittVector p S} {j : ℕ} (hx : ∀ l < j, x.coeff l = 0)
    (hy : ∀ l < j, y.coeff l = 0) :
    (∀ l < j, (x + y).coeff l = 0) ∧ (x + y).coeff j = x.coeff j + y.coeff j := by
  rw [WittVector.eq_iterate_verschiebung hx, WittVector.eq_iterate_verschiebung hy,
    ← iterate_map_add]
  refine ⟨fun l hl => WittVector.iterate_verschiebung_coeff_eq_zero _ hl, ?_⟩
  have e := fun z : WittVector p S => WittVector.iterate_verschiebung_coeff z j 0
  simp only [zero_add] at e
  rw [e, e, e, WittVector.add_coeff_zero]
end EquivariantBasisChanges

private theorem witt_eq_low_add_high (c : WittVector p S) (j : ℕ) :
    c = WittVector.mk p (fun l => if l < j then c.coeff l else 0) +
      WittVector.mk p (fun l => if l < j then 0 else c.coeff l) := by
  ext l
  rw [WittVector.coeff_add_of_disjoint l _ _ fun n => by
    simp only [WittVector.coeff_mk]; split_ifs <;> simp]
  simp only [WittVector.coeff_mk]
  split_ifs <;> simp

private theorem add_coeff_of_high_coeffs_zero {L H : WittVector p S} {j : ℕ} (hH : ∀ l < j, H.coeff l = 0) :
    (L + H).coeff j = L.coeff j + H.coeff j := by
  obtain ⟨h0, hj⟩ := add_coeff_of_low_zero (j := j)
    (x := WittVector.mk p fun l => if l < j then 0 else L.coeff l)
    (fun l hl => by simp [WittVector.coeff_mk, hl]) hH
  have hd : ∀ n, (WittVector.mk p fun l => if l < j then L.coeff l else 0).coeff n = 0 ∨
      (WittVector.mk p (fun l => if l < j then 0 else L.coeff l) + H).coeff n = 0 := by
    intro n
    by_cases hn : n < j
    · exact Or.inr (h0 n hn)
    · left
      simp [WittVector.coeff_mk, hn]
  conv_lhs => rw [witt_eq_low_add_high L j, add_assoc, WittVector.coeff_add_of_disjoint j _ _ hd, hj]
  simp [WittVector.coeff_mk]

theorem add_coeff_sub_mem_of_low_mem (A : Subring S) (j : ℕ) (ha : ∀ l < j, a.coeff l ∈ A)
    (hb : ∀ l < j, b.coeff l ∈ A) :
    (a + b).coeff j - a.coeff j - b.coeff j ∈ A := by
  have hlo : ∀ c : WittVector p S, (∀ l < j, c.coeff l ∈ A) →
      (WittVector.mk p fun l => if l < j then c.coeff l else 0) ∈ wittSubring A := fun c hc =>
    mem_wittSubring_iff.2 fun l => by
      rw [WittVector.coeff_mk]
      split_ifs with hl
      exacts [hc l hl, zero_mem _]
  obtain ⟨h0, hj⟩ := add_coeff_of_low_zero (j := j)
    (x := WittVector.mk p fun l => if l < j then 0 else a.coeff l)
    (y := WittVector.mk p fun l => if l < j then 0 else b.coeff l)
    (fun l hl => by simp [WittVector.coeff_mk, hl]) (fun l hl => by simp [WittVector.coeff_mk, hl])
  have key := add_coeff_of_high_coeffs_zero (L := (WittVector.mk p fun l => if l < j then a.coeff l else 0) +
    WittVector.mk p fun l => if l < j then b.coeff l else 0) h0
  rw [add_add_add_comm, ← witt_eq_low_add_high a j, ← witt_eq_low_add_high b j, hj] at key
  rw [key]
  simp only [WittVector.coeff_mk, lt_self_iff_false, if_false]
  convert mem_wittSubring_iff.1 (add_mem (hlo a ha) (hlo b hb)) j using 1
  ring
end WittAuxiliary
