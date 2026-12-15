import RationalAbc.RecursiveGrid.Evaluation
import RationalAbc.RecursiveGrid.SlotDerivation
import RationalAbc.RecursiveGrid.GhostRecurrence
import RationalAbc.RecursiveGrid.Grading

/-!
# Teichmüller shifts detect irreducible polynomials

Project 11, Q.M63624. Reading of Alpöge–Anonymous–Claude.
Digit carries involve only earlier digits in their own slot.
This makes translation triangular. A shift adds the Teichmüller vector
of the parameter in one slot, so it commutes with every translation.
If every linear shift coefficient vanished, the ghost recurrence
would force all ordinary partials to vanish. Over a perfect field of
characteristic p the polynomial would then be a p-th power.
-/

open RationalAbcReading.WeightedCount.Support

noncomputable section
namespace RationalAbcReading.Preliminary.GridShift
open RationalAbcReading.Auxiliary (map_mapCoefficients map_unitVector)
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k]

namespace WittShift

theorem map_map {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] (f : B →+* C) (g : A →+* B)
    (x : WittVector p A) : WittVector.map f (WittVector.map g x) = WittVector.map (f.comp g) x := by
  ext j; simp

theorem map_id {A : Type*} [CommRing A] (f : A →+* A) (hf : ∀ x, f x = x) (x : WittVector p A) :
    WittVector.map f x = x := by
  ext j; simp [hf]

theorem shift_coeff_zero (i : Fin n) (P : MvPolynomial (Digit n) k) : (shift p k i P).coeff 0 = P := by
  let φ : (MvPolynomial (Digit n) k)[X] →ₐ[k] MvPolynomial (Digit n) k :=
    (Polynomial.aeval (0 : MvPolynomial (Digit n) k)).restrictScalars k
  have h := map_evaluateDigits φ (fun i' => WittVector.map Polynomial.C (digitVariables p k i') +
    if i' = i then WittVector.teichmuller p Polynomial.X else 0) P
  have e : (fun i' => WittVector.map (φ : _ →+* _) (WittVector.map Polynomial.C (digitVariables p k i') +
      if i' = i then WittVector.teichmuller p Polynomial.X else 0)) = digitVariables p k := by
    funext i'
    rw [map_add, map_map, map_id]
    · split_ifs <;> simp [φ, WittVector.map_teichmuller]
    · intro x; simp [φ]
  rw [e, evaluateDigits_variables] at h
  rw [Polynomial.coeff_zero_eq_eval_zero]
  refine Eq.trans ?_ h
  simp only [φ, AlgHom.restrictScalars_apply, Polynomial.coe_aeval_eq_eval]; rfl

end WittShift

theorem constantCoeff_trans (z : Fin n → WittVector p k) (P : MvPolynomial (Digit n) k) :
    constantCoeff (trans z P) = evaluateDigits k z P := by
  let ψ : MvPolynomial (Digit n) k →ₐ[k] k := MvPolynomial.aeval (R := k) (fun _ : Digit n => (0 : k))
  have h := map_evaluateDigits ψ (fun i => mapCoefficients p k _ (z i) + digitVariables p k i) P
  have e : (fun i => WittVector.map (ψ : MvPolynomial (Digit n) k →+* k)
      (mapCoefficients p k _ (z i) + digitVariables p k i)) = z := by
    funext i
    rw [map_add, map_mapCoefficients]
    have : WittVector.map (ψ : MvPolynomial (Digit n) k →+* k) (digitVariables p k i) = 0 := by
      ext j; simp [digitVariables, ψ]
    rw [this, add_zero]
    exact WittShift.map_id _ (fun x => rfl) _
  rw [e] at h
  rw [← h, trans]
  simp [ψ]

theorem trans_commutes (z : Fin n → WittVector p k) : CommutesWithShift (fun i => shift p k i) (trans z) := by
  intro i P a
  have key : Polynomial.mapAlgHom (trans z) (shift p k i P) = shift p k i (trans z P) := by
    conv_lhs => rw [shift, map_evaluateDigits]
    conv_rhs => rw [trans, map_evaluateDigits]
    refine congrArg (fun z => evaluateDigits k z P) ?_
    funext i'
    have h1 : WittVector.map ((Polynomial.mapAlgHom (trans z) : _ →ₐ[k] _) : _ →+* _)
        (WittVector.map Polynomial.C (digitVariables p k i')) =
        WittVector.map Polynomial.C (mapCoefficients p k _ (z i') + digitVariables p k i') := by
      rw [WittShift.map_map, ← map_digitVariables (k := k) (fun i => mapCoefficients p k _ (z i) + digitVariables p k i) i',
        WittShift.map_map]
      exact congrArg (fun f => WittVector.map f _) (RingHom.ext fun x => by simp; rfl)
    have h2 : WittVector.map ((shift p k i : _ →ₐ[k] _) : _ →+* _) (digitVariables p k i') =
        WittVector.map Polynomial.C (digitVariables p k i') +
          if i' = i then WittVector.teichmuller p Polynomial.X else 0 := by
      rw [shift, map_digitVariables]
    have h3 : WittVector.map Polynomial.C (mapCoefficients p k (MvPolynomial (Digit n) k) (z i')) =
        mapCoefficients p k (MvPolynomial (Digit n) k)[X] (z i') := by
      rw [mapCoefficients, mapCoefficients, WittShift.map_map]; congr 1
    rw [map_add, map_add, h1, map_mapCoefficients, h2, map_add, h3]
    split_ifs
    · rw [WittVector.map_teichmuller]; simp; ring
    · simp
  have := congrArg (fun G => G.coeff a) key
  simpa [Polynomial.coeff_map] using this

theorem trans_triangular (z : Fin n → WittVector p k) : Triangular rank (trans z) := by
  rintro ⟨i, j⟩
  let A := (supported k {u : Digit n | rank u < rank ((i, j) : Digit n)}).toSubring
  have hlt : ∀ l < j, rank ((i, l) : Digit n) < rank ((i, j) : Digit n) := by
    intro l hl; have := i.isLt; simp only [rank]; nlinarith
  have hc : ∀ l, (mapCoefficients p k (MvPolynomial (Digit n) k) (z i)).coeff l ∈ A := fun l => by
    simp only [mapCoefficients, WittVector.map_coeff]; exact Subalgebra.algebraMap_mem _ _
  have hu : ∀ l < j, (digitVariables p k i).coeff l ∈ A := fun l hl => by
    simp only [digitVariables, WittVector.coeff_mk]; exact (X_mem_supported).2 (hlt l hl)
  have hcarry := carry_mem A j (fun l _ => hc l) hu
  have e : trans z (X ((i, j) : Digit n)) = (mapCoefficients p k _ (z i) + digitVariables p k i).coeff j := by
    simp [trans, evaluateDigits_X]
  rw [e]
  have hX : (digitVariables p k i).coeff j = X (i, j) := by simp [digitVariables]
  have e2 : (mapCoefficients p k _ (z i) + digitVariables p k i).coeff j - X (i, j) =
      ((mapCoefficients p k _ (z i) + digitVariables p k i).coeff j - (mapCoefficients p k _ (z i)).coeff j - (digitVariables p k i).coeff j) +
        (mapCoefficients p k _ (z i)).coeff j := by rw [hX]; ring
  rw [e2]; exact A.add_mem hcarry (hc j)

namespace WittShift

theorem shift_X (i : Fin n) (v : Digit n) : shift p k i (X v) =
    (WittVector.map Polynomial.C (digitVariables p k v.1) +
      if v.1 = i then WittVector.teichmuller p Polynomial.X else 0).coeff v.2 := by
  simp [shift, evaluateDigits_X]

theorem coeff_mapped_variables (i : Fin n) (j : ℕ) :
    (WittVector.map Polynomial.C (digitVariables p k i)).coeff j = Polynomial.C (X (i, j)) := by
  simp [digitVariables]

theorem teichmuller_coeff_supported (s : Set (Digit n)) (l a : ℕ) :
    ((WittVector.teichmuller p (Polynomial.X : (MvPolynomial (Digit n) k)[X])).coeff l).coeff a ∈
      supported k s := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [WittVector.teichmuller_coeff_zero, Polynomial.coeff_X]
    split_ifs
    exacts [Subalgebra.one_mem _, Subalgebra.zero_mem _]
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hl]; simp

theorem shift_coeff_support (i : Fin n) (v : Digit n) (a : ℕ) :
    (shift p k i (X v)).coeff a ∈ supported k {u | rank u ≤ rank v} := by
  obtain ⟨i', j⟩ := v
  rw [shift_X]
  by_cases h : i' = i
  · subst h
    simp only [if_true]
    let s : Set (Digit n) := {u | rank u < rank ((i', j) : Digit n)}
    let B := Polynomial.liftsRing ((supported k s).toSubring.subtype)
    have of_coeff_mem : ∀ G : (MvPolynomial (Digit n) k)[X], (∀ a, G.coeff a ∈ supported k s) → G ∈ B := by
      intro G hG
      rw [← Polynomial.lifts_iff_liftsRing, Polynomial.lifts_iff_coeff_lifts]
      intro a; exact ⟨⟨_, hG a⟩, rfl⟩
    have coeff_mem_of_lift : ∀ G ∈ B, ∀ a, G.coeff a ∈ supported k s := by
      intro G hG a
      rw [← Polynomial.lifts_iff_liftsRing, Polynomial.lifts_iff_coeff_lifts] at hG
      obtain ⟨⟨x, hx⟩, e⟩ := hG a
      rw [← e]; exact hx
    have hlt : ∀ l < j, rank ((i', l) : Digit n) < rank ((i', j) : Digit n) := by
      intro l hl; have := i'.isLt; simp only [rank]; nlinarith
    have ha : ∀ l < j, (WittVector.map Polynomial.C (digitVariables p k i')).coeff l ∈ B := by
      intro l hl; apply of_coeff_mem; intro a
      rw [coeff_mapped_variables, Polynomial.coeff_C]
      split_ifs
      exacts [(X_mem_supported).2 (hlt l hl), Subalgebra.zero_mem _]
    have hb : ∀ l < j, (WittVector.teichmuller p (Polynomial.X : (MvPolynomial (Digit n) k)[X])).coeff l ∈ B :=
      fun l _ => of_coeff_mem _ fun a => teichmuller_coeff_supported s l a
    have hcarry := coeff_mem_of_lift _ (carry_mem B j ha hb) a
    have hmono : supported k s ≤ supported k {u | rank u ≤ rank ((i', j) : Digit n)} :=
      supported_mono fun u (hu : rank u < _) => show rank u ≤ _ from le_of_lt hu
    set x := WittVector.map Polynomial.C (digitVariables p k i')
    set y := WittVector.teichmuller p (Polynomial.X : (MvPolynomial (Digit n) k)[X])
    have e : (x + y).coeff j = ((x + y).coeff j - x.coeff j - y.coeff j) + x.coeff j + y.coeff j := by
      ring
    rw [e, Polynomial.coeff_add, Polynomial.coeff_add]
    refine Subalgebra.add_mem _ (Subalgebra.add_mem _ (hmono (by simpa using hcarry)) ?_)
      (teichmuller_coeff_supported _ j a)
    rw [coeff_mapped_variables, Polynomial.coeff_C]
    split_ifs
    exacts [(X_mem_supported).2 (show rank _ ≤ rank _ from le_rfl), Subalgebra.zero_mem _]
  · simp only [h, if_false, add_zero, coeff_mapped_variables, Polynomial.coeff_C]
    split_ifs
    exacts [(X_mem_supported).2 (show rank _ ≤ rank _ from le_rfl), Subalgebra.zero_mem _]

end WittShift

namespace WittShift

def parameterGrading (σ : Type*) (w : σ → ℕ) : Filtration (MvPolynomial σ k)[X] where
  F x := { carrier := {G | ∀ a, ∀ c ∈ (G.coeff a).support, ((Finsupp.weight w c + a : ℕ) : ℤ) = x}
           zero_mem' := fun a c hc => by simp at hc
           add_mem' := fun {G H} hG hH a c hc => by
             classical
             rw [Polynomial.coeff_add] at hc
             rcases Finset.mem_union.mp (support_add hc) with h | h
             exacts [hG a c h, hH a c h]
           neg_mem' := fun {G} hG a c hc => hG a c (by simpa using hc) }
  one := by
    intro a c hc
    rw [Polynomial.coeff_one] at hc
    split_ifs at hc with h
    · subst h; rw [← C_1] at hc; rw [Monomial.index_of_mem_C hc]; simp
    · simp at hc
  mul := by
    intro x y G H hG hH a c hc
    classical
    rw [Polynomial.coeff_mul] at hc
    obtain ⟨⟨b, d⟩, hanti, hc'⟩ := Finset.mem_biUnion.mp (support_sum hc)
    obtain ⟨c1, h1, c2, h2, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hc')
    have hbd' : b + d = a := by simpa using hanti
    have e1 := hG b c1 h1
    have e2 := hH d c2 h2
    rw [← e1, ← e2, map_add, ← hbd']; push_cast; ring

theorem mem_parameterGrading {σ : Type*} {w : σ → ℕ} {x : ℤ} {G : (MvPolynomial σ k)[X]} :
    G ∈ (parameterGrading σ w).F x ↔ ∀ a, ∀ c ∈ (G.coeff a).support, ((Finsupp.weight w c + a : ℕ) : ℤ) = x :=
  Iff.rfl

theorem hom (i : Fin n) (v : Digit n) (a : ℕ) :
    ∀ c ∈ ((shift p k i (X v)).coeff a).support, Finsupp.weight (cost p) c + a = cost p v := by
  let Φ := parameterGrading (k := k) (Digit n) (cost p)
  have hx : DegreeBound Φ 1 v.2 (WittVector.map Polynomial.C (digitVariables p k v.1)) := by
    intro j _
    rw [coeff_mapped_variables, mem_parameterGrading]
    intro a c hc
    rw [Polynomial.coeff_C] at hc
    split_ifs at hc with h
    · subst h; rw [Monomial.index_of_mem_X hc, Monomial.weight_variable]; simp [cost]
    · simp at hc
  have hy : DegreeBound Φ 1 v.2 (if v.1 = i then WittVector.teichmuller p
      (Polynomial.X : (MvPolynomial (Digit n) k)[X]) else 0) := by
    split_ifs
    · apply DegreeBound.teichmuller
      rw [mem_parameterGrading]
      intro a c hc
      rw [Polynomial.coeff_X] at hc
      split_ifs at hc with h
      · subst h; rw [← C_1] at hc; rw [Monomial.index_of_mem_C hc]; simp
      · simp at hc
    · exact DegreeBound.zero
  have := (hx.add hy) v.2 le_rfl
  rw [← shift_X, mem_parameterGrading] at this
  intro c hc
  have h := this a c hc
  simp only [one_mul] at h
  exact_mod_cast h

def shiftDerivation (i : Fin n) : Derivation k (MvPolynomial (Digit n) k) (MvPolynomial (Digit n) k) where
  toFun P := (shift p k i P).coeff 1
  map_add' P Q := by simp
  map_smul' c P := by simp
  map_one_eq_zero' := by simp [Polynomial.coeff_one]
  leibniz' P Q := by
    show (shift p k i (P * Q)).coeff 1 = P • (shift p k i Q).coeff 1 + Q • (shift p k i P).coeff 1
    rw [map_mul, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp [shift_coeff_zero, smul_eq_mul]
    ring

theorem shiftDerivation_apply (i : Fin n) (P : MvPolynomial (Digit n) k) :
    shiftDerivation (p := p) i P = (shift p k i P).coeff 1 := rfl

end WittShift

theorem witt_shift_laws [CharP k p] [PerfectRing k p] :
    ShiftLaws (cost p) (rank (n := n)) (fun i => shift p k i) where
  weight_pos v := pow_pos (Fact.out : p.Prime).pos _
  rank_injective := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    change a * n + i = b * n + j at h
    have hi := i.isLt; have hj := j.isLt
    have h1 : a = b := by
      have : (a * n + i) / n = (b * n + j) / n := congrArg (· / n) h
      rwa [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, zero_add,
        Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, zero_add] at this
    subst h1
    have : (i : ℕ) = j := by omega
    exact Prod.ext (Fin.ext this) rfl
  zero i P := WittShift.shift_coeff_zero i P
  hom i v a := WittShift.hom i v a
  supp i v a := WittShift.shift_coeff_support i v a
  ker F hF := by
    by_contra hvanish
    push Not at hvanish
    apply not_irreducible_of_zero_partials (p := p) _ hF
    rintro ⟨i, j⟩
    refine slot_partials_zero i (WittShift.shiftDerivation (p := p) i) ?_ ?_ ?_ (hvanish i) j
    · intro v hv
      rw [WittShift.shiftDerivation_apply, WittShift.shift_X]
      simp [hv]
    · rw [WittShift.shiftDerivation_apply, WittShift.shift_X]
      simp [WittVector.add_coeff_zero]
    · intro j hj
      have h := linear_shift_recurrence (digitVariables p k i) j hj
      refine Eq.trans ?_ h
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [WittShift.shiftDerivation_apply, WittShift.shift_X]
      simp [digitVariables]

end RationalAbcReading.Preliminary.GridShift
