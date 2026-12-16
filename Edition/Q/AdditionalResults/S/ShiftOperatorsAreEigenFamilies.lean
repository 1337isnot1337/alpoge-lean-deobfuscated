/- Reading edition
Shows Witt translations trans have constantCoeff (trans z P) = ev k z P, commute with shift,
and act triangularly in variableRank. Defines gradedPolyFiltration and shiftDerivation to
prove IsWeightedShiftFamily for shift over a perfect field of characteristic p.
-/

module
public import Q.AdditionalResults.E.EvaluationNaturality
public import Q.AdditionalResults.D.DerivationKernelOnWittVariables
public import Q.AdditionalResults.W.WittTeichmullerLinearCoefficients

@[expose] public section

noncomputable section
namespace WittAuxiliary
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k]

namespace WittMapIdentities

theorem map_map_comp {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] (f : B →+* C) (g : A →+* B)
    (x : WittVector p A) : WittVector.map f (WittVector.map g x) = WittVector.map (f.comp g) x := by
  ext j; simp

theorem map_eq_self_of_forall {A : Type*} [CommRing A] (f : A →+* A) (hf : ∀ x, f x = x) (x : WittVector p A) :
    WittVector.map f x = x := by
  ext j; simp [hf]

theorem shift_coeff_zero (i : Fin n) (P : MvPolynomial (V n) k) : (shift p k i P).coeff 0 = P := by
  let φ : (MvPolynomial (V n) k)[X] →ₐ[k] MvPolynomial (V n) k :=
    (Polynomial.aeval (0 : MvPolynomial (V n) k)).restrictScalars k
  have h := ev_map_eq φ (fun i' => WittVector.map Polynomial.C (wittVariables p k i') +
    if i' = i then WittVector.teichmuller p Polynomial.X else 0) P
  have e : (fun i' => WittVector.map (φ : _ →+* _) (WittVector.map Polynomial.C (wittVariables p k i') +
      if i' = i then WittVector.teichmuller p Polynomial.X else 0)) = wittVariables p k := by
    funext i'
    rw [map_add, map_map_comp, map_eq_self_of_forall]
    · split_ifs <;> simp [φ, WittVector.map_teichmuller]
    · intro x; simp [φ]
  rw [e, ev_witt_variables] at h
  rw [Polynomial.coeff_zero_eq_eval_zero]
  refine Eq.trans ?_ h
  simp only [φ, AlgHom.restrictScalars_apply, Polynomial.coe_aeval_eq_eval]; rfl

end WittMapIdentities

theorem constantCoeff_trans (z : Fin n → WittVector p k) (P : MvPolynomial (V n) k) :
    constantCoeff (trans z P) = ev k z P := by
  let ψ : MvPolynomial (V n) k →ₐ[k] k := MvPolynomial.aeval (R := k) (fun _ : V n => (0 : k))
  have h := ev_map_eq ψ (fun i => constantLift p k _ (z i) + wittVariables p k i) P
  have e : (fun i => WittVector.map (ψ : MvPolynomial (V n) k →+* k)
      (constantLift p k _ (z i) + wittVariables p k i)) = z := by
    funext i
    rw [map_add, map_constantLift]
    have : WittVector.map (ψ : MvPolynomial (V n) k →+* k) (wittVariables p k i) = 0 := by
      ext j; simp [wittVariables, ψ]
    rw [this, add_zero]
    exact WittMapIdentities.map_eq_self_of_forall _ (fun x => rfl) _
  rw [e] at h
  rw [← h, trans]
  simp [ψ]

theorem trans_compatible_shift (z : Fin n → WittVector p k) : CommutesWithFamily (fun i => shift p k i) (trans z) := by
  intro i P a
  have key : Polynomial.mapAlgHom (trans z) (shift p k i P) = shift p k i (trans z P) := by
    conv_lhs => rw [shift, ev_map_eq]
    conv_rhs => rw [trans, ev_map_eq]
    refine congrArg (fun z => ev k z P) ?_
    funext i'
    have h1 : WittVector.map ((Polynomial.mapAlgHom (trans z) : _ →ₐ[k] _) : _ →+* _)
        (WittVector.map Polynomial.C (wittVariables p k i')) =
        WittVector.map Polynomial.C (constantLift p k _ (z i') + wittVariables p k i') := by
      rw [WittMapIdentities.map_map_comp, ← map_ev_wittVariables (k := k) (fun i => constantLift p k _ (z i) + wittVariables p k i) i',
        WittMapIdentities.map_map_comp]
      exact congrArg (fun f => WittVector.map f _) (RingHom.ext fun x => by simp; rfl)
    have h2 : WittVector.map ((shift p k i : _ →ₐ[k] _) : _ →+* _) (wittVariables p k i') =
        WittVector.map Polynomial.C (wittVariables p k i') +
          if i' = i then WittVector.teichmuller p Polynomial.X else 0 := by
      rw [shift, map_ev_wittVariables]
    have h3 : WittVector.map Polynomial.C (constantLift p k (MvPolynomial (V n) k) (z i')) =
        constantLift p k (MvPolynomial (V n) k)[X] (z i') := by
      rw [constantLift, constantLift, WittMapIdentities.map_map_comp]; congr 1
    rw [map_add, map_add, h1, map_constantLift, h2, map_add, h3]
    split_ifs
    · rw [WittVector.map_teichmuller]; simp; ring
    · simp
  have := congrArg (fun G => G.coeff a) key
  simpa [Polynomial.coeff_map] using this

theorem trans_isUnitriangular (z : Fin n → WittVector p k) : IsUnitriangular variableRank (trans z) := by
  rintro ⟨i, j⟩
  let A := (supported k {u : V n | variableRank u < variableRank ((i, j) : V n)}).toSubring
  have hlt : ∀ l < j, variableRank ((i, l) : V n) < variableRank ((i, j) : V n) := by
    intro l hl; have := i.isLt; simp only [variableRank]; nlinarith
  have hc : ∀ l, (constantLift p k (MvPolynomial (V n) k) (z i)).coeff l ∈ A := fun l => by
    simp only [constantLift, WittVector.map_coeff]; exact Subalgebra.algebraMap_mem _ _
  have hu : ∀ l < j, (wittVariables p k i).coeff l ∈ A := fun l hl => by
    simp only [wittVariables, WittVector.coeff_mk]; exact (X_mem_supported).2 (hlt l hl)
  have hCoeffMem19 := add_coeff_sub_mem_of_low_mem A j (fun l _ => hc l) hu
  have e : trans z (X ((i, j) : V n)) = (constantLift p k _ (z i) + wittVariables p k i).coeff j := by
    simp [trans, ev_X]
  rw [e]
  have hX : (wittVariables p k i).coeff j = X (i, j) := by simp [wittVariables]
  have e2 : (constantLift p k _ (z i) + wittVariables p k i).coeff j - X (i, j) =
      ((constantLift p k _ (z i) + wittVariables p k i).coeff j - (constantLift p k _ (z i)).coeff j - (wittVariables p k i).coeff j) +
        (constantLift p k _ (z i)).coeff j := by rw [hX]; ring
  rw [e2]; exact A.add_mem hCoeffMem19 (hc j)

namespace WittMapIdentities

theorem shift_X (i : Fin n) (v : V n) : shift p k i (X v) =
    (WittVector.map Polynomial.C (wittVariables p k v.1) +
      if v.1 = i then WittVector.teichmuller p Polynomial.X else 0).coeff v.2 := by
  simp [shift, ev_X]

theorem map_C_wittVariables_coeff (i : Fin n) (j : ℕ) :
    (WittVector.map Polynomial.C (wittVariables p k i)).coeff j = Polynomial.C (X (i, j)) := by
  simp [wittVariables]

theorem teichmuller_X_coeff_supported (s : Set (V n)) (l a : ℕ) :
    ((WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])).coeff l).coeff a ∈
      supported k s := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [WittVector.teichmuller_coeff_zero, Polynomial.coeff_X]
    split_ifs
    exacts [Subalgebra.one_mem _, Subalgebra.zero_mem _]
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hl]; simp

theorem shift_X_coeff_mem_supported (i : Fin n) (v : V n) (a : ℕ) :
    (shift p k i (X v)).coeff a ∈ supported k {u | variableRank u ≤ variableRank v} := by
  obtain ⟨i', j⟩ := v
  rw [shift_X]
  by_cases h : i' = i
  · subst h
    simp only [if_true]
    let s : Set (V n) := {u | variableRank u < variableRank ((i', j) : V n)}
    let B := Polynomial.liftsRing ((supported k s).toSubring.subtype)
    have hMemBOfCoeffs : ∀ G : (MvPolynomial (V n) k)[X], (∀ a, G.coeff a ∈ supported k s) → G ∈ B := by
      intro G hG
      rw [← Polynomial.lifts_iff_liftsRing, Polynomial.lifts_iff_coeff_lifts]
      intro a; exact ⟨⟨_, hG a⟩, rfl⟩
    have hCoeffMem4 : ∀ G ∈ B, ∀ a, G.coeff a ∈ supported k s := by
      intro G hG a
      rw [← Polynomial.lifts_iff_liftsRing, Polynomial.lifts_iff_coeff_lifts] at hG
      obtain ⟨⟨x, hx⟩, e⟩ := hG a
      rw [← e]; exact hx
    have hlt : ∀ l < j, variableRank ((i', l) : V n) < variableRank ((i', j) : V n) := by
      intro l hl; have := i'.isLt; simp only [variableRank]; nlinarith
    have ha : ∀ l < j, (WittVector.map Polynomial.C (wittVariables p k i')).coeff l ∈ B := by
      intro l hl; apply hMemBOfCoeffs; intro a
      rw [map_C_wittVariables_coeff, Polynomial.coeff_C]
      split_ifs
      exacts [(X_mem_supported).2 (hlt l hl), Subalgebra.zero_mem _]
    have hb : ∀ l < j, (WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])).coeff l ∈ B :=
      fun l _ => hMemBOfCoeffs _ fun a => teichmuller_X_coeff_supported s l a
    have hCoeffMem19 := hCoeffMem4 _ (add_coeff_sub_mem_of_low_mem B j ha hb) a
    have hmono : supported k s ≤ supported k {u | variableRank u ≤ variableRank ((i', j) : V n)} :=
      supported_mono fun u (hu : variableRank u < _) => show variableRank u ≤ _ from le_of_lt hu
    set x := WittVector.map Polynomial.C (wittVariables p k i')
    set y := WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])
    have e : (x + y).coeff j = ((x + y).coeff j - x.coeff j - y.coeff j) + x.coeff j + y.coeff j := by
      ring
    rw [e, Polynomial.coeff_add, Polynomial.coeff_add]
    refine Subalgebra.add_mem _ (Subalgebra.add_mem _ (hmono (by simpa using hCoeffMem19)) ?_)
      (teichmuller_X_coeff_supported _ j a)
    rw [map_C_wittVariables_coeff, Polynomial.coeff_C]
    split_ifs
    exacts [(X_mem_supported).2 (show variableRank _ ≤ variableRank _ from le_rfl), Subalgebra.zero_mem _]
  · simp only [h, if_false, add_zero, map_C_wittVariables_coeff, Polynomial.coeff_C]
    split_ifs
    exacts [(X_mem_supported).2 (show variableRank _ ≤ variableRank _ from le_rfl), Subalgebra.zero_mem _]

end WittMapIdentities

namespace WittMapIdentities

def gradedPolyFiltration (σ : Type*) (w : σ → ℕ) : Filtration2 (MvPolynomial σ k)[X] where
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
    · subst h; rw [← C_1] at hc; rw [WeightedBounds.eq_zero_of_mem_support_C hc]; simp
    · simp at hc
  mul := by
    intro x y G H hG hH a c hc
    classical
    rw [Polynomial.coeff_mul] at hc
    obtain ⟨⟨b, d⟩, hPairMem, hc'⟩ := Finset.mem_biUnion.mp (support_sum hc)
    obtain ⟨c1, h1, c2, h2, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hc')
    have hbd' : b + d = a := by simpa using hPairMem
    have e1 := hG b c1 h1
    have e2 := hH d c2 h2
    rw [← e1, ← e2, map_add, ← hbd']; push_cast; ring

theorem mem_gradedPolyFiltration_iff {σ : Type*} {w : σ → ℕ} {x : ℤ} {G : (MvPolynomial σ k)[X]} :
    G ∈ (gradedPolyFiltration σ w).F x ↔ ∀ a, ∀ c ∈ (G.coeff a).support, ((Finsupp.weight w c + a : ℕ) : ℤ) = x :=
  Iff.rfl

theorem hom (i : Fin n) (v : V n) (a : ℕ) :
    ∀ c ∈ ((shift p k i (X v)).coeff a).support, Finsupp.weight (slotVectorWeight p) c + a = slotVectorWeight p v := by
  let Φ := gradedPolyFiltration (k := k) (V n) (slotVectorWeight p)
  have hx : HasWittDegreeBound Φ 1 v.2 (WittVector.map Polynomial.C (wittVariables p k v.1)) := by
    intro j _
    rw [map_C_wittVariables_coeff, mem_gradedPolyFiltration_iff]
    intro a c hc
    rw [Polynomial.coeff_C] at hc
    split_ifs at hc with h
    · subst h; rw [WeightedBounds.eq_single_of_mem_support_X hc, WeightedBounds.weight_single_one]; simp [slotVectorWeight]
    · simp at hc
  have hy : HasWittDegreeBound Φ 1 v.2 (if v.1 = i then WittVector.teichmuller p
      (Polynomial.X : (MvPolynomial (V n) k)[X]) else 0) := by
    split_ifs
    · apply HasWittDegreeBound.teichmuller2
      rw [mem_gradedPolyFiltration_iff]
      intro a c hc
      rw [Polynomial.coeff_X] at hc
      split_ifs at hc with h
      · subst h; rw [← C_1] at hc; rw [WeightedBounds.eq_zero_of_mem_support_C hc]; simp
      · simp at hc
    · exact HasWittDegreeBound.zero_wittVector
  have := (hx.add hy) v.2 le_rfl
  rw [← shift_X, mem_gradedPolyFiltration_iff] at this
  intro c hc
  have h := this a c hc
  simp only [one_mul] at h
  exact_mod_cast h

def shiftDerivation (i : Fin n) : Derivation k (MvPolynomial (V n) k) (MvPolynomial (V n) k) where
  toFun P := (shift p k i P).coeff 1
  map_add' P Q := by simp
  map_smul' c P := by simp
  map_one_eq_zero' := by simp [Polynomial.coeff_one]
  leibniz' P Q := by
    show (shift p k i (P * Q)).coeff 1 = P • (shift p k i Q).coeff 1 + Q • (shift p k i P).coeff 1
    rw [map_mul, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp [shift_coeff_zero, smul_eq_mul]
    ring

theorem shiftDerivation_apply (i : Fin n) (P : MvPolynomial (V n) k) :
    shiftDerivation (p := p) i P = (shift p k i P).coeff 1 := rfl

end WittMapIdentities

theorem shift_isWeightedShiftFamily [CharP k p] [PerfectRing k p] :
    IsWeightedShiftFamily (slotVectorWeight p) (variableRank (n := n)) (fun i => shift p k i) where
  weight_pos2 v := pow_pos (Fact.out : p.Prime).pos _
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
  zero i P := WittMapIdentities.shift_coeff_zero i P
  hom i v a := WittMapIdentities.hom i v a
  supp i v a := WittMapIdentities.shift_X_coeff_mem_supported i v a
  ker F hF := by
    by_contra hShiftDerivZero
    push Not at hShiftDerivZero
    apply not_irreducible_of_pderiv_eq_zero (p := p) _ hF
    rintro ⟨i, j⟩
    refine pderiv_eq_zero_of_derivation_eq_zero i (WittMapIdentities.shiftDerivation (p := p) i) ?_ ?_ ?_ (hShiftDerivZero i) j
    · intro v hSlotNe
      rw [WittMapIdentities.shiftDerivation_apply, WittMapIdentities.shift_X]
      simp [hSlotNe]
    · rw [WittMapIdentities.shiftDerivation_apply, WittMapIdentities.shift_X]
      simp [WittVector.add_coeff_zero]
    · intro j hj
      have h := linear_coeff_sum_zero (wittVariables p k i) j hj
      refine Eq.trans ?_ h
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [WittMapIdentities.shiftDerivation_apply, WittMapIdentities.shift_X]
      simp [wittVariables]

end WittAuxiliary
