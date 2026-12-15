/- Reading edition
Develops shift maps on Witt variable polynomials, a weighted graded filtration on
polynomial rings, and the derivation taken from the first shift coefficient, verifying the
shifted dimension axioms.
-/

module
public import Q.SpecialSubvarieties.W.WittEvaluationNaturality
public import Q.SpecialSubvarieties.D.DerivationsOnWittVariables
public import Q.SpecialSubvarieties.W.WittTeichmullerPerturbationDerivative

@[expose] public section

noncomputable section
namespace WittAuxiliary
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k]

namespace ShiftOperator

theorem map_map_comp {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] (f : B →+* C) (g : A →+* B)
    (x : WittVector p A) : WittVector.map f (WittVector.map g x) = WittVector.map (f.comp g) x := by
  ext j; simp [WittVector.map_coeff]
theorem map_eq_self_of_forall {A : Type*} [CommRing A] (f : A →+* A) (hf : ∀ x, f x = x) (x : WittVector p A) :
    WittVector.map f x = x := by
  ext j; simp [WittVector.map_coeff, hf]
theorem shift_coeff_zero (i : Fin n) (P : MvPolynomial (V n) k) : (shift p k i P).coeff 0 = P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    show ((shift p k i) (algebraMap k _ c)).coeff 0 = algebraMap k _ c
    rw [AlgHom.commutes, Polynomial.algebraMap_apply, Polynomial.coeff_C_zero]
  | add P Q hP hQ => rw [map_add, Polynomial.coeff_add, hP, hQ]
  | mul_X P v hP =>
    rw [map_mul, Polynomial.mul_coeff_zero, hP]
    congr 1
    rw [show shift p k i (X v) = _ from ev_X _ v]
    split_ifs
    · rw [Polynomial.coeff_zero_eq_eval_zero, LinearRelation.add_teichmuller_X_coeff_eval_zero]; simp [wittVariables]
    · simp [wittVariables, WittVector.map_coeff]
end ShiftOperator

theorem constantCoeff_trans (z : Fin n → WittVector p k) (P : MvPolynomial (V n) k) :
    constantCoeff (trans z P) = ev k z P := by
  have hu : ∀ i, WittVector.map (constantCoeff : MvPolynomial (V n) k →+* k)
      (wittVariables p k i) = 0 := by
    intro i; ext j; simp [wittVariables, WittVector.map_coeff]
  have hc : ∀ i, WittVector.map (constantCoeff : MvPolynomial (V n) k →+* k)
      (constantLift p k (MvPolynomial (V n) k) (z i)) = z i := by
    intro i
    rw [WittAuxiliary.constantLift, ShiftOperator.map_map_comp]
    exact ShiftOperator.map_eq_self_of_forall _ (fun x => by simp) _
  have key : (constantCoeff : MvPolynomial (V n) k →+* k).comp
      (trans z : MvPolynomial (V n) k →+* MvPolynomial (V n) k) =
      (ev k z : MvPolynomial (V n) k →+* k) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      show constantCoeff (trans z (C c)) = ev k z (C c)
      simp [MvPolynomial.algHom_C]
    · intro v
      show constantCoeff (trans z (X v)) = ev k z (X v)
      simp only [WittAuxiliary.trans, ev_X]
      rw [← WittVector.map_coeff (constantCoeff : MvPolynomial (V n) k →+* k), map_add, hu, hc,
        add_zero]
  exact DFunLike.congr_fun key P
theorem trans_compatible_shift (z : Fin n → WittVector p k) : CompatibleOppositePairs (fun i => shift p k i) (trans z) := by
  intro i P a
  show trans z ((shift p k i P).coeff a) = (shift p k i (trans z P)).coeff a
  have hWittMapEq : ∀ i', WittVector.map
      ((Polynomial.mapAlgHom (trans z) :
          (MvPolynomial (V n) k)[X] →ₐ[k] (MvPolynomial (V n) k)[X]) :
        (MvPolynomial (V n) k)[X] →+* (MvPolynomial (V n) k)[X])
      (WittVector.map Polynomial.C (wittVariables p k i') +
        if i' = i then WittVector.teichmuller p Polynomial.X else 0) =
      WittVector.map (shift p k i : MvPolynomial (V n) k →+* (MvPolynomial (V n) k)[X])
        (constantLift p k _ (z i') + wittVariables p k i') := by
    intro i'
    have h1 : ((Polynomial.mapAlgHom (trans z) : (MvPolynomial (V n) k)[X] →ₐ[k]
        (MvPolynomial (V n) k)[X]) : (MvPolynomial (V n) k)[X] →+* (MvPolynomial (V n) k)[X]).comp
        Polynomial.C =
        Polynomial.C.comp (trans z : MvPolynomial (V n) k →+* MvPolynomial (V n) k) :=
      RingHom.ext fun x => by simp [Polynomial.coe_mapAlgHom]
    have h2 : (Polynomial.C : MvPolynomial (V n) k →+* (MvPolynomial (V n) k)[X]).comp
        (algebraMap k (MvPolynomial (V n) k)) = algebraMap k (MvPolynomial (V n) k)[X] :=
      RingHom.ext fun c => (Polynomial.algebraMap_apply c).symm
    have hT : WittVector.map (trans z : MvPolynomial (V n) k →+* MvPolynomial (V n) k)
        (wittVariables p k i') = constantLift p k _ (z i') + wittVariables p k i' := map_ev_wittVariables _ i'
    have hS : WittVector.map (shift p k i : MvPolynomial (V n) k →+* (MvPolynomial (V n) k)[X])
        (wittVariables p k i') = WittVector.map Polynomial.C (wittVariables p k i') +
          (if i' = i then WittVector.teichmuller p Polynomial.X else 0) := map_ev_wittVariables _ i'
    have hd : WittVector.map ((Polynomial.mapAlgHom (trans z) : (MvPolynomial (V n) k)[X] →ₐ[k]
        (MvPolynomial (V n) k)[X]) : (MvPolynomial (V n) k)[X] →+* (MvPolynomial (V n) k)[X])
        (if i' = i then WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])
          else 0) =
        if i' = i then WittVector.teichmuller p Polynomial.X else 0 := by
      split_ifs
      · rw [WittVector.map_teichmuller]; simp [Polynomial.coe_mapAlgHom]
      · exact map_zero _
    rw [map_add, map_add, map_constantLift, hS, hd, ShiftOperator.map_map_comp, h1, ← ShiftOperator.map_map_comp, hT, map_add,
      WittAuxiliary.constantLift, WittAuxiliary.constantLift, ShiftOperator.map_map_comp, h2, add_assoc]
  have key : Polynomial.mapAlgHom (trans z) (shift p k i P) = shift p k i (trans z P) := by
    unfold WittAuxiliary.shift WittAuxiliary.trans
    rw [ev_map_eq, ev_map_eq]
    exact congrArg (fun Z => ev k Z P) (funext hWittMapEq)
  rw [← key, Polynomial.coe_mapAlgHom, Polynomial.coeff_map]
  rfl
theorem trans_isSplitGadget (z : Fin n → WittVector p k) : IsSplitGadget variableRank (trans z) := by
  rintro ⟨i, j⟩
  have hc : ∀ l, (constantLift p k (MvPolynomial (V n) k) (z i)).coeff l ∈
      supported k {u : V n | variableRank u < variableRank (i, j)} := by
    intro l; rw [WittAuxiliary.constantLift, WittVector.map_coeff]; exact Subalgebra.algebraMap_mem _ _
  have hu : ∀ l < j, (wittVariables p k i).coeff l ∈ supported k {u : V n | variableRank u < variableRank (i, j)} := by
    intro l hl
    simp only [wittVariables, WittVector.coeff_mk]
    apply X_mem_supported.2
    show variableRank (i, l) < variableRank (i, j)
    have := i.pos
    simp only [variableRank]; nlinarith
  have key := add_coeff_sub_mem_of_low_mem (supported k {u : V n | variableRank u < variableRank (i, j)}).toSubring j
    (fun l _ => hc l) hu
  have h := add_mem key (hc j)
  rw [sub_right_comm, sub_add_cancel] at h
  simpa [WittAuxiliary.trans, ev_X, wittVariables] using h
namespace ShiftOperator

theorem shift_X (i : Fin n) (v : V n) : shift p k i (X v) =
    (WittVector.map Polynomial.C (wittVariables p k v.1) +
      if v.1 = i then WittVector.teichmuller p Polynomial.X else 0).coeff v.2 := by
  exact ev_X _ v
theorem map_C_wittVariables_coeff (i : Fin n) (j : ℕ) :
    (WittVector.map Polynomial.C (wittVariables p k i)).coeff j = Polynomial.C (X (i, j)) := by
  simp [wittVariables, WittVector.map_coeff]
theorem teichmuller_X_coeff_supported (s : Set (V n)) (l a : ℕ) :
    ((WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])).coeff l).coeff a ∈
      supported k s := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [WittVector.teichmuller_coeff_zero, Polynomial.coeff_X]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hl]; simp
private theorem mem_range_mapRingHom_iff {s : Set (V n)} {f : (MvPolynomial (V n) k)[X]} :
    f ∈ (Polynomial.mapRingHom (supported k s).toSubring.subtype).range ↔
      ∀ a, f.coeff a ∈ supported k s := by
  constructor
  · rintro ⟨g, rfl⟩ a
    rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map]
    exact (g.coeff a).2
  · intro h
    obtain ⟨g, hg⟩ := (Polynomial.lifts_iff_coeff_lifts (f := (supported k s).toSubring.subtype)
      f).2 fun a => ⟨⟨_, h a⟩, rfl⟩
    exact ⟨g, hg⟩
theorem supportFunction (i : Fin n) (v : V n) (a : ℕ) :
    (shift p k i (X v)).coeff a ∈ supported k {u | variableRank u ≤ variableRank v} := by
  have hx : ∀ l ≤ v.2, (WittVector.map Polynomial.C (wittVariables p k v.1)).coeff l ∈
      (Polynomial.mapRingHom (supported k {u : V n | variableRank u ≤ variableRank v}).toSubring.subtype).range := by
    intro l hl
    rw [mem_range_mapRingHom_iff, map_C_wittVariables_coeff]
    intro b
    rw [Polynomial.coeff_C]
    split_ifs
    · apply X_mem_supported.2
      show variableRank (v.1, l) ≤ variableRank v
      simp only [variableRank]; gcongr
    · exact zero_mem _
  have hy : ∀ l, (if v.1 = i then
      WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X]) else 0).coeff l ∈
      (Polynomial.mapRingHom (supported k {u : V n | variableRank u ≤ variableRank v}).toSubring.subtype).range := by
    intro l; rw [mem_range_mapRingHom_iff]; intro b
    split_ifs
    · exact teichmuller_X_coeff_supported _ l b
    · simp
  have h := add_mem (add_coeff_sub_mem_of_low_mem _ v.2 (fun l hl => hx l hl.le) (fun l _ => hy l))
    (add_mem (hx v.2 le_rfl) (hy v.2))
  rw [sub_sub, sub_add_cancel] at h
  rw [shift_X]
  exact mem_range_mapRingHom_iff.1 h a
end ShiftOperator

namespace ShiftOperator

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
    obtain ⟨⟨b, d⟩, hbEqD, hc'⟩ := Finset.mem_biUnion.mp (support_sum hc)
    obtain ⟨c1, h1, c2, h2, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hc')
    have hbd' : b + d = a := by simpa using hbEqD
    have e1 := hG b c1 h1
    have e2 := hH d c2 h2
    rw [← e1, ← e2, map_add, ← hbd']; push_cast; ring

theorem mem_gradedPolyFiltration_iff {σ : Type*} {w : σ → ℕ} {x : ℤ} {G : (MvPolynomial σ k)[X]} :
    G ∈ (gradedPolyFiltration σ w).F x ↔ ∀ a, ∀ c ∈ (G.coeff a).support, ((Finsupp.weight w c + a : ℕ) : ℤ) = x :=
  Iff.rfl
theorem hom (i : Fin n) (v : V n) (a : ℕ) :
    ∀ c ∈ ((shift p k i (X v)).coeff a).support, Finsupp.weight (slotVectorWeight p) c + a = slotVectorWeight p v := by
  intro c hc
  have hW : HasWittDegreeBound (gradedPolyFiltration (k := k) (V n) (slotVectorWeight p)) 1 v.2
      (WittVector.map Polynomial.C (wittVariables p k v.1) +
        if v.1 = i then WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])
        else 0) := by
    refine HasWittDegreeBound.add ?_ ?_
    · intro j _
      rw [map_C_wittVariables_coeff, mem_gradedPolyFiltration_iff]
      intro b c' hc'
      rw [Polynomial.coeff_C] at hc'
      split_ifs at hc' with hb
      · rw [WeightedBounds.eq_single_of_mem_support_X hc', WeightedBounds.weight_single_one, hb]; simp [slotVectorWeight]
      · simp at hc'
    · split_ifs
      · refine HasWittDegreeBound.teichmuller2 ?_
        rw [mem_gradedPolyFiltration_iff]; intro b c' hc'
        rw [Polynomial.coeff_X] at hc'
        split_ifs at hc' with hb
        · rw [← C_1] at hc'; rw [WeightedBounds.eq_zero_of_mem_support_C hc', ← hb]; simp
        · simp at hc'
      · exact HasWittDegreeBound.topPath
  have h := mem_gradedPolyFiltration_iff.1 (hW v.2 le_rfl) a c (by rw [shift_X] at hc; exact hc)
  have h' : ((Finsupp.weight (slotVectorWeight p) c + a : ℕ) : ℤ) = ((slotVectorWeight p v : ℕ) : ℤ) := by
    rw [h]; simp [slotVectorWeight]
  exact_mod_cast h'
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
end ShiftOperator

theorem shift_isEigen [CharP k p] [PerfectRing k p] :
    IsEigen (slotVectorWeight p) (variableRank (n := n)) (fun i => shift p k i) := by
  refine ⟨fun v => pow_pos (Fact.out : Nat.Prime p).pos _, ?_,
    ShiftOperator.shift_coeff_zero,
    ShiftOperator.hom, ShiftOperator.supportFunction, ?_⟩
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [variableRank] at h
    have ha := a.isLt
    have hc := c.isLt
    have hbEqD : b = d := by
      rcases lt_trichotomy b d with hbEqD | hbEqD | hbEqD
      · exfalso; have : (b + 1) * n ≤ d * n := Nat.mul_le_mul_right _ hbEqD; nlinarith
      · exact hbEqD
      · exfalso; have : (d + 1) * n ≤ b * n := Nat.mul_le_mul_right _ hbEqD; nlinarith
    subst hbEqD
    exact Prod.ext (Fin.ext (Nat.add_left_cancel h)) rfl
  · intro F hF
    by_contra imported_bound_spec
    push_neg at imported_bound_spec
    refine not_irreducible_of_pderiv_eq_zero (p := p) (fun v => ?_) hF
    refine pderiv_eq_zero_of_derivation_eq_zero v.1 (ShiftOperator.shiftDerivation (p := p) v.1) ?_ ?_ ?_
      (by rw [ShiftOperator.shiftDerivation_apply]; exact imported_bound_spec v.1) v.2
    · intro u hu
      simp [ShiftOperator.shiftDerivation_apply, ShiftOperator.shift_X, hu, ShiftOperator.map_C_wittVariables_coeff]
    · simp [ShiftOperator.shiftDerivation_apply, ShiftOperator.shift_X, ShiftOperator.map_C_wittVariables_coeff,
        WittVector.add_coeff_zero, WittVector.teichmuller_coeff_zero]
    · intro j hj
      have := linear_coeff_sum_zero (p := p) (wittVariables p k v.1) j hj
      simpa [ShiftOperator.shiftDerivation_apply, ShiftOperator.shift_X, wittVariables] using this
end WittAuxiliary
