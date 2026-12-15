/- Reading edition
Bounds determinants of derivative pairing matrices, shows alternating determinants vanish
beyond the index cardinality and are nonzero when empty, then proves either exceptionality
or matching maximal nonzero minors exist.
-/

module
public import P.AbelianHeights.H.HeightGapAuxiliaryStatements
public import P.AbelianHeights.S.SizeParameterMonotonicity
public import P.Vojta.B.BoundedIntegerPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ForwardStepReduction3
open MvPolynomial ArithmeticCore.V.Vojta Fintype

namespace rankAlternative

section TranscendenceBasisAlgSize
variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem bounded_X (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ 0 0 0 0).2.2.1 i

private theorem bounded_mul57 (hP : Bounded2 g P) (hQ : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) :=
  (polynomial_bound_properties2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem bounded_rename51 (f : σ → τ) (hP : Bounded2 g P) : Bounded2 g (rename f P) :=
  (polynomial_bound_properties2 σ τ g 0 P 0).2.2.2.2.2.2.2.2.2.1 hP f

private theorem bounded_sum25 (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, Bounded2 g (f i)) :
    Bounded2 (g + s.card) (∑ i ∈ s, f i) :=
  ((polynomial_bound_properties2 σ τ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

private theorem bounded_det [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ))
    (h : ∀ i j, Bounded2 g (M i j)) : Bounded2 (card τ * (g + card τ)) M.det :=
  (polynomial_bound_properties2 σ τ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

end TranscendenceBasisAlgSize

variable {𝒞 : Cone} {g : ℕ} (𝓗 : ConePolynomialData 𝒞 g) {τ : Type}

private def partnerEntry2 (a₀ : 𝒞.θ) (c : 𝓗.E) (q : τ × 𝓗.E) :
    MvPolynomial ((𝒞.θ ⊕ 𝒞.η) ⊕ τ × (𝒞.θ ⊕ 𝒞.η)) ℤ :=
  ∑ c', rename Sum.inl (𝓗.R a₀ c q.2 c') * X (Sum.inr (q.1, Sum.inl c'))

private def partnerDeterminant2 (a₀ : 𝒞.θ) {k : ℕ} (col : Fin k → τ × 𝓗.E) (row : Fin k → 𝓗.E) :
    MvPolynomial ((𝒞.θ ⊕ 𝒞.η) ⊕ τ × (𝒞.θ ⊕ 𝒞.η)) ℤ :=
  (Matrix.of fun i j => partnerEntry2 𝓗 a₀ (row i) (col j)).det

private theorem aeval_partnerDeterminant2 {S : Type} [CommRing S] (a₀ : 𝒞.θ) (x : 𝒞.θ ⊕ 𝒞.η → S)
    (v : τ → 𝒞.θ ⊕ 𝒞.η → S) {k : ℕ} (col : Fin k → τ × 𝓗.E) (row : Fin k → 𝓗.E) :
    aeval (Sum.elim x fun q : τ × (𝒞.θ ⊕ 𝒞.η) => v q.1 q.2) (partnerDeterminant2 𝓗 a₀ col row) =
      minorDet (fun c q => 𝓗.relationPairing x a₀ (v q.1) c q.2) col row := by
  rw [partnerDeterminant2, AlgHom.map_det]
  unfold minorDet
  congr 1
  ext i j
  simp [partnerEntry2, ConePolynomialData.relationPairing, aeval_rename]

private theorem bounded_pairDeterminant {s : ℕ} (hS : 𝓗.Sized2 s) (a₀ : 𝒞.θ) {k : ℕ} (col : Fin k → τ × 𝓗.E)
    (row : Fin k → 𝓗.E) : Bounded2 (k * (s + 1 + card 𝒞.θ + k)) (partnerDeterminant2 𝓗 a₀ col row) := by
  have hp : ∀ c (q : τ × 𝓗.E), Bounded2 (s + 1 + card 𝒞.θ) (partnerEntry2 𝓗 a₀ c q) := fun c q =>
    bounded_sum25 Finset.univ _ fun c' _ =>
      bounded_mul57 (bounded_rename51 Sum.inl (hS.forms2.2.2.1 a₀ c q.2 c')) (bounded_X _)
  have h := bounded_det (Matrix.of fun i j => partnerEntry2 𝓗 a₀ (row i) (col j)) fun i j => hp (row i) (col j)
  rw [Fintype.card_fin] at h
  exact h

private theorem alternatingDet_eq_zero_of_card_lt {ε κ S : Type} [Fintype ε] [CommRing S] (N : ε → κ → S) {k : ℕ}
    (hk : card ε < k) (col : Fin k → κ) : minorDet N col = 0 := by
  funext row
  have hRowNotInj : ¬ Function.Injective row := fun h => by
    have := Fintype.card_le_of_injective row h
    simp at this
    omega
  obtain ⟨i, j, hij, hNonzero⟩ := Function.not_injective_iff.mp hRowNotInj
  show (Matrix.of fun i j => N (row i) (col j)).det = 0
  exact Matrix.det_zero_of_row_eq hNonzero (by funext l; simp [hij])

private theorem alternatingDet_empty_ne_zero {ε κ S : Type} [CommRing S] [Nontrivial S] (N : ε → κ → S)
    (col : Fin 0 → κ) : minorDet N col ≠ 0 := fun h => by
  have := congrFun h Fin.elim0
  simp [minorDet, Matrix.det_isEmpty] at this

end rankAlternative

open rankAlternative in
public theorem rank_alternative_holds : rankAlternative := by
  intro G hG hT s e g 𝒞 𝓗 E _ F _ _ w a₀ T shiftDeriv x v hS hShiftV hgen
  classical
  obtain ⟨⟨hL, -⟩, -⟩ := hT
  have hSizeProp : Size2.ArithmeticSizeBounds G := hL.1
  have hDerivBound : Size2.DerivationSizeBound G := hL.2.2.2.2.2.2.2.1
  have hSpecBound : Size2.SpecialisationVanishingBound G := hL.2.2.2.2.2.2.2.2.1
  set goodSet := fun c (q : E.τ × 𝓗.E) => 𝓗.relationPairing w a₀ (fun l => shiftDeriv q.1 (w l)) c q.2
  set goodSetX := fun c (q : E.τ × 𝓗.E) => 𝓗.relationPairing x a₀ (v q.1) c q.2
  let existsCol : ℕ → Prop := fun k => ∃ col : Fin k → E.τ × 𝓗.E, minorDet goodSet col ≠ 0
  set k := Nat.findGreatest existsCol (card 𝓗.E)
  have hKLe : k ≤ card 𝓗.E := Nat.findGreatest_le _
  obtain ⟨col, hcol⟩ : existsCol k := Nat.findGreatest_spec (Nat.zero_le _) ⟨Fin.elim0, alternatingDet_empty_ne_zero goodSet _⟩
  have hw1 : ∀ col' : Fin (k + 1) → E.τ × 𝓗.E, minorDet goodSet col' = 0 := by
    intro col'
    by_cases h : k + 1 ≤ card 𝓗.E
    · by_contra hNonzero
      exact Nat.findGreatest_is_greatest (Nat.lt_succ_self k) h ⟨col', hNonzero⟩
    · exact alternatingDet_eq_zero_of_card_lt goodSet (by omega) col'
  have hx1 : ∀ col' : Fin (k + 1) → E.τ × 𝓗.E, minorDet goodSetX col' = 0 := by
    intro col'
    funext row
    exact (aeval_partnerDeterminant2 𝓗 a₀ x v col' row).symm.trans (hgen.specialises _
      ((aeval_partnerDeterminant2 𝓗 a₀ w (fun t l => shiftDeriv t (w l)) col' row).trans (congrFun (hw1 col') row)))
  obtain ⟨colIdx, hColNe⟩ := Function.ne_iff.mp hcol
  by_cases hx0 : minorDet goodSetX col colIdx = 0
  · left
    have hnum := hS.baseLe3
    have he1 : e ≤ G e := (hG.lowerTail e).le
    have hELeIter : e ≤ G^[2] e := hG.le_growth_iterate 2 e
    have hGELe : G e ≤ G^[2] e := hG.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl
    have hz : ∀ l, AlgOfSize2 (G^[2] e) E.y
        ((Sum.elim w fun q : E.τ × (𝒞.θ ⊕ 𝒞.η) => shiftDeriv q.1 (w q.2)) l) := by
      rintro (l | ⟨t, l⟩)
      · exact exceptional_mono hELeIter (hgen.weightedColumnBlocks.2.2 l)
      · have hc := (hSizeProp E e (w (.inl a₀)) (w (.inl a₀)) (hgen.weightedColumnBlocks.2.2 _) (hgen.weightedColumnBlocks.2.2 _)).2.2.2.2.2
        have hShiftE : E.StructuralData (G e) fun i => shiftDeriv t (E.y i) := by
          refine ⟨hgen.weightedColumnBlocks.1.trans he1, hgen.weightedColumnBlocks.1.trans he1, fun i => ?_⟩
          show AlgOfSize2 (G e) E.y (shiftDeriv t (E.y i))
          rw [hgen.dual t i]
          split_ifs
          · simpa using hc 1 (by simp [Nat.one_le_two_pow])
          · simpa using hc 0 (by simp)
        exact hDerivBound E (G e) (shiftDeriv t) (w l) hShiftE (exceptional_mono he1 (hgen.weightedColumnBlocks.2.2 l))
    have hcard : card 𝒞.θ ≤ s := by
      have : card 𝒞.θ ≤ card (𝒞.θ ⊕ 𝒞.η) := by simp [Fintype.card_sum]
      omega
    have hGeLinear : 3 * e + 1 ≤ G e := by
      have h1 := hG.2 e
      have h2 : (e + 2) ^ 2 ≤ (e + 2) ^ (e + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    have hsize : k * (s + 1 + card 𝒞.θ + k) ≤ G^[2] e :=
      hG.val_prod_le_add (i := 1) (x := k) (y := s + 1 + card 𝒞.θ + k) (by show k ≤ G e; omega)
        (by show s + 1 + card 𝒞.θ + k ≤ G e; omega)
    have hb := bounded_mono203 hsize (bounded_pairDeterminant 𝓗 hS a₀ col colIdx)
    have hNonzero : aeval (Sum.elim w fun q : E.τ × (𝒞.θ ⊕ 𝒞.η) => shiftDeriv q.1 (w q.2)) (partnerDeterminant2 𝓗 a₀ col colIdx) ≠ 0 := by
      exact (aeval_partnerDeterminant2 𝓗 a₀ w (fun t l => shiftDeriv t (w l)) col colIdx).trans_ne hColNe
    obtain ⟨H, hHNonneg, hErrorBound, hEstimate⟩ := hSpecBound E (G^[2] e) _ (Sum.elim w fun q : E.τ × (𝒞.θ ⊕ 𝒞.η) => shiftDeriv q.1 (w q.2))
      (Sum.inl ∘ Sum.inl ∘ T) _
      (funext fun t => congrFun hgen.free t) hz hb hNonzero
    have hGIterLe : G (G^[2] e) ≤ G^[9] e := by
      rw [← Function.iterate_succ_apply' G 2 e]
      exact hG.iterate_growth_le_tower (by norm_num) le_rfl
    refine ⟨H, hHNonneg, bounded_mono203 hGIterLe hErrorBound, ?_⟩
    have hAevalZero : aeval (Sum.elim x fun q : E.τ × (𝒞.θ ⊕ 𝒞.η) => v q.1 q.2) (partnerDeterminant2 𝓗 a₀ col colIdx) = 0 :=
      (aeval_partnerDeterminant2 𝓗 a₀ x v col colIdx).trans hx0
    have hH := hEstimate F (Sum.elim x fun q : E.τ × (𝒞.θ ⊕ 𝒞.η) => v q.1 q.2) hgen.specialises hAevalZero
    simpa only [Function.comp_def, Sum.elim_inl] using hH
  · exact Or.inr ⟨k, col, ⟨hcol, hw1⟩, ⟨fun h => hx0 (congrFun h colIdx), hx1⟩⟩

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ForwardStepReduction3
