/- Reading edition
Extends elimination of one variable to arbitrary maps between finite index types by
composing projections, renaming variables and imposing coordinate equalities.
-/

module
public import P.Arithmetic.E.EffectiveEliminationStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
open MvPolynomial ArithmeticCore.V.Vojta
open Fintype (card)

private theorem bounded_mono168 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem bounded_rename_of_injective29 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} {f : σ → τ}
    (hf : Function.Injective f) (hP : Bounded2 g P) : Bounded2 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

private theorem bounded_X_sub_X {σ : Type} {g : ℕ} {a b : σ} (hab : a ≠ b) (hg : 1 ≤ g) :
    Bounded2 g (X a - X b : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_sub _ _).trans (by simp [totalDegree_X, hg]), ?_⟩
  have hsub : (X a - X b : MvPolynomial σ ℤ).support ⊆
      {Finsupp.single a 1, Finsupp.single b 1} := fun m hm => by
    have := support_sub σ (X a : MvPolynomial σ ℤ) (X b) hm
    simp only [support_X, Finset.mem_union, Finset.mem_singleton] at this
    simpa using this
  have hNonzero : Finsupp.single a 1 ≠ Finsupp.single b 1 := fun h =>
    hab ((Finsupp.single_left_inj one_ne_zero).1 h)
  calc ∑ m ∈ (X a - X b : MvPolynomial σ ℤ).support, ((X a - X b : MvPolynomial σ ℤ).coeff m).natAbs
      ≤ ∑ m ∈ {Finsupp.single a 1, Finsupp.single b 1},
          ((X a - X b : MvPolynomial σ ℤ).coeff m).natAbs := Finset.sum_le_sum_of_subset hsub
    _ = 2 := by simp [Finset.sum_pair hNonzero, coeff_X, hNonzero, hNonzero.symm]
    _ ≤ 2 ^ g := by simpa using Nat.pow_le_pow_right two_pos hg

private theorem two_mul_lt_growth {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : 2 * b < G b := by
  have h₁ := hG.2 b
  have h₂ : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

private def BoundedEliminationAlong (c : ℕ) (B : ℕ → ℕ) {μ ι : Type} (e : μ → ι) : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (g : ℕ) (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ)
    (t : ι → F), c ≤ g → allBounded g S → Bounded2 g D → IsCommonZero2 S t → aeval t D ≠ 0 →
    ∃ (S' : Set (MvPolynomial μ ℤ)) (D' : MvPolynomial μ ℤ), allBounded (B g) S' ∧
      Bounded2 (B g) D' ∧ IsCommonZero2 S' (t ∘ e) ∧ aeval (t ∘ e) D' ≠ 0 ∧
      ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
        (y : μ → WittVector p K), isNondegenerateWittPoint S' D' y → ∃ x, isNondegenerateWittPoint S D x ∧ x ∘ e = y

private theorem bounded_elimination_along_mono {c c' : ℕ} {B B' : ℕ → ℕ} {μ ι : Type} {e : μ → ι}
    (h : BoundedEliminationAlong c B e) (hc : c ≤ c') (hB : ∀ g, c' ≤ g → B g ≤ B' g) :
    BoundedEliminationAlong c' B' e := by
  intro F _ _ g S D t hg hS hD h0 h1
  obtain ⟨S', D', hS', hD', hAtZero, hFirst, hl⟩ := h F g S D t (hc.trans hg) hS hD h0 h1
  exact ⟨S', D', fun q hq => bounded_mono168 (hB g hg) (hS' q hq), bounded_mono168 (hB g hg) hD',
    hAtZero, hFirst, hl⟩

private theorem bounded_elimination_along_comp {c₁ c₂ : ℕ} {B₁ B₂ : ℕ → ℕ} {μ κ ι : Type} {e₁ : μ → κ}
    {e₂ : κ → ι} (h₁ : BoundedEliminationAlong c₁ B₁ e₁) (h₂ : BoundedEliminationAlong c₂ B₂ e₂)
    (hc : ∀ g, c₂ ≤ g → c₁ ≤ B₂ g) : BoundedEliminationAlong c₂ (B₁ ∘ B₂) (e₂ ∘ e₁) := by
  intro F _ _ g S D t hg hS hD h0 h1
  obtain ⟨S₁, D₁, hS₁, hDBound, hFirstNonneg, hStepAux24, hl₁⟩ := h₂ F g S D t hg hS hD h0 h1
  obtain ⟨S', D', hS', hD', hAtZero, hFirst, hl⟩ := h₁ F (B₂ g) S₁ D₁ (t ∘ e₂) (hc g hg) hS₁ hDBound hFirstNonneg hStepAux24
  refine ⟨S', D', hS', hD', hAtZero, hFirst, fun p _ K _ _ _ y hy => ?_⟩
  obtain ⟨x₁, hx₁, rfl⟩ := hl p K y hy
  obtain ⟨x, hx, rfl⟩ := hl₁ p K x₁ hx₁
  exact ⟨x, hx, rfl⟩

private theorem bounded_elimination_along_equiv (c : ℕ) {μ ι : Type} (φ : μ ≃ ι) : BoundedEliminationAlong c id φ := by
  intro F _ _ g S D t _ hS hD h0 h1
  refine ⟨rename φ.symm '' S, rename φ.symm D, ?_, bounded_rename_of_injective29 φ.symm.injective hD, ?_, ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact bounded_rename_of_injective29 φ.symm.injective (hS q hq)
  · rintro _ ⟨q, hq, rfl⟩
    simpa [aeval_rename, Function.comp_def] using h0 q hq
  · simpa [aeval_rename, Function.comp_def] using h1
  · rintro p _ K _ _ _ y ⟨hy0, hy1⟩
    refine ⟨y ∘ φ.symm, ⟨fun q hq => ?_, ?_⟩, funext fun m => by simp⟩
    · simpa [aeval_rename] using hy0 _ ⟨q, hq, rfl⟩
    · simpa [aeval_rename] using hy1

private theorem elimination_along_of_sum_inl {c : ℕ} {B : ℕ → ℕ} {μ ι : Type} (e : μ → ι)
    (h : BoundedEliminationAlong c B (Sum.inl : μ → μ ⊕ ι)) : BoundedEliminationAlong (max c 1) B e := by
  intro F _ _ g S D t hg hS hD h0 h1
  let S₂ : Set (MvPolynomial (μ ⊕ ι) ℤ) :=
    rename Sum.inr '' S ∪ Set.range fun m => X (Sum.inl m) - X (Sum.inr (e m))
  have hS₂ : allBounded g S₂ := by
    rintro _ (⟨q, hq, rfl⟩ | ⟨m, rfl⟩)
    · exact bounded_rename_of_injective29 Sum.inr_injective (hS q hq)
    · exact bounded_X_sub_X Sum.inl_ne_inr (le_of_max_le_right hg)
  have hSecondAux9 : IsCommonZero2 S₂ (Sum.elim (t ∘ e) t) := by
    rintro _ (⟨q, hq, rfl⟩ | ⟨m, rfl⟩)
    · simpa [aeval_rename] using h0 q hq
    · simp
  obtain ⟨S', D', hS', hD', hAtZero, hFirst, hl⟩ := h F g S₂ (rename Sum.inr D) _
    (le_of_max_le_left hg) hS₂ (bounded_rename_of_injective29 Sum.inr_injective hD) hSecondAux9
    (by simpa [aeval_rename] using h1)
  refine ⟨S', D', hS', hD', hAtZero, hFirst, fun p _ K _ _ _ y hy => ?_⟩
  obtain ⟨x, ⟨hx0, hx1⟩, rfl⟩ := hl p K y hy
  refine ⟨x ∘ Sum.inr, ⟨fun q hq => ?_, ?_⟩, funext fun m => ?_⟩
  · simpa [aeval_rename] using hx0 _ (Or.inl ⟨q, hq, rfl⟩)
  · simpa [aeval_rename] using hx1
  · exact (sub_eq_zero.1 (by simpa using hx0 _ (Or.inr ⟨m, rfl⟩))).symm

private theorem elimination_along_sum_inl_fin {G : ℕ → ℕ} (hG : Good G) (hE : OptionProjectionLifts G) (n : ℕ)
    (μ : Type) [Fintype μ] :
    BoundedEliminationAlong (2 * (card μ + n)) G^[n] (Sum.inl : μ → μ ⊕ Fin n) := by
  induction n with
  | zero => exact bounded_elimination_along_equiv _ (Equiv.sumEmpty μ (Fin 0)).symm
  | succ n ih =>
    let φ : Option (μ ⊕ Fin n) ≃ μ ⊕ Fin (n + 1) :=
      (Equiv.optionEquivSumPUnit.{0} (μ ⊕ Fin n)).trans <|
      (Equiv.sumAssoc _ _ _).trans <| Equiv.sumCongr (Equiv.refl μ) <|
        (Equiv.optionEquivSumPUnit.{0} (Fin n)).symm.trans (finSuccEquiv n).symm
    have hStep17 : BoundedEliminationAlong (card (μ ⊕ Fin n) + card (Option (μ ⊕ Fin n))) G some :=
      hE (μ ⊕ Fin n)
    have h := bounded_elimination_along_comp ih (bounded_elimination_along_comp hStep17 (bounded_elimination_along_equiv _ φ)
      fun _ hg => hg) fun g hg => by
        have := two_mul_lt_growth hG g
        simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin] at hg
        simp only [Function.comp_apply, id_eq]
        omega
    have hFun : (φ ∘ some) ∘ (Sum.inl : μ → μ ⊕ Fin n) = Sum.inl := funext fun _ => by simp [φ]
    rw [hFun] at h
    refine bounded_elimination_along_mono h ?_ fun g _ => (Function.iterate_succ_apply G n g).ge
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    omega

theorem finite_map_elimination_of_single_step : projectionGeneralization := by
  intro G G' hIndexJ hE μ ι _ _ e
  have hG := hIndexJ.1
  let φ : μ ⊕ Fin (card ι) ≃ μ ⊕ ι := Equiv.sumCongr (Equiv.refl μ) (Fintype.equivFin ι).symm
  have h₁ := bounded_elimination_along_comp (elimination_along_sum_inl_fin hG hE (card ι) μ) (bounded_elimination_along_equiv _ φ)
    fun _ hg => hg
  have hFun : φ ∘ (Sum.inl : μ → μ ⊕ Fin (card ι)) = Sum.inl := funext fun _ => rfl
  rw [hFun] at h₁
  have hExpansion26 : BoundedEliminationAlong (card μ + card ι) G (Equiv.refl ι) :=
    bounded_elimination_along_mono (bounded_elimination_along_equiv _ (Equiv.refl ι)) le_rfl fun g _ =>
      (by have := two_mul_lt_growth hG g; simp only [id_eq]; omega)
  have h₂ := bounded_elimination_along_comp (elimination_along_of_sum_inl e h₁) hExpansion26 fun g hg => by
    have := two_mul_lt_growth hG g
    exact max_le (by omega) (by omega)
  refine bounded_elimination_along_mono h₂ le_rfl fun g hg => ?_
  have hg' : g ≤ G g := by have := two_mul_lt_growth hG g; omega
  have hmono := hG.1.monotone_iterate_of_le_map hg'
  have hIterate2 : G g ≤ G^[99] g := by simpa using hmono (show 1 ≤ 99 by norm_num)
  calc ((G^[card ι] ∘ id) ∘ G) g = G^[card ι + 1] g := (Function.iterate_succ_apply G _ g).symm
    _ ≤ G^[G^[99] g] g := hmono (by have := two_mul_lt_growth hG g; omega)
    _ ≤ G' g := by simpa [jump2] using hIndexJ.2 g

end ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
