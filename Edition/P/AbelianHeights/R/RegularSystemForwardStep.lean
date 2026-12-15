/- Reading edition
Bounds sizes of derivatives, products and sums of integer polynomials, builds bounded
regular systems from monic relations via vanishing derivatives, and iterates a forward
step to derive the imported height bound.
-/

module
public import P.AbelianHeights.H.HeightBoundStatementCatalog
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.C.CutOutInWeightShortProof
public import P.Vojta.B.BoundedIntegerPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
open MvPolynomial ArithmeticCore.V.Vojta

section TranscendenceBasisAlgSize
variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem bounded_mono197 (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  (polynomial_bound_properties2 σ σ g g' P 0).1 h hP

private theorem bounded_X (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ 0 0 0 0).2.2.1 i

private theorem bounded_mul54 (hP : Bounded2 g P) (hQ : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) :=
  (polynomial_bound_properties2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem bounded_pow (hP : Bounded2 g P) (k : ℕ) : Bounded2 (k * g) (P ^ k) :=
  (polynomial_bound_properties2 σ σ g 0 P 0).2.2.2.2.2.2.2.1 hP k

private theorem bounded_pderiv (hP : Bounded2 g P) (i : σ) : Bounded2 (2 * g) (pderiv i P) :=
  (polynomial_bound_properties2 σ σ g 0 P 0).2.2.2.2.2.2.2.2.1 hP i

private theorem bounded_rename47 (f : σ → τ) (hP : Bounded2 g P) : Bounded2 g (rename f P) :=
  (polynomial_bound_properties2 σ τ g 0 P 0).2.2.2.2.2.2.2.2.2.1 hP f

private theorem bounded_finset_sum {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, Bounded2 g (f i)) :
    Bounded2 (g + s.card) (∑ i ∈ s, f i) :=
  ((polynomial_bound_properties2 σ ι g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1

private theorem bounded_iterated_pderiv3 (hP : Bounded2 g P) (ℓ : List σ) :
    Bounded2 (2 ^ ℓ.length * g) (ℓ.foldr (fun i R => pderiv i R) P) := by
  induction ℓ with
  | nil => simpa using hP
  | cons i ℓ ih =>
    have := bounded_pderiv ih i
    simpa [pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using this

end TranscendenceBasisAlgSize

section OneVariable
variable {θ η : Type} [DecidableEq θ] [DecidableEq η]

private theorem pderiv_inr_rename_inl5 (y : η) (c : MvPolynomial θ ℤ) :
    pderiv (Sum.inr y) (rename (Sum.inl : θ → θ ⊕ η) c) = 0 := by
  induction c using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p i hp => simp [Derivation.leibniz, hp, pderiv_X]

private theorem pderiv_inr_eval_self (y : η) (p : Polynomial (MvPolynomial θ ℤ)) :
    pderiv (Sum.inr y) (p.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) =
      (Polynomial.derivative p).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.derivative_add, Polynomial.eval₂_add]
  | monomial n c =>
    rcases n with _ | n
    · simp [pderiv_inr_rename_inl5]
    · simp [Polynomial.derivative_monomial, Derivation.leibniz, Derivation.leibniz_pow, pderiv_inr_rename_inl5,
        pderiv_X]
      ring

private theorem pderiv_inr_eval_other {y y' : η} (h : y' ≠ y) (p : Polynomial (MvPolynomial θ ℤ)) :
    pderiv (Sum.inr y') (p.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, map_add, hp, hq, add_zero]
  | monomial n c =>
    simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_inr_rename_inl5, pderiv_X, Pi.single_apply, h]

private theorem aeval_eval_extraVar {F : Type} [CommRing F] (x : θ ⊕ η → F) (y : η) (p : Polynomial (MvPolynomial θ ℤ)) :
    aeval x (p.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) =
      (p.map (aeval (x ∘ Sum.inl)).toRingHom).eval (x (Sum.inr y)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.map_add, Polynomial.eval_add]
  | monomial n c => simp [aeval_rename]

private theorem bounded_eval_rename_inl_X_inr {s : ℕ} (y : η) {p : Polynomial (MvPolynomial θ ℤ)} (hp : UnivariateCoefficientBound s p) :
    Bounded2 (3 * s + 1) (p.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine bounded_mono197 ?_ (bounded_finset_sum _ _ fun i hi => bounded_mono197 (g := s + i * 1) (g' := 2 * s) ?_
    (bounded_mul54 (bounded_rename47 Sum.inl (hp.2 i)) (bounded_pow (bounded_X _) i)))
  · rw [Finset.card_range]; have := hp.1; omega
  · have := Finset.mem_range.mp hi; have := hp.1; omega

end OneVariable

private theorem exists_last_vanishing_derivative {F : Type} [Field F] [CharZero F] (z : F) :
    ∀ p : Polynomial F, p ≠ 0 → p.eval z = 0 → ∃ k < p.natDegree,
      (Polynomial.derivative^[k] p).eval z = 0 ∧ (Polynomial.derivative^[k + 1] p).eval z ≠ 0 := by
  intro p
  obtain ⟨d, hd⟩ : ∃ d, p.natDegree = d := ⟨_, rfl⟩
  induction d using Nat.strong_induction_on generalizing p with
  | _ d ih =>
    intro hp hz
    have hNatDegreeNe : p.natDegree ≠ 0 := by
      intro h
      rw [Polynomial.eq_C_of_natDegree_eq_zero h, Polynomial.eval_C] at hz
      exact hp (by rw [Polynomial.eq_C_of_natDegree_eq_zero h, hz, map_zero])
    by_cases h0 : (Polynomial.derivative p).eval z = 0
    · have hDerivNe : Polynomial.derivative p ≠ 0 :=
        fun h => hNatDegreeNe (Polynomial.natDegree_eq_zero_of_derivative_eq_zero h)
      have hlt : (Polynomial.derivative p).natDegree < d := hd ▸ Polynomial.natDegree_derivative_lt hNatDegreeNe
      obtain ⟨k, hk, h1, h2⟩ := ih _ hlt _ rfl hDerivNe h0
      exact ⟨k + 1, by omega, by rwa [Function.iterate_succ_apply],
        by rwa [Function.iterate_succ_apply]⟩
    · exact ⟨0, Nat.pos_of_ne_zero hNatDegreeNe, hz, h0⟩

private theorem exists_bounded_regular_system {θ η F : Type} [Fintype θ] [Fintype η] [DecidableEq θ] [DecidableEq η]
    [Field F] [CharZero F] (I : Ideal (MvPolynomial (θ ⊕ η) ℤ)) (s : ℕ)
    (hI : ∀ y, ∃ q : Polynomial (MvPolynomial θ ℤ), q.Monic ∧ UnivariateCoefficientBound s q ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ I)
    (x : θ ⊕ η → F) (hx : ∀ G ∈ I, aeval x G = 0) :
    ∃ ρ : θ ⊕ η → MvPolynomial (θ ⊕ η) ℤ, (∀ i, Bounded2 (2 ^ s * (3 * s + 1)) (ρ i)) ∧
      IsRegularSystemAt (Finset.univ.filter fun t => t.isLeft) ρ x := by
  choose q hMonic60 hq hQNotMem using hI
  have root : ∀ y, ∃ k ≤ s, aeval x ((Polynomial.derivative^[k] (q y)).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) = 0 ∧
      aeval x ((Polynomial.derivative^[k + 1] (q y)).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) ≠ 0 := by
    intro y
    have hz : ((q y).map (aeval (x ∘ Sum.inl)).toRingHom).eval (x (Sum.inr y)) = 0 := by
      rw [← aeval_eval_extraVar]; exact hx _ (hQNotMem y)
    obtain ⟨k, hk, h0, h1⟩ := exists_last_vanishing_derivative (x (Sum.inr y)) _ ((hMonic60 y).map _).ne_zero hz
    refine ⟨k, (hk.le.trans Polynomial.natDegree_map_le).trans (hq y).1, ?_, ?_⟩
    · rw [aeval_eval_extraVar, ← Polynomial.iterate_derivative_map]; exact h0
    · rw [aeval_eval_extraVar, ← Polynomial.iterate_derivative_map]; exact h1
  choose k hEqOn hkReal hkBound5 using root
  have hDerivEval : ∀ y j, (Polynomial.derivative^[j] (q y)).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) =
      (pderiv (Sum.inr y))^[j] ((q y).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) := by
    intro y j
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, pderiv_inr_eval_self]
  have hbound : ∀ y j, Bounded2 (2 ^ j * (3 * s + 1)) ((pderiv (Sum.inr y))^[j] ((q y).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)))) := by
    intro y j
    induction j with
    | zero => simpa using bounded_eval_rename_inl_X_inr y (hq y)
    | succ j ih =>
      rw [Function.iterate_succ_apply', pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc]
      exact bounded_pderiv ih _
  refine ⟨Sum.elim (fun _ => 0) fun y => (Polynomial.derivative^[k y] (q y)).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)), ?_, ?_, ?_⟩
  · rintro (a | y)
    · exact (polynomial_bound_properties2 (θ ⊕ η) (θ ⊕ η) (2 ^ s * (3 * s + 1)) 0 0 0).2.1
    · simp only [Sum.elim_inr]
      rw [hDerivEval]
      exact bounded_mono197 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (hEqOn y))) (hbound y (k y))
  · rintro (a | y) hi
    · simp at hi
    · exact hkReal y
  · intro v hvProp hsum
    funext i
    rcases i with a | y
    · exact hvProp _ (by simp)
    · have h := hsum (Sum.inr y) (by simp)
      rw [Fintype.sum_sum_type, Finset.sum_eq_zero (fun a _ => by rw [hvProp (Sum.inl a) (by simp), zero_mul]),
        zero_add, Finset.sum_eq_single y (fun y' _ hy' => by
          simp only [Sum.elim_inr]; rw [pderiv_inr_eval_other hy', map_zero, mul_zero]) (by simp)] at h
      simp only [Sum.elim_inr] at h
      rw [pderiv_inr_eval_self, ← Function.iterate_succ_apply' Polynomial.derivative] at h
      exact (mul_eq_zero.mp h).resolve_right (hkBound5 y)

private theorem aeval_ne_zero_of_is_empty {σ F : Type} [IsEmpty σ] [CommRing F] [CharZero F] (t : σ → F)
    {H : MvPolynomial σ ℤ} (hH : H ≠ 0) : aeval t H ≠ 0 := by
  have e : (aeval t : MvPolynomial σ ℤ →ₐ[ℤ] F) = (Algebra.ofId ℤ F).comp (isEmptyAlgEquiv ℤ σ).toAlgHom :=
    MvPolynomial.algHom_ext fun i => isEmptyElim i
  intro h
  have h2 : algebraMap ℤ F (isEmptyAlgEquiv ℤ σ H) = 0 := (DFunLike.congr_fun e H).symm.trans h
  have h3 : isEmptyAlgEquiv ℤ σ H = 0 := (algebraMap ℤ F).injective_int (h2.trans (map_zero _).symm)
  exact hH ((isEmptyAlgEquiv ℤ σ).injective (h3.trans (map_zero _).symm))

private theorem regular_system_induction_growth_bound {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] {G : ℕ → ℕ}
    (hG : Good G) (x : ι → F) (left : ι → Prop) (Q : ℕ → Prop) (hQ : ∀ b b', b ≤ b' → Q b → Q b') (s : ℕ)
    (step : ∀ s', s ≤ s' → ∀ (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ), (∀ t ∈ T, left t) →
      (∀ i, Bounded2 s' (ρ i)) → IsRegularSystemAt T ρ x → Exceptional2 (G s') (fun t : T => x t) ∨ Q (G s')) :
    ∀ (k : ℕ) (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ) (b : ℕ), (∀ t ∈ T, left t) → T.card ≤ k → s ≤ b →
      (∀ i, Bounded2 b (ρ i)) → IsRegularSystemAt T ρ x → Q (G ((G^[99])^[k] b)) := by
  intro k
  induction k with
  | zero =>
    intro T ρ b hl hk hb hρ hx
    rcases step b hb T ρ hl hρ hx with ⟨H, hHNeZero3, -, hH⟩ | hQb
    · obtain rfl : T = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
      haveI : IsEmpty (∅ : Finset ι) := Finset.isEmpty_coe_sort.mpr rfl
      exact absurd hH (aeval_ne_zero_of_is_empty _ hHNeZero3)
    · exact hQb
  | succ k ih =>
    intro T ρ b hl hk hb hρ hx
    rcases step b hb T ρ hl hρ hx with ⟨H, hHNeZero3, hHDeg, hH⟩ | hQb
    · have hMapNe : map (algebraMap ℤ F) H ≠ 0 := fun h =>
        hHNeZero3 (MvPolynomial.map_injective _ (algebraMap ℤ F).injective_int (h.trans (map_zero _).symm))
      obtain ⟨ℓ, j, hℓ, hx'⟩ := ArithmeticCore.V.Vojta.QuantitativeMatrixDescent.cut2 ι ℤ F T ρ x H hx hMapNe hH
      have hb' : b ≤ G^[99] b := hG.le_growth_iterate 99 b
      have hnew : Bounded2 (G^[99] b) (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) H)) := by
        refine bounded_rename47 _ (bounded_mono197 ?_ (bounded_iterated_pderiv3 hHDeg ℓ))
        have h1 : G b ≤ G^[1] b := le_rfl
        have h2 : 2 ^ ℓ.length ≤ G^[2] b :=
          (Nat.pow_le_pow_right two_pos (hℓ.trans hHDeg.1)).trans (hG.two_pow_le_growth h1)
        exact (hG.val_prod_le_add h2 (hG.up h1 (by norm_num))).trans (hG.iterate_growth_le_tower (by norm_num) le_rfl)
      have := ih (T.erase j) _ (G^[99] b) (fun t ht => hl t (Finset.mem_of_mem_erase ht))
        (by rw [Finset.card_erase_of_mem j.2]; omega) (hb.trans hb')
        (fun i => by
          by_cases hij : i = j
          · rw [hij, Function.update_self]; exact hnew
          · rw [Function.update_of_ne hij]; exact bounded_mono197 hb' (hρ i)) hx'
      rwa [Function.iterate_succ_apply]
    · refine hQ _ _ (hG.1 ?_) hQb
      rw [← Function.iterate_mul]
      exact hG.le_growth_iterate _ b

public theorem forwardStep_implies_importedBelow : chartsReduction := by
  intro G G' hGBound hOcticSplit s g n b 𝒞 𝓗 L L' _ _ _ _ _ y x a₀ E₀ hLogHeightLe hGrowthAux hDegReduction hcol hGood
  classical
  have hG := hGBound.1
  have st := hOcticSplit s g n b 𝒞 𝓗 L L' y x a₀ E₀ hLogHeightLe hGrowthAux hDegReduction hcol hGood
  obtain ⟨ρ, hρ, hx⟩ := exists_bounded_regular_system 𝒞.I s hLogHeightLe.integral x hGood.isOpen.1
  have hcard : Fintype.card (𝒞.θ ⊕ 𝒞.η) ≤ s := by have := hLogHeightLe.baseLe3; omega
  have hQ : ∀ C C' : ℕ, C ≤ C' → ImportedBelow g n C y → ImportedBelow g n C' y := fun C C' h hC => by
    unfold ImportedBelow at *
    have : (C : ℝ) ≤ C' := by exact_mod_cast h
    linarith
  have key := regular_system_induction_growth_bound hG x (fun t => t.isLeft = true) (fun C => ImportedBelow g n C y) hQ s
    (fun s' hs' T ρ hl hρ hx => st s' hs' T ρ hl hρ hx) (Fintype.card (𝒞.θ ⊕ 𝒞.η)) _ ρ
    (2 ^ s * (3 * s + 1) + s) (fun t ht => (Finset.mem_filter.mp ht).2) (Finset.card_le_univ _)
    (Nat.le_add_left _ _) (fun i => bounded_mono197 (Nat.le_add_right _ _) (hρ i)) hx
  refine hQ _ _ ?_ key
  have h0 : 2 ^ s * (3 * s + 1) + s ≤ G^[99] s := by
    have a3 : s + 3 ≤ G^[3] s := hG.add_le_iterate 3 s
    have hThreeLeG3 : 3 ≤ G^[3] s := by omega
    have hG4Lower : 3 * (s + 3) ≤ G^[4] s := hG.val_prod_le_add hThreeLeG3 a3
    have p1 : 2 ^ s ≤ G^[1] s := hG.two_pow_le_growth (i := 0) le_rfl
    have hG5Lower : 2 ^ s * (3 * s + 1) ≤ G^[5] s :=
      (Nat.mul_le_mul_left _ (by omega : 3 * s + 1 ≤ 3 * (s + 3))).trans
        (hG.val_prod_le_add (hG.up p1 (by norm_num)) hG4Lower)
    exact hG.up (hG.val_add_le hG5Lower (hG.le_growth_iterate 5 s)) (by norm_num)
  have hrec := hG.iterate_growth_bound2 (b := s) (n := Fintype.card (𝒞.θ ⊕ 𝒞.η))
    (x := fun j => (G^[99])^[j] (2 ^ s * (3 * s + 1) + s)) (hcard.trans (hG.le_growth_iterate 97 s)) h0
    (fun j _ => (Function.iterate_succ_apply' _ _ _).le)
  exact (hG.iterate_growth_le_tower (i := 1) (j := 99) (by norm_num) le_rfl).trans (hrec.trans (hGBound.2 s))

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
