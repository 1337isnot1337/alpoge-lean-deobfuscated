/- Reading edition
Combines bounded quotient representations with compatibility of specialization under
polynomial evaluation and multiplication to derive a conditional independence estimate.
-/

module
public import P.Vojta.E.EffectiveFieldReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Field
open StatementData NumberField Height MvPolynomial Module

private lemma bounded_mono64 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private lemma algOfSize_mono21 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, bounded_mono64 h hb, hz⟩

private lemma bounded_one {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

private lemma self_le_apply3 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private lemma growth_two_iterates_le_lift {G G' : ℕ → ℕ} (hL : Lift G G') (b : ℕ) : G (G b) ≤ G' b :=
  (Function.monotone_iterate_of_id_le (self_le_apply3 hL.1) (by norm_num : 2 ≤ 99) b).trans (hL.2 b)

private lemma ht_nonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma aeval_mem_and_val_aeval21 {ι K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) (w : ι → K)
    (hw : ∀ l, w l ∈ z.A) (P : MvPolynomial ι ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (fun l ↦ z.val (w l)) P := by
  set wSub : ι → z.A := fun l ↦ ⟨w l, hw l⟩
  have h1 : (aeval wSub P : K) = aeval w P := comp_aeval_apply wSub z.A.subtype.toIntAlgHom P
  have h2 : z.φ (aeval wSub P) = aeval (fun l ↦ z.φ (wSub l)) P :=
    comp_aeval_apply wSub z.φ.toIntAlgHom P
  have hWitness : ∀ x : z.A, z.val x = z.φ x := fun x ↦ by simp [RationalPoint2.val]
  refine ⟨h1 ▸ (aeval wSub P).2, ?_⟩
  rw [← h1, hWitness, h2]
  exact congrArg (aeval · P) (funext fun l ↦ (hWitness (wSub l)).symm)

private lemma val_mul27 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {x y : K} (hx : x ∈ z.A)
    (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  simp only [RationalPoint2.val, hx, hy, mul_mem hx hy, dite_true, ← map_mul]
  rfl

private lemma val_one2 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) : z.val 1 = 1 := by
  simp only [RationalPoint2.val, one_mem, dite_true, ← map_one z.φ]
  rfl

theorem independence_of_quotient_bounds : SpecialisedHeightBoundOfLift := by
  classical
  intro G G' hL hS hQ E g ι _ w S hw hFinite5 hUpperEstimate3
  have hq : ∀ f ∈ S, QuotOfSize2 (G g) w f := fun f hf ↦
    hS.2.2.2.2.1 E g ι w f hw (hFinite5.2 f hf) (hUpperEstimate3 f hf)
  choose a b ha hb hNonneg6 hab using hq
  let d : S → E.K := fun f ↦ (aeval w (b f.1 f.2))⁻¹
  refine ⟨Finset.univ.image w ∪ S.attach.image d, ⟨?_, ?_⟩, ?_⟩
  · refine (Finset.card_union_le _ _).trans ?_
    have h1 := Finset.card_image_le (s := Finset.univ) (f := w)
    have h2 := Finset.card_image_le (s := S.attach) (f := d)
    rw [Finset.card_univ] at h1
    rw [Finset.card_attach] at h2
    have h3 : g + g ≤ (g + 2) ^ (g + 2) :=
      calc g + g ≤ (g + 2) ^ 2 := by nlinarith
        _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 := hL.1.2 g
    have h5 := self_le_apply3 hL.1 (G g)
    have h6 := growth_two_iterates_le_lift hL g
    have h7 := hw.2.1
    have hAuxBound := hFinite5.1
    omega
  · have hg : g ≤ G' g := (self_le_apply3 hL.1 g).trans ((self_le_apply3 hL.1 _).trans (growth_two_iterates_le_lift hL g))
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_attach]
    rintro x (⟨l, rfl⟩ | ⟨f, rfl⟩)
    · exact algOfSize_mono21 hg (hw.2.2 l)
    · refine algOfSize_mono21 (growth_two_iterates_le_lift hL g) ((hS.2.1 E (G g) ι).1 w (d f)
        (fun l ↦ algOfSize_mono21 (self_le_apply3 hL.1 g) (hw.2.2 l)) ⟨1, b f.1 f.2, bounded_one _,
          hb f.1 f.2, hNonneg6 f.1 f.2, ?_⟩)
      rw [mul_inv_cancel₀ (hNonneg6 f.1 f.2), map_one]
  · intro F _ _ z hz f hf
    have hwAux5 : ∀ l, w l ∈ z.A := fun l ↦
      hz _ (Finset.mem_union_left _ (Finset.mem_image_of_mem w (Finset.mem_univ l)))
    have hdBound : d ⟨f, hf⟩ ∈ z.A :=
      hz _ (Finset.mem_union_right _ (Finset.mem_image_of_mem d (Finset.mem_attach S ⟨f, hf⟩)))
    obtain ⟨hAbsLe, hav⟩ := aeval_mem_and_val_aeval21 z w hwAux5 (a f hf)
    obtain ⟨hScaleEq, hbv⟩ := aeval_mem_and_val_aeval21 z w hwAux5 (b f hf)
    have hfeq : f = aeval w (a f hf) * d ⟨f, hf⟩ :=
      (eq_mul_inv_iff_mul_eq₀ (hNonneg6 f hf)).2 (by rw [mul_comm]; exact hab f hf)
    have hfA : f ∈ z.A := hfeq ▸ mul_mem hAbsLe hdBound
    have hNonzero : aeval (fun l ↦ z.val (w l)) (b f hf) ≠ 0 := by
      intro h0
      have h := val_mul27 z hScaleEq hdBound
      rw [mul_inv_cancel₀ (hNonneg6 f hf), val_one2, hbv, h0, zero_mul] at h
      exact one_ne_zero h
    have hquot : QuotOfSize2 (G g) (fun l ↦ z.val (w l)) (z.val f) :=
      ⟨a f hf, b f hf, ha f hf, hb f hf, hNonzero, by rw [← hbv, ← hav, ← val_mul27 z hScaleEq hfA, hab f hf]⟩
    refine (hQ (G g) F ι _ _ hquot).trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · exact_mod_cast growth_two_iterates_le_lift hL g
    · exact add_nonneg zero_le_one (Finset.sum_nonneg fun l _ ↦ ht_nonneg _)

end ArithmeticCore.V.Vojta.Field
