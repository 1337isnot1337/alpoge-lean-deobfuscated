/- Reading edition
Builds a graded family by pulling back graded pieces of a Witt representation along an
algebra map, then extracts signed digit expansions from exponential polynomials and
assembles a lift from a refactorization.
-/

module
public import P.CoordinateModels.R.RefactorizationOfTailPolynomials

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.GradedFamilies
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {K A E : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A] [Ring E] [Algebra K E]

def weightedColumnBlocks {t : WittMultiIndex dep →₀ E} (ht : IsWittRepresentation p K t) (f : A →ₐ[K] E) : StructuralData K A (ι → ℕ) where
  G S := (gradedPiece p K t S).comap f.toLinearMap
  mono h := Submodule.comap_mono (Submodule.span_mono fun _ ⟨I, hI, e⟩ => ⟨I, h _ hI, e⟩)
  one h := Submodule.subset_span ⟨0, by rwa [slot_degree_zero], by simp [ht.zero]⟩
  mul h x y hx hy := by simpa using ht.mul_mem2 h hx hy

theorem mem_pullbackFiltration_iff {t : WittMultiIndex dep →₀ E} (ht : IsWittRepresentation p K t) {f : A →ₐ[K] E} {S : (ι → ℕ) → Prop} {x : A} :
    x ∈ (weightedColumnBlocks ht f).G S ↔ f x ∈ gradedPiece p K t S := Iff.rfl
variable [CharP K p] {D : ℕ} {t : WittMultiIndex (slotLengths dep) →₀ E} {f : A →ₐ[K] E}

theorem exists_val_eq_prod_wittCharacterSeries (hc : IsWittCharacterSequence p c) (ht : IsWittRepresentation p K t)
    (hCut3 : ∀ I (β : CoordIndex dep), p ^ (D + β.1.2 + 1) ≤ slotDegree p I β → t I = 0) (hf : Function.Injective f)
    {T : CoordPolynomial A (slotLengths dep)} (hT : IsWittExponential p T) (hcoeff : ∀ I, f (T.coeff I) = t I)
    (hValEq14 : ∀ y : CoordinateFamily p (CoordIndex dep) K,
      f (ev A (slotLengths dep) (CoordinateFamily.map (algebraMap K A) y) T) = val t y) :
    ∃ n M, SignedDigitExpansion p (weightedColumnBlocks ht f) D n ∧ (∀ β : CoordIndex dep, D + β.1.2 + 1 ≤ M) ∧
      ∀ z : CoordIndex dep → ℤ, val t (integerWittPoint p K z) =
        f (∏ β, ∏ i ∈ Finset.range M, wittCharacterSeries c (β.1.2 + 1) (z β : WittVector p A) (n β i)) := by
  have hp := natCast_eq_zero_of_charP (p := p) K (A := A)
  obtain ⟨M, hM, hMBound⟩ := exists_bound_coeff_eq_zero (p := p) T
  obtain ⟨n, hn, hnil, e⟩ := IsWittExponential.exists_restricted_action hc K hT (D + M) fun I β h =>
    hMBound I β ((Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_add_left _ _)).trans h)
  refine ⟨n, _, ⟨fun β i => ?_, hnil, fun β x hx => hf ?_⟩, fun β => Nat.add_le_add_left (hM β) D,
    fun z => ?_⟩
  · refine (Submodule.span_le.2 ?_ : _ ≤ (weightedColumnBlocks ht f).G (· = Pi.single β (p ^ i))) (hn β i)
    rintro _ ⟨I, hI, rfl⟩
    exact Submodule.subset_span ⟨I, hI, hcoeff I⟩
  · rw [map_zero, ← Submodule.mem_bot K]
    refine (Submodule.span_le.2 ?_ : gradedPiece p K t _ ≤ ⊥) ((mem_pullbackFiltration_iff ht).1 hx)
    rintro _ ⟨I, hI, rfl⟩
    exact hCut3 I β hI
  · rw [← hValEq14, show CoordinateFamily.map (algebraMap K A) (integerWittPoint p K z) = integerWittPoint p A z from
      funext fun l => map_intCast (WittVector.map _) _, e]
    simp only [map_prod, ev_integer_branchSelector hp]
    rfl
omit [CharP K p] in
theorem map_mem_iSup_shiftedSpan {ht : IsWittRepresentation p K t} {S : WittMultiIndex dep → Prop} {x : A}
    (hx : x ∈ ((weightedColumnBlocks ht f).comap2 (shift p D)).G S) : f x ∈ ⨆ s ∈ {s | S s}, scaledGradedPiece p K D t s := by
  refine (Submodule.span_le.2 ?_ : gradedPiece p K t _ ≤ _) ((mem_pullbackFiltration_iff ht).1 hx)
  rintro _ ⟨I, ⟨s, hs, e⟩, rfl⟩
  exact (le_iSup₂ (f := fun s _ => scaledGradedPiece p K D t s) s hs)
    (Submodule.subset_span ⟨I, congrFun e, rfl⟩)
theorem lift_of_digit_factorization (hc : IsWittCharacterSequence p c) {ht : IsWittRepresentation p K t} {n : CoordIndex dep → ℕ → A}
    (h : SignedDigitExpansion p (weightedColumnBlocks ht f) D n) {M' : ℕ} {ν : ι → ℕ → A} (g : Refactorization p c (weightedColumnBlocks ht f) D n M' ν) {M : ℕ}
    (hM : ∀ β : CoordIndex dep, D + β.1.2 + 1 ≤ M)
    (hValEq14 : ∀ z : CoordIndex dep → ℤ, val t (integerWittPoint p K z) =
      f (∏ β, ∏ i ∈ Finset.range M, wittCharacterSeries c (β.1.2 + 1) (z β : WittVector p A) (n β i))) :
    Lift p K D t (integerCharacterPolynomial p dep c K) (f.comp (aeval fun β : CoordIndex dep => ν β.1.1 (dep β.1.1 - 1 - β.1.2)))
      fun β => f (n β D) := by
  refine ⟨fun β => ?_, fun a L hL hL' => ?_, fun z => ?_, fun β => ?_⟩
  · refine (mem_pullbackFiltration_iff ht).1 ((weightedColumnBlocks ht f).mono (fun w ⟨s, hs, e⟩ β' => by subst hs e; simp [shift])
      (h.shifted_digit_mem_single β 0))
  · have e1 : (L.map fun β => f (n β D) ^ a β).prod = f (∏ β, n β D ^ a β) := by
      simp only [← Finset.eq_univ_of_forall fun β => List.mem_toFinset.2 (hL' β),
        List.prod_toFinset _ hL, map_list_prod, List.map_map, Function.comp_def, map_pow]
    rw [e1, AlgHom.comp_apply, aeval_monomial, map_one, one_mul,
      Finsupp.prod_fintype _ _ fun _ => pow_zero _, ← map_sub]
    exact map_mem_iSup_shiftedSpan (g.lead h hc a)
  · refine ⟨f (∏ β, negPrefixExpProduct p c D n β (z β.1.1)), (mem_pullbackFiltration_iff ht).1 ((weightedColumnBlocks ht f).mono (fun w hw β => by
        simpa [Finset.sum_apply, Pi.single_apply] using hw β)
      ((weightedColumnBlocks ht f).prod_mem2 (R := fun a w : CoordIndex dep → ℕ => w ≤ a) ⟨le_rfl, fun _ _ _ _ => add_le_add⟩
        Finset.univ (a := fun β => Pi.single β (2 * p ^ (D + β.1.2))) fun β _ =>
          (weightedColumnBlocks ht f).mono (fun w hw => Pi.le_def.2 fun β' => by
            rcases eq_or_ne β' β with rfl | hb <;> simp [hw.1, hw.2 _, *])
            (h.negPrefixExpProduct_mem_weight_le hc β (z β.1.1)))), ?_⟩
    rw [AlgHom.comp_apply, integerCharacterPolynomial, map_prod, hValEq14, ← map_mul, ← Finset.prod_mul_distrib,
      Finset.prod_congr rfl fun β _ => h.prod_mul_negPrefix_eq_tail hc β (z β.1.1) (hM β), ← map_sub]
    convert (mem_pullbackFiltration_iff ht).1 (g.trivialAbelianVariety h hc z) using 5
    exact (map_witt_character_series c _ (aeval (R := K) fun β : CoordIndex dep => ν β.1.1 (dep β.1.1 - 1 - β.1.2)).toRingHom
      _ _).trans (by simp [integerWittPoint])
  · obtain ⟨q, hq2, hq⟩ := h.exists_poly_tail_prod_pow_p hc β
    refine ⟨f (negPrefixExpProduct p c D n β ((p : ℤ) ^ β.1.2)), (mem_pullbackFiltration_iff ht).1 (h.negPrefixExpProduct_mem_weight_le hc β _), q, hq2, ?_⟩
    rw [hValEq14, ← map_mul, Finset.prod_eq_single β, Pi.single_eq_same, h.prod_mul_negPrefix_eq_tail hc β _ (hM β),
      hq, ← Polynomial.aeval_algHom_apply, map_pow]
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, Int.cast_zero]
      refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun k _ => ?_
      rw [WittVector.zero_coeff, zero_mul, Finset.sum_eq_single 0, pow_zero, mul_one, hc.zero,
        Nat.cast_one]
      · exact fun j _ hj => by rw [zero_pow hj, mul_zero]
      · simp [pow_pos (Fact.out : p.Prime).pos]
    · exact fun h => absurd (Finset.mem_univ β) h
end AuxiliaryTheory.CoordinateModels.WittPolynomials.GradedFamilies
