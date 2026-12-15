/- Reading edition
Defines refactorizations of tail Witt polynomials into character series factors, proves
they exist via coefficient bounds, and compares leading products and character products
modulo higher-weight graded pieces.
-/

module
public import P.CoordinateModels.S.SignedDigitExpansionsAndTailPolynomials

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.GradedFamilies
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {K A : Type} [Field K] [CharP K p] [CommRing A] [Algebra K A]
  {F : StructuralData K A (CoordIndex dep → ℕ)} {D : ℕ} {n : CoordIndex dep → ℕ → A}


variable (p c) in
structure Refactorization (F : StructuralData K A (CoordIndex dep → ℕ)) (D : ℕ) (n : CoordIndex dep → ℕ → A) (M : ℕ)
    (ν : ι → ℕ → A) : Prop where
  le : ∀ l, dep l ≤ M
  mem : ∀ l i, ν l i ∈ (F.comap2 (shift p D)).G (HasUniformWeights p (Pi.single l (p ^ i)))
  nil : ∀ l i, ν l i ^ p ^ dep l = 0
  eq : tailWittPolynomial p c D n = ∏ l, ∏ i ∈ Finset.range M, branchSelector p dep c l i (ν l i)

omit [DecidableEq ι] in
theorem exists_bound_coeff_eq_zero [DecidableEq ι] (T : CoordPolynomial A dep) :
    ∃ M, (∀ l, dep l ≤ M) ∧ ∀ I l, p ^ M ≤ slotDegree p I l → T.coeff I = 0 := by
  obtain ⟨N, hN⟩ := (T.support.image fun I => ∑ l, slotDegree p I l).exists_le
  refine ⟨N + ∑ l, dep l, fun l => le_add_left (Finset.single_le_sum (by simp) (Finset.mem_univ l)),
    fun I l h => by_contra fun hI => ?_⟩
  have := (Finset.single_le_sum (f := slotDegree p I) (by simp) (Finset.mem_univ l)).trans
    (hN _ (Finset.mem_image_of_mem _ (mem_support_iff.2 hI)))
  have := Nat.lt_pow_self (n := N + ∑ l, dep l) (Fact.out : p.Prime).one_lt
  omega

theorem SignedDigitExpansion.exists_refactorization (h : SignedDigitExpansion p F D n) (hc : IsWittCharacterSequence p c) : ∃ M ν, Refactorization p c F D n M ν := by
  obtain ⟨M, hd, hM⟩ := exists_bound_coeff_eq_zero (p := p) (tailWittPolynomial p c D n)
  obtain ⟨ν, hm, hn, e⟩ := (h.tailWittPolynomial_isExponential hc).exists_restricted_action hc K M hM
  exact ⟨M, ν, hd, fun l i => h.coeffSpan_le_comap_shift _ (hm l i), hn, e⟩

variable {M : ℕ} {ν : ι → ℕ → A}

theorem Refactorization.nu_sub_digit_mem_higher (g : Refactorization p c F D n M ν) (h : SignedDigitExpansion p F D n) (hc : IsWittCharacterSequence p c) (β : CoordIndex dep) :
    ν β.1.1 (dep β.1.1 - 1 - β.1.2) - n β D ∈
      (F.comap2 (shift p D)).G (SameWeightHeightLt p (Finsupp.single β 1)) := by
  have hl : 0 < dep β.1.1 := (Nat.zero_le _).trans_lt β.2
  have hi : dep β.1.1 - 1 - β.1.2 < M := by have := β.2; have := g.le β.1.1; omega
  have h1 := prod_branchSelector_coeff_sub_mem (c := c) hc (natCast_eq_zero_of_charP K) balanced_additive balanced_add_degTwo
    (F := F.comap2 (shift p D)) (Finset.univ ×ˢ Finset.range M)
    (fun a _ => g.mem a.1 a.2) (fun a _ => g.nil a.1 a.2) hl
    (dep β.1.1 - 1 - β.1.2)
  simp only [Finset.prod_product, ← g.eq, Finset.sum_product_right, ite_and, Finset.sum_ite_eq',
    Finset.mem_univ, Finset.mem_range, hi, if_true] at h1
  have h2 := sub_mem (h.linear_coeff_sub_digit_mem_higher hc β hl) h1
  rw [sub_sub_sub_cancel_left] at h2
  exact (F.comap2 _).mono (fun _ hs => BalancedDegTwo.to_heightLt_single hs) h2

theorem Refactorization.lead (g : Refactorization p c F D n M ν) (h : SignedDigitExpansion p F D n) (hc : IsWittCharacterSequence p c) (a : WittMultiIndex dep) :
    ∏ β : CoordIndex dep, ν β.1.1 (dep β.1.1 - 1 - β.1.2) ^ a β - ∏ β, n β D ^ a β ∈
      (F.comap2 (shift p D)).G (SameWeightHeightLt p a) := by
  have hy : ∀ β, n β D ∈ (F.comap2 (shift p D)).G (SameWeightHeightLe p (Finsupp.single β 1)) := fun β =>
    (F.comap2 _).mono (fun s hs => by rw [hs, pow_zero]; exact ⟨fun _ => rfl, le_rfl⟩)
      (h.shifted_digit_mem_single β 0)
  have key := (F.comap2 (shift p D)).prod_sub_prod_mem (R' := SameWeightHeightLt p) sameWeightHeightLe_additive (fun _ _ h => ⟨h.1, h.2.le⟩)
    heightLt_add_heightLe Finset.univ (a := fun β => a β • Finsupp.single β 1)
    (x := fun β => ν β.1.1 (dep β.1.1 - 1 - β.1.2) ^ a β) (y := fun β => n β D ^ a β)
    (fun β _ => (F.comap2 _).pow_mem_scaled_span sameWeightHeightLe_additive (hy β) _) fun β _ =>
      (F.comap2 _).pow_sub_pow_mem (R' := SameWeightHeightLt p) sameWeightHeightLe_additive (fun _ _ h => ⟨h.1, h.2.le⟩) heightLt_add_heightLe (hy β)
        (g.nu_sub_digit_mem_higher h hc β) _
  simpa only [Finsupp.smul_single_one, Finsupp.univ_sum_single] using key

omit [DecidableEq ι] in
theorem prod_index_eq_prod_range {R : Type} [CommMonoid R] (g : ι → ℕ → R) :
    ∏ β : CoordIndex dep, g β.1.1 β.1.2 = ∏ l, ∏ k ∈ Finset.range (dep l), g l k := by
  refine Eq.trans ?_ (Finset.prod_sigma Finset.univ (fun l => Finset.range (dep l))
    (fun x => g x.1 x.2))
  exact Finset.prod_bij' (fun β _ => ⟨β.1.1, β.1.2⟩) (fun x hx => ⟨(x.1, x.2), by simpa using hx⟩)
    (fun β _ => by simpa using β.2) (fun _ _ => Finset.mem_univ _) (fun _ _ => rfl)
    (fun _ _ => rfl) fun _ _ => rfl

private theorem prod_reindexed_sub_prod_range_mem {S : (CoordIndex dep → ℕ) → Prop} (hS : ∀ w w', S w → S (w + w'))
    (E : ι → ℕ → A) (hE : ∀ l i, E l i ∈ F.G fun _ => True)
    (hTailMem : ∀ l i, dep l ≤ i → E l i - 1 ∈ F.G S) (hM : ∀ l, dep l ≤ M) :
    ∏ β : CoordIndex dep, E β.1.1 (dep β.1.1 - 1 - β.1.2) - ∏ l, ∏ i ∈ Finset.range M, E l i ∈ F.G S := by
  have e : ∀ l, ∏ i ∈ Finset.range M, E l i =
      (∏ k ∈ Finset.range (dep l), E l (dep l - 1 - k)) * ∏ i ∈ Finset.Ico (dep l) M, E l i :=
    fun l => by rw [Finset.prod_range_reflect (E l), Finset.prod_range_mul_prod_Ico _ (hM l)]
  rw [prod_index_eq_prod_range fun l k => E l (dep l - 1 - k), Finset.prod_congr rfl fun l _ => e l,
    Finset.prod_mul_distrib, show ∀ x q : A, x - x * q = -((q - 1) * x) from fun _ _ => by ring]
  exact neg_mem (F.mul (fun w w' hw _ => hS w w' hw)
    (F.prod_sub_one_mem hS _ fun l _ => F.prod_sub_one_mem hS _ fun i hi =>
      hTailMem l i (Finset.mem_Ico.1 hi).1)
    (F.prod_mem_true _ fun l _ => F.prod_mem_true _ fun i _ => hE l _))

theorem Refactorization.trivialAbelianVariety (g : Refactorization p c F D n M ν) (h : SignedDigitExpansion p F D n) (hc : IsWittCharacterSequence p c) (z : ι → ℤ) :
    ∏ β : CoordIndex dep, wittCharacterSeries c (dep β.1.1) (z β.1.1 : WittVector p A)
        (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) -
      ∏ β : CoordIndex dep, ∏ k ∈ Finset.range (β.1.2 + 1),
        wittCharacterSeries c (β.1.2 + 1) (z β.1.1 : WittVector p A) (n β (D + k)) ∈
      F.G fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
  rw [← h.ev_integer_tailWittPolynomial hc z, g.eq]
  simp only [map_prod, ev_integer_branchSelector (natCast_eq_zero_of_charP (A := A) K)]
  refine prod_reindexed_sub_prod_range_mem (fun w w' hw => hw.trans (Finset.sum_le_sum fun β _ => by gcongr; simp))
    (fun l i => wittCharacterSeries c (dep l) (z l : WittVector p A) (ν l i))
    (fun l i => truncExp_int_mem (p := p) hc.zero
      (F.pow_mem_true (F.mono (fun _ _ => trivial) (g.mem l i))) _ _)
    (fun l i hi => truncExp_int_sub_one_mem (p := p) hc.zero (fun s => ?_) _ _) g.le
  have := (F.comap2 (shift p D)).pow_mem_scaled_span balanced_additive (g.mem l i) (s + 1)
  rw [← Pi.single_smul, smul_eq_mul] at this
  refine F.mono ?_ this
  rintro w ⟨s', hs', rfl⟩
  exact hs'.prime_le_sum_shift_of_large ((Nat.pow_le_pow_right (Fact.out : p.Prime).pos hi).trans
    (Nat.le_mul_of_pos_left _ s.succ_pos)) D

end AuxiliaryTheory.CoordinateModels.WittPolynomials.GradedFamilies
