/- Reading edition
Counts ring maps to algebraic closures at unramified primes, defines finite sets of prime
pairs with optional Frobenius condition, and rewrites weighted logarithmic sums over them
as sums over primes.
-/

module
public import P.AuxiliaryBounds.N.NumberFieldExtensionLatticeData
public import P.ZeroEstimates.F.FrobeniusSharesAndKernelPrimeSums
public import P.ZeroEstimates.S.SplitPrimeFrobeniusCounting
public import P.ZeroEstimates.R.ResidueHomomorphismsAndFrobenius

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped BigOperators NumberField
noncomputable section

namespace ZeroEstimates.Field.Quantitative2.WittHomCountBounds
open ZeroEstimates.Field AuxiliaryTheory

variable {L : Type} [Field L] [NumberField L]

theorem card_ringHom_algClosure_eq_finrank (P : Nat.Primes) (hP : Good L P) :
    Nat.card (𝓞 L →+* algClosureZMod P) = Module.finrank ℚ L := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact ZeroEstimates.Field.card_hom_algClosure_eq_finrank (L := L) (P : ℕ) hP

theorem finite_ring_hom_alg_closure_zmod (P : Nat.Primes) (hP : Good L P) : Finite (𝓞 L →+* algClosureZMod P) := by
  apply Nat.finite_of_card_ne_zero
  rw [card_ringHom_algClosure_eq_finrank P hP]
  exact (Module.finrank_pos (R := ℚ) (M := L)).ne'

theorem finite_points_over_finset (S : Finset Nat.Primes) : {p : Place2 L | p.1.P ∈ S}.Finite := by
  haveI : ∀ P : {P : Nat.Primes // P ∈ S ∧ Good L P}, Finite (𝓞 L →+* algClosureZMod P.1) :=
    fun P => finite_ring_hom_alg_closure_zmod P.1 P.2.2
  haveI : Finite {P : Nat.Primes // P ∈ S ∧ Good L P} :=
    ((S.finite_toSet).subset fun P hP => hP.1).to_subtype
  refine (Set.finite_range (fun x : (Σ P : {P : Nat.Primes // P ∈ S ∧ Good L P}, (𝓞 L →+* algClosureZMod P.1)) =>
    (⟨⟨x.1.1, x.2⟩, x.1.2.2⟩ : Place2 L))).subset ?_
  rintro ⟨⟨P, ι⟩, hg⟩ hP
  exact ⟨⟨⟨P, hP, hg⟩, ι⟩, rfl⟩

theorem card_filter_prime_eq (T : Finset (Place2 L)) (P : Nat.Primes) (hP : Good L P)
    (R : (𝓞 L →+* algClosureZMod P) → Prop) (hT : ∀ ι, (⟨⟨P, ι⟩, hP⟩ : Place2 L) ∈ T ↔ R ι) :
    (T.filter (fun p => p.1.P = P)).card = Nat.card {ι // R ι} := by
  rw [← Nat.card_eq_finsetCard]
  symm
  refine Nat.card_eq_of_bijective
    (fun ι => (⟨⟨⟨P, ι.1⟩, hP⟩, Finset.mem_filter.2 ⟨(hT ι.1).2 ι.2, rfl⟩⟩ :
      (T.filter (fun p => p.1.P = P) : Set (Place2 L)))) ⟨?_, ?_⟩
  · intro a b h
    have h1 := congrArg (fun p : Place2 L => p.1) (Subtype.ext_iff.1 h)
    exact Subtype.ext (eq_of_heq (Pair.mk.inj h1).2)
  · rintro ⟨⟨⟨P', ι⟩, hg⟩, hm⟩
    obtain ⟨hMemSet, hPEq⟩ := Finset.mem_filter.1 hm
    change P' = P at hPEq
    subst hPEq
    exact ⟨⟨ι, (hT ι).1 hMemSet⟩, rfl⟩

theorem card_filter_bad_prime_eq_zero (T : Finset (Place2 L)) (P : Nat.Primes) (hP : ¬ Good L P) :
    (T.filter (fun p => p.1.P = P)).card = 0 :=
  Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun p _ hp => hP (hp ▸ p.2))

end ZeroEstimates.Field.Quantitative2.WittHomCountBounds

namespace ZeroEstimates.Field.Quantitative2
open ZeroEstimates.Field ZeroEstimates.Field.Quantitative2.WittHomCountBounds AuxiliaryTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def frobeniusPairs (σ : L ≃ₐ[ℚ] L) (S : Finset Nat.Primes) : Finset (Place2 L) :=
  if h : {p : Place2 L | p.1.P ∈ S ∧ ∀ x : 𝓞 L, p.1.ι (σ • x) = p.1.ι x ^ (p.1.P : ℕ)}.Finite then h.toFinset else ∅

open Classical in
def pairsOver (S : Finset Nat.Primes) : Finset (Place2 L) :=
  if h : {p : Place2 L | p.1.P ∈ S}.Finite then h.toFinset else ∅

theorem mem_frobeniusPairs (σ : L ≃ₐ[ℚ] L) (S : Finset Nat.Primes) (p : Place2 L) :
    p ∈ frobeniusPairs σ S ↔ p.1.P ∈ S ∧ ∀ x : 𝓞 L, p.1.ι (σ • x) = p.1.ι x ^ (p.1.P : ℕ) := by
  unfold frobeniusPairs
  rw [dif_pos ((finite_points_over_finset S).subset fun q hq => hq.1), Set.Finite.mem_toFinset]
  rfl

theorem mem_pairsOver (S : Finset Nat.Primes) (p : Place2 L) : p ∈ pairsOver S ↔ p.1.P ∈ S := by
  unfold pairsOver
  rw [dif_pos (finite_points_over_finset S), Set.Finite.mem_toFinset]
  rfl

theorem sum_frobeniusPairs_log (σ : L ≃ₐ[ℚ] L) (S : Finset Nat.Primes) (f : Nat.Primes → ℝ) :
    ∑ p ∈ frobeniusPairs σ S, Real.log (p.1.P : ℕ) / Module.finrank ℚ L * f p.1.P =
      ∑ P ∈ S, frobeniusShare L σ (P : ℕ) * Real.log (P : ℕ) * f P := by
  classical
  have hd : (Module.finrank ℚ L : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := L)).ne'
  rw [← Finset.sum_fiberwise_of_maps_to (s := frobeniusPairs σ S) (t := S) (g := fun p : Place2 L => p.1.P)
    (fun p hp => ((mem_frobeniusPairs σ S p).1 hp).1)]
  beta_reduce
  refine Finset.sum_congr rfl fun P hPMem7 => ?_
  rw [Finset.sum_congr rfl (g := fun _ => Real.log (P : ℕ) / Module.finrank ℚ L * f P)
    (fun p hp => by rw [(Finset.mem_filter.1 hp).2]), Finset.sum_const, nsmul_eq_mul]
  by_cases hP : Good L P
  · rw [card_filter_prime_eq (frobeniusPairs σ S) P hP (fun ι => ∀ x : 𝓞 L, ι (σ • x) = ι x ^ (P : ℕ))
      (fun ι => by rw [mem_frobeniusPairs]; exact and_iff_right hPMem7)]
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    have hF : frobeniusShare L σ (P : ℕ) =
        (Nat.card {ι : 𝓞 L →+* algClosureZMod P // ∀ x : 𝓞 L, ι (σ • x) = ι x ^ (P : ℕ)} : ℝ) /
          Module.finrank ℚ L :=
      ZeroEstimates.frobDensity_eq_card_frob_homs_div (L := L) hP σ
    rw [hF]
    field_simp
  · have h0 : frobeniusShare L σ (P : ℕ) = 0 := by
      unfold frobeniusShare
      rw [if_neg]
      rintro ⟨_, h⟩
      exact hP h
    rw [card_filter_bad_prime_eq_zero (frobeniusPairs σ S) P hP, h0]
    simp

open Classical in
theorem sum_pairsOver_log (S : Finset Nat.Primes) (f : Nat.Primes → ℝ) :
    ∑ p ∈ pairsOver (L := L) S, Real.log (p.1.P : ℕ) / Module.finrank ℚ L * f p.1.P =
      ∑ P ∈ S.filter (fun P => Good L P), Real.log (P : ℕ) * f P := by
  have hd : (Module.finrank ℚ L : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := L)).ne'
  rw [← Finset.sum_fiberwise_of_maps_to (s := pairsOver (L := L) S) (t := S) (g := fun p : Place2 L => p.1.P)
    (fun p hp => (mem_pairsOver S p).1 hp), Finset.sum_filter]
  beta_reduce
  refine Finset.sum_congr rfl fun P hPMem7 => ?_
  rw [Finset.sum_congr rfl (g := fun _ => Real.log (P : ℕ) / Module.finrank ℚ L * f P)
    (fun p hp => by rw [(Finset.mem_filter.1 hp).2]), Finset.sum_const, nsmul_eq_mul]
  by_cases hP : Good L P
  · rw [card_filter_prime_eq (pairsOver S) P hP (fun _ => True)
      (fun ι => by rw [mem_pairsOver]; exact iff_true_intro hPMem7),
      Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial), card_ringHom_algClosure_eq_finrank P hP, if_pos hP]
    field_simp
  · rw [card_filter_bad_prime_eq_zero (pairsOver S) P hP, if_neg hP]
    simp

end ZeroEstimates.Field.Quantitative2
