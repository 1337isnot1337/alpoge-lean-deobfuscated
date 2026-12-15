/- Reading edition
For an injective character of an abelian Galois group, with ray norm index equal to the
degree and Frobenius generation, upgrades either implication into an equivalence between a
trivial character product and the ray norm relation.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.F.FrobeniusCharacterProductMultiplicative
import P.Analytic.R.RayNormClassQuotientMonoid
import P.Analytic.C.CharacterTrivialOnRelativeNorms
import P.Analytic.F.FaithfulComplexCharactersOfCyclicGroups

namespace Deduction2

namespace RayNormReciprocity

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private theorem galois_comm_of_injective_character (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ)
    (a b : Gal(L/K)) : a * b = b * a :=
  hψ (by rw [map_mul, map_mul, mul_comm])

private theorem maximal_ideal_ne_bot3 (p : Ideal (𝓞 K)) (hp : p.IsMaximal) : p ≠ ⊥ := by
  rintro rfl
  exact RingOfIntegers.not_isField K (Ring.isField_iff_maximal_bot.mpr hp)

private theorem frobeniusCharacterProduct_mem_range (ψ : Gal(L/K) →* ℂˣ) (I : Ideal (𝓞 K)) :
    ∃ g : Gal(L/K), frobeniusCharacterProduct K L ψ I = ψ g := by
  unfold frobeniusCharacterProduct
  generalize UniqueFactorizationMonoid.normalizedFactors I = s
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | cons a s ih =>
    obtain ⟨g, hg⟩ := ih
    exact ⟨arithmeticFrobeniusOrOne K L a * g, by rw [Multiset.map_cons, Multiset.prod_cons, hg, map_mul, Units.val_mul]⟩

private theorem exists_coprime_ideal_character_one (ψ : Gal(L/K) →* ℂˣ) (m : Ideal (𝓞 K)) :
    ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧ IsCoprime I m ∧ frobeniusCharacterProduct K L ψ I = ψ 1 :=
  ⟨⊤, top_ne_bot, (ResidueRing.top_nonzero_coprime m).2, by rw [frobeniusCharProd_top, map_one, Units.val_one]⟩

private theorem exists_coprime_ideal_character_eq (ψ : Gal(L/K) →* ℂˣ) (m : Ideal (𝓞 K))
    (hsurj : Subgroup.closure {g : Gal(L/K) | ∃ p : Ideal (𝓞 K), p.IsMaximal ∧
      ¬ isRamifiedPrime K L p ∧ IsCoprime p m ∧ arithmeticFrobeniusOrOne K L p = g} = ⊤) (g : Gal(L/K)) :
    ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧ IsCoprime I m ∧ frobeniusCharacterProduct K L ψ I = ψ g := by
  have hg : g ∈ Subgroup.closure {g : Gal(L/K) | ∃ p : Ideal (𝓞 K), p.IsMaximal ∧
      ¬ isRamifiedPrime K L p ∧ IsCoprime p m ∧ arithmeticFrobeniusOrOne K L p = g} := hsurj ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨p, hp, -, hpAux, rfl⟩ := hx
    exact ⟨p, maximal_ideal_ne_bot3 p hp, hpAux,
      frobeniusCharProd_prime ψ hp (maximal_ideal_ne_bot3 p hp)⟩
  | one => exact exists_coprime_ideal_character_one ψ m
  | mul x y _ _ hx hy =>
    obtain ⟨I, hI0, hIm, hI⟩ := hx
    obtain ⟨J, hJZero2, hJBound9, hIndexJ⟩ := hy
    obtain ⟨h0, hc⟩ := ResidueRing.coprime_nonzero_mul ⟨hI0, hIm⟩ ⟨hJZero2, hJBound9⟩
    exact ⟨I * J, h0, hc, by rw [frobeniusCharProd_mul ψ hI0 hJZero2, hI, hIndexJ, map_mul, Units.val_mul]⟩
  | inv x _ hx =>
    obtain ⟨I, hI0, hIm, hI⟩ := hx
    have hExistsCoprimeIdeal : ∀ n : ℕ, ∃ J : Ideal (𝓞 K), J ≠ ⊥ ∧ IsCoprime J m ∧
        frobeniusCharacterProduct K L ψ J = ψ (x ^ n) := by
      intro n
      induction n with
      | zero => rw [pow_zero]; exact exists_coprime_ideal_character_one ψ m
      | succ n ihn =>
        obtain ⟨J, hJZero2, hJBound9, hIndexJ⟩ := ihn
        obtain ⟨h0, hc⟩ := ResidueRing.coprime_nonzero_mul ⟨hJZero2, hJBound9⟩ ⟨hI0, hIm⟩
        exact ⟨J * I, h0, hc, by
          rw [frobeniusCharProd_mul ψ hJZero2 hI0, hIndexJ, hI, pow_succ, map_mul, Units.val_mul]⟩
    have hinv : x⁻¹ = x ^ (orderOf x - 1) :=
      inv_eq_of_mul_eq_one_left (by rw [pow_sub_one_mul (orderOf_pos x).ne', pow_orderOf_eq_one])
    rw [hinv]
    exact hExistsCoprimeIdeal _

private theorem card_character_range_eq_finrank (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ) :
    Nat.card (Set.range fun g : Gal(L/K) => (ψ g : ℂ)) = Module.finrank K L := by
  rw [← Nat.card_congr (Equiv.ofInjective (fun g : Gal(L/K) => (ψ g : ℂ))
      (Units.val_injective.comp hψ))]
  convert IsGalois.card_aut_eq_finrank K L using 1

private theorem finite_rayNormQuotient_of_index (m : Ideal (𝓞 K)) (hidx : rayNormQuotientCard K L m = Module.finrank K L) :
    Finite (ResidueRing.RayNormQuotient K L m) := by
  apply Nat.finite_of_card_ne_zero
  rw [ResidueRing.card_rayNormQuotient_eq_index, hidx]
  exact Module.finrank_pos.ne'


theorem character_one_iff_rayNorm_of_forward (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ)
    {m : Ideal (𝓞 K)} (hm : m ≠ ⊥)
    (hIdealLeMaximal : ∀ p : Ideal (𝓞 K), p.IsMaximal → isRamifiedPrime K L p → m ≤ p)
    (hidx : rayNormQuotientCard K L m = Module.finrank K L)
    (hsurj : Subgroup.closure {g : Gal(L/K) | ∃ p : Ideal (𝓞 K), p.IsMaximal ∧
      ¬ isRamifiedPrime K L p ∧ IsCoprime p m ∧ arithmeticFrobeniusOrOne K L p = g} = ⊤)
    (h : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m → rayNormRelation K L m I ⊤ →
      frobeniusCharacterProduct K L ψ I = 1) :
    ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m →
      (frobeniusCharacterProduct K L ψ I = 1 ↔ rayNormRelation K L m I ⊤) := by
  classical
  intro I hI0 hIm
  have := finite_rayNormQuotient_of_index m hidx
  have hab : ∀ a b : Gal(L/K), a * b = b * a := galois_comm_of_injective_character ψ hψ
  have hPrincipalValueOne : ∀ a : 𝓞 K, satisfiesRayCondition K L m a → frobeniusCharacterProduct K L ψ (Ideal.span {a}) = 1 := by
    intro a ha
    have h0 : Ideal.span {a} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact ha.1
    refine h _ h0 (ResidueRing.span_nonzero_coprime_of_sub_one_mem ha.1 ha.2.1).2
      ⟨1, a, ⊤, ⊤, ResidueRing.satisfiesRayCondition_one m, ha, top_ne_bot, top_ne_bot, ?_, ?_, ?_⟩
    · rw [← Ideal.one_eq_top]; exact isCoprime_one_left
    · rw [← Ideal.one_eq_top]; exact isCoprime_one_left
    · simp [Ideal.relNorm_top]
  have hconst : ∀ J J' : Ideal (𝓞 K), J ≠ ⊥ → J' ≠ ⊥ → rayNormRelation K L m J J' →
      frobeniusCharacterProduct K L ψ J = frobeniusCharacterProduct K L ψ J' := by
    rintro J J' hIndexJ hJ' ⟨a, b, A, B, ha, hb, hA, hB, haAux, hbAux, heq⟩
    have hsa : Ideal.span {a} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact ha.1
    have hSpanBNeBot : Ideal.span {b} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact hb.1
    have hnA : Ideal.relNorm (𝓞 K) A ≠ ⊥ := by rwa [Ne, Ideal.relNorm_eq_bot_iff]
    have hnB : Ideal.relNorm (𝓞 K) B ≠ ⊥ := by rwa [Ne, Ideal.relNorm_eq_bot_iff]
    have hpa : Ideal.span {a} * Ideal.relNorm (𝓞 K) A ≠ ⊥ := by
      rw [Ne, Ideal.mul_eq_bot, not_or]; exact ⟨hsa, hnA⟩
    have hpb : Ideal.span {b} * Ideal.relNorm (𝓞 K) B ≠ ⊥ := by
      rw [Ne, Ideal.mul_eq_bot, not_or]; exact ⟨hSpanBNeBot, hnB⟩
    have e := congrArg (frobeniusCharacterProduct K L ψ) heq
    rw [frobeniusCharProd_mul ψ hpa hIndexJ, frobeniusCharProd_mul ψ hsa hnA, frobeniusCharProd_mul ψ hpb hJ',
      frobeniusCharProd_mul ψ hSpanBNeBot hnB, hPrincipalValueOne a ha, hPrincipalValueOne b hb, frobeniusCharacterProduct_relNorm_eq_one hab ψ hIdealLeMaximal hA haAux,
      frobeniusCharacterProduct_relNorm_eq_one hab ψ hIdealLeMaximal hB hbAux] at e
    simpa using e
  let χ : ResidueRing.RayNormQuotient K L m → ℂ := fun x => frobeniusCharacterProduct K L ψ (Classical.choose (ResidueRing.exists_rayClassMk_eq x))
  have hχ : ∀ (J : Ideal (𝓞 K)) (hIndexJ : J ≠ ⊥ ∧ IsCoprime J m),
      χ (ResidueRing.rayClassMk hIndexJ) = frobeniusCharacterProduct K L ψ J := by
    intro J hIndexJ
    obtain ⟨hJ', heq⟩ := Classical.choose_spec (ResidueRing.exists_rayClassMk_eq (ResidueRing.rayClassMk (M := L) hIndexJ))
    exact hconst _ _ hJ'.1 hIndexJ.1 ((ResidueRing.rayClassMk_mul hJ' hIndexJ).mp heq)
  have hmem : ∀ x, χ x ∈ Set.range fun g : Gal(L/K) => (ψ g : ℂ) := by
    intro x
    obtain ⟨g, hg⟩ := frobeniusCharacterProduct_mem_range ψ (Classical.choose (ResidueRing.exists_rayClassMk_eq x))
    exact ⟨g, hg.symm⟩
  let f : ResidueRing.RayNormQuotient K L m → Set.range fun g : Gal(L/K) => (ψ g : ℂ) := fun x => ⟨χ x, hmem x⟩
  have hf : Function.Surjective f := by
    rintro ⟨_, g, rfl⟩
    obtain ⟨J, hJZero2, hJBound9, hIndexJ⟩ := exists_coprime_ideal_character_eq ψ m hsurj g
    exact ⟨ResidueRing.rayClassMk (M := L) ⟨hJZero2, hJBound9⟩, Subtype.ext (by simp only [f, hχ, hIndexJ])⟩
  have hbij : Function.Bijective f := hf.bijective_of_nat_card_le (by
    rw [ResidueRing.card_rayNormQuotient_eq_index, hidx, card_character_range_eq_finrank ψ hψ])
  constructor
  · intro h1
    have e : f (ResidueRing.rayClassMk (M := L) ⟨hI0, hIm⟩) = f (ResidueRing.rayClassMk (M := L) (ResidueRing.top_nonzero_coprime m)) :=
      Subtype.ext (by simp only [f, hχ, h1, frobeniusCharProd_top])
    exact (ResidueRing.rayClassMk_mul _ _).mp (hbij.1 e)
  · exact h I hI0 hIm

theorem character_one_iff_rayNorm_of_backward (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ)
    {m : Ideal (𝓞 K)} (hm : m ≠ ⊥)
    (hIdealLeMaximal : ∀ p : Ideal (𝓞 K), p.IsMaximal → isRamifiedPrime K L p → m ≤ p)
    (hidx : rayNormQuotientCard K L m = Module.finrank K L)
    (hsurj : Subgroup.closure {g : Gal(L/K) | ∃ p : Ideal (𝓞 K), p.IsMaximal ∧
      ¬ isRamifiedPrime K L p ∧ IsCoprime p m ∧ arithmeticFrobeniusOrOne K L p = g} = ⊤)
    (h : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m → frobeniusCharacterProduct K L ψ I = 1 →
      rayNormRelation K L m I ⊤) :
    ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m →
      (frobeniusCharacterProduct K L ψ I = 1 ↔ rayNormRelation K L m I ⊤) := by
  classical
  intro I hI0 hIm
  have := finite_rayNormQuotient_of_index m hidx
  have := ResidueRing.isCancelMul_rayNormQuotient K L m
  have hIdealPairAux : ∀ (J J' : Ideal (𝓞 K)) (hIndexJ : J ≠ ⊥ ∧ IsCoprime J m) (hJ' : J' ≠ ⊥ ∧ IsCoprime J' m),
      frobeniusCharacterProduct K L ψ J = frobeniusCharacterProduct K L ψ J' → ResidueRing.rayClassMk (M := L) hIndexJ = ResidueRing.rayClassMk hJ' := by
    intro J J' hIndexJ hJ' heq
    obtain ⟨g, hg⟩ := frobeniusCharacterProduct_mem_range ψ J'
    obtain ⟨N, hNNeBot, hNCoprime, hN⟩ := exists_coprime_ideal_character_eq ψ m hsurj g⁻¹
    have hNNeBotAndCoprime : N ≠ ⊥ ∧ IsCoprime N m := ⟨hNNeBot, hNCoprime⟩
    have hPsiMulInvEqOne : (ψ g : ℂ) * ψ g⁻¹ = 1 := by
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
    have h1 : frobeniusCharacterProduct K L ψ (J * N) = 1 := by
      rw [frobeniusCharProd_mul ψ hIndexJ.1 hNNeBot, heq, hg, hN, hPsiMulInvEqOne]
    have h2 : frobeniusCharacterProduct K L ψ (J' * N) = 1 := by
      rw [frobeniusCharProd_mul ψ hJ'.1 hNNeBot, hg, hN, hPsiMulInvEqOne]
    have r1 := (ResidueRing.rayClassMk_mul (M := L) (ResidueRing.coprime_nonzero_mul hIndexJ hNNeBotAndCoprime) (ResidueRing.top_nonzero_coprime m)).mpr
      (h _ (ResidueRing.coprime_nonzero_mul hIndexJ hNNeBotAndCoprime).1 (ResidueRing.coprime_nonzero_mul hIndexJ hNNeBotAndCoprime).2 h1)
    have r2 := (ResidueRing.rayClassMk_mul (M := L) (ResidueRing.coprime_nonzero_mul hJ' hNNeBotAndCoprime) (ResidueRing.top_nonzero_coprime m)).mpr
      (h _ (ResidueRing.coprime_nonzero_mul hJ' hNNeBotAndCoprime).1 (ResidueRing.coprime_nonzero_mul hJ' hNNeBotAndCoprime).2 h2)
    have e1 : ResidueRing.rayClassMk (M := L) hIndexJ * ResidueRing.rayClassMk hNNeBotAndCoprime = 1 := by
      rw [← ResidueRing.rayClassMk_eq_of_rel, ← ResidueRing.rayClassMk_one]; exact r1
    have e2 : ResidueRing.rayClassMk (M := L) hJ' * ResidueRing.rayClassMk hNNeBotAndCoprime = 1 := by
      rw [← ResidueRing.rayClassMk_eq_of_rel, ← ResidueRing.rayClassMk_one]; exact r2
    exact mul_right_cancel (e1.trans e2.symm)
  have hV : ∀ v : Set.range (fun g : Gal(L/K) => (ψ g : ℂ)),
      ∃ J : Ideal (𝓞 K), (J ≠ ⊥ ∧ IsCoprime J m) ∧ frobeniusCharacterProduct K L ψ J = v := by
    rintro ⟨_, g, rfl⟩
    obtain ⟨J, hJZero2, hJBound9, hIndexJ⟩ := exists_coprime_ideal_character_eq ψ m hsurj g
    exact ⟨J, ⟨hJZero2, hJBound9⟩, hIndexJ⟩
  let G : Set.range (fun g : Gal(L/K) => (ψ g : ℂ)) → ResidueRing.RayNormQuotient K L m :=
    fun v => ResidueRing.rayClassMk (Classical.choose_spec (hV v)).1
  have hmem : ∀ J : Ideal (𝓞 K), frobeniusCharacterProduct K L ψ J ∈ Set.range fun g : Gal(L/K) => (ψ g : ℂ) := by
    intro J
    obtain ⟨g, hg⟩ := frobeniusCharacterProduct_mem_range ψ J
    exact ⟨g, hg.symm⟩
  have hG : ∀ (J : Ideal (𝓞 K)) (hIndexJ : J ≠ ⊥ ∧ IsCoprime J m),
      G ⟨frobeniusCharacterProduct K L ψ J, hmem J⟩ = ResidueRing.rayClassMk hIndexJ := fun J hIndexJ =>
    hIdealPairAux _ _ _ hIndexJ (Classical.choose_spec (hV ⟨frobeniusCharacterProduct K L ψ J, hmem J⟩)).2
  have hGSurjective : Function.Surjective G := by
    intro x
    obtain ⟨J, hIndexJ, rfl⟩ := ResidueRing.exists_rayClassMk_eq x
    exact ⟨_, hG J hIndexJ⟩
  have hbij : Function.Bijective G := hGSurjective.bijective_of_nat_card_le (by
    rw [ResidueRing.card_rayNormQuotient_eq_index, hidx, card_character_range_eq_finrank ψ hψ])
  constructor
  · exact h I hI0 hIm
  · intro hrel
    have e : G ⟨frobeniusCharacterProduct K L ψ I, hmem I⟩ = G ⟨frobeniusCharacterProduct K L ψ ⊤, hmem ⊤⟩ := by
      rw [hG I ⟨hI0, hIm⟩, hG ⊤ (ResidueRing.top_nonzero_coprime m)]
      exact (ResidueRing.rayClassMk_mul _ _).mpr hrel
    have := congrArg Subtype.val (hbij.1 e)
    simpa [frobeniusCharProd_top] using this

end

end RayNormReciprocity

end Deduction2
