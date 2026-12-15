/- Reading edition
Counts ring homomorphisms from the ring of integers to an algebraic closure of ZMod P,
constructs the unique Frobenius automorphism for each unramified embedding, and expresses
sums over embeddings via Frobenius shares.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs

@[expose] public section

noncomputable section

open scoped NumberField BigOperators

namespace ZetaTheory.FrobeniusOfEmbeddings

open ZeroEstimates ZeroEstimates.Field

section Count

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (P : ℕ) [hP : Fact P.Prime]

omit [IsGalois ℚ L] in
theorem card_hom_ker_eq_inertiaDeg2 (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] [𝔓.LiesOver (Ideal.span {(P : ℤ)})] :
    Nat.card {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // RingHom.ker ι = 𝔓} = 𝔓.inertiaDeg ℤ := by
  have hCastPMem : ((P : ℤ) : 𝓞 L) ∈ 𝔓 := by
    have h : (P : ℤ) ∈ 𝔓.under ℤ := by
      rw [← Ideal.over_def 𝔓 (Ideal.span {(P : ℤ)})]; exact Ideal.mem_span_singleton_self _
    simpa [Ideal.under, Ideal.mem_comap] using h
  have hPrimeNeBot : 𝔓 ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mem_bot] at hCastPMem
    exact hP.out.ne_zero (by exact_mod_cast hCastPMem)
  have : 𝔓.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hPrimeNeBot
  obtain ⟨ι₀, rfl⟩ := exists_hom_algClosure_ker_eq P 𝔓 (by exact_mod_cast hCastPMem)
  change Nat.card {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) | RingHom.ker ι = RingHom.ker ι₀} = _
  rw [setOf_ker_eq_range_iterateFrobenius, Nat.card_range_of_injective (iterateFrobenius_comp_injective P ι₀),
    Nat.card_fin]

theorem card_hom_eq_primesOver_mul_inertiaDeg (pairConsistencyIndicator : Ideal (𝓞 L) → Prop) :
    Nat.card {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // pairConsistencyIndicator (RingHom.ker ι)} =
      Nat.card {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ pairConsistencyIndicator 𝔓} *
        (Ideal.span {(P : ℤ)}).inertiaDegIn (𝓞 L) := by
  classical
  let e : {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // pairConsistencyIndicator (RingHom.ker ι)} ≃
      Σ 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ pairConsistencyIndicator 𝔓},
        {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // RingHom.ker ι = 𝔓.1} :=
    { toFun := fun ι => ⟨⟨RingHom.ker ι.1, ⟨(ker_isMaximal_and_liesOver_prime P ι.1).1.isPrime,
          (ker_isMaximal_and_liesOver_prime P ι.1).2⟩, ι.2⟩, ι.1, rfl⟩
      invFun := fun x => ⟨x.2.1, by rw [x.2.2]; exact x.1.2.2⟩
      left_inv := fun ι => rfl
      right_inv := fun x => by
        obtain ⟨⟨𝔓, hPrimeOver, hPrimeSpec⟩, ⟨ι, hι⟩⟩ := x
        cases hι
        rfl }
  have : Finite ((Ideal.span {(P : ℤ)}).primesOver (𝓞 L)) := inferInstance
  have : Finite {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ pairConsistencyIndicator 𝔓} :=
    Finite.of_injective (fun 𝔓 => (⟨𝔓.1, 𝔓.2.1⟩ : (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)))
      (fun a b h => Subtype.ext
        (congrArg (fun x : (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) => x.1) h))
  have : Fintype {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ pairConsistencyIndicator 𝔓} :=
    Fintype.ofFinite _
  have hfin : ∀ 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ pairConsistencyIndicator 𝔓},
      Nat.card {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // RingHom.ker ι = 𝔓.1} =
        (Ideal.span {(P : ℤ)}).inertiaDegIn (𝓞 L) := by
    intro 𝔓
    have : 𝔓.1.IsPrime := 𝔓.2.1.1
    have : 𝔓.1.LiesOver (Ideal.span {(P : ℤ)}) := 𝔓.2.1.2
    rw [card_hom_ker_eq_inertiaDeg2 L P 𝔓.1,
      Ideal.inertiaDegIn_eq_inertiaDeg (Ideal.span {(P : ℤ)}) 𝔓.1 Gal(L/ℚ)]
  have : ∀ 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ pairConsistencyIndicator 𝔓},
      Finite {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // RingHom.ker ι = 𝔓.1} := by
    intro 𝔓
    have : 𝔓.1.IsPrime := 𝔓.2.1.1
    have : 𝔓.1.LiesOver (Ideal.span {(P : ℤ)}) := 𝔓.2.1.2
    refine Nat.finite_of_card_ne_zero ?_
    rw [card_hom_ker_eq_inertiaDeg2 L P 𝔓.1]
    exact (Ideal.inertiaDeg_pos 𝔓.1 ℤ).ne'
  rw [Nat.card_congr e, Nat.card_sigma, Finset.sum_congr rfl (fun 𝔓 _ => hfin 𝔓), Finset.sum_const,
    Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

variable {L P}

def frobOfHom (hd : ¬ (P : ℤ) ∣ NumberField.discr L) (ι : 𝓞 L →+* AlgebraicClosure (ZMod P)) : L ≃ₐ[ℚ] L :=
  (existsUnique_frobenius_galois P hd ι).exists.choose

theorem hom_frobOfHom_smul_eq_pow (hd : ¬ (P : ℤ) ∣ NumberField.discr L) (ι : 𝓞 L →+* AlgebraicClosure (ZMod P)) :
    ∀ x : 𝓞 L, ι (frobOfHom hd ι • x) = ι x ^ P :=
  (existsUnique_frobenius_galois P hd ι).exists.choose_spec

theorem eq_frobOfHom_of_pow (hd : ¬ (P : ℤ) ∣ NumberField.discr L) (ι : 𝓞 L →+* AlgebraicClosure (ZMod P))
    (σ : L ≃ₐ[ℚ] L) (h : ∀ x : 𝓞 L, ι (σ • x) = ι x ^ P) : σ = frobOfHom hd ι :=
  (existsUnique_frobenius_galois P hd ι).unique h (hom_frobOfHom_smul_eq_pow hd ι)

theorem frobOfHom_eq_iff_isArithFrobAt (hd : ¬ (P : ℤ) ∣ NumberField.discr L) (ι : 𝓞 L →+* AlgebraicClosure (ZMod P))
    (c : L ≃ₐ[ℚ] L) : frobOfHom hd ι = c ↔ IsArithFrobAt ℤ c (RingHom.ker ι) := by
  constructor
  · rintro rfl
    exact (frob_action_iff_isArithFrobAt P ι _).1 (hom_frobOfHom_smul_eq_pow hd ι)
  · intro h
    exact (eq_frobOfHom_of_pow hd ι c ((frob_action_iff_isArithFrobAt P ι c).2 h)).symm

theorem sum_frobOfHom_eq_finrank_mul_share (hd : ¬ (P : ℤ) ∣ NumberField.discr L) [Fintype (𝓞 L →+* AlgebraicClosure (ZMod P))]
    (F : (L ≃ₐ[ℚ] L) → ℝ) :
    ∑ ι : 𝓞 L →+* AlgebraicClosure (ZMod P), F (frobOfHom hd ι) =
      (Module.finrank ℚ L : ℝ) * ∑ c, frobeniusShare L c P * F c := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (frobOfHom hd) (fun ι => F (frobOfHom hd ι)), Finset.mul_sum]
  have hFinrankEq : Module.finrank ℚ L =
      Nat.card {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)} *
        (Ideal.span {(P : ℤ)}).inertiaDegIn (𝓞 L) := by
    rw [← card_hom_algClosure_eq_finrank (L := L) P hd,
      ← Nat.card_congr (Equiv.subtypeUnivEquiv (p := fun _ : 𝓞 L →+* AlgebraicClosure (ZMod P) => True)
        (fun _ => trivial)), card_hom_eq_primesOver_mul_inertiaDeg L P (fun _ => True)]
    congr 1
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => by simp))
  have hFinrankNeZero : (Module.finrank ℚ L : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  refine Finset.sum_congr rfl fun c _ => ?_
  have hsum : ∑ ι ∈ Finset.univ with frobOfHom hd ι = c, F (frobOfHom hd ι) =
      ((Finset.univ.filter fun ι => frobOfHom hd ι = c).card : ℝ) * F c := by
    rw [Finset.sum_congr rfl (fun ι hι => by rw [(Finset.mem_filter.1 hι).2]), Finset.sum_const,
      nsmul_eq_mul]
  rw [hsum]
  have hcard : (Finset.univ.filter fun ι => frobOfHom hd ι = c).card =
      Nat.card {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧
        IsArithFrobAt ℤ c 𝔓} * (Ideal.span {(P : ℤ)}).inertiaDegIn (𝓞 L) := by
    rw [← card_hom_eq_primesOver_mul_inertiaDeg L P (fun 𝔓 => IsArithFrobAt ℤ c 𝔓), ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun ι => frobOfHom_eq_iff_isArithFrobAt hd ι c))
  rw [hcard, frobeniusShare, ite_eq_left_of_eq_true _ _ (eq_true ⟨hP.out, hd⟩)]
  have hg : (Nat.card {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)} : ℝ) ≠ 0 := by
    intro h0
    apply hFinrankNeZero
    rw [hFinrankEq, Nat.cast_mul, h0, zero_mul]
  rw [hFinrankEq]
  push_cast
  field_simp

end Count

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def frobOfPlace (q : Place2 L) : L ≃ₐ[ℚ] L :=
  haveI : Fact (q.1.P : ℕ).Prime := ⟨q.1.P.2⟩
  frobOfHom q.2 q.1.ι

theorem eq_frobOfPlace_of_pow (q : Place2 L) (σ : L ≃ₐ[ℚ] L) (h : ∀ x : 𝓞 L, q.1.ι (σ • x) = q.1.ι x ^ (q.1.P : ℕ)) :
    σ = frobOfPlace q :=
  haveI : Fact (q.1.P : ℕ).Prime := ⟨q.1.P.2⟩
  eq_frobOfHom_of_pow q.2 q.1.ι σ h

end ZetaTheory.FrobeniusOfEmbeddings
