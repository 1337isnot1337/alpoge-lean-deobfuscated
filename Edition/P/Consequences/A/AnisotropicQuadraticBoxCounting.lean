/- Reading edition
Bounds the number of pairs of lattice points in a box with equal values of an anisotropic
binary quadratic form mod p, reducing to zeros of the polar pairing and proportional
pairs.
-/

import P.Consequences.T.ThetaSeriesAndCyclotomicHeightEstimates
import P.Consequences.L.LatticeGcdCountingLemmas

open Finset Real

namespace ArithmeticResults

open LatticeCountingLemmas
private lemma quadraticForm_eq_basis_expansion {R : Type*} [CommRing R] (Q : QuadraticForm R (Fin 2 → R)) (x y : R) :
    Q ![x, y] = Q ![1, 0] * x ^ 2 + QuadraticMap.polar Q ![1, 0] ![0, 1] * x * y +
      Q ![0, 1] * y ^ 2 := by
  have hWitness : (![x, y] : Fin 2 → R) = x • ![1, 0] + y • ![0, 1] := by
    ext i; fin_cases i <;> simp
  have hp : Q (x • ![1, 0] + y • ![0, 1]) = QuadraticMap.polar Q (x • ![1, 0]) (y • ![0, 1]) +
      Q (x • ![1, 0]) + Q (y • ![0, 1]) := by
    simp only [QuadraticMap.polar]; ring
  rw [hWitness, hp, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, QuadraticMap.map_smul,
    QuadraticMap.map_smul]
  simp only [smul_eq_mul]
  ring

private lemma anisotropic_coeffs_ne_zero {K : Type*} [Field K] (Q : QuadraticForm K (Fin 2 → K))
    (hQ : Q.Anisotropic) (h2 : (2 : K) ≠ 0) :
    Q ![1, 0] ≠ 0 ∧ Q ![0, 1] ≠ 0 ∧
      4 * Q ![1, 0] * Q ![0, 1] - QuadraticMap.polar Q ![1, 0] ![0, 1] ^ 2 ≠ 0 := by
  have hQBasisNeZero : Q ![1, 0] ≠ 0 := fun h => by
    have := congrFun (hQ _ h) 0; simp at this
  refine ⟨hQBasisNeZero, fun h => by have := congrFun (hQ _ h) 1; simp at this, fun h => ?_⟩
  set β := QuadraticMap.polar Q ![1, 0] ![0, 1]
  have hz : Q ![β, -2 * Q ![1, 0]] = 0 := by
    rw [quadraticForm_eq_basis_expansion]; linear_combination (Q ![1, 0]) * h
  have := congrFun (hQ _ hz) 1
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply, neg_mul, neg_eq_zero,
    mul_eq_zero] at this
  tauto

private def intBox2 (a b : ℕ) : Finset (ℤ × ℤ) := Icc (-(a : ℤ)) a ×ˢ Icc (-(b : ℤ)) b

private lemma mem_intBox {a b : ℕ} {z : ℤ × ℤ} :
    z ∈ intBox2 a b ↔ (-(a : ℤ) ≤ z.1 ∧ z.1 ≤ a) ∧ (-(b : ℤ) ≤ z.2 ∧ z.2 ≤ b) := by
  simp [intBox2, mem_product, mem_Icc]

private lemma card_intBox (a b : ℕ) : (intBox2 a b).card = (2 * a + 1) * (2 * b + 1) := by
  simp only [intBox2, card_product, Int.card_Icc]
  rw [show ((a : ℤ) + 1 - -(a : ℤ)).toNat = 2 * a + 1 by omega,
    show ((b : ℤ) + 1 - -(b : ℤ)).toNat = 2 * b + 1 by omega]

private def polarPairing (p : ℕ) (α β γ : ZMod p) (s t : ℤ × ℤ) : ZMod p :=
  2 * α * s.1 * t.1 + β * (s.1 * t.2 + s.2 * t.1) + 2 * γ * s.2 * t.2

private lemma intCast_ne_zero_of_abs_lt {p : ℕ} {n : ℤ} (hn : n ≠ 0) (h : |n| < p) : (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact fun hd => hn (Int.eq_zero_of_abs_lt_dvd hd h)

private lemma eq_of_abs_sub_lt {p : ℕ} {m n : ℤ} (h : |m - n| < p) (he : (m : ZMod p) = n) : m = n := by
  by_contra hNonzero
  exact intCast_ne_zero_of_abs_lt (sub_ne_zero.2 hNonzero) h (by push_cast; rw [he, sub_self])

private lemma snd_eq_of_polarPairing_zero {p : ℕ} [Fact p.Prime] {α β γ : ZMod p} {b : ℕ} (hγ : 2 * γ ≠ 0)
    (hp : 2 * b < p) {s t t' : ℤ × ℤ} (hs : s.1 = 0) (hSndNeZero : s.2 ≠ 0) (hAbsLt2 : |s.2| < p)
    (ht : -(b : ℤ) ≤ t.2 ∧ t.2 ≤ b) (ht' : -(b : ℤ) ≤ t'.2 ∧ t'.2 ≤ b) (h1 : t.1 = t'.1)
    (hP : polarPairing p α β γ s t = 0) (hP' : polarPairing p α β γ s t' = 0) : t.2 = t'.2 := by
  have hc := intCast_ne_zero_of_abs_lt (p := p) hSndNeZero hAbsLt2
  simp only [polarPairing, hs, Int.cast_zero, h1] at hP hP'
  have e : (s.2 : ZMod p) * (2 * γ * (t.2 - t'.2)) = 0 := by linear_combination hP - hP'
  rcases mul_eq_zero.1 e with h | h
  · exact absurd h hc
  rcases mul_eq_zero.1 h with h | h
  · exact absurd h hγ
  refine eq_of_abs_sub_lt ?_ (sub_eq_zero.1 h)
  have : (2 * b : ℤ) < p := by exact_mod_cast hp
  rw [abs_lt]; constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]

private lemma polarPairing_comm {p : ℕ} (α β γ : ZMod p) (s t : ℤ × ℤ) :
    polarPairing p α β γ s t = polarPairing p α β γ t s := by
  simp only [polarPairing]; ring

private lemma card_quadratic_zeros_le {p : ℕ} [Fact p.Prime] (α β γ : ZMod p) (a b : ℕ) (hγ : 2 * γ ≠ 0)
    (hdisc : 4 * α * γ - β ^ 2 ≠ 0) (hab : a ≤ b) (hp : 2 * b < p) :
    ((intBox2 a b ×ˢ intBox2 a b).filter fun z => polarPairing p α β γ z.1 z.2 = 0).card ≤
      4 * (intBox2 a b).card + ((((intBox2 a b).filter fun s => s.1 ≠ 0) ×ˢ
        ((intBox2 a b).filter fun s => s.1 ≠ 0)).filter fun z =>
          ((z.1.2 : ℤ) : ZMod p) * z.2.1 = z.2.2 * z.1.1).card := by
  set box := intBox2 a b
  set X := (box ×ˢ box).filter fun z => polarPairing p α β γ z.1 z.2 = 0
  have hpb : (2 * b : ℤ) < p := by exact_mod_cast hp
  have hab' : (a : ℤ) ≤ b := by exact_mod_cast hab
  have hNormLe20 : ∀ z ∈ box, |z.1| < p := fun z hz => by
    rw [mem_intBox] at hz; rw [abs_lt]; constructor <;> linarith [hz.1.1, hz.1.2]
  have hAbsSndLtP : ∀ z ∈ box, |z.2| < p := fun z hz => by
    rw [mem_intBox] at hz; rw [abs_lt]; constructor <;> linarith [hz.2.1, hz.2.2]
  have hMemX : ∀ z, z ∈ X ↔ (z.1 ∈ box ∧ z.2 ∈ box) ∧ polarPairing p α β γ z.1 z.2 = 0 := fun z => by
    simp only [X, mem_filter, mem_product]
  set leftZero := X.filter fun z => z.1 = 0
  set rightZero := X.filter fun z => z.2 = 0
  set leftVertical := X.filter fun z => z.1 ≠ 0 ∧ z.1.1 = 0
  set rightVertical := X.filter fun z => z.2 ≠ 0 ∧ z.2.1 = 0
  set bothFirstNonzero := X.filter fun z => z.1.1 ≠ 0 ∧ z.2.1 ≠ 0
  have hcover : X ⊆ leftZero ∪ rightZero ∪ leftVertical ∪ rightVertical ∪ bothFirstNonzero := by
    intro z hz
    simp only [leftZero, rightZero, leftVertical, rightVertical, bothFirstNonzero, mem_union, mem_filter]
    by_cases h0 : z.1 = 0
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hz, h0⟩)))
    by_cases h1 : z.2 = 0
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hz, h1⟩)))
    by_cases h2 : z.1.1 = 0
    · exact Or.inl (Or.inl (Or.inr ⟨hz, h0, h2⟩))
    by_cases h3 : z.2.1 = 0
    · exact Or.inl (Or.inr ⟨hz, h1, h3⟩)
    exact Or.inr ⟨hz, h2, h3⟩
  have c0 : leftZero.card ≤ box.card := by
    refine card_le_card_of_injOn (fun z => z.2) (fun z hz => ?_) (fun z hz z' hz' h => ?_)
    · have hz := mem_filter.1 (mem_coe.1 hz); exact mem_coe.2 ((hMemX z).1 hz.1).1.2
    · have hz := mem_filter.1 (mem_coe.1 hz); have hz' := mem_filter.1 (mem_coe.1 hz')
      exact Prod.ext (hz.2.trans hz'.2.symm) h
  have c1 : rightZero.card ≤ box.card := by
    refine card_le_card_of_injOn (fun z => z.1) (fun z hz => ?_) (fun z hz z' hz' h => ?_)
    · have hz := mem_filter.1 (mem_coe.1 hz); exact mem_coe.2 ((hMemX z).1 hz.1).1.1
    · have hz := mem_filter.1 (mem_coe.1 hz); have hz' := mem_filter.1 (mem_coe.1 hz')
      exact Prod.ext h (hz.2.trans hz'.2.symm)
  have c2 : leftVertical.card ≤ box.card := by
    refine card_le_card_of_injOn (fun z => (z.2.1, z.1.2)) (fun z hz => ?_) (fun z hz z' hz' h => ?_)
    · have hz := (hMemX z).1 (mem_filter.1 (mem_coe.1 hz)).1
      have h1 := mem_intBox.1 hz.1.1
      have h2 := mem_intBox.1 hz.1.2
      exact mem_coe.2 (mem_intBox.2 ⟨⟨by linarith [h2.1.1], by linarith [h2.1.2]⟩,
        ⟨h1.2.1, h1.2.2⟩⟩)
    · have hz := mem_filter.1 (mem_coe.1 hz)
      have hz' := mem_filter.1 (mem_coe.1 hz')
      have hzMemSpec := (hMemX z).1 hz.1
      have hzSpec13 := (hMemX z').1 hz'.1
      simp only [Prod.mk.injEq] at h
      have hs : z.1 = z'.1 := Prod.ext (hz.2.2.trans hz'.2.2.symm) h.2
      have hSndNeZero : z.1.2 ≠ 0 := fun h0 => hz.2.1 (Prod.ext hz.2.2 h0)
      have ht := snd_eq_of_polarPairing_zero hγ hp hz.2.2 hSndNeZero (hAbsSndLtP _ hzMemSpec.1.1)
        (mem_intBox.1 hzMemSpec.1.2).2 (mem_intBox.1 hzSpec13.1.2).2 h.1 hzMemSpec.2 (hs ▸ hzSpec13.2)
      exact Prod.ext hs (Prod.ext h.1 ht)
  have hRightVerticalCardLe : rightVertical.card ≤ box.card := by
    refine card_le_card_of_injOn (fun z => (z.1.1, z.2.2)) (fun z hz => ?_) (fun z hz z' hz' h => ?_)
    · have hz := (hMemX z).1 (mem_filter.1 (mem_coe.1 hz)).1
      have h1 := mem_intBox.1 hz.1.1
      have h2 := mem_intBox.1 hz.1.2
      exact mem_coe.2 (mem_intBox.2 ⟨h1.1, h2.2⟩)
    · have hz := mem_filter.1 (mem_coe.1 hz)
      have hz' := mem_filter.1 (mem_coe.1 hz')
      have hzMemSpec := (hMemX z).1 hz.1
      have hzSpec13 := (hMemX z').1 hz'.1
      simp only [Prod.mk.injEq] at h
      have ht : z.2 = z'.2 := Prod.ext (hz.2.2.trans hz'.2.2.symm) h.2
      have hRightSndNeZero : z.2.2 ≠ 0 := fun h0 => hz.2.1 (Prod.ext hz.2.2 h0)
      have hP := hzMemSpec.2
      have hP' := hzSpec13.2
      rw [polarPairing_comm] at hP hP'
      have hs := snd_eq_of_polarPairing_zero hγ hp hz.2.2 hRightSndNeZero (hAbsSndLtP _ hzMemSpec.1.2)
        (mem_intBox.1 hzMemSpec.1.1).2 (mem_intBox.1 hzSpec13.1.1).2 h.1 hP (ht ▸ hP')
      exact Prod.ext (Prod.ext h.1 hs) ht
  have hBothFirstNonzeroCardLe : bothFirstNonzero.card ≤ ((((intBox2 a b).filter fun s => s.1 ≠ 0) ×ˢ
      ((intBox2 a b).filter fun s => s.1 ≠ 0)).filter fun z =>
        ((z.1.2 : ℤ) : ZMod p) * z.2.1 = z.2.2 * z.1.1).card := by
    set S := box.filter fun s => s.1 ≠ 0
    let first : ℤ × ℤ → ZMod p := fun t => 2 * α * t.1 + β * t.2
    let second : ℤ × ℤ → ZMod p := fun t => β * t.1 + 2 * γ * t.2
    set T := box.filter fun t => t.1 ≠ 0 ∧ second t ≠ 0
    let slope : ℤ × ℤ → ZMod p := fun s => (s.2 : ZMod p) / s.1
    let negRatio : ℤ × ℤ → ZMod p := fun t => -first t / second t
    have hS : ∀ s ∈ S, (s.1 : ZMod p) ≠ 0 := fun s hs => by
      have hs := mem_filter.1 hs; exact intCast_ne_zero_of_abs_lt hs.2 (hNormLe20 _ hs.1)
    have hsub : bothFirstNonzero ⊆ (S ×ˢ T).filter fun z => slope z.1 = negRatio z.2 := by
      intro z hz
      have hz := mem_filter.1 hz
      have hzMemSpec := (hMemX z).1 hz.1
      have hs1 : (z.1.1 : ZMod p) ≠ 0 := intCast_ne_zero_of_abs_lt hz.2.1 (hNormLe20 _ hzMemSpec.1.1)
      have hCastNeZero7 : (z.2.1 : ZMod p) ≠ 0 := intCast_ne_zero_of_abs_lt hz.2.2 (hNormLe20 _ hzMemSpec.1.2)
      have hP : first z.2 * z.1.1 + second z.2 * z.1.2 = 0 := by
        have := hzMemSpec.2; simp only [polarPairing] at this; simp only [first, second]
        linear_combination this
      have hSecondRightNeZero : second z.2 ≠ 0 := by
        intro h0
        rw [h0, zero_mul, add_zero] at hP
        have hf : first z.2 = 0 := (mul_eq_zero.1 hP).resolve_right hs1
        have : (4 * α * γ - β ^ 2) * z.2.1 = 0 := by
          simp only [first, second] at hf h0; linear_combination 2 * γ * hf - β * h0
        exact (mul_eq_zero.1 this).elim hdisc hCastNeZero7
      simp only [mem_filter, mem_product, S, T]
      refine ⟨⟨⟨hzMemSpec.1.1, hz.2.1⟩, hzMemSpec.1.2, hz.2.2, hSecondRightNeZero⟩, ?_⟩
      simp only [slope, negRatio]
      rw [div_eq_div_iff hs1 hSecondRightNeZero]
      linear_combination hP
    have hT : ((T ×ˢ T).filter fun z => negRatio z.1 = negRatio z.2) ⊆
        (S ×ˢ S).filter fun z => slope z.1 = slope z.2 := by
      intro z hz
      simp only [mem_filter, mem_product, S, T] at hz ⊢
      obtain ⟨⟨⟨h1, h2, h3⟩, h4, h5, hRightAux⟩, h⟩ := hz
      refine ⟨⟨⟨h1, h2⟩, h4, h5⟩, ?_⟩
      have hLeftCastNeZero := intCast_ne_zero_of_abs_lt (p := p) h2 (hNormLe20 _ h1)
      have hRightCastNeZero := intCast_ne_zero_of_abs_lt (p := p) h5 (hNormLe20 _ h4)
      simp only [negRatio, slope] at h ⊢
      rw [div_eq_div_iff h3 hRightAux] at h
      rw [div_eq_div_iff hLeftCastNeZero hRightCastNeZero]
      have : (4 * α * γ - β ^ 2) * ((z.1.2 : ZMod p) * z.2.1 - z.2.2 * z.1.1) = 0 := by
        simp only [first, second] at h; linear_combination h
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hdisc)
    have hD : ((S ×ˢ S).filter fun z => slope z.1 = slope z.2) =
        (S ×ˢ S).filter fun z => ((z.1.2 : ℤ) : ZMod p) * z.2.1 = z.2.2 * z.1.1 := by
      refine filter_congr fun z hz => ?_
      have hz := mem_product.1 hz
      simp only [slope]
      exact div_eq_div_iff (hS _ hz.1) (hS _ hz.2)
    have key := two_mul_card_fibre_le_energy S T slope negRatio
    have hc1 := card_le_card hsub
    have hTCardLe := card_le_card hT
    rw [hD] at key hTCardLe
    omega
  calc X.card ≤ (leftZero ∪ rightZero ∪ leftVertical ∪ rightVertical ∪ bothFirstNonzero).card := card_le_card hcover
    _ ≤ leftZero.card + rightZero.card + leftVertical.card + rightVertical.card + bothFirstNonzero.card := by
        refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
        refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
        refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
        exact card_union_le _ _
    _ ≤ 4 * box.card + bothFirstNonzero.card := by omega
    _ ≤ _ := Nat.add_le_add_left hBothFirstNonzeroCardLe _
private lemma card_proportional_pairs_le {p : ℕ} [Fact p.Prime] (a b : ℕ) :
    (((((intBox2 a b).filter fun s => s.1 ≠ 0) ×ˢ ((intBox2 a b).filter fun s => s.1 ≠ 0)).filter
      fun z => ((z.1.2 : ℤ) : ZMod p) * z.2.1 = z.2.2 * z.1.1).card : ℝ) ≤
      (2 * (((2 * a * b : ℕ) : ℤ) / p : ℤ) + 1) *
        (2 * b * (4 * (a * (∑ d ∈ Icc 1 a, (1 / (d : ℝ))) ^ 2)) + (2 * a + 1) ^ 2) := by
  set K : ℤ := ((2 * a * b : ℕ) : ℤ) / p
  have hp0 : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hK : 0 ≤ K := Int.ediv_nonneg (by positivity) hp0.le
  set nonzeroInterval := (Icc (-(a : ℤ)) a).filter (· ≠ 0)
  set secondInterval := Icc (-(b : ℤ)) b
  set T := (((nonzeroInterval ×ˢ nonzeroInterval) ×ˢ Icc (-K) K) ×ˢ (secondInterval ×ˢ secondInterval)).filter
    fun q : ((ℤ × ℤ) × ℤ) × (ℤ × ℤ) => q.1.1.1 * q.2.2 - q.1.1.2 * q.2.1 = q.1.2 * (p : ℤ)
  have h1 : ((((intBox2 a b).filter fun s => s.1 ≠ 0) ×ˢ ((intBox2 a b).filter fun s => s.1 ≠ 0)).filter
      fun z => ((z.1.2 : ℤ) : ZMod p) * z.2.1 = z.2.2 * z.1.1).card ≤ T.card := by
    refine card_le_card_of_injOn (fun z => (((z.1.1, z.2.1), (z.1.1 * z.2.2 - z.2.1 * z.1.2) / p),
      (z.1.2, z.2.2))) (fun z hz => ?_) (fun z hz z' hz' h => ?_)
    · have hz := mem_filter.1 (mem_coe.1 hz)
      obtain ⟨⟨hs, hs1⟩, ht, hCastNeZero7⟩ := And.intro (mem_filter.1 (mem_product.1 hz.1).1)
        (mem_filter.1 (mem_product.1 hz.1).2)
      rw [mem_intBox] at hs ht
      have hdvd : (p : ℤ) ∣ z.1.1 * z.2.2 - z.2.1 * z.1.2 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; linear_combination -hz.2
      have hk := Int.ediv_mul_cancel hdvd
      set k := (z.1.1 * z.2.2 - z.2.1 * z.1.2) / p
      have hxv : |z.1.1 * z.2.2| ≤ a * b := by
        rw [abs_mul]
        exact mul_le_mul (abs_le.2 hs.1) (abs_le.2 ht.2) (abs_nonneg _) (by positivity)
      have hAbsCrossProductLe : |z.2.1 * z.1.2| ≤ a * b := by
        rw [abs_mul]
        exact mul_le_mul (abs_le.2 ht.1) (abs_le.2 hs.2) (abs_nonneg _) (by positivity)
      have hxvBounds := abs_le.1 hxv
      have hyBounds := abs_le.1 hAbsCrossProductLe
      have hCastTwoMulAB : (((2 * a * b : ℕ) : ℤ)) = 2 * a * b := by push_cast; ring
      have hkLeK : k ≤ K := Int.le_ediv_of_mul_le hp0 (by rw [hk, hCastTwoMulAB]; linarith)
      have hNegKLeK : -k ≤ K := Int.le_ediv_of_mul_le hp0 (by rw [neg_mul, hk, hCastTwoMulAB]; linarith)
      refine mem_coe.2 (mem_filter.2 ⟨?_, ?_⟩)
      · simp only [mem_product, mem_filter, mem_Icc, nonzeroInterval, secondInterval]
        exact ⟨⟨⟨⟨hs.1, hs1⟩, ht.1, hCastNeZero7⟩, by linarith, hkLeK⟩, hs.2, ht.2⟩
      · simp only
        rw [hk]
    · simp only [Prod.mk.injEq] at h
      obtain ⟨⟨⟨h1, h2⟩, -⟩, h3, h4⟩ := h
      exact Prod.ext (Prod.ext h1 h3) (Prod.ext h2 h4)
  have h2 : T.card = ∑ q ∈ (nonzeroInterval ×ˢ nonzeroInterval) ×ˢ Icc (-K) K,
      ((secondInterval ×ˢ secondInterval).filter fun w => q.1.1 * w.2 - q.1.2 * w.1 = q.2 * (p : ℤ)).card :=
    card_filter_product_eq_sum _ _ (fun (q : (ℤ × ℤ) × ℤ) (w : ℤ × ℤ) => q.1.1 * w.2 - q.1.2 * w.1 = q.2 * (p : ℤ))
  have hb : (0 : ℤ) ≤ b := by positivity
  have h3 : (T.card : ℝ) ≤ ∑ q ∈ (nonzeroInterval ×ˢ nonzeroInterval) ×ˢ Icc (-K) K,
      (2 * (b : ℤ) * Int.gcd q.1.1 q.1.2 / |((q.1.1 : ℤ) : ℝ)| + 1 : ℝ) := by
    rw [h2, Nat.cast_sum]
    refine sum_le_sum fun q hq => ?_
    have hx : q.1.1 ≠ 0 := (mem_filter.1 (mem_product.1 (mem_product.1 hq).1).1).2
    have := card_linear_solutions_in_box_le q.1.1 q.1.2 (q.2 * (p : ℤ)) b hx hb
    push_cast at this ⊢
    exact this
  have hIntervalCard : (((Icc (-K) K).card : ℕ) : ℝ) = 2 * K + 1 := by
    rw [Int.card_Icc]
    have : (((K + 1 - -K).toNat : ℕ) : ℤ) = 2 * K + 1 := by omega
    exact_mod_cast this
  have hNonzeroIntervalCardLe : ((nonzeroInterval.card : ℕ) : ℝ) ≤ 2 * a + 1 := by
    have : nonzeroInterval.card ≤ (Icc (-(a : ℤ)) a).card := card_filter_le _ _
    rw [Int.card_Icc] at this
    have h' : nonzeroInterval.card ≤ 2 * a + 1 := by omega
    exact_mod_cast h'
  have hsum : ∑ x ∈ nonzeroInterval, ∑ y ∈ nonzeroInterval, (Int.gcd x y : ℝ) / |(x : ℝ)| ≤
      4 * (a * (∑ d ∈ Icc 1 a, (1 / (d : ℝ))) ^ 2) := sum_gcd_div_abs_le a
  rw [sum_product, sum_product] at h3
  simp only [sum_const, hIntervalCard, nsmul_eq_mul] at h3
  simp only [← mul_sum] at h3
  push_cast at h3
  have h4 : ∑ x ∈ nonzeroInterval, ∑ y ∈ nonzeroInterval, (2 * (b : ℝ) * Int.gcd x y / |(x : ℝ)| + 1) ≤
      2 * b * (4 * (a * (∑ d ∈ Icc 1 a, (1 / (d : ℝ))) ^ 2)) + (2 * a + 1) ^ 2 := by
    have e : ∑ x ∈ nonzeroInterval, ∑ y ∈ nonzeroInterval, (2 * (b : ℝ) * Int.gcd x y / |(x : ℝ)| + 1) =
        2 * b * ∑ x ∈ nonzeroInterval, ∑ y ∈ nonzeroInterval, (Int.gcd x y : ℝ) / |(x : ℝ)| + (nonzeroInterval.card : ℝ) * nonzeroInterval.card := by
      rw [mul_sum]
      simp only [mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
      congr 1
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      ring
    rw [e]
    have hCardNonneg4 : (0 : ℝ) ≤ nonzeroInterval.card := by positivity
    have : (nonzeroInterval.card : ℝ) * nonzeroInterval.card ≤ (2 * a + 1) ^ 2 := by nlinarith
    have hb' : (0 : ℝ) ≤ 2 * b := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hsum hb']
  have hK' : (0 : ℝ) ≤ 2 * K + 1 := by
    have : (0 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  calc _ ≤ (T.card : ℝ) := by exact_mod_cast h1
    _ ≤ _ := h3
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 hK'

private lemma card_equal_values_le_polar_zeros {p : ℕ} [Fact p.Prime] (Q : QuadraticForm (ZMod p) (Fin 2 → ZMod p))
    (A B : ℕ) :
    ((intBox2 A B ×ˢ intBox2 A B).filter fun z =>
        Q ![(z.1.1 : ZMod p), z.1.2] = Q ![(z.2.1 : ZMod p), z.2.2]).card ≤
      ((intBox2 (2 * A) (2 * B) ×ˢ intBox2 (2 * A) (2 * B)).filter fun z =>
        polarPairing p (Q ![1, 0]) (QuadraticMap.polar Q ![1, 0] ![0, 1]) (Q ![0, 1]) z.1 z.2 = 0).card := by
  refine card_le_card_of_injOn
    (fun z => ((z.1.1 - z.2.1, z.1.2 - z.2.2), (z.1.1 + z.2.1, z.1.2 + z.2.2)))
    (fun z hz => ?_) (fun z hz z' hz' h => ?_)
  · obtain ⟨hm, hq⟩ := mem_filter.1 (mem_coe.1 hz)
    obtain ⟨hu, hWitness⟩ := mem_product.1 hm
    rw [mem_intBox] at hu hWitness
    refine mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨mem_intBox.2 ?_, mem_intBox.2 ?_⟩, ?_⟩)
    · push_cast; omega
    · push_cast; omega
    · rw [quadraticForm_eq_basis_expansion Q (z.1.1 : ZMod p) (z.1.2 : ZMod p),
        quadraticForm_eq_basis_expansion Q (z.2.1 : ZMod p) (z.2.2 : ZMod p)] at hq
      simp only [polarPairing]
      push_cast
      linear_combination 2 * hq
  · simp only [Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact Prod.ext (Prod.ext (by omega) (by omega)) (Prod.ext (by omega) (by omega))

theorem anisotropic_box_count_bound : AnisotropicQuadraticBoxCount := by
  intro p _ Q A B s hQ hA1 hAB hp
  have hp2 : (2 : ZMod p) ≠ 0 := by
    have := intCast_ne_zero_of_abs_lt (p := p) (n := 2) (by norm_num)
      (by rw [abs_of_pos (by norm_num)]; exact_mod_cast (by omega : 2 < p))
    exact_mod_cast this
  obtain ⟨-, hγ, hdisc⟩ := anisotropic_coeffs_ne_zero Q hQ hp2
  set α := Q ![1, 0]
  set β := QuadraticMap.polar Q ![1, 0] ![0, 1]
  set γ := Q ![0, 1]
  set f : ℤ × ℤ → ZMod p := fun w => Q ![(w.1 : ZMod p), (w.2 : ZMod p)]
  have hs : ((s : ℤ) : ZMod p) ≠ 0 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  have hE : ((intBox2 A B ×ˢ intBox2 A B).filter fun z => f z.1 = ((s : ℤ) : ZMod p) * f z.2).card ≤
      ((intBox2 A B ×ˢ intBox2 A B).filter fun z => f z.1 = f z.2).card := by
    have key := two_mul_card_fibre_le_energy (intBox2 A B) (intBox2 A B) f (fun w => ((s : ℤ) : ZMod p) * f w)
    have hG : ((intBox2 A B ×ˢ intBox2 A B).filter fun z =>
        ((s : ℤ) : ZMod p) * f z.1 = ((s : ℤ) : ZMod p) * f z.2) =
        (intBox2 A B ×ˢ intBox2 A B).filter fun z => f z.1 = f z.2 :=
      filter_congr fun z _ => mul_right_inj' hs
    rw [hG] at key
    omega
  have hO := card_quadratic_zeros_le α β γ (2 * A) (2 * B) (mul_ne_zero hp2 hγ) hdisc (by omega) (by omega)
  have hC := card_proportional_pairs_le (p := p) (2 * A) (2 * B)
  have hV := card_equal_values_le_polar_zeros Q A B
  set D := ((((intBox2 (2 * A) (2 * B)).filter fun s => s.1 ≠ 0) ×ˢ
    ((intBox2 (2 * A) (2 * B)).filter fun s => s.1 ≠ 0)).filter fun z =>
      ((z.1.2 : ℤ) : ZMod p) * z.2.1 = z.2.2 * z.1.1).card
  set K : ℤ := (((2 * (2 * A) * (2 * B) : ℕ) : ℤ) / p)
  set H := ∑ d ∈ Icc 1 (2 * A), (1 / (d : ℝ))
  have hDoubleBoxCard : ((intBox2 (2 * A) (2 * B)).card : ℝ) = (4 * A + 1) * (4 * B + 1) := by
    rw [card_intBox]; push_cast; ring
  have hOneLeAReal : (1 : ℝ) ≤ A := by exact_mod_cast hA1
  have hALeBReal : (A : ℝ) ≤ B := by exact_mod_cast hAB
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hLogANonneg : 0 ≤ log (A : ℝ) := log_nonneg hOneLeAReal
  set L := 1 + log (A : ℝ)
  have hL : 1 ≤ L := by linarith
  have hHNonneg : 0 ≤ H := sum_nonneg fun _ _ => by positivity
  have hH : H ≤ 2 * L := by
    have h1 := harmonic_sum_le_one_add_log (2 * A)
    have h2 : log ((2 * A : ℕ) : ℝ) = log 2 + log A := by
      push_cast; exact log_mul (by norm_num) (by positivity)
    have h3 := log_two_lt_d9
    rw [h2] at h1
    simp only [L]
    linarith
  have hK0 : (0 : ℝ) ≤ K := by
    have : (0 : ℤ) ≤ K := Int.ediv_nonneg (by positivity) (by positivity)
    exact_mod_cast this
  have hK : (K : ℝ) ≤ 8 * (A * B / p) := by
    have h1 : K * (p : ℤ) ≤ ((2 * (2 * A) * (2 * B) : ℕ) : ℤ) := Int.ediv_mul_le _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    have h2 : (K : ℝ) * p ≤ 8 * A * B := by
      have : ((K * (p : ℤ) : ℤ) : ℝ) ≤ (((2 * (2 * A) * (2 * B) : ℕ) : ℤ) : ℝ) := by exact_mod_cast h1
      push_cast at this
      linarith
    rw [mul_div_assoc', le_div_iff₀ hp0]
    linarith
  set Y := (A : ℝ) * B / p
  have hY : 0 ≤ Y := by positivity
  set M := (A : ℝ) * B
  have hM : 1 ≤ M := by nlinarith
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  have hBoxCardBound : (4 * A + 1) * (4 * B + 1) ≤ 25 * M := by nlinarith
  have hsq : (2 * ((2 * A : ℕ) : ℝ) + 1) ^ 2 ≤ 25 * M := by push_cast; nlinarith
  have hHSqLe : H ^ 2 ≤ 4 * L ^ 2 := by nlinarith
  have hQuadraticBound : 2 * ((2 * B : ℕ) : ℝ) * (4 * ((2 * A : ℕ) * H ^ 2)) + (2 * ((2 * A : ℕ) : ℝ) + 1) ^ 2 ≤
      153 * M * L ^ 2 := by
    push_cast at hsq ⊢
    nlinarith
  have hIntervalLengthBound : 2 * (K : ℝ) + 1 ≤ 16 * (1 + Y) := by linarith
  have hD : (D : ℝ) ≤ 16 * (1 + Y) * (153 * M * L ^ 2) := by
    refine hC.trans (mul_le_mul hIntervalLengthBound hQuadraticBound (by positivity) (by positivity))
  have hchain : ((intBox2 A B ×ˢ intBox2 A B).filter fun z => f z.1 = ((s : ℤ) : ZMod p) * f z.2).card ≤
      4 * (intBox2 (2 * A) (2 * B)).card + D := hE.trans (hV.trans hO)
  have hFilteredPairsBound : (((intBox2 A B ×ˢ intBox2 A B).filter fun z =>
      f z.1 = ((s : ℤ) : ZMod p) * f z.2).card : ℝ) ≤ 4 * ((4 * A + 1) * (4 * B + 1)) + D := by
    rw [← hDoubleBoxCard]; exact_mod_cast hchain
  have hfin : 4 * ((4 * A + 1) * (4 * B + 1)) + (D : ℝ) ≤ 10 ^ 5 * (1 + Y) * M * L ^ 2 := by
    have : 0 ≤ Y * M * L ^ 2 := by positivity
    nlinarith
  exact hFilteredPairsBound.trans hfin

end ArithmeticResults
