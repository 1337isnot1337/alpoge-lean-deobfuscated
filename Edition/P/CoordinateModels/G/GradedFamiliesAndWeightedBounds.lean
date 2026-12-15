/- Reading edition
Introduces graded families of submodules indexed by weight predicates and additive
relations, proving closure under finite products, powers and differences, and
coefficientwise weighted bounds for products of multivariable polynomials.
-/

module
public import Mathlib

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.GradedFamilies
open MvPolynomial

structure StructuralData (K A W : Type) [CommRing K] [CommRing A] [Algebra K A] [AddCommMonoid W] where
  G : (W → Prop) → Submodule K A
  mono : ∀ {S S' : W → Prop}, (∀ w, S w → S' w) → G S ≤ G S'
  one : ∀ {S : W → Prop}, S 0 → 1 ∈ G S
  mul : ∀ {S S' S'' : W → Prop}, (∀ w w', S w → S' w' → S'' (w + w')) → ∀ {x y : A},
    x ∈ G S → y ∈ G S' → x * y ∈ G S''

variable {K A W : Type} [CommRing K] [CommRing A] [Algebra K A] [AddCommMonoid W]

structure IsAdditiveRelation {M W : Type} [AddCommMonoid M] [AddCommMonoid W] (R : M → W → Prop) : Prop where
  zero : R 0 0
  add : ∀ a b w w', R a w → R b w' → R (a + b) (w + w')

theorem eq_isAdditiveRelation : IsAdditiveRelation fun a w : W => w = a := ⟨rfl, by rintro _ _ _ _ rfl rfl; rfl⟩

namespace StructuralData
variable (F : StructuralData K A W) {M : Type} [AddCommMonoid M] {R : M → W → Prop}

def comap2 {W' : Type} [AddCommMonoid W'] (φ : W' →+ W) : StructuralData K A W' where
  G S := F.G fun w => ∃ s, S s ∧ w = φ s
  mono h := F.mono (by rintro _ ⟨s, hs, rfl⟩; exact ⟨s, h s hs, rfl⟩)
  one h := F.one ⟨0, h, by simp⟩
  mul h _ _ := F.mul (by
    rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩; exact ⟨s + t, h s t hs ht, (map_add φ s t).symm⟩)

theorem prod_mem2 (hR : IsAdditiveRelation R) {α : Type} (s : Finset α) {a : α → M} {x : α → A}
    (h : ∀ i ∈ s, x i ∈ F.G (R (a i))) : ∏ i ∈ s, x i ∈ F.G (R (∑ i ∈ s, a i)) := by
  induction s using Finset.cons_induction with
  | empty => simpa using F.one hR.zero
  | cons i s hi ih =>
    simp only [Finset.mem_cons, forall_eq_or_imp] at h
    rw [Finset.prod_cons, Finset.sum_cons]
    exact F.mul (hR.add _ _) h.1 (ih h.2)

theorem pow_mem_scaled_span (hR : IsAdditiveRelation R) {a : M} {x : A} (h : x ∈ F.G (R a)) (n : ℕ) :
    x ^ n ∈ F.G (R (n • a)) := by
  induction n with
  | zero => simpa using F.one hR.zero
  | succ n ih => rw [pow_succ, succ_nsmul]; exact F.mul (hR.add _ _) ih h

theorem natCast_mul_mem {S : W → Prop} {x : A} (h : x ∈ F.G S) (z : ℕ) : (z : A) * x ∈ F.G S :=
  nsmul_eq_mul z x ▸ nsmul_mem h z

theorem prod_mem_true {α : Type} (s : Finset α) {x : α → A} (h : ∀ i ∈ s, x i ∈ F.G fun _ => True) :
    ∏ i ∈ s, x i ∈ F.G fun _ => True :=
  Finset.prod_induction x _ (fun _ _ => F.mul fun _ _ _ _ => trivial) (F.one trivial) h

theorem pow_mem_true {x : A} (h : x ∈ F.G fun _ => True) (n : ℕ) : x ^ n ∈ F.G fun _ => True := by
  simpa using F.prod_mem_true (Finset.range n) fun _ _ => h

theorem prod_sub_one_mem {S : W → Prop} (hS : ∀ w w', S w → S (w + w')) {α : Type}
    (s : Finset α) {x : α → A} (h : ∀ i ∈ s, x i - 1 ∈ F.G S) : ∏ i ∈ s, x i - 1 ∈ F.G S := by
  refine Finset.prod_induction x (fun y => y - 1 ∈ F.G S) (fun y z hy hz => ?_) (by simp) h
  rw [show y * z - 1 = (y - 1) * (z - 1) + ((y - 1) + (z - 1)) by ring]
  exact add_mem (F.mul (fun w _ hw _ => hS _ _ hw) hy hz) (add_mem hy hz)

theorem prod_sub_prod_mem {R' : M → W → Prop} (hR : IsAdditiveRelation R) (hle : ∀ a w, R' a w → R a w)
    (hR' : ∀ a b w w', R' a w → R b w' → R' (a + b) (w + w')) {α : Type} (s : Finset α) {a : α → M}
    {x y : α → A} (hy : ∀ i ∈ s, y i ∈ F.G (R (a i))) (hxy : ∀ i ∈ s, x i - y i ∈ F.G (R' (a i))) :
    ∏ i ∈ s, x i - ∏ i ∈ s, y i ∈ F.G (R' (∑ i ∈ s, a i)) := by
  have hx : ∀ i ∈ s, x i ∈ F.G (R (a i)) := fun i hi => by
    simpa using add_mem (F.mono (hle _) (hxy i hi)) (hy i hi)
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    simp only [Finset.mem_cons, forall_eq_or_imp] at hy hxy hx
    rw [Finset.prod_cons, Finset.prod_cons, Finset.sum_cons, show x i * ∏ j ∈ s, x j - y i *
      ∏ j ∈ s, y j = (x i - y i) * ∏ j ∈ s, x j + y i * (∏ j ∈ s, x j - ∏ j ∈ s, y j) by ring]
    refine add_mem (F.mul (hR' _ _) hxy.1 (F.prod_mem2 hR s hx.2)) (F.mul (fun w w' hw hw' => ?_)
      hy.1 (ih hy.2 hxy.2 hx.2))
    rw [add_comm (a i), add_comm w]
    exact hR' _ _ _ _ hw' hw

theorem pow_sub_pow_mem {R' : M → W → Prop} (hR : IsAdditiveRelation R) (hle : ∀ a w, R' a w → R a w)
    (hR' : ∀ a b w w', R' a w → R b w' → R' (a + b) (w + w')) {a : M} {x y : A} (hy : y ∈ F.G (R a))
    (hxy : x - y ∈ F.G (R' a)) (n : ℕ) : x ^ n - y ^ n ∈ F.G (R' (n • a)) := by
  have hx : x ∈ F.G (R a) := by simpa using add_mem (F.mono (hle _) hxy) hy
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, succ_nsmul,
      show x ^ n * x - y ^ n * y = (x ^ n - y ^ n) * x + y ^ n * (x - y) by ring]
    refine add_mem (F.mul (hR' _ _) ih hx) (F.mul (fun w w' hw hw' => ?_) (F.pow_mem_scaled_span hR hy n) hxy)
    rw [add_comm (n • a), add_comm w]
    exact hR' _ _ _ _ hw' hw

variable {σ : Type} {P P' : (σ →₀ ℕ) → W → Prop}

def weightedCoeffBound (P : (σ →₀ ℕ) → W → Prop) (Q : MvPolynomial σ A) : Prop := ∀ I, Q.coeff I ∈ F.G (P I)

variable {F}

theorem weightedCoeffBound.mul (hP : IsAdditiveRelation P) {Q Q' : MvPolynomial σ A} (h : F.weightedCoeffBound P Q)
    (h' : F.weightedCoeffBound P Q') : F.weightedCoeffBound P (Q * Q') := fun I => by
  classical
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq]
  exact F.mul (hP.add _ _) (h _) (h' _)

theorem weightedCoeffBound_one2 (hP : IsAdditiveRelation P) : F.weightedCoeffBound P 1 := fun I => by
  classical
  by_cases hI : I = 0
  · subst hI; simpa using F.one hP.zero
  · simp [coeff_one, Ne.symm hI]

theorem weightedCoeffBound.abelianProd (hP : IsAdditiveRelation P) {α : Type} (s : Finset α) {Q : α → MvPolynomial σ A}
    (h : ∀ i ∈ s, F.weightedCoeffBound P (Q i)) : F.weightedCoeffBound P (∏ i ∈ s, Q i) :=
  Finset.prod_induction Q (F.weightedCoeffBound P) (fun _ _ => weightedCoeffBound.mul hP) (weightedCoeffBound_one2 hP) h

theorem weightedCoeffBound.coeff_mul_sub_add_mem
    (hP' : ∀ I J w w', I ≠ 0 → J ≠ 0 → P I w → P J w' → P' (I + J) (w + w'))
    {Q Q' : MvPolynomial σ A} (h : F.weightedCoeffBound P Q) (h' : F.weightedCoeffBound P Q') (h0 : constantCoeff Q = 1)
    (hConstOne2 : constantCoeff Q' = 1) {I : σ →₀ ℕ} (hI : I ≠ 0) :
    (Q * Q').coeff I - (Q.coeff I + Q'.coeff I) ∈ F.G (P' I) := by
  classical
  rw [constantCoeff_eq] at h0 hConstOne2
  have h1 : ((I, 0) : (σ →₀ ℕ) × (σ →₀ ℕ)) ∈ Finset.HasAntidiagonal.antidiagonal I := by simp
  have h2 : ((0, I) : (σ →₀ ℕ) × (σ →₀ ℕ)) ∈
      (Finset.HasAntidiagonal.antidiagonal I).erase (I, 0) := by simp [hI, Ne.symm hI]
  rw [coeff_mul, ← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ h2]
  simp only [h0, hConstOne2, mul_one, one_mul]
  rw [← add_assoc, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun q hq => ?_
  simp only [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal] at hq
  obtain ⟨hqNeZero, hqAux, hq⟩ := hq
  have a1 : q.1 ≠ 0 := fun e => hqNeZero (Prod.ext e (by simpa [e] using hq))
  have a2 : q.2 ≠ 0 := fun e => hqAux (Prod.ext (by simpa [e] using hq) e)
  rw [← hq]
  exact F.mul (fun w w' => hP' _ _ w w' a1 a2) (h _) (h' _)

theorem weightedCoeffBound.coeff_prod_sub_sum_mem (hP : IsAdditiveRelation P)
    (hP' : ∀ I J w w', I ≠ 0 → J ≠ 0 → P I w → P J w' → P' (I + J) (w + w')) {α : Type}
    (s : Finset α) {Q : α → MvPolynomial σ A} (h : ∀ i ∈ s, F.weightedCoeffBound P (Q i))
    (h0 : ∀ i ∈ s, constantCoeff (Q i) = 1) {I : σ →₀ ℕ} (hI : I ≠ 0) :
    (∏ i ∈ s, Q i).coeff I - ∑ i ∈ s, (Q i).coeff I ∈ F.G (P' I) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [coeff_one, Ne.symm hI]
  | cons i s hi ih =>
    simp only [Finset.mem_cons, forall_eq_or_imp] at h h0
    rw [Finset.prod_cons, Finset.sum_cons]
    have hc : constantCoeff (∏ j ∈ s, Q j) = 1 := by rw [map_prod]; exact Finset.prod_eq_one h0.2
    convert add_mem (weightedCoeffBound.coeff_mul_sub_add_mem hP' h.1 (weightedCoeffBound.abelianProd hP s h.2) h0.1 hc hI) (ih h.2 h0.2)
      using 1
    ring

end StructuralData

end AuxiliaryTheory.CoordinateModels.WittPolynomials.GradedFamilies
