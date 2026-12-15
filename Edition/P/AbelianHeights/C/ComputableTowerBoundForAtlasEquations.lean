/- Reading edition
Iterates a primitive recursive step function to build a level-indexed bound, tracks each
construction through these levels, and concludes that atlas equation degrees and
coefficients are computably bounded.
-/

module
public import P.AbelianHeights.M.MarkedChartSystemComputableBounds
public import P.AbelianHeights.B.BoundedPolynomialsOverMvPolynomial

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial AtlasAssembly

section OrderedLevels

def growthBound7 (u : ℕ) : ℕ := (u + 2) ^ (2 * u + 2)

def towerBound7 (M k : ℕ) : ℕ := growthBound7^[k] M

private theorem pow_le_towerStep {u e : ℕ} (he : e ≤ 2 * u + 2) : (u + 2) ^ e ≤ growthBound7 u :=
  Nat.pow_le_pow_right (by omega) he

private theorem le_towerStep (u : ℕ) : u ≤ growthBound7 u :=
  le_trans (by rw [pow_one]; omega) (pow_le_towerStep (u := u) (e := 1) (by omega))

private theorem towerBound_zero (M : ℕ) : towerBound7 M 0 = M := rfl

private theorem towerBound_succ (M k : ℕ) : towerBound7 M (k + 1) = growthBound7 (towerBound7 M k) :=
  Function.iterate_succ_apply' growthBound7 k M

private theorem towerBound_mono3 (M : ℕ) {k k' : ℕ} (h : k ≤ k') : towerBound7 M k ≤ towerBound7 M k' :=
  (monotone_nat_of_le_succ fun j => by rw [towerBound_succ]; exact le_towerStep _) h

private theorem le_towerBound2 (M k : ℕ) : M ≤ towerBound7 M k :=
  towerBound_mono3 M (Nat.zero_le k)

private theorem add_le_towerStep {s t u : ℕ} (hs : s ≤ u) (ht : t ≤ u) : s + t ≤ growthBound7 u :=
  le_trans (by nlinarith) (pow_le_towerStep (u := u) (e := 2) (by omega))

private theorem succ_mul_succ_le_towerStep {s t u : ℕ} (hs : s ≤ u) (ht : t ≤ u) :
    (s + 1) * (t + 1) ≤ growthBound7 u :=
  le_trans (by nlinarith [Nat.mul_le_mul hs ht]) (pow_le_towerStep (u := u) (e := 2) (by omega))

private theorem mul_le_towerStep {s t u : ℕ} (hs : s ≤ u) (ht : t ≤ u) : s * t ≤ growthBound7 u :=
  le_trans (by nlinarith) (succ_mul_succ_le_towerStep hs ht)

private theorem pow_le_towerStep_of_le {s t u : ℕ} (hs : s ≤ u) (ht : t ≤ u) : s ^ t ≤ growthBound7 u :=
  (Nat.pow_le_pow_left (by omega) t).trans (pow_le_towerStep (by omega))

private theorem mul_succ_pow_le_towerStep {s t r u : ℕ} (hs : s ≤ u) (ht : t ≤ u) (hr : r ≤ u) :
    s * (t + 1) ^ r ≤ growthBound7 u :=
  calc s * (t + 1) ^ r ≤ (u + 2) * (u + 2) ^ u :=
        Nat.mul_le_mul (by omega)
          ((Nat.pow_le_pow_left (by omega) r).trans (Nat.pow_le_pow_right (by omega) hr))
    _ = (u + 2) ^ (u + 1) := by ring
    _ ≤ growthBound7 u := pow_le_towerStep (by omega)

private theorem factorial_mul_pow_le_towerStep {s t u : ℕ} (hs : s ≤ u) (ht : t ≤ u) :
    t.factorial * s ^ t ≤ growthBound7 u :=
  calc t.factorial * s ^ t ≤ (u + 2) ^ u * (u + 2) ^ u :=
        Nat.mul_le_mul ((Nat.factorial_le_pow t).trans ((Nat.pow_le_pow_left (by omega) t).trans
          (Nat.pow_le_pow_right (by omega) ht)))
          ((Nat.pow_le_pow_left (by omega) t).trans (Nat.pow_le_pow_right (by omega) ht))
    _ = (u + 2) ^ (2 * u) := by ring
    _ ≤ growthBound7 u := pow_le_towerStep (by omega)

private theorem towerStep_primrec : Primrec growthBound7 := by
  have hPowPrimrec : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact (hPowPrimrec.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 2))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
      (Primrec.const 2))).of_eq fun u => rfl

private theorem towerStep_iterate_primrec (k : ℕ) : Primrec (growthBound7^[k]) := by
  induction k with
  | zero => rw [Function.iterate_zero]; exact Primrec.id
  | succ k ih => rw [Function.iterate_succ']; exact towerStep_primrec.comp ih

end OrderedLevels

section Representation2

variable {σ : Type*} {M k : ℕ}

private def MvAtLevel (M k : ℕ) (p : MvPolynomial σ ℤ) : Prop :=
  CoeffBounded (towerBound7 M k) (towerBound7 M k) p

private def PolyAtLevel (M k : ℕ) (P : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  PolyBound (towerBound7 M k) (towerBound7 M k) P

private theorem MvAtLevel.mono {p : MvPolynomial σ ℤ} (h : MvAtLevel M k p) {k' : ℕ} (hk : k ≤ k') :
    MvAtLevel M k' p :=
  CoeffBounded.mono h (towerBound_mono3 M hk) (towerBound_mono3 M hk)

private theorem PolyAtLevel.mono {P : Polynomial (MvPolynomial σ ℤ)} (h : PolyAtLevel M k P) {k' : ℕ}
    (hk : k ≤ k') : PolyAtLevel M k' P :=
  PolyBound.mono h (towerBound_mono3 M hk) (towerBound_mono3 M hk)

private theorem MvAtLevel.X (hM : 2 ≤ M) (i : σ) : MvAtLevel M 0 (MvPolynomial.X i : MvPolynomial σ ℤ) :=
  (CoeffBounded.X i).mono (by rw [towerBound_zero]; omega) (by rw [towerBound_zero]; omega)

private theorem MvAtLevel.one_mem_iterated_bound (hM : 2 ≤ M) : MvAtLevel M k (1 : MvPolynomial σ ℤ) :=
  (CoeffBounded.one2 _).mono le_rfl ((by omega : 1 ≤ M).trans (le_towerBound2 M k))

private theorem MvAtLevel.add {p q : MvPolynomial σ ℤ} (hp : MvAtLevel M k p) (hq : MvAtLevel M k q) :
    MvAtLevel M (k + 1) (p + q) := by
  unfold MvAtLevel at *; rw [towerBound_succ]
  exact (hp.add hq).mono (max_le (le_towerStep _) (le_towerStep _)) (add_le_towerStep le_rfl le_rfl)

private theorem MvAtLevel.sub2 {p q : MvPolynomial σ ℤ} (hp : MvAtLevel M k p) (hq : MvAtLevel M k q) :
    MvAtLevel M (k + 1) (p - q) := by
  unfold MvAtLevel at *; rw [towerBound_succ]
  exact (hp.sub2 hq).mono (max_le (le_towerStep _) (le_towerStep _)) (add_le_towerStep le_rfl le_rfl)

private theorem MvAtLevel.mul {p q : MvPolynomial σ ℤ} (hp : MvAtLevel M k p) (hq : MvAtLevel M k q) :
    MvAtLevel M (k + 1) (p * q) := by
  unfold MvAtLevel at *; rw [towerBound_succ]
  exact (hp.mul hq).mono (add_le_towerStep le_rfl le_rfl) (mul_le_towerStep le_rfl le_rfl)

private theorem MvAtLevel.pow {p : MvPolynomial σ ℤ} (hp : MvAtLevel M k p) {n : ℕ}
    (hn : n ≤ towerBound7 M k) : MvAtLevel M (k + 1) (p ^ n) := by
  unfold MvAtLevel at *; rw [towerBound_succ]
  exact (hp.pow n).mono (mul_le_towerStep hn le_rfl) (pow_le_towerStep_of_le le_rfl hn)

private theorem MvAtLevel.mvPolynomial_prod_next_level {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hs : s.card ≤ towerBound7 M k) (h : ∀ i ∈ s, MvAtLevel M k (f i)) :
    MvAtLevel M (k + 1) (∏ i ∈ s, f i) := by
  unfold MvAtLevel at *; rw [towerBound_succ]
  exact (CoeffBounded.abelianProd s f h).mono (mul_le_towerStep hs le_rfl) (pow_le_towerStep_of_le le_rfl hs)

private theorem MvAtLevel.det {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n (MvPolynomial σ ℤ))
    (hn : Fintype.card n ≤ towerBound7 M k) (h : ∀ i j, MvAtLevel M k (A i j)) :
    MvAtLevel M (k + 1) A.det := by
  unfold MvAtLevel at *; rw [towerBound_succ]
  exact (CoeffBounded.det A h).mono (mul_le_towerStep hn le_rfl)
    (factorial_mul_pow_le_towerStep le_rfl hn)

private theorem MvAtLevel.partial_homogenize {ι : Type} (T : ι → Prop) [DecidablePred T] (n : ι)
    {E : MvPolynomial ι ℤ} (h : MvAtLevel M k E) : MvAtLevel M (k + 1) (partial_homogenize T n E) := by
  unfold MvAtLevel at *; rw [towerBound_succ]
  exact (h.partial_homogenize T n).mono (by rw [two_mul]; exact add_le_towerStep le_rfl le_rfl) (le_towerStep _)

private theorem MvAtLevel.partial_homogenize_to_degree {ι : Type} (T : ι → Prop) [DecidablePred T] (n : ι) {K : ℕ}
    {E : MvPolynomial ι ℤ} (h : MvAtLevel M k E) (hK : K ≤ towerBound7 M k) :
    MvAtLevel M (k + 1) (partial_homogenize_to_degree T n K E) := by
  unfold MvAtLevel at *; rw [towerBound_succ]
  exact (h.partial_homogenize_to_degree T n K).mono (add_le_towerStep le_rfl hK) (le_towerStep _)

private theorem PolyAtLevel.coeff {P : Polynomial (MvPolynomial σ ℤ)} (h : PolyAtLevel M k P) (n : ℕ) :
    MvAtLevel M k (P.coeff n) :=
  PolyBound.coeff h n

private theorem PolyAtLevel.C {p : MvPolynomial σ ℤ} (h : MvAtLevel M k p) : PolyAtLevel M k (Polynomial.C p) :=
  PolyBound.C h

private theorem PolyAtLevel.X (hM : 2 ≤ M) : PolyAtLevel M k (Polynomial.X : Polynomial (MvPolynomial σ ℤ)) :=
  PolyBound.X.mono ((by omega : 1 ≤ M).trans (le_towerBound2 M k))
    ((by omega : 1 ≤ M).trans (le_towerBound2 M k))

private theorem PolyAtLevel.x_pow_of_le (hM : 2 ≤ M) {n : ℕ} (hn : n ≤ towerBound7 M k) :
    PolyAtLevel M k (Polynomial.X ^ n : Polynomial (MvPolynomial σ ℤ)) :=
  (PolyBound.X.pow n).mono (by rw [mul_one]; exact hn)
    (by rw [one_pow]; exact (by omega : 1 ≤ M).trans (le_towerBound2 M k))

private theorem PolyAtLevel.add {P Q : Polynomial (MvPolynomial σ ℤ)} (hP : PolyAtLevel M k P)
    (hQ : PolyAtLevel M k Q) : PolyAtLevel M (k + 1) (P + Q) := by
  unfold PolyAtLevel at *; rw [towerBound_succ]
  exact (hP.add hQ).mono (max_le (le_towerStep _) (le_towerStep _)) (add_le_towerStep le_rfl le_rfl)

private theorem PolyAtLevel.sub2 {P Q : Polynomial (MvPolynomial σ ℤ)} (hP : PolyAtLevel M k P)
    (hQ : PolyAtLevel M k Q) : PolyAtLevel M (k + 1) (P - Q) := by
  unfold PolyAtLevel at *; rw [towerBound_succ]
  exact (hP.sub2 hQ).mono (max_le (le_towerStep _) (le_towerStep _)) (add_le_towerStep le_rfl le_rfl)

private theorem PolyAtLevel.mul {P Q : Polynomial (MvPolynomial σ ℤ)} (hP : PolyAtLevel M k P)
    (hQ : PolyAtLevel M k Q) : PolyAtLevel M (k + 1) (P * Q) := by
  unfold PolyAtLevel at *; rw [towerBound_succ]
  exact (hP.mul hQ).mono (add_le_towerStep le_rfl le_rfl) (mul_le_towerStep le_rfl le_rfl)

private theorem PolyAtLevel.pow {P : Polynomial (MvPolynomial σ ℤ)} (hP : PolyAtLevel M k P) {n : ℕ}
    (hn : n ≤ towerBound7 M k) : PolyAtLevel M (k + 1) (P ^ n) := by
  unfold PolyAtLevel at *; rw [towerBound_succ]
  exact (hP.pow n).mono (mul_le_towerStep hn le_rfl) (pow_le_towerStep_of_le le_rfl hn)

private theorem PolyAtLevel.polynomial_sum_next_level {ι : Type*} (s : Finset ι) (f : ι → Polynomial (MvPolynomial σ ℤ))
    (hs : s.card ≤ towerBound7 M k) (h : ∀ i ∈ s, PolyAtLevel M k (f i)) :
    PolyAtLevel M (k + 1) (∑ i ∈ s, f i) := by
  unfold PolyAtLevel at *; rw [towerBound_succ]
  exact (PolyBound.sum2 s f h).mono (le_towerStep _) (mul_le_towerStep hs le_rfl)

private theorem PolyAtLevel.derivative2 {P : Polynomial (MvPolynomial σ ℤ)} (hP : PolyAtLevel M k P) :
    PolyAtLevel M (k + 1) (Polynomial.derivative P) := by
  unfold PolyAtLevel at *; rw [towerBound_succ]
  exact hP.derivative2.mono (le_towerStep _) (mul_le_towerStep le_rfl le_rfl)

private theorem PolyAtLevel.comp {P Q : Polynomial (MvPolynomial σ ℤ)} (hP : PolyAtLevel M k P)
    (hQ : PolyAtLevel M k Q) : PolyAtLevel M (k + 1) (P.comp Q) := by
  unfold PolyAtLevel at *; rw [towerBound_succ]
  exact (hP.comp hQ).mono (le_trans (by nlinarith) (succ_mul_succ_le_towerStep le_rfl le_rfl))
    (mul_succ_pow_le_towerStep le_rfl le_rfl le_rfl)

private theorem PolyAtLevel.modByMonic_next_level {P c : Polynomial (MvPolynomial σ ℤ)} (hc : c.Monic)
    (hcs : PolyAtLevel M k c) (hP : PolyAtLevel M k P) : PolyAtLevel M (k + 1) (P %ₘ c) := by
  unfold PolyAtLevel at *; rw [towerBound_succ]
  exact (PolyBound.coefficientBound_modByMonic hc hcs hP).mono (succ_mul_succ_le_towerStep le_rfl le_rfl)
    (mul_succ_pow_le_towerStep le_rfl le_rfl le_rfl)

private theorem PolyAtLevel.aeval {τ : Type*} [Finite τ] {G : MvPolynomial τ ℤ}
    {x : τ → Polynomial (MvPolynomial σ ℤ)} (hG : MvAtLevel M k G) (hx : ∀ v, PolyAtLevel M k (x v)) :
    PolyAtLevel M (k + 1) (MvPolynomial.aeval x G) := by
  have := Fintype.ofFinite τ
  unfold PolyAtLevel MvAtLevel at *; rw [towerBound_succ]
  exact (PolyBound.aeval G x hx).mono (mul_le_towerStep hG.1 le_rfl)
    (mul_succ_pow_le_towerStep hG.2 le_rfl hG.1)

private theorem MvAtLevel.total_degree_and_abs_coeff_le {p : MvPolynomial σ ℤ} (h : MvAtLevel M k p) :
    p.totalDegree ≤ towerBound7 M k ∧ ∀ m, |p.coeff m| ≤ (towerBound7 M k : ℤ) :=
  ⟨h.1, fun m => CoeffBounded.abs_coeff_le h m⟩

end Representation2

section Elements

variable {𝒞 : Cone} {d₀ d' M : ℕ}

private theorem polyOfCoeffs_atLevel_aux {σ : Type*} {n : ℕ} (hn : n ≤ M)
    (v : Fin n → MvPolynomial σ ℤ) (hWitness : ∀ i, MvAtLevel M 0 (v i)) :
    PolyAtLevel M 1 (∑ i : Fin n, Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)) := by
  refine PolyAtLevel.polynomial_sum_next_level _ _ (by rw [Finset.card_univ, Fintype.card_fin, towerBound_zero]; exact hn)
    fun i _ => ?_
  exact (PolyBound.c_mul_X_pow (hWitness i) i).mono
    (max_le le_rfl (by rw [towerBound_zero]; have := i.2; omega)) le_rfl

private theorem polyOfCoeffs_atLevel (hM : 2 ≤ M) (hd' : d' ≤ M) (f : Fin d' → AtlasAssembly 𝒞 d₀ d') :
    PolyAtLevel M 1 (polyOfCoeffs12 fun k => (X (f k) : CoordPoly 𝒞 d₀ d')) :=
  polyOfCoeffs_atLevel_aux hd' _ fun _ => MvAtLevel.X hM _

private theorem baseMinpoly_atLevel (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (c : Bool) :
    PolyAtLevel M 2 (baseMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) :=
  ((PolyAtLevel.x_pow_of_le hM (by rw [towerBound_zero]; exact hd₀)).mono (by norm_num)).add
    (polyOfCoeffs_atLevel_aux hd₀ _ fun _ => MvAtLevel.X hM _)

private theorem extMinpoly_atLevel (hM : 2 ≤ M) (hd' : d' ≤ M) (c : Bool) :
    PolyAtLevel M 2 (extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) :=
  ((PolyAtLevel.x_pow_of_le hM (by rw [towerBound_zero]; exact hd')).mono (by norm_num)).add
    (polyOfCoeffs_atLevel_aux hd' _ fun _ => MvAtLevel.X hM _)

private theorem extMinpoly_monic (c : Bool) : (extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private theorem baseElementPoly_atLevel (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) (c : Bool)
    (f : Fin d₀ → AtlasAssembly 𝒞 d₀ d') :
    PolyAtLevel M 4 (baseElementPoly c fun k => (X (f k) : CoordPoly 𝒞 d₀ d')) := by
  refine PolyAtLevel.polynomial_sum_next_level _ _ ?_ fun k _ => ?_
  · rw [Finset.card_univ, Fintype.card_fin]; exact hd₀.trans (le_towerBound2 M 3)
  · exact ((PolyAtLevel.C (MvAtLevel.X hM _)).mono (by norm_num)).mul
      ((polyOfCoeffs_atLevel hM hd' _).pow ((le_of_lt k.2).trans (hd₀.trans (le_towerBound2 M 1))))

private theorem variablePoly_atLevel (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) (c : Bool)
    (v : 𝒞.θ ⊕ 𝒞.η) : PolyAtLevel M 4 (coordinatePolynomial2 (d₀ := d₀) (d' := d') c v) := by
  rcases v with a | j
  · exact baseElementPoly_atLevel hM hd₀ hd' c _
  · exact (polyOfCoeffs_atLevel hM hd' _).mono (by norm_num)

private theorem reducedCoords_atLevel (hM : 2 ≤ M) (hd' : d' ≤ M) {k : ℕ} (hk : 2 ≤ k) (c : Bool)
    {h : Polynomial (CoordPoly 𝒞 d₀ d')} (hh : PolyAtLevel M k h) (i : Fin d') :
    MvAtLevel M (k + 1) (reducedCoords2 c h i) :=
  (PolyAtLevel.modByMonic_next_level (extMinpoly_monic c) ((extMinpoly_atLevel hM hd' c).mono hk) hh).coeff i

private theorem homogenizeAll_atLevel {k : ℕ} {E : CoordPoly 𝒞 d₀ d'} (hE : MvAtLevel M k E) :
    MvAtLevel M (k + 3) (homogenizeAll E) :=
  ((hE.partial_homogenize _ _).partial_homogenize _ _).partial_homogenize _ _

private theorem resultantNorm_atLevel (hM : 2 ≤ M) (hd' : d' ≤ M) {k : ℕ} (hk : 2 ≤ k) (c : Bool)
    {h : Polynomial (CoordPoly 𝒞 d₀ d')} (hh : PolyAtLevel M k h) :
    MvAtLevel M (k + 3) (resultantDet (extMinpoly c) d' h) := by
  refine MvAtLevel.det _ ?_ fun i j => ?_
  · rw [Fintype.card_fin]; exact hd'.trans (le_towerBound2 M _)
  · exact (PolyAtLevel.modByMonic_next_level (extMinpoly_monic c) ((extMinpoly_atLevel hM hd' c).mono (by omega))
      ((PolyAtLevel.x_pow_of_le hM ((le_of_lt j.2).trans (hd'.trans (le_towerBound2 M k)))).mul hh)).coeff i

private theorem atLevel_three_of_bounds {τ : Type*} [Fintype τ] {N : ℕ} (hM : 2 ≤ M) (hN : N ≤ M)
    (hτ : Fintype.card τ ≤ 2 * M) {p : MvPolynomial τ ℤ} (hD : p.totalDegree ≤ N)
    (hB : ∀ m, |p.coeff m| ≤ (N : ℤ)) : MvAtLevel M 3 p := by
  have h := CoeffBounded.of_coeff_bounds hD hB
  have h1 : N + 1 ≤ towerBound7 M 1 := by
    rw [towerBound_succ, towerBound_zero]; exact add_le_towerStep hN (by omega)
  have h2 : Fintype.card τ ≤ towerBound7 M 1 := by
    rw [towerBound_succ, towerBound_zero, two_mul] at *
    exact hτ.trans (add_le_towerStep le_rfl le_rfl)
  have h3 : (N + 1) ^ Fintype.card τ ≤ towerBound7 M 2 := by
    rw [towerBound_succ]; exact pow_le_towerStep_of_le h1 h2
  have h4 : N ≤ towerBound7 M 2 := hN.trans (le_towerBound2 M 2)
  refine h.mono (hN.trans (le_towerBound2 M 3)) ?_
  rw [towerBound_succ]; exact mul_le_towerStep h3 h4

end Elements

section AuxLemmas14

variable {𝒞 : Cone} {d₀ d' M : ℕ}

private theorem copyEquation_atLevel (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) {g : ℕ}
    (hg : g ≤ M) (hΦ : Fintype.card 𝒞.Φ ≤ M) {polys4 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)}
    (hGenerators6 : ∀ G ∈ polys4, MvAtLevel M 4 G) (hW : ∀ f, MvAtLevel M 4 (𝒞.W f)) (c : Bool)
    (i : ReducedEquationIndex 𝒞 d' polys4) :
    MvAtLevel M 10 (reducedGeneratorEquation (d₀ := d₀) polys4 g c i) := by
  rcases i with k | ⟨G, k⟩ | k
  · exact (reducedCoords_atLevel hM hd' (by norm_num) c
      ((baseMinpoly_atLevel hM hd₀ c).comp ((polyOfCoeffs_atLevel hM hd' _).mono (by norm_num))) k).mono
      (by norm_num)
  · exact (reducedCoords_atLevel hM hd' (by norm_num) c
      (PolyAtLevel.aeval (hGenerators6 G.1 G.2) (variablePoly_atLevel hM hd₀ hd' c)) k).mono (by norm_num)
  · refine reducedCoords_atLevel hM hd' (by norm_num) c (PolyAtLevel.sub2 ?_ ?_) k
    · refine PolyAtLevel.polynomial_sum_next_level _ _ ?_ fun f _ => ?_
      · rw [Finset.card_univ]; exact hΦ.trans (le_towerBound2 M 7)
      · exact ((polyOfCoeffs_atLevel hM hd' _).mono (by norm_num)).mul
          ((PolyAtLevel.aeval (hW f) (variablePoly_atLevel hM hd₀ hd' c)).pow (hg.trans (le_towerBound2 M 5)))
    · exact ((polyOfCoeffs_atLevel hM hd' _).pow (hg.trans (le_towerBound2 M 1))).mono (by norm_num)

private theorem sharedEquation_atLevel (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M)
    (hwt : ∀ v, 𝒞.lossWeight v ≤ M) (i : SharedEquationIndex 𝒞 d') :
    MvAtLevel M 8 (sharedEquation (d₀ := d₀) i) := by
  rcases i with k | k | ⟨v, k⟩
  · exact (reducedCoords_atLevel hM hd' (by norm_num) true
      ((extMinpoly_atLevel hM hd' false).comp ((polyOfCoeffs_atLevel hM hd' _).mono (by norm_num))) k).mono
      (by norm_num)
  · exact (reducedCoords_atLevel hM hd' (by norm_num) true
      (((polyOfCoeffs_atLevel hM hd' _).comp (polyOfCoeffs_atLevel hM hd' _)).sub2
        ((PolyAtLevel.X hM).mono le_rfl)) k).mono (by norm_num)
  · refine reducedCoords_atLevel hM hd' (by norm_num) true (PolyAtLevel.sub2 ?_ ?_) k
    · exact ((variablePoly_atLevel hM hd₀ hd' false v).comp
        ((polyOfCoeffs_atLevel hM hd' _).mono (by norm_num))).mono (by norm_num)
    · exact ((baseElementPoly_atLevel hM hd₀ hd' true _).pow
        ((hwt v).trans (le_towerBound2 M 4))).mul
        ((variablePoly_atLevel hM hd₀ hd' true v).mono (by norm_num))

private theorem derivNormPower_atLevel (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) {g a : ℕ}
    (hga : g * a ≤ towerBound7 M 5) (c : Bool) :
    MvAtLevel M 9 (derivNormPower (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g a c) :=
  resultantNorm_atLevel hM hd' (by norm_num) c
    (((((baseMinpoly_atLevel hM hd₀ c).derivative2).comp ((polyOfCoeffs_atLevel hM hd' _).mono (by norm_num))).mul
      ((polyOfCoeffs_atLevel hM hd' _).mono (by norm_num))).pow hga)

private theorem scaleNorm_atLevel (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) :
    MvAtLevel M 7 (scaleNorm (𝒞 := 𝒞) (d₀ := d₀) (d' := d')) :=
  resultantNorm_atLevel hM hd' (by norm_num) true (baseElementPoly_atLevel hM hd₀ hd' true _)

private theorem homogenizeJointly_atLevel {k : ℕ} {E E' : CoordPoly 𝒞 d₀ d'} (hE : MvAtLevel M k E)
    (hRenamed : MvAtLevel M k E') : MvAtLevel M (k + 3) (homogenizeJointly E E') := by
  have hK : ∀ (T : AtlasAssembly 𝒞 d₀ d' → Prop) [DecidablePred T] j, k ≤ j →
      max (maxMarkedDegree T E) (maxMarkedDegree T E') ≤ towerBound7 M j := fun T _ j hj =>
    max_le ((maxMarkedDegree_le_totalDegree T E).trans (hE.1.trans (towerBound_mono3 M hj)))
      ((maxMarkedDegree_le_totalDegree T E').trans (hRenamed.1.trans (towerBound_mono3 M hj)))
  exact ((hE.partial_homogenize_to_degree _ _ (hK _ k le_rfl)).partial_homogenize_to_degree _ _ (hK _ (k + 1) (by omega))).partial_homogenize_to_degree _ _
    (hK _ (k + 2) (by omega))

private theorem normExponent_toNat_bounds (𝒞 : Cone) (g e a : ℕ) :
    (normExponent2 (𝒞 := 𝒞) g e a).toNat ≤ a * e + 1 ∧
      (-(normExponent2 (𝒞 := 𝒞) g e a)).toNat ≤ a * g * 𝒞.k₁ := by
  unfold normExponent2
  have h1 : (0 : ℤ) ≤ a * g * 𝒞.k₁ := by positivity
  have h2 : (0 : ℤ) ≤ a * e := by positivity
  constructor <;> (rw [Int.toNat_le]; push_cast; nlinarith)

private theorem stageEquation_atLevel (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) {g e a a' : ℕ}
    (hg : g ≤ M) (he : e ≤ M) (ha : a ≤ M) (ha' : a' ≤ M) (hk₁ : 𝒞.k₁ ≤ M) (i : Fin 3) :
    MvAtLevel M 16 (stageEquation (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) := by
  have hga : g * a ≤ towerBound7 M 5 := by
    refine le_trans ?_ (towerBound_mono3 M (by norm_num : 1 ≤ 5))
    rw [towerBound_succ, towerBound_zero]; exact mul_le_towerStep hg ha
  have h2 : towerBound7 M 1 ≤ towerBound7 M 7 := towerBound_mono3 M (by norm_num)
  have hAGLe : a * g ≤ towerBound7 M 1 := by
    rw [towerBound_succ, towerBound_zero]; exact mul_le_towerStep ha hg
  have hw := normExponent_toNat_bounds 𝒞 g e a
  have hneg : (-(normExponent2 (𝒞 := 𝒞) g e a)).toNat ≤ towerBound7 M 7 := by
    refine hw.2.trans (le_trans ?_ (towerBound_mono3 M (by norm_num : 2 ≤ 7)))
    rw [towerBound_succ]; exact mul_le_towerStep hAGLe (hk₁.trans (le_towerBound2 M 1))
  have hpos : (normExponent2 (𝒞 := 𝒞) g e a).toNat ≤ towerBound7 M 7 := by
    refine hw.1.trans (le_trans ?_ (towerBound_mono3 M (by norm_num : 2 ≤ 7)))
    have : a * e ≤ towerBound7 M 1 := by
      rw [towerBound_succ, towerBound_zero]; exact mul_le_towerStep ha he
    rw [towerBound_succ]; exact add_le_towerStep this ((by omega : 1 ≤ M).trans (le_towerBound2 M 1))
  have hnum : MvAtLevel M 11 (trueSideTerm (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a') :=
    ((((MvAtLevel.X hM _).pow (by rw [towerBound_zero]; exact ha')).mono (by norm_num)).mul
      (derivNormPower_atLevel hM hd₀ hd' hga true)).mul
      (((scaleNorm_atLevel hM hd₀ hd').pow hneg).mono (by norm_num))
  have hden : MvAtLevel M 11 (falseSideTerm (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a') :=
    ((((MvAtLevel.X hM _).pow (by rw [towerBound_zero]; exact ha')).mono (by norm_num)).mul
      (derivNormPower_atLevel hM hd₀ hd' hga false)).mul
      (((scaleNorm_atLevel hM hd₀ hd').pow hpos).mono (by norm_num))
  fin_cases i
  · exact (((MvAtLevel.X hM _).mono (k' := 14) (by norm_num)).mul (homogenizeJointly_atLevel hden hnum)).sub2
      (((MvAtLevel.X hM _).mono (k' := 14) (by norm_num)).mul (homogenizeJointly_atLevel hnum hden))
  · exact (((MvAtLevel.X hM _).mono (k' := 1) (by norm_num)).sub2
      ((MvAtLevel.X hM _).mul (MvAtLevel.X hM _))).mono (by norm_num)
  · exact ((((MvAtLevel.X hM _).mul (MvAtLevel.X hM _)).add ((MvAtLevel.X hM _).mul (MvAtLevel.X hM _))).sub2
      (MvAtLevel.one_mem_iterated_bound hM)).mono (by norm_num)

private theorem nondegeneracyPoly_atLevel (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) (a₀ : 𝒞.θ) (α : 𝒞.A)
    (hΔ : MvAtLevel M 4 (𝒞.Δ α)) :
    MvAtLevel M 17 (nondegeneracyPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α) := by
  have hX : MvAtLevel M 2 (X (den true) * X (den false) * X sharedDen : CoordPoly 𝒞 d₀ d') :=
    ((MvAtLevel.X hM _).mul (MvAtLevel.X hM _)).mul ((MvAtLevel.X hM _).mono (by norm_num))
  have hProdBound : MvAtLevel M 13 (∏ c : Bool,
      homogenizeAll (resultantDet (extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) d'
        (Polynomial.derivative (extMinpoly c))) *
      homogenizeAll (resultantDet (extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) d'
        ((Polynomial.derivative (baseMinpoly c)).comp (embeddingPoly c))) *
      homogenizeAll (resultantDet (extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) d' (homogenizerPoly c))) := by
    refine MvAtLevel.mvPolynomial_prod_next_level _ _ ?_ fun c _ => ?_
    · rw [Finset.card_univ, Fintype.card_bool]; exact (by omega : 2 ≤ M).trans (le_towerBound2 M 12)
    · exact (((homogenizeAll_atLevel (resultantNorm_atLevel hM hd' (by norm_num) c
          (extMinpoly_atLevel hM hd' c).derivative2)).mono (by norm_num)).mul
        (homogenizeAll_atLevel (resultantNorm_atLevel hM hd' (by norm_num) c
          ((baseMinpoly_atLevel hM hd₀ c).derivative2.comp
            ((polyOfCoeffs_atLevel hM hd' _).mono (k' := 3) (by norm_num)))))).mul
        ((homogenizeAll_atLevel (resultantNorm_atLevel hM hd' (by norm_num) c
          ((polyOfCoeffs_atLevel hM hd' _).mono (k' := 2) (by norm_num)))).mono (by norm_num))
  exact ((((hX.mono (by norm_num)).mul hProdBound).mul
    ((homogenizeAll_atLevel (resultantNorm_atLevel hM hd' (by norm_num) true
      (variablePoly_atLevel hM hd₀ hd' true (Sum.inl a₀)))).mono (by norm_num))).mul
    ((homogenizeAll_atLevel (resultantNorm_atLevel hM hd' (by norm_num) true
      (PolyAtLevel.aeval hΔ (variablePoly_atLevel hM hd₀ hd' true)))).mono (by norm_num))).mul
    ((homogenizeAll_atLevel (scaleNorm_atLevel hM hd₀ hd')).mono (by norm_num))

end AuxLemmas14

section Final

variable {𝒞 : Cone} {d₀ d' M : ℕ}

private theorem sixteen_le_towerBound_one (hM : 2 ≤ M) : 16 ≤ towerBound7 M 1 := by
  rw [towerBound_succ, towerBound_zero]
  calc 16 ≤ (M + 2) ^ 2 := by nlinarith
    _ ≤ growthBound7 M := pow_le_towerStep   (by omega)

private theorem le_towerBound_two (hM : 2 ≤ M) {x : ℕ} (hx : x ≤ 16 * (M * M)) :
    x ≤ towerBound7 M 2 := by
  refine hx.trans ?_
  rw [towerBound_succ]
  exact mul_le_towerStep (sixteen_le_towerBound_one hM)
    (by rw [towerBound_succ, towerBound_zero]; exact mul_le_towerStep le_rfl le_rfl)

private theorem card_coords_le2 (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M)
    (hθ : Fintype.card 𝒞.θ ≤ M) (hη : Fintype.card 𝒞.η ≤ M) (hΦ : Fintype.card 𝒞.Φ ≤ M) :
    Fintype.card (AtlasAssembly 𝒞 d₀ d') ≤ towerBound7 M 2 := by
  refine le_towerBound_two hM ?_
  simp only [AtlasAssembly, CopyCoord, SharedCoord, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_unit, Fintype.card_fin]
  nlinarith [Nat.mul_le_mul hθ hd₀, Nat.mul_le_mul hη hd', Nat.mul_le_mul hΦ hd']

private theorem card_copyEquations_le (hM : 2 ≤ M) (hd' : d' ≤ M)
    (hθ : Fintype.card 𝒞.θ ≤ M) (hη : Fintype.card 𝒞.η ≤ M)
    {polys4 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)} (hCardLe66 : polys4.card ≤ M) :
    Fintype.card (GeneratorEquationIndex 𝒞 d' polys4) ≤ towerBound7 M 2 := by
  refine le_towerBound_two hM ?_
  simp only [GeneratorEquationIndex, ReducedEquationIndex, SharedEquationIndex, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe]
  nlinarith [Nat.mul_le_mul hCardLe66 hd', Nat.mul_le_mul hθ hd', Nat.mul_le_mul hη hd']

def equationSizeBound (N a a' : ℕ) : ℕ := towerBound7 (N + a + a' + 2) 20

private theorem equationSizeBound_computable :
    Computable (fun x : ℕ × ℕ × ℕ => equationSizeBound x.1 x.2.1 x.2.2) :=
  ((towerStep_iterate_primrec 20).comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)) (Primrec.const 2))).to_comp

theorem equationSizeBound_spec : GeneratorEquationsBoundedBy equationSizeBound := by
  intro 𝒞 N d₀ d' g e a a' a₀ α polys4 hCardLe66 hGenerators6 hθ hη hΦ hk₁ hwt hW hWeightSpec hBaseBound hd₀ hd' hg he
  set M := N + a + a' + 2 with hMDef
  have hM : 2 ≤ M := by omega
  have hN : N ≤ M := by omega
  have hτ : Fintype.card (𝒞.θ ⊕ 𝒞.η) ≤ 2 * M := by rw [Fintype.card_sum]; omega
  have hGens : ∀ G ∈ polys4, MvAtLevel M 4 G := fun G hG =>
    (atLevel_three_of_bounds hM hN hτ (hGenerators6 G hG).1 (hGenerators6 G hG).2).mono (by norm_num)
  have hW' : ∀ f, MvAtLevel M 4 (𝒞.W f) := fun f =>
    (atLevel_three_of_bounds hM hN hτ (hW f).1 (hW f).2).mono (by norm_num)
  have hΔ : MvAtLevel M 4 (𝒞.Δ α) := (atLevel_three_of_bounds hM hN hτ hWeightSpec hBaseBound).mono (by norm_num)
  have hLeM : ∀ v, 𝒞.lossWeight v ≤ M := by
    intro v; rcases v with _ | y
    · change 1 ≤ M; omega
    · exact (hwt y).trans hN
  have hU := (nondegeneracyPoly_atLevel (d₀ := d₀) (d' := d') hM (hd₀.trans hN) (hd'.trans hN) a₀ α hΔ).mono
    (k' := 20) (by norm_num)
  refine ⟨⟨(card_coords_le2 hM (hd₀.trans hN) (hd'.trans hN) (hθ.trans hN) (hη.trans hN)
    (hΦ.trans hN)).trans (towerBound_mono3 M (by norm_num)),
    (card_copyEquations_le hM (hd'.trans hN) (hθ.trans hN) (hη.trans hN)
      (hCardLe66.trans hN)).trans (towerBound_mono3 M (by norm_num)), fun j => ?_⟩,
    hU.total_degree_and_abs_coeff_le.1, hU.total_degree_and_abs_coeff_le.2⟩
  rcases j with ⟨c, i⟩ | i | i
  · exact ((homogenizeAll_atLevel (copyEquation_atLevel hM (hd₀.trans hN) (hd'.trans hN) (hg.trans hN)
      (hΦ.trans hN) hGens hW' c i)).mono (by norm_num)).total_degree_and_abs_coeff_le
  · exact ((homogenizeAll_atLevel (sharedEquation_atLevel hM (hd₀.trans hN) (hd'.trans hN) hLeM i)).mono
      (by norm_num)).total_degree_and_abs_coeff_le
  · exact ((stageEquation_atLevel hM (hd₀.trans hN) (hd'.trans hN) (hg.trans hN) (he.trans hN)
      (by omega) (by omega) (hk₁.trans hN) i).mono (by norm_num)).total_degree_and_abs_coeff_le

end Final

theorem computable_equation_bound : ComputableGeneratorEquationBounds :=
  ⟨equationSizeBound, equationSizeBound_computable, equationSizeBound_spec⟩

end ArithmeticCore.AbelianHeights2
