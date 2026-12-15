/- Reading edition
Defines small uniformizers and the relation of transport matrices between homomorphisms
close in valuation, then proves reflexivity, symmetry, transitivity, uniqueness and
invertibility using adic completeness for primes above three.
-/

import P.PureShimura.A.AdicTransportBasicLemmas
import P.PureShimura.A.AlgebraicGeneratorAndUniformReduction
import P.PureShimura.C.ChevalleyGroupBruhatDecomposition

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.Witness
open Matrix TriBits IsLocalRing
open Transfer4 (WeightedLieData)
section
variable {n l : ℕ} {H : WeightedLieData n l}
variable (H) in
structure hgLe2 (c : ℕ) : Prop where
  two : ∀ {R : Type} [CommRing R], IsUnit (c.factorial : R) → IsUnit (2 : R)
  aut : ∀ {R : Type} [CommRing R] {Λ} {g : SquareMatrix n R}, IsUnit (c.factorial : R) → g ∈ FiniteGrowthAlgebra.G H Λ ⊤ → isLatticeAutomorphism H Λ g ∧ g⁻¹ ∈ FiniteGrowthAlgebra.G H Λ ⊤
  controlled_approx_of_same_point : ∀ {R : Type} [CommRing R] [IsLocalRing R] {Λ} {g : SquareMatrix n R}, IsUnit (c.factorial : R) → isLatticeAutomorphism H Λ g →
    FiniteGrowthAlgebra.EntrywiseCongrMod (maximalIdeal R) g 1 → g ∈ FiniteGrowthAlgebra.G H Λ ⊤
  desc : ∀ {R S : Type} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S] (τ : R →+* S) {g : SquareMatrix n R},
    IsUnit (c.factorial : R) → isLatticeAutomorphism H ⊤ g → g.map τ ∈ FiniteGrowthAlgebra.G H ⊤ ⊤ → g ∈ FiniteGrowthAlgebra.G H ⊤ ⊤
theorem exists_constant2 (idealUnit : FiniteGrowthAlgebra.domainAutomorphismProperties) (σ : FiniteGrowthAlgebra.Std H) : ∃ c, hgLe2 H c := by
  obtain ⟨c, -, h⟩ := σ.std_properties
  obtain ⟨c', -, h'⟩ := idealUnit n l H σ
  obtain ⟨𝒟, -, h'⟩ := h' ⊤
  replace h := h (c + c') (by omega)
  have hFactorialUnit : ∀ {R : Type} [CommRing R], IsUnit ((c + c').factorial : R) → IsUnit (c'.factorial : R) := fun u =>
    isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial (by omega))) u
  have ok : ∀ {R : Type} [CommRing R], IsUnit ((c + c').factorial : R) → FiniteGrowthAlgebra.withinBounds c' (⊤ : Subring R) := fun u =>
    (hFactorialUnit u).exists_left_inv.imp fun _ b => ⟨trivial, b⟩
  have a1 : ∀ {R : Type} [CommRing R] {Λ} {g : SquareMatrix n R}, IsUnit ((c + c').factorial : R) → g ∈ FiniteGrowthAlgebra.G H Λ ⊤ →
      isLatticeAutomorphism H Λ g ∧ g⁻¹ ∈ FiniteGrowthAlgebra.G H Λ ⊤ := fun u m => ⟨⟨(h _ u).1.mem_lieAut_of_mem_G m, fun i j z => by_contra fun k => z (FiniteGrowthAlgebra.SecondAuxIndex.mem_weightSpace_of_mem m i j k)⟩,
    ((h _ u).1.G_le_units m).elim fun _ k => inv_eq_right_inv k.2.1 ▸ k.1⟩
  refine ⟨c + c', fun u => (h _ u).1.two, a1, fun {R _ _ Λ g} u a m => (h _ u).1.lift (h _ u).2 (residue R) residue_surjective a.1.2
    (mul_nonsing_inv _ (bounded_det2 a)) (fun i j k => by_contra fun z => k (a.2 i j z)) (fun i j k => by_contra fun z => k ((nonsing_inv a).2 i j z))
    (Set.mem_of_eq_of_mem ((Matrix.ext fun i j => Ideal.Quotient.eq.2 (m i j)).trans (map_one (residue R).mapMatrix)) (one_mem _)),
    fun {R S _ _ _ _} τ g u a m => ?_⟩
  have u' : IsUnit ((c + c').factorial : S) := map_natCast τ _ ▸ u.map τ
  have t := (h _ u).1.two
  have q := h' R (ok u)
  have q' := (h' S (ok u') _).1 (map_ringHom2 a τ).1
  rw [FiniteGrowthAlgebra.K_eq_G_top (h _ u').1.two] at q'
  rw [FiniteGrowthAlgebra.K_eq_G_top t] at q
  obtain ⟨δ, ⟨d1, k, hDeltaIndexCond, hDeltaIndexBound⟩, -⟩ := (q g).1 a.1
  obtain ⟨δ', ⟨d2, k', hFirstProp, hSecondProp⟩, -⟩ := (q 1).1 (isLatticeAutomorphism_one (Λ := ⊤)).1
  have mp : ∀ {δ : SquareMatrix n ℤ} {g k : SquareMatrix n R}, (c'.factorial : R) • g = δ.map Int.cast * k →
      (c'.factorial : S) • τ.mapMatrix g = δ.map Int.cast * τ.mapMatrix k := fun e => by
    have := congrArg τ.mapMatrix e
    rw [map_mul, Nat.cast_smul_eq_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul S] at this
    exact this.trans (congrArg (· * _) (Matrix.ext fun _ _ => map_intCast τ _))
  obtain rfl := q'.unique ⟨d1, _, FiniteGrowthAlgebra.map_mem_group τ t hDeltaIndexCond, mp hDeltaIndexBound⟩ ⟨d2, _, mul_mem (FiniteGrowthAlgebra.map_mem_group τ t hFirstProp) m, by
    rw [← mul_assoc, ← mp hSecondProp, map_one, smul_mul_assoc, one_mul]⟩
  rw [show g = k'⁻¹ * k from smul_left_cancel_of_isRegular (hFactorialUnit u).isRegular (by
    rw [hDeltaIndexBound, ← one_mul (k'⁻¹ * k), ← smul_mul_assoc, hSecondProp, mul_assoc, mul_nonsing_inv_cancel_left _ _ (bounded_det2 (a1 u hFirstProp).1)])]
  exact mul_mem (a1 u hFirstProp).2 hDeltaIndexCond
theorem isUnit_factorial_of_lt_prime3 {A : Type} [CommRing A] {p c : ℕ} (hp : p.Prime) (l : c < p) (h : TorsionApproximation p A) : IsUnit (c.factorial : A) := by
  obtain ⟨s, t, st⟩ := (Nat.isCoprime_iff_coprime.2 (hp.coprime_factorial_of_lt l)).intCast (R := A)
  rw [Int.cast_natCast, Int.cast_natCast] at st
  exact isUnit_of_mul_isUnit_right (isUnit_of_sub_one_mem h.2 (z := t * _) (by
    rw [← st, sub_add_cancel_right]; exact neg_mem (Ideal.mul_mem_left _ s (Ideal.mem_span_singleton_self _))))
end

variable {p m m' : ℕ} {e : Loc p} {Λ : FiniteGrowthAlgebra.AuxVar2 e.l} {R R' : Type} [CommRing R] [CommRing R'] {a : LocalAlgebraicChart e.s.N m R} {b : LocalAlgebraicChart e.s.N m' R'}
  {x x' x'' : R →+* e.w.V} {Y Y' : SquareMatrix e.s.N e.w.V} {π s t : e.w.V} {I : Ideal e.w.V} {η : R' →+* R} {Γ : SquareMatrix e.s.N R}
theorem valuation_le_one4 (s : e.w.V) : e.v.ν s ≤ 1 := (e.hMemIff14 _).1 s.2
theorem dvd_iff_valuation_le4 : s ∣ t ↔ e.v.ν t ≤ e.v.ν s := ⟨fun ⟨u, h⟩ => h ▸ (map_mul e.v.ν s.1 u).trans_le
  (mul_le_of_le_one_right (e.v.ν.nonneg _) (valuation_le_one4 u)), fun h => by
    obtain z | z := eq_or_ne s.1 0
    · rw [z, map_zero, e.v.ν.nonpos_iff] at h
      exact (show t = 0 from Subtype.ext h) ▸ dvd_zero s
    · exact ⟨⟨t / s, (e.hMemIff14 _).2 (map_div₀ e.v.ν _ _ ▸ div_le_one_of_le₀ h (e.v.ν.nonneg _))⟩,
        Subtype.ext (mul_div_cancel₀ _ z).symm⟩⟩
theorem exists_pow_mul_mem6 (h : e.v.ν s < 1) (z : t ≠ 0) : ∃ k, Ideal.span {s} ^ k ≤ Ideal.span {t} :=
  (exists_pow_lt_of_lt_one (e.v.ν.pos fun u => z (Subtype.ext u)) h).imp fun k u => by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton, dvd_iff_valuation_le4]
    exact (map_pow e.v.ν s.1 k).trans_le u.le
theorem hMax2 {ι : Type} [Finite ι] (s : e.w.V) (f : ι → e.w.V) : ∃ π, (π = s ∨ ∃ i, π = f i) ∧ π ∣ s ∧ ∀ i, π ∣ f i := by
  obtain ⟨o, h⟩ := Finite.exists_max fun o : Option ι => e.v.ν (o.elim s f : e.w.V)
  exact ⟨o.elim s f, o.casesOn (.inl rfl) fun i => .inr ⟨i, rfl⟩, dvd_iff_valuation_le4.2 (h none), fun i => dvd_iff_valuation_le4.2 (h (some i))⟩
include e in
theorem weight_polynomial_matrix_bound : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast e.v.hp.1.one_lt)
theorem valuation_p2 : e.v.ν (p : e.w.V) = (p : ℝ)⁻¹ := e.v.hp.2
theorem projection_zero_of_neg_eigenvector : (p : e.w.V) ≠ 0 := fun h => e.v.hp.1.ne_zero (by exact_mod_cast h)
variable (e) in
def Condition (π : e.w.V) : Prop := e.v.ν π.1 ^ (p - 1) < (p : ℝ)⁻¹
theorem Condition.lowerTail (h : Condition e π) : e.v.ν π < 1 := not_le.1 fun u => (h.trans (weight_polynomial_matrix_bound (e := e))).not_ge (one_le_pow₀ u)
theorem isSmall_prime_of_three_lt (h3 : 3 < p) : Condition e p := by
  rw [Condition, valuation_p2]
  exact pow_lt_self_of_lt_one₀ (by positivity) (weight_polynomial_matrix_bound (e := e)) (by omega)
variable (e) in
def EncodedState (π : e.w.V) (I : Ideal e.w.V) : Prop := Condition e π ∧ isChartPlace p I π ∧ ∃ k, I ^ k ≤ Ideal.span {π}
variable (e a) in
def T (x x' : R →+* e.w.V) (Y : SquareMatrix e.s.N e.w.V) : Prop := ∃ π, Condition e π ∧ IsPrimrecBoundedIndex e.H a (Ideal.span {π}) x x' Y
theorem EncodedState.down2 (h : EncodedState e π I) (m : AsympMonotone (Ideal.span {π}) x x') (y : IsPrimrecBoundedIndex e.H a I x x' Y) : T e a x x' Y :=
  ⟨π, h.1, transport_mono_of_ideal_pow_le y m h.2.2.choose_spec⟩
theorem EncodedState.up (h : EncodedState e π I) (d : π ∣ s) (y : IsPrimrecBoundedIndex e.H a (Ideal.span {s}) x x' Y) : AsympMonotone (Ideal.span {π}) x x' ∧ IsPrimrecBoundedIndex e.H a I x x' Y :=
  have l := Ideal.span_singleton_le_span_singleton.2 d
  have l' := l.trans ((Ideal.span_singleton_le_iff_mem I).2 h.2.1.2.2.2.2.1)
  ⟨fun f => l (y.1 f), transport_mono_of_ideal_pow_le y (fun f => l' (y.1 f)) ((pow_one _).trans_le l')⟩
theorem valuation_sub_lt_one_of_congr (h : e.v.ν π < 1) (m : AsympMonotone (Ideal.span {π}) x x') (f : R) : e.v.ν (x' f - x f).1 < 1 :=
  (dvd_iff_valuation_le4.1 (Ideal.mem_span_singleton.1 (m f))).trans_lt h
theorem T.lowerTail (h : T e a x x' Y) (f : R) : e.v.ν (x' f - x f).1 < 1 := h.elim fun _ k => valuation_sub_lt_one_of_congr k.1.lowerTail k.2.1 f
variable (e a b η Γ) in
def idealNorm : Prop := ∀ (A : Type) [CommRing A] I (π : A) x x' Y Y', isChartPlace p I π → AsympMonotone (Ideal.span {π}) x x' → IsPrimrecBoundedIndex e.H a I x x' Y →
  IsPrimrecBoundedIndex e.H b I (x.comp η) (x'.comp η) Y' → Y' * Γ.map x = Γ.map x' * Y
variable (p η) in
def LiftingProperty : Prop := ∀ (A : Type) [CommRing A] I (π : A) (x : R →+* A) y, isChartPlace p I π → AsympMonotone (Ideal.span {π}) (x.comp η) y →
  ∃ x', AsympMonotone (Ideal.span {π}) x x' ∧ x'.comp η = y

variable (v : TorsionApproximation p e.w.V)
include v
theorem torsion_bound_of_projection_inputs (h : e.v.ν π < 1) (d : π ∣ p) : IsAdicComplete (Ideal.span {π}) e.w.V :=
  isAdicComplete_of_pow_le v.2 (Ideal.span_singleton_le_span_singleton.2 d) (exists_pow_mul_mem6 h projection_zero_of_neg_eigenvector).choose_spec
theorem exists_common_divisor (h3 : 3 < p) {ι : Type} [Finite ι] {f : ι → e.w.V} (h : ∀ i, Condition e (f i)) :
    ∃ π I, EncodedState e π I ∧ (π = p ∨ ∃ i, π = f i) ∧ ∀ i, π ∣ f i := by
  obtain ⟨π, c, d, d'⟩ := hMax2 p f
  have hPiCondition : Condition e π := c.elim (· ▸ isSmall_prime_of_three_lt h3) fun ⟨i, u⟩ => u ▸ h i
  have z : π ≠ 0 := ne_zero_of_dvd_ne_zero projection_zero_of_neg_eigenvector d
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ) (show 0 < p - 1 by omega)
  have l1 : e.v.ν l ^ (p - 1) = (p : ℝ)⁻¹ := by rw [← map_pow, hl, e.v.hp.2]
  lift l to e.w.V using (e.hMemIff14 l).2 (not_lt.1 fun u => (l1.trans_lt (weight_polynomial_matrix_bound (e := e))).not_ge (one_le_pow₀ u.le))
  replace hl : l ^ (p - 1) = p := Subtype.ext hl
  have hValPiLtValL : e.v.ν π < e.v.ν l := lt_of_pow_lt_pow_left₀ _ (e.v.ν.nonneg _) (hPiCondition.trans_eq l1.symm)
  obtain ⟨w, rfl⟩ := dvd_iff_valuation_le4.2 hValPiLtValL.le
  have hValWLtOne : e.v.ν w < 1 := lt_of_mul_lt_mul_left (((map_mul e.v.ν l.1 w).symm.trans_lt hValPiLtValL).trans_eq (mul_one _).symm) (e.v.ν.nonneg _)
  have hWDvd := (dvd_mul_left w l).trans d
  exact ⟨_, _, ⟨hPiCondition, dividedPowerCond_of_pow_factor e.v.hp.1 v.1 (.of_ne_zero z) (torsion_bound_of_projection_inputs v hValWLtOne hWDvd) (Ideal.mem_span_singleton.2 hWDvd)
    (Ideal.mem_span_singleton.2 (dvd_mul_left w l)) fun j u q => ⟨l ^ (j - (p - 1) * u) * w ^ j, Ideal.pow_le_pow_right (by omega)
      (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self w) j)), by
        rw [← hl, ← pow_mul, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' q, mul_pow]⟩, exists_pow_mul_mem6 hValWLtOne z⟩, c, d'⟩
variable (K : KeyAssumptions p e.H e.μ Λ)
include K
theorem T.exists_common_uniformizer {y y' : R' →+* e.w.V} (h : T e a x x' Y) (k : T e b y y' Y') : ∃ π I, EncodedState e π I ∧
    (AsympMonotone (Ideal.span {π}) x x' ∧ IsPrimrecBoundedIndex e.H a I x x' Y) ∧ AsympMonotone (Ideal.span {π}) y y' ∧ IsPrimrecBoundedIndex e.H b I y y' Y' := by
  obtain ⟨s, s1, s2⟩ := h
  obtain ⟨t, t1, t2⟩ := k
  obtain ⟨π, I, u, -, d⟩ := exists_common_divisor v K.hp.2 (f := fun i => cond i s t) (Bool.forall_bool.2 ⟨t1, s1⟩)
  exact ⟨π, I, u, u.up (d true) s2, u.up (d false) t2⟩
theorem T.dropUnit (o : b.withinBounds p e.H e.μ Λ) (N : idealNorm e a b η Γ) (h : T e a x x' Y) :
    ∃ Y', T e b (x.comp η) (x'.comp η) Y' ∧ Y' * Γ.map x = Γ.map x' * Y := by
  obtain ⟨π, I, u, ⟨m, y⟩, -⟩ := h.exists_common_uniformizer v K h
  obtain ⟨Y', y', -⟩ := (K.ty _ _ b o _ I π (x.comp η) (x'.comp η) u.2.1 fun f => m (η f)).1
  exact ⟨Y', u.down2 (fun f => m (η f)) y', N _ I π x x' Y Y' u.2.1 m y y'⟩
variable (o : a.withinBounds p e.H e.μ Λ)
include o
theorem T.up (N : idealNorm e a b η Γ) (U : LiftingProperty p η) {y} (h : T e b y (x.comp η) Y') :
    ∃ x' Y, x'.comp η = y ∧ T e a x' x Y ∧ Y' * Γ.map x' = Γ.map x * Y := by
  obtain ⟨π, I, u, ⟨m, y'⟩, -⟩ := h.exists_common_uniformizer v K h
  obtain ⟨x', m', rfl⟩ := U _ I π x y u.2.1 (congMod_symm m)
  obtain ⟨Y, y, -⟩ := (K.ty _ _ a o _ I π _ _ u.2.1 (congMod_symm m')).1
  exact ⟨x', Y, rfl, u.down2 (congMod_symm m') y, N _ I π _ _ Y Y' u.2.1 (congMod_symm m') y y'⟩
theorem T.refl2 (x : R →+* e.w.V) : T e a x x 1 := ⟨p, isSmall_prime_of_three_lt K.hp.2, K.one2 o (dividedPowerCond_span_prime K.hp.1 K.hp.2 v) x⟩
theorem T.isAut_unipotent_real (h : T e a x x' Y) : isLatticeAutomorphism e.H Λ Y ∧ FiniteGrowthAlgebra.EntrywiseCongrMod (maximalIdeal _) Y 1 := by
  obtain ⟨π, I, u, ⟨m, y⟩, -⟩ := h.exists_common_uniformizer v K h
  obtain ⟨c, d, -⟩ := (K.ty _ _ a o _ I π _ _ u.2.1 m).2 Y y
  exact ⟨c, fun i j => (e.w.V.valuation_lt_one_iff _).2 (e.lowerTail.2 ((dvd_iff_valuation_le4.1 (Ideal.mem_span_singleton.1 (d i j))).trans_lt u.1.lowerTail))⟩
theorem T.model_hom_ext_of_projection (h : T e a x x' Y) (k : T e a x x' Y') : Y = Y' :=
  let ⟨π, I, u, ⟨m, y⟩, _, y'⟩ := h.exists_common_uniformizer v K k
  (K.ty _ _ a o _ I π _ _ u.2.1 m).1.unique y y'
theorem T.trans (h : T e a x x' Y) (k : T e a x' x'' Y') : T e a x x'' (Y' * Y) :=
  let ⟨π, I, u, ⟨m, y⟩, m', y'⟩ := h.exists_common_uniformizer v K k
  u.down2 (congMod_trans m m') (((K.ty _ _ a o _ I π _ _ u.2.1 m).2 Y y).2.2.2 _ _ m' y')
theorem T.symm (h : T e a x x' Y) : T e a x' x Y⁻¹ := by
  obtain ⟨π, I, u, ⟨m, -⟩, -⟩ := h.exists_common_uniformizer v K h
  obtain ⟨Z, z, -⟩ := (K.ty _ _ a o _ I π _ _ u.2.1 (congMod_symm m)).1
  have z := u.down2 (congMod_symm m) z
  rwa [inv_eq_left_inv ((h.trans v K o z).model_hom_ext_of_projection v K o (.refl2 v K o x))]
theorem T.torsion_card_eq_of_base_change (h : T e a x x' Y) (f : isWeightTriangular e.H e.μ Y) : x = x' ∧ Y = 1 := by
  obtain ⟨π, I, u, ⟨m, y⟩, -⟩ := h.exists_common_uniformizer v K h
  obtain rfl := K.torsion_card_eq_of_base_change o u.2.1 m y f
  exact ⟨rfl, h.model_hom_ext_of_projection v K o (.refl2 v K o x)⟩
theorem T.hgZero2 (x : R →+* e.w.V) {Z : Vec2 e.s.N ℂ} (z : ActiveKeysBounded e.H e.μ Λ Z) (h : ∀ i, e.v.ν (Z i) ^ (p - 1) < (p : ℝ)⁻¹) :
    ∃ x' Y π I, EncodedState e π I ∧ (π = p ∨ ∃ i, π.1 = Z i) ∧ AsympMonotone (Ideal.span {π}) x x' ∧ T e a x x' Y ∧
      isWeightTriangular e.H e.μ (Y.map e.w.V.subtype * ex e.H Z) := by
  obtain ⟨π, I, u, c, d⟩ := exists_common_divisor v K.hp.2 (f := fun i => ⟨Z i, (e.hMemIff14 _).2 (not_lt.1 fun u =>
    ((h i).trans (weight_polynomial_matrix_bound (e := e))).not_ge (one_le_pow₀ u.le))⟩) h
  choose W hW using d
  obtain rfl : Z = e.w.V.subtype ∘ (π • W) := funext fun i => congrArg Subtype.val (hW i)
  obtain ⟨x', ⟨m, Y, y, f⟩, -⟩ := (K.hgZero2 _ _ a o _ I π x u.2.1).1 W fun i n => z i fun k =>
    mul_ne_zero u.2.1.2.1.ne_zero n (Subtype.ext k)
  have := isWeightTriangular_map f e.w.V.subtype
  rw [Matrix.map_mul, (K.hRelation3 _ _ v.2 (Ideal.mem_span_singleton_self _)).map_ex] at this
  exact ⟨x', Y, π, I, u, c.imp_right (·.imp fun _ => congrArg Subtype.val), m, u.down2 m y, this⟩
theorem inj {b : LocalAlgebraicChart e.s.N m R'} (o' : b.withinBounds p e.H e.μ Λ) (U : LiftingProperty p η) (h : e.v.ν π < 1) (d : π ∣ p) (c : AsympMonotone (Ideal.span {π}) x x')
    (z : x.comp η = x'.comp η) : x = x' := by
  have mp := Ideal.mem_span_singleton_self (p : e.w.V)
  obtain ⟨J, hJEntry⟩ : ∃ J : SquareMatrix m e.w.V, ∀ j i, J j i = x (a.d i (η (b.t j))) := ⟨of _, fun _ _ => rfl⟩
  have : ∀ k, ∃ w, ∀ j, (p : e.w.V) ∣ (J *ᵥ w) j - (1 : SquareMatrix m e.w.V) j k := fun k => by
    obtain ⟨y, ⟨hYCondition, y2⟩, -⟩ := o'.intervalProjection2 _ _ v.2 mp (x.comp η) (fun j => x.comp η (b.t j) + p * (1 : SquareMatrix m e.w.V) j k) fun j => by
      rw [add_sub_cancel_left]; exact Ideal.mul_mem_right _ _ mp
    obtain ⟨u, u1, rfl⟩ := U _ _ _ x y (dividedPowerCond_span_prime K.hp.1 K.hp.2 v) hYCondition
    have q := fun i => Ideal.mem_span_singleton.1 (u1 (a.t i))
    have := sq_dvd_taylor o mp u1 (Ideal.span_singleton_pow _ 2).le q
    choose w hw using q
    refine ⟨w, fun j => dvd_sub_comm.1 ((mul_dvd_mul_iff_left projection_zero_of_neg_eigenvector).1 ?_)⟩
    convert sq (p : e.w.V) ▸ this (η (b.t j)) using 1
    rw [show u (η (b.t j)) = _ from y2 j, RingHom.comp_apply, add_sub_add_left_eq_sub, mul_sub]
    simp only [hw, ← hJEntry, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
  choose w hw using this
  have u : IsUnit J.det := isUnit_of_mul_isUnit_left (det_mul J (of w)ᵀ ▸ isUnit_of_sub_one_mem v.2 (z := (J * (of w)ᵀ).det) (Ideal.Quotient.eq.1 (by
    rw [RingHom.map_det, show (Ideal.Quotient.mk _).mapMatrix (J * (of w)ᵀ) = (Ideal.Quotient.mk _).mapMatrix 1 from
      Matrix.ext fun j k => Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (hw k j)), map_one, det_one, map_one])))
  have m' := Ideal.mem_span_singleton.2 d
  obtain ⟨s, s1, -, s2⟩ := hMax2 0 fun i => x' (a.t i) - x (a.t i)
  obtain rfl | s0 := eq_or_ne s 0
  · exact (o.intervalProjection2 _ _ (torsion_bound_of_projection_inputs v h d) m' x (fun i => x (a.t i)) fun i => congMod_refl x _).unique ⟨congMod_refl x, fun _ => rfl⟩
      ⟨c, fun i => sub_eq_zero.1 (zero_dvd_iff.1 (s2 i))⟩
  obtain ⟨i, hi⟩ := s1.resolve_left s0
  have q : ∀ j, s ^ 2 ∣ (J *ᵥ fun i => x' (a.t i) - x (a.t i)) j := fun j => by
    have := sq_dvd_taylor o m' c (exists_pow_mul_mem6 h (pow_ne_zero 2 s0)).choose_spec s2 (η (b.t j))
    rw [show x' (η (b.t j)) = x (η (b.t j)) from (DFunLike.congr_fun z _).symm, sub_add_cancel_left, dvd_neg] at this
    simpa only [mulVec, dotProduct, hJEntry] using this
  have : s ^ 2 ∣ (J⁻¹ *ᵥ J *ᵥ fun i => x' (a.t i) - x (a.t i)) i := by
    rw [mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => (q j).mul_left _
  rw [mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec, ← hi, sq] at this
  have := dvd_iff_valuation_le4.1 ((mul_dvd_mul_iff_left s0).1 (this.trans (mul_one s).symm.dvd))
  exact ((hi ▸ valuation_sub_lt_one_of_congr h c _ :).not_ge ((map_one e.v.ν).ge.trans this)).elim

end PureShimura2.LatticeModel.Witness
