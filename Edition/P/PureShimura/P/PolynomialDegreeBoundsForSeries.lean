/- Reading edition
Embeds polynomials into one-variable power series and develops a degree-bound predicate
closed under sums, products, determinants, adjugates, and Frobenius iterates, with
unit-matrix maps and principal-submatrix invertibility.
-/

import Mathlib

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.Reduction25
open Matrix

section RingLemmas2
variable {W : Type} [CommRing W]
open Polynomial
def polynomialToPowerSeries (W : Type) [CommRing W] : W[X] →+* MvPowerSeries (Fin 1) W := eval₂RingHom MvPowerSeries.C (MvPowerSeries.X 0)
theorem poly_to_series_C (a : W) : polynomialToPowerSeries W (C a) = MvPowerSeries.C a := eval₂_C _ _
theorem poly_to_series_X : polynomialToPowerSeries W X = MvPowerSeries.X 0 := eval₂_X _ _
theorem eq_single_zero_apply (s : Fin 1 →₀ ℕ) : s = Finsupp.single 0 (s 0) := Finsupp.ext fun i => by rw [Subsingleton.elim i 0, Finsupp.single_eq_same]
theorem coeff_poly_to_series (q : W[X]) (s : Fin 1 →₀ ℕ) : MvPowerSeries.coeff s (polynomialToPowerSeries W q) = q.coeff (s 0) := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, ha, hb, coeff_add]
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, poly_to_series_C, poly_to_series_X, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X_pow, coeff_C_mul,
      coeff_X_pow]
    congr 2
    exact propext ⟨fun e => by rw [e, Finsupp.single_eq_same], fun e => e ▸ eq_single_zero_apply s⟩
theorem constant_coeff_poly_to_series : MvPowerSeries.constantCoeff.comp (polynomialToPowerSeries W) = evalRingHom 0 := Polynomial.ringHom_ext (by simp [poly_to_series_C]) (by simp [poly_to_series_X])
def hOrderAux (p : ℕ) (σ : W →+* W) : W[X] →+* W[X] := eval₂RingHom (C.comp σ) (X ^ p)
theorem frob_poly_natDegree_le (p : ℕ) (σ : W →+* W) (q : W[X]) : (hOrderAux p σ q).natDegree ≤ q.natDegree * p := by
  rw [show hOrderAux p σ = (expand W p : W[X] →+* W[X]).comp (mapRingHom σ) from Polynomial.ringHom_ext (by simp [hOrderAux]) (by simp [hOrderAux])]
  exact (natDegree_expand p _).trans_le (Nat.mul_le_mul_right _ natDegree_map_le)
theorem evalRingHom_one_comp (p : ℕ) (σ : W →+* W) : (evalRingHom 1).comp (hOrderAux p σ) = σ.comp (evalRingHom 1) :=
  Polynomial.ringHom_ext (by simp [hOrderAux]) (by simp [hOrderAux])
theorem frobenius_comp_poly_to_series {p : ℕ} {σ : W →+* W} {φ : MvPowerSeries (Fin 1) W →+* MvPowerSeries (Fin 1) W}
    (x : ∀ i, φ (.X i) = .X i ^ p) (c : ∀ a, φ (.C a) = .C (σ a)) : φ.comp (polynomialToPowerSeries W) = (polynomialToPowerSeries W).comp (hOrderAux p σ) :=
  Polynomial.ringHom_ext (by simp [hOrderAux, poly_to_series_C, c]) (by simp [hOrderAux, poly_to_series_X, x])
theorem C_dvd_iff_forall_coeff_dvd {a : W} {f : MvPowerSeries (Fin 1) W} : .C a ∣ f ↔ ∀ j, a ∣ MvPowerSeries.coeff (Finsupp.single 0 j) f := by
  refine ⟨fun ⟨g, e⟩ j => ⟨_, by rw [e, MvPowerSeries.coeff_C_mul]⟩, fun h => ?_⟩
  choose g e using h
  exact ⟨fun s => g (s 0), MvPowerSeries.ext fun s => ((congrArg (MvPowerSeries.coeff · f) (eq_single_zero_apply s)).trans (e _)).trans
    (MvPowerSeries.coeff_C_mul s (fun s => g (s 0)) a).symm⟩
theorem dvd_eval_one_of_C_dvd {a : W} {q : W[X]} (h : .C a ∣ polynomialToPowerSeries W q) : a ∣ q.eval 1 := by
  obtain ⟨g, rfl⟩ := (C_dvd_iff_dvd_coeff a q).2 fun j => by simpa [coeff_poly_to_series] using C_dvd_iff_forall_coeff_dvd.1 h j
  simp
def IsPolynomialOfDegreeLE2 (d : ℕ) (f : MvPowerSeries (Fin 1) W) : Prop := ∃ q : W[X], q.natDegree ≤ d ∧ polynomialToPowerSeries W q = f
variable {d d' : ℕ} {f g : MvPowerSeries (Fin 1) W}
theorem isPolynomialOfDegreeLE_iff_coeff_eq_zero : IsPolynomialOfDegreeLE2 d f ↔ ∀ s : Fin 1 →₀ ℕ, d < s 0 → MvPowerSeries.coeff s f = 0 := by
  refine ⟨fun ⟨q, a, e⟩ s h => by rw [← e, coeff_poly_to_series, coeff_eq_zero_of_natDegree_lt (a.trans_lt h)], fun h =>
    ⟨∑ j ∈ Finset.range (d + 1), monomial j (MvPowerSeries.coeff (Finsupp.single 0 j) f), natDegree_sum_le_of_forall_le _ _ fun j a =>
      (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.1 a)), MvPowerSeries.ext fun s => ?_⟩⟩
  simp only [coeff_poly_to_series, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with a
  · rw [← eq_single_zero_apply]
  · exact (h s (by omega)).symm
theorem IsPolynomialOfDegreeLE2.mono (a : IsPolynomialOfDegreeLE2 d f) (h : d ≤ d') : IsPolynomialOfDegreeLE2 d' f := a.imp fun _ b => ⟨b.1.trans h, b.2⟩
theorem isPolynomialOfDegreeLE_C (a : W) : IsPolynomialOfDegreeLE2 d (.C a : MvPowerSeries (Fin 1) W) := ⟨C a, by simp, poly_to_series_C a⟩
theorem isPolynomialOfDegreeLE_intCast (a : ℤ) : IsPolynomialOfDegreeLE2 d (a : MvPowerSeries (Fin 1) W) := ⟨a, by simp, map_intCast _ a⟩
theorem IsPolynomialOfDegreeLE2.add (a : IsPolynomialOfDegreeLE2 d f) (b : IsPolynomialOfDegreeLE2 d g) : IsPolynomialOfDegreeLE2 d (f + g) :=
  let ⟨q, a, e⟩ := a; let ⟨q', b, e'⟩ := b; ⟨q + q', natDegree_add_le_of_degree_le a b, by rw [map_add, e, e']⟩
theorem IsPolynomialOfDegreeLE2.mul (a : IsPolynomialOfDegreeLE2 d f) (b : IsPolynomialOfDegreeLE2 d' g) : IsPolynomialOfDegreeLE2 (d + d') (f * g) :=
  let ⟨q, a, e⟩ := a; let ⟨q', b, e'⟩ := b; ⟨q * q', natDegree_mul_le_of_le a b, by rw [map_mul, e, e']⟩
theorem isPolynomialOfDegreeLE_sum {ι : Type} (s : Finset ι) {u : ι → MvPowerSeries (Fin 1) W} (h : ∀ i, IsPolynomialOfDegreeLE2 d (u i)) : IsPolynomialOfDegreeLE2 d (∑ i ∈ s, u i) :=
  Finset.sum_induction _ _ (fun _ _ => IsPolynomialOfDegreeLE2.add) (by simpa using isPolynomialOfDegreeLE_intCast 0) fun i _ => h i
theorem extended_degree_prod {ι : Type} (s : Finset ι) {u : ι → MvPowerSeries (Fin 1) W} (h : ∀ i, IsPolynomialOfDegreeLE2 d (u i)) : IsPolynomialOfDegreeLE2 (s.card * d) (∏ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPolynomialOfDegreeLE_intCast 1
  | insert i s a ih => rw [Finset.prod_insert a, Finset.card_insert_of_notMem a, add_comm, add_mul, one_mul]; exact (h i).mul ih
theorem IsPolynomialOfDegreeLE2.survives {p : ℕ} {σ : W →+* W} {φ : MvPowerSeries (Fin 1) W →+* MvPowerSeries (Fin 1) W}
    (e : φ.comp (polynomialToPowerSeries W) = (polynomialToPowerSeries W).comp (hOrderAux p σ)) (a : IsPolynomialOfDegreeLE2 d f) (N : ℕ) : IsPolynomialOfDegreeLE2 (d * p ^ N) ((φ ^ N) f) := by
  induction N with
  | zero => simpa using a
  | succ N ih =>
    obtain ⟨q, b, c⟩ := ih
    exact ⟨hOrderAux p σ q, (frob_poly_natDegree_le p σ q).trans (by rw [pow_succ, ← mul_assoc]; exact Nat.mul_le_mul_right _ b), by
      rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, ← c]; exact (RingHom.congr_fun e q).symm⟩
variable {n : ℕ} {M M' : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin 1) W)}
theorem isPolynomialOfDegreeLE_matrix_mul_apply (a : ∀ i j, IsPolynomialOfDegreeLE2 d (M i j)) (b : ∀ i j, IsPolynomialOfDegreeLE2 d' (M' i j)) (i j) : IsPolynomialOfDegreeLE2 (d + d') ((M * M') i j) :=
  isPolynomialOfDegreeLE_sum Finset.univ fun k => (a i k).mul (b k j)
theorem isPolynomialOfDegreeLE_det (a : ∀ i j, IsPolynomialOfDegreeLE2 d (M i j)) : IsPolynomialOfDegreeLE2 (n * d) M.det := by
  rw [det_apply']
  exact isPolynomialOfDegreeLE_sum _ fun σ => by simpa using (isPolynomialOfDegreeLE_intCast (d := 0) _).mul (extended_degree_prod Finset.univ fun i => a (σ i) i)
theorem extended_degree_adjugate (a : ∀ i j, IsPolynomialOfDegreeLE2 d (M i j)) (i j) : IsPolynomialOfDegreeLE2 (n * d) (M.adjugate i j) := by
  rw [adjugate_apply]
  refine isPolynomialOfDegreeLE_det fun u v => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [by simpa using isPolynomialOfDegreeLE_intCast 1, by simpa using isPolynomialOfDegreeLE_intCast 0, a u v]
theorem extended_degree_poly_iff {q : W[X]} : IsPolynomialOfDegreeLE2 d (polynomialToPowerSeries W q) ↔ q.natDegree ≤ d := ⟨fun h => natDegree_le_iff_coeff_eq_zero.2 fun j a => by
  simpa [coeff_poly_to_series] using isPolynomialOfDegreeLE_iff_coeff_eq_zero.1 h (Finsupp.single 0 j) (by simpa using a), fun h => ⟨q, h, rfl⟩⟩
end RingLemmas2

theorem isUnit_det_submatrix_of_diagonal_projection {k : Type} [Field k] {n : ℕ} (S : Fin n → Prop) [DecidablePred S] {d : Fin n → k} {P g κ κ' : Matrix (Fin n) (Fin n) k}
    (hP : P = diagonal fun i => if S i then 1 else 0) (hg : IsUnit g.det) (h : IsUnit κ.det) (h' : IsUnit κ'.det)
    (z : ∀ i j, κ' i j = 0 → κ i j = 0) (e : P * g * κ = κ' * diagonal d) :
    IsUnit ((P * g).submatrix (fun i : {i // S i} => i.1) fun i => i.1).det := by
  have a : ∀ i, ¬ S i → ∀ j, (κ * diagonal d⁻¹ * κ'⁻¹ : Matrix _ _ k) i j = 0 := fun i s j => (mul_apply ..).trans <| Finset.sum_eq_zero fun c _ => by
    have := congrFun₂ e i c
    rw [mul_assoc, hP, diagonal_mul, ite_eq_right s, zero_mul, mul_diagonal, eq_comm, mul_eq_zero] at this
    rw [mul_diagonal]
    rcases this with t | t
    · rw [z _ _ t, zero_mul, zero_mul]
    · rw [Pi.inv_apply, t, _root_.inv_zero, mul_zero, zero_mul]
  have b : P * g * (κ * diagonal d⁻¹ * κ'⁻¹) * P = P := by
    have : diagonal d * diagonal d⁻¹ * diagonal d = diagonal d := by
      simp only [diagonal_mul_diagonal]; congr; ext i; exact mul_inv_mul_cancel _
    rw [← mul_nonsing_inv_cancel_right (g * κ) (_ * P) (det_mul g κ ▸ hg.mul h), mul_assoc _ P, ← mul_assoc P, ← mul_assoc (P * g),
      ← mul_assoc (P * g), e, mul_assoc _ κ'⁻¹, nonsing_inv_mul_cancel_left _ _ h', mul_assoc κ', mul_assoc κ', this, ← e, mul_assoc P,
      mul_nonsing_inv_cancel_right _ _ (det_mul g κ ▸ hg.mul h)]
  refine isUnit_det_of_right_inverse (B := (κ * diagonal d⁻¹ * κ'⁻¹).submatrix (fun i : {i // S i} => i.1) fun i => i.1) (Matrix.ext fun i j => ?_)
  have c := congrFun₂ b i j
  generalize κ * diagonal d⁻¹ * κ'⁻¹ = M at a c
  generalize P * g = G at c
  rw [hP, mul_diagonal, ite_eq_left j.2, mul_one, mul_apply, ← Fintype.sum_subtype_add_sum_subtype S,
    Finset.sum_eq_zero (f := fun i : {i // ¬ S i} => _) fun b _ => by rw [a _ b.2, mul_zero], add_zero] at c
  refine c.trans ?_
  by_cases q : i = j
  · subst q; simp [i.2]
  · rw [one_apply_ne q, diagonal_apply_ne _ (Subtype.val_injective.ne q)]
theorem unit_det_principal_submatrix {W K : Type} [CommRing W] [IsLocalRing W] [CommRing K] {ι : W →+* K} (hι : Function.Injective ι) (σ : W →+* W) {n : ℕ}
    (S : Fin n → Prop) [DecidablePred S] {u : Fin n → W} {d : Fin n → K} {g κ : Matrix (Fin n) (Fin n) W} (u1 : ∀ i, S i → u i = 1)
    (u0 : ∀ i, ¬ S i → ¬ IsUnit (u i)) (hg : IsUnit g.det) (h : IsUnit κ.det)
    (e : (diagonal u * g * κ).map ι = (κ.map σ).map ι * diagonal d) :
    IsUnit ((diagonal u * g).submatrix (fun i : {i // S i} => i.1) fun i => i.1).det := by
  have h' : IsUnit (κ.map σ).det := σ.map_det κ ▸ h.map σ
  have D : ((κ.map σ)⁻¹ * (diagonal u * g * κ)).IsDiag := fun i j q => hι (by
    rw [← map_apply (f := ι), Matrix.map_mul, e, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ h', Matrix.map_one _ (map_zero ι) (map_one ι),
      one_mul, diagonal_apply_ne _ q, map_zero])
  let ρ := IsLocalRing.residue W
  have E := congrArg (·.map ρ) (mul_nonsing_inv_cancel_left _ (diagonal u * g * κ) h').symm
  rw [← D.diagonal_diag] at E
  simp only [Matrix.map_mul, diagonal_map (map_zero ρ)] at E
  refine isUnit_of_map_unit ρ _ ?_
  rw [RingHom.map_det, RingHom.mapMatrix_apply, ← submatrix_map, Matrix.map_mul, diagonal_map (map_zero ρ)]
  refine isUnit_det_submatrix_of_diagonal_projection S (congrArg _ (funext fun i => ?_)) (ρ.map_det g ▸ hg.map ρ) (ρ.map_det κ ▸ h.map ρ) (ρ.map_det (κ.map σ) ▸ h'.map ρ) (fun i j z => ?_) E
  · split_ifs with s
    · rw [u1 i s, map_one]
    · exact (IsLocalRing.residue_eq_zero_iff _).2 (u0 i s)
  · exact (IsLocalRing.residue_eq_zero_iff _).2 fun t => (IsLocalRing.residue_eq_zero_iff _).1 z (t.map σ)

theorem group_compatibility_of_lifts {G P : Type} [Group G] [Group P] (c : G →* P) (e0 e1 : P →* G) (h0 : ∀ x, e0 (c x) = x) (h1 : ∀ x, e1 (c x) = x)
    (K T : Subgroup G) (L : Subgroup P) (hConstMem4 : ∀ x ∈ K, c x ∈ L) (eL : ∀ x ∈ L, e1 x ∈ K) (σ : G →* G) (hSigmaK : ∀ x, σ x ∈ K ↔ x ∈ K)
    (hSigmaT : ∀ x ∈ T, σ x ∈ T) {μ ν μ' η g g' k₁ k₂ k₀ k j : G} {U V : P} (s : σ μ = μ ∧ σ ν = ν ∧ σ μ' = μ') (cm : μ' * ν = ν * μ')
    (m : g ∈ K ∧ k₁ ∈ K ∧ k₂ ∈ K) (m₀ : k₀ ∈ K ∧ ν⁻¹ * k₀ * ν ∈ K) (mk : k ∈ K ∧ (ν * μ')⁻¹ * k * (ν * μ') ∈ K)
    (hjMem9 : j ∈ K ∧ ν⁻¹ * j * ν ∈ K) (mU : U ∈ L ∧ (c ν)⁻¹ * U * c ν ∈ L) (hVMem8 : V ∈ L ∧ (c (ν * μ'))⁻¹ * V * c (ν * μ') ∈ L)
    (t : ν ∈ T ∧ μ' ∈ T ∧ e1 U ∈ T ∧ e1 V ∈ T) (hEtaDecomp : η = k₁ * ν * k₂) (hEtaConj : η⁻¹ * (g⁻¹ * μ) * σ η = g'⁻¹ * μ)
    (E2 : k₁⁻¹ * (g⁻¹ * μ) * σ k₁ = k₀ * σ k * μ' * σ j) (UniformConstantsImplication : e0 U = (j * k₀)⁻¹) (hEvalV2 : e0 V = k) :
    ∃ α ∈ L, ∃ β ∈ L, ∃ α' ∈ L, ∃ β' ∈ L, e0 α = 1 ∧ e0 β = 1 ∧ α' = (c η)⁻¹ * α * c η ∧ β' = (c (μ * η))⁻¹ * β * c (μ * η) ∧
      (∃ a b, α = c a * U * c b) ∧ (∃ a b, β = c a * V * c b) ∧ (∃ κ ∈ K, ∃ D ∈ T, μ⁻¹ * ((σ (e1 β))⁻¹ * g * e1 α) * κ = σ κ * D) ∧
      ∃ κ ∈ K, ∃ D ∈ T, μ⁻¹ * (g' * e1 α' * (e1 β')⁻¹) * κ = σ κ * D := by
  obtain ⟨s1, s2, hDecomp⟩ := s
  have eg : g = μ * σ k₁ * (k₀ * σ k * μ' * σ j)⁻¹ * k₁⁻¹ := by rw [← E2]; group
  have hgPrimeEq : g' = μ * (η⁻¹ * (g⁻¹ * μ) * σ η)⁻¹ := by rw [hEtaConj]; group
  have y : μ * k₁ * j⁻¹ * μ'⁻¹ ∈ K := (hSigmaK _).1 (by
    convert mul_mem (mul_mem (mul_mem m.1 m.2.1) m₀.1) ((hSigmaK k).2 mk.1) using 1
    simp only [map_mul, map_inv, s1, hDecomp, eg]; group)
  have b' : (c (μ * η))⁻¹ * (c (μ * k₁ * j⁻¹ * μ'⁻¹ * k⁻¹) * V * c (μ * k₁ * j⁻¹ * μ'⁻¹)⁻¹) * c (μ * η) ∈ L := by
    convert mul_mem (mul_mem (hConstMem4 _ (mul_mem (inv_mem (mul_mem hjMem9.2 m.2.2)) (inv_mem mk.2))) hVMem8.2) (hConstMem4 _ (mul_mem hjMem9.2 m.2.2)) using 1
    simp only [← cm, hEtaDecomp, map_mul, map_inv]; group
  have D := mul_mem (mul_mem (inv_mem t.2.1) (inv_mem (hSigmaT _ t.2.2.2))) t.2.2.1
  refine ⟨c (k₁ * k₀) * U * c (j * k₁⁻¹), mul_mem (mul_mem (hConstMem4 _ (mul_mem m.2.1 m₀.1)) mU.1) (hConstMem4 _ (mul_mem hjMem9.1 (inv_mem m.2.1))), _,
    mul_mem (mul_mem (hConstMem4 _ (mul_mem y (inv_mem mk.1))) hVMem8.1) (hConstMem4 _ (inv_mem y)), _, ?_, _, b', ?_, ?_, rfl, rfl, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩,
    ⟨_, mul_mem m.2.1 (inv_mem hjMem9.1), _, D, ?_⟩, _, mul_mem (eL _ b') (inv_mem (mul_mem hjMem9.2 m.2.2)), _,
    mul_mem (mul_mem (inv_mem t.1) D) t.1, ?_⟩
  · convert mul_mem (mul_mem (hConstMem4 _ (mul_mem (inv_mem m.2.2) m₀.2)) mU.2) (hConstMem4 _ (mul_mem hjMem9.2 m.2.2)) using 1
    simp only [hEtaDecomp, map_mul, map_inv]; group
  · simp only [map_mul, map_inv, h0, UniformConstantsImplication]; group
  · simp only [map_mul, map_inv, h0, hEvalV2]; group
  · simp only [map_mul, map_inv, h1, s1, hDecomp, eg]; group
  · simp only [map_mul, map_inv, h1, s1, s2, hDecomp, hgPrimeEq, eg, hEtaDecomp]; group

section Core
open Polynomial
variable {n : ℕ} {R S R' S' : Type} [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
abbrev SquareMatrix5 (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
def unitsMatrixMap (f : R →+* S) : (SquareMatrix5 n R)ˣ →* (SquareMatrix5 n S)ˣ := Units.map f.mapMatrix.toMonoidHom
theorem units_map_coe (f : R →+* S) (x : (SquareMatrix5 n R)ˣ) : (unitsMatrixMap f x).1 = x.1.map f := rfl
theorem map_map_eq_of_comp_eq {f : R →+* S} {g : S →+* S'} {f' : R →+* R'} {g' : R' →+* S'} (e : g.comp f = g'.comp f') (x : SquareMatrix5 n R) :
    (x.map f).map g = (x.map f').map g' := Matrix.ext fun i j => RingHom.congr_fun e (x i j)
theorem units_map_comm_square {f : R →+* S} {g : S →+* S'} {f' : R →+* R'} {g' : R' →+* S'} (e : g.comp f = g'.comp f') (x : (SquareMatrix5 n R)ˣ) :
    unitsMatrixMap g (unitsMatrixMap f x) = unitsMatrixMap g' (unitsMatrixMap f' x) := Units.ext (map_map_eq_of_comp_eq e x.1)
theorem units_eval_C (a : R) (x : (SquareMatrix5 n R)ˣ) : unitsMatrixMap (evalRingHom a) (unitsMatrixMap C x) = x := Units.ext (Matrix.ext fun _ _ => eval_C)
theorem evalRingHom_comp_mapRingHom (ι : R →+* S) (a : R) : (evalRingHom (ι a)).comp (mapRingHom ι) = ι.comp (evalRingHom a) :=
  Polynomial.ringHom_ext (by simp) (by simp)
theorem matrix_map_smul (f : R →+* S) (a : R) (x : SquareMatrix5 n R) : (a • x).map f = f a • x.map f := Matrix.ext fun _ _ => map_mul f _ _
def normProduct (d : ℕ) (x : SquareMatrix5 n R[X]) : Prop := ∀ i j, (x i j).natDegree ≤ d
theorem normProduct.degree4 {d} {x : SquareMatrix5 n R[X]} (a : normProduct d x) (i j) : IsPolynomialOfDegreeLE2 d (x.map (polynomialToPowerSeries R) i j) := extended_degree_poly_iff.2 (a i j)
theorem normProduct.mul {d d'} {x y : SquareMatrix5 n R[X]} (a : normProduct d x) (b : normProduct d' y) : normProduct (d + d') (x * y) := fun i j =>
  extended_degree_poly_iff.1 (congrFun₂ (Matrix.map_mul (L := x) (M := y) (f := polynomialToPowerSeries R)) i j ▸ isPolynomialOfDegreeLE_matrix_mul_apply a.degree4 b.degree4 i j :)
theorem degree_bound_const_matrix (x : SquareMatrix5 n R) : normProduct 0 (x.map C) := fun _ _ => (natDegree_C _).le
theorem normProduct.mul_const_units {d} {x : (SquareMatrix5 n R[X])ˣ} (h : normProduct d x.1) (a b : (SquareMatrix5 n R)ˣ) : normProduct d (unitsMatrixMap C a * x * unitsMatrixMap C b).1 := by
  simpa [units_map_coe] using ((degree_bound_const_matrix a.1).mul h).mul (degree_bound_const_matrix b.1)
theorem normProduct.inv2 [IsDomain R] {d} {x : (SquareMatrix5 n R[X])ˣ} (h : normProduct d x.1) : normProduct (n * d) x⁻¹.1 := fun i j => by
  obtain ⟨r, -, e⟩ := Polynomial.isUnit_iff.1 (isUnits_det_units x).ringInverse
  rw [coe_units_inv, inv_def, Matrix.smul_apply, ← e]
  exact (natDegree_C_mul_le _ _).trans (extended_degree_poly_iff.1 (congrFun₂ ((polynomialToPowerSeries R).map_adjugate x.1) i j ▸ extended_degree_adjugate h.degree4 i j :))
theorem normProduct.of_dist_le2 {ι : R →+* S} (hι : Function.Injective ι) {d} {x : (SquareMatrix5 n R[X])ˣ} (h : normProduct d (unitsMatrixMap (mapRingHom ι) x).1) : normProduct d x.1 :=
  fun i j => (natDegree_map_eq_of_injective hι _).ge.trans (h i j)

variable {W K : Type} [CommRing W] [Field K] {ι : W →+* K} (hι : Function.Injective ι)
include hι
theorem constantCoeff_map_eq_one_of_eval_zero_eq_one {a : (SquareMatrix5 n W[X])ˣ} (h : unitsMatrixMap (evalRingHom 0) (unitsMatrixMap (mapRingHom ι) a) = 1) :
    (a.1.map (polynomialToPowerSeries W)).map MvPowerSeries.constantCoeff = 1 := Matrix.map_injective hι (by
  have := congrArg Units.val ((units_map_comm_square (evalRingHom_comp_mapRingHom ι 0) a).symm.trans (map_zero ι ▸ h))
  rw [← constant_coeff_poly_to_series] at this
  exact this.trans (Matrix.map_one _ (map_zero ι) (map_one ι)).symm)
theorem exists_integral_conjugate {a a' : (SquareMatrix5 n W[X])ˣ} {ξ : (SquareMatrix5 n K)ˣ} {x : SquareMatrix5 n W} {s : K} (e : x.map ι = s • ξ⁻¹.1)
    (h : unitsMatrixMap (mapRingHom ι) a' = (unitsMatrixMap C ξ)⁻¹ * unitsMatrixMap (mapRingHom ι) a * unitsMatrixMap C ξ) :
    a'.1.map (polynomialToPowerSeries W) * x.map MvPowerSeries.C = x.map MvPowerSeries.C * a.1.map (polynomialToPowerSeries W) := by
  have : a'.1 * x.map C = x.map C * a.1 := Matrix.map_injective (f := mapRingHom ι) (Polynomial.map_injective ι hι) (by
    have h := congrArg Units.val (mul_inv_eq_iff_eq_mul.2 h)
    rw [← map_inv] at h
    simp only [Matrix.map_mul]
    rw [map_map_eq_of_comp_eq (f' := ι) (g' := C) (RingHom.ext fun _ => map_C ι), e, matrix_map_smul, mul_smul_comm, smul_mul_assoc]
    exact congrArg _ h)
  simpa only [Matrix.map_mul, Matrix.map_map, Function.comp_def, poly_to_series_C] using congrArg (·.map (polynomialToPowerSeries W)) this
variable [IsLocalRing W] {σ₀ : W →+* W} {σ : K →+* K} (hσ : σ.comp ι = ι.comp σ₀) {p : ℕ} (hp : ¬ IsUnit (p : W))
  (Q : Fin n → Prop) [DecidablePred Q] {u : Fin n → W} (u1 : ∀ i, Q i → u i = 1) (u0 : ∀ i, ¬ Q i → ¬ IsUnit (u i))
  {μ : (SquareMatrix5 n K)ˣ} (hμ : (diagonal u).map ι = (p : K) • μ⁻¹.1)
include hσ hp u1 u0 hμ
theorem weightedProductSum {x : (SquareMatrix5 n W[X])ˣ} {κ : (SquareMatrix5 n W)ˣ} {D : (SquareMatrix5 n K)ˣ} (hD : ∃ d, D.1 = diagonal d)
    (e : μ⁻¹ * unitsMatrixMap ι (unitsMatrixMap (evalRingHom 1) x) * unitsMatrixMap ι κ = unitsMatrixMap σ (unitsMatrixMap ι κ) * D) : ¬ (p : MvPowerSeries (Fin 1) W) ∣
      (((diagonal u).map MvPowerSeries.C * x.1.map (polynomialToPowerSeries W) : SquareMatrix5 n _).submatrix (fun i : {i // Q i} => i.1) fun i => i.1).det := fun h => by
  obtain ⟨d, hD⟩ := hD
  refine hp (isUnit_of_dvd_unit ?_ (unit_det_principal_submatrix hι σ₀ Q (d := (p : K) • d) u1 u0 (isUnits_det_units (unitsMatrixMap (evalRingHom 1) x)) (isUnits_det_units κ) ?_))
  · have := dvd_eval_one_of_C_dvd (a := (p : W)) (q := (((diagonal u).map C * x.1).submatrix (fun i : {i // Q i} => i.1) fun i => i.1).det) (by
      simpa only [map_natCast, RingHom.map_det, RingHom.mapMatrix_apply, ← submatrix_map, Matrix.map_mul, Matrix.map_map, Function.comp_def,
        poly_to_series_C] using h)
    rw [← coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply, ← submatrix_map, Matrix.map_mul] at this
    convert this using 4
    exacts [Matrix.ext fun _ _ => eval_C.symm, rfl]
  · rw [Matrix.map_mul, Matrix.map_mul, hμ, diagonal_smul, ← hD, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, ← map_map_eq_of_comp_eq hσ]
    exact congrArg (fun z : (SquareMatrix5 n K)ˣ => (p : K) • z.1) e
theorem exists_powerSeries_conjugacy_with_degree_bounds {φ : MvPowerSeries (Fin 1) W →+* MvPowerSeries (Fin 1) W} (hφ : φ.comp (polynomialToPowerSeries W) = (polynomialToPowerSeries W).comp (hOrderAux p σ₀))
    (𝒜 : SquareMatrix5 n (MvPowerSeries (Fin 1) W) → Prop) (𝒦 T : Subgroup (SquareMatrix5 n K)ˣ) (L : Subgroup (SquareMatrix5 n K[X])ˣ)
    (hKLift : ∀ x ∈ 𝒦, ∃ y, unitsMatrixMap ι y = x) (lL : ∀ x ∈ L, ∃ y, 𝒜 (y.1.map (polynomialToPowerSeries W)) ∧ unitsMatrixMap (mapRingHom ι) y = x) (hTDiagonal : ∀ x ∈ T, ∃ d, x.1 = diagonal d)
    (hConstMem4 : ∀ x ∈ 𝒦, unitsMatrixMap C x ∈ L) (eL : ∀ x ∈ L, unitsMatrixMap (evalRingHom 1) x ∈ 𝒦) (hSigmaK : ∀ x, unitsMatrixMap σ x ∈ 𝒦 ↔ x ∈ 𝒦) (hSigmaT : ∀ x ∈ T, unitsMatrixMap σ x ∈ T)
    {ν μ' η k₁ k₂ k₀ k j : (SquareMatrix5 n K)ˣ} {g g' : (SquareMatrix5 n W)ˣ} {U V : (SquareMatrix5 n K[X])ˣ} {γ : SquareMatrix5 n W} {z : K} {c : ℕ} (hγ : γ.map ι = z • η⁻¹.1)
    (s : unitsMatrixMap σ μ = μ ∧ unitsMatrixMap σ ν = ν ∧ unitsMatrixMap σ μ' = μ') (cm : μ' * ν = ν * μ')
    (m : unitsMatrixMap ι g ∈ 𝒦 ∧ k₁ ∈ 𝒦 ∧ k₂ ∈ 𝒦) (m₀ : k₀ ∈ 𝒦 ∧ ν⁻¹ * k₀ * ν ∈ 𝒦) (mk : k ∈ 𝒦 ∧ (ν * μ')⁻¹ * k * (ν * μ') ∈ 𝒦)
    (hjMem9 : j ∈ 𝒦 ∧ ν⁻¹ * j * ν ∈ 𝒦) (mU : U ∈ L ∧ (unitsMatrixMap C ν)⁻¹ * U * unitsMatrixMap C ν ∈ L) (hVMem8 : V ∈ L ∧ (unitsMatrixMap C (ν * μ'))⁻¹ * V * unitsMatrixMap C (ν * μ') ∈ L)
    (t : ν ∈ T ∧ μ' ∈ T ∧ unitsMatrixMap (evalRingHom 1) U ∈ T ∧ unitsMatrixMap (evalRingHom 1) V ∈ T) (hEtaDecomp : η = k₁ * ν * k₂)
    (hEtaConj : η⁻¹ * ((unitsMatrixMap ι g)⁻¹ * μ) * unitsMatrixMap σ η = (unitsMatrixMap ι g')⁻¹ * μ) (E2 : k₁⁻¹ * ((unitsMatrixMap ι g)⁻¹ * μ) * unitsMatrixMap σ k₁ = k₀ * unitsMatrixMap σ k * μ' * unitsMatrixMap σ j)
    (UniformConstantsImplication : unitsMatrixMap (evalRingHom 0) U = (j * k₀)⁻¹) (hEvalV2 : unitsMatrixMap (evalRingHom 0) V = k) (hNormU : normProduct c U.1) (hNormV3 : normProduct c V.1)
    {Δ : SquareMatrix5 n (MvPowerSeries (Fin 1) W)} (hΔ : (diagonal u).map MvPowerSeries.C = Δ) :
    ∃ α α' β β' G G' : SquareMatrix5 n (MvPowerSeries (Fin 1) W), (∀ x ∈ ({α, α', β, β'} : Set _), 𝒜 x ∧ x.map MvPowerSeries.constantCoeff = 1) ∧
      α' * γ.map MvPowerSeries.C = γ.map MvPowerSeries.C * α ∧ β' * (γ.map MvPowerSeries.C * Δ) = γ.map MvPowerSeries.C * Δ * β ∧
      G = Δ * ((β.map φ)⁻¹ * g.1.map MvPowerSeries.C * α) ∧ G' * β' = (diagonal u * g'.1).map MvPowerSeries.C * α' ∧
      (¬ (p : MvPowerSeries (Fin 1) W) ∣ (G.submatrix (fun i : {i // Q i} => i.1) fun i => i.1).det) ∧
      (¬ (p : MvPowerSeries (Fin 1) W) ∣ (G'.submatrix (fun i : {i // Q i} => i.1) fun i => i.1).det) ∧
      (∀ i j, IsPolynomialOfDegreeLE2 (n * c * p + c) (G i j)) ∧ ∀ i j, IsPolynomialOfDegreeLE2 c ((β' * γ.map MvPowerSeries.C : SquareMatrix5 n _) i j) := by
  obtain ⟨α, a1, β, hScaledNLe, α', a2, β', hTagCapacity, a3, hFirstIndexCard, hIterAckLe, hConstructionCost, ⟨x1, hScaledCZero, hIterLeAckSucc⟩, ⟨hOneLeY, y2, hFirstSize⟩, ⟨κ, hAdjointPairs, D, d1, h1⟩, κ', hkAddTwo, D', d2, h2⟩ :=
    group_compatibility_of_lifts (unitsMatrixMap C) _ _ (units_eval_C 0) (units_eval_C 1) 𝒦 T L hConstMem4 eL (unitsMatrixMap σ) hSigmaK hSigmaT s cm m m₀ mk hjMem9 mU hVMem8 t hEtaDecomp hEtaConj E2 UniformConstantsImplication hEvalV2
  obtain ⟨α, hAlphaMem, rfl⟩ := lL _ a1
  obtain ⟨β, hBetaMem, rfl⟩ := lL _ hScaledNLe
  obtain ⟨α', a7, rfl⟩ := lL _ a2
  obtain ⟨β', hBetaPrimeMem, rfl⟩ := lL _ hTagCapacity
  obtain ⟨κ, rfl⟩ := hKLift _ hAdjointPairs
  obtain ⟨κ', rfl⟩ := hKLift _ hkAddTwo
  subst hΔ
  have q : ∀ x : (SquareMatrix5 n W[X])ˣ, unitsMatrixMap (evalRingHom 1) (unitsMatrixMap (mapRingHom ι) x) = unitsMatrixMap ι (unitsMatrixMap (evalRingHom 1) x) := map_one ι ▸ units_map_comm_square (evalRingHom_comp_mapRingHom ι 1)
  have r : ∀ x : SquareMatrix5 n W, (x.map C).map (polynomialToPowerSeries W) = x.map MvPowerSeries.C := fun _ => Matrix.ext fun _ _ => poly_to_series_C _
  have hSizeBound := (hFirstSize ▸ hNormV3.mul_const_units hOneLeY y2 :)
  refine ⟨α.1.map (polynomialToPowerSeries W), α'.1.map (polynomialToPowerSeries W), β.1.map (polynomialToPowerSeries W), β'.1.map (polynomialToPowerSeries W), _, _, ?_, exists_integral_conjugate hι hγ hIterAckLe, ?_, ?_, ?_,
    weightedProductSum hι hσ hp Q u1 u0 hμ (x := (unitsMatrixMap (hOrderAux p σ₀) β)⁻¹ * unitsMatrixMap C g * α) (κ := κ) (hTDiagonal _ d1) ?_,
    weightedProductSum hι hσ hp Q u1 u0 hμ (x := unitsMatrixMap C g' * α' * β'⁻¹) (κ := κ') (hTDiagonal _ d2) ?_, ?_, ?_⟩
  · rintro _ (rfl | rfl | rfl | rfl)
    exacts [⟨hAlphaMem, constantCoeff_map_eq_one_of_eval_zero_eq_one hι a3⟩, ⟨a7, constantCoeff_map_eq_one_of_eval_zero_eq_one hι (by simp [hIterAckLe, a3])⟩, ⟨hBetaMem, constantCoeff_map_eq_one_of_eval_zero_eq_one hι hFirstIndexCard⟩, ⟨hBetaPrimeMem, constantCoeff_map_eq_one_of_eval_zero_eq_one hι (by simp [hConstructionCost, hFirstIndexCard])⟩]
  · rw [← Matrix.map_mul]
    exact exists_integral_conjugate hι (s := z * p) (by rw [Matrix.map_mul, hγ, hμ, smul_mul_smul_comm, _root_.mul_inv_rev, Units.val_mul]) hConstructionCost
  · rw [map_map_eq_of_comp_eq hφ, ← r g, ← units_map_coe, ← units_map_coe, ← units_map_coe, ← coe_units_inv, map_mul, map_mul, map_inv]; rfl
  · rw [mul_assoc, ← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel_right, Units.val_mul, Matrix.map_mul, units_map_coe, r, Matrix.map_mul, mul_assoc]
  · simpa only [map_mul, map_inv, units_eval_C, q, units_map_comm_square (evalRingHom_one_comp p σ₀), units_map_comm_square hσ] using h1
  · simpa only [map_mul, map_inv, units_eval_C, q] using h2
  · rw [← r, ← Matrix.map_mul, ← map_inv]
    have := (degree_bound_const_matrix (diagonal u)).mul ((normProduct.mul (x := (unitsMatrixMap (hOrderAux p σ₀) β⁻¹).1) (fun i j => (frob_poly_natDegree_le p σ₀ _).trans
      (Nat.mul_le_mul_right p (normProduct.of_dist_le2 hι (map_inv (unitsMatrixMap (mapRingHom ι)) β ▸ hSizeBound.inv2) i j))) (degree_bound_const_matrix g.1)).mul (normProduct.of_dist_le2 hι (hIterLeAckSucc ▸ hNormU.mul_const_units x1 hScaledCZero)))
    rw [zero_add] at this
    exact this.degree4
  · rw [← r, ← Matrix.map_mul]
    exact ((normProduct.of_dist_le2 hι (by rw [hConstructionCost, ← map_inv]; exact hSizeBound.mul_const_units _ _)).mul (degree_bound_const_matrix γ)).degree4
end Core

section RingHomMap
variable {S O : Type} [CommRing S] [CommRing O] (ι : S →+* O) {n : ℕ}
theorem val {p : ℕ} (sat : ∀ a, (p : O) ∣ ι a → (p : S) ∣ a) (r : IsRegular (p : O)) (hp : ¬ IsUnit (p : O)) {δ : S} {k : ℕ}
    (h : ι δ ∣ p ^ k) : ∃ (a : ℕ) (s : S), δ = p ^ a * s ∧ ¬ (p : S) ∣ s ∧ ∀ y, ι δ * (p * y) ∈ ι.range → ι s * y ∈ ι.range := by
  classical
  have q : ∀ (a : ℕ) (y : O), p ^ a * y ∈ ι.range → y ∈ ι.range := fun a => by
    induction a with
    | zero => simp
    | succ a ih =>
      rintro y ⟨v, e⟩
      rw [pow_succ', mul_assoc] at e
      obtain ⟨v, rfl⟩ := sat v ⟨_, e⟩
      exact ih y ⟨v, r.left (by simpa using e)⟩
  have ex : ∃ a, ¬ (p : S) ^ (a + 1) ∣ δ := ⟨k, fun e => hp (isUnit_of_dvd_one (by
    obtain ⟨v, e⟩ := (map_dvd ι e).trans h
    exact ⟨v, (r.pow k).left (by simpa [pow_succ, mul_assoc] using e)⟩))⟩
  obtain ⟨s, e⟩ : (p : S) ^ Nat.find ex ∣ δ := by
    rcases h : Nat.find ex with _ | a
    · simp
    · exact not_not.1 (Nat.find_min ex (by omega))
  refine ⟨_, s, e, fun t => Nat.find_spec ex (by rw [pow_succ]; exact (mul_dvd_mul_left _ t).trans e.symm.dvd), fun y t => q (Nat.find ex + 1) _ ?_⟩
  generalize Nat.find ex = a at e
  convert t using 1
  rw [e, map_mul, map_pow, map_natCast]; ring
theorem projected_det_dvd_pow_and_mul_mem_range {P A : Matrix (Fin n) (Fin n) S} {h : Fin n → S} {P' E f : Matrix (Fin n) (Fin n) O} {z : Fin n → O} {d : O} (hP : P.map ι = P')
    (PP : P' * P' = P') (AlgebraicIdempotentExists : E * P' = P') (hEH : E *ᵥ (ι ∘ h) = ι ∘ h + -z) (hProjZ : P' *ᵥ z = z) (hProjH : P' *ᵥ (ι ∘ h) = 0)
    (k : P' * (A.map ι * E) * P' = P' * (A.map ι * E)) (kf : A.map ι * E * f = d • 1) :
    ι (P * A * P + (1 - P)).det ∣ d ^ n ∧ ∀ i, ι (P * A * P + (1 - P)).det * z i ∈ ι.range := by
  have k' : P' * A.map ι * P' = P' * (A.map ι * E) := by rw [← k, ← mul_assoc, mul_assoc _ E, AlgebraicIdempotentExists]
  have c : (P * A * P + (1 - P)).map ι = P' * A.map ι * P' + (1 - P') := by
    rw [← hP]; simp only [← RingHom.mapMatrix_apply, map_add, map_sub, map_mul, map_one]
  constructor
  · refine ⟨(P' * f * P' + d • (1 - P')).det, ?_⟩
    rw [RingHom.map_det, ← det_mul, RingHom.mapMatrix_apply, c, show d ^ n = (d • (1 : Matrix (Fin n) (Fin n) O)).det by simp]
    congr
    simp only [add_mul, mul_add, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, ← mul_assoc, PP, mul_assoc _ P' P']
    rw [k', mul_assoc P', kf]
    simp [smul_sub, PP]
  · intro i
    have e : (P * A * P + (1 - P)).map ι *ᵥ z = (P * A).map ι *ᵥ (ι ∘ h) := by
      have := congrArg (· *ᵥ (ι ∘ h)) k
      simp only [← mulVec_mulVec, hProjH, hEH, mulVec_zero, mulVec_add, mulVec_neg] at this
      rw [c, Matrix.map_mul, hP]
      simp only [add_mulVec, sub_mulVec, ← mulVec_mulVec, hProjZ, one_mulVec, sub_self, add_zero]
      exact (add_neg_eq_zero.1 this.symm).symm
    generalize P * A * P + (1 - P) = B at e
    refine ⟨((B.adjugate * (P * A)) *ᵥ h) i, ?_⟩
    rw [ι.map_mulVec, Matrix.map_mul, ← mulVec_mulVec, ← e, mulVec_mulVec, ← Matrix.map_mul, adjugate_mul, matrix_map_smul,
      Matrix.map_one _ (map_zero ι) (map_one ι), smul_mulVec, one_mulVec]
    rfl
end RingHomMap

section PrimePower
variable {W : Type} [CommRing W] {n p : ℕ}
theorem isUnit_of_not_mem_maximal {I : Ideal W} (m : I.IsMaximal) (j : I ≤ Ideal.jacobson ⊥) {a : W} (h : a ∉ I) : IsUnit a := by
  obtain ⟨y, i, b, e⟩ := m.exists_inv h
  exact isUnit_of_mul_isUnit_right (x := y) (by convert Ideal.mem_jacobson_bot.1 (j b) (-1) using 1; linear_combination e)
theorem projected_det_isPolynomialOfDegreeLE {d : ℕ} (P : SquareMatrix5 n W) {P' A : SquareMatrix5 n (MvPowerSeries (Fin 1) W)} (e : P.map MvPowerSeries.C = P') (h : ∀ i j, IsPolynomialOfDegreeLE2 d (A i j)) :
    IsPolynomialOfDegreeLE2 (n * d) (P' * A * P' + (1 - P')).det := isPolynomialOfDegreeLE_det fun i j => by
  have a : ∀ i j, IsPolynomialOfDegreeLE2 0 (P' i j) := fun i j => e ▸ isPolynomialOfDegreeLE_C _
  have b : 1 - P' = (1 - P).map MvPowerSeries.C := by rw [← e]; simp only [← RingHom.mapMatrix_apply, map_sub, map_one]
  exact ((isPolynomialOfDegreeLE_matrix_mul_apply (isPolynomialOfDegreeLE_matrix_mul_apply a h) a i j).mono (by omega)).add (b ▸ isPolynomialOfDegreeLE_C _)
theorem le_of_not_dvd_coeff_of_pow_mul (r : IsRegular (p : W)) {D a j : ℕ} {s : MvPowerSeries (Fin 1) W} (h : IsPolynomialOfDegreeLE2 D ((p : MvPowerSeries (Fin 1) W) ^ a * s))
    (k : ¬ (p : W) ∣ MvPowerSeries.coeff (Finsupp.single 0 j) s) : j ≤ D := not_lt.1 fun c => k (by
  have := isPolynomialOfDegreeLE_iff_coeff_eq_zero.1 h (Finsupp.single 0 j) (by simpa using c)
  rw [← map_natCast MvPowerSeries.C, ← map_pow, MvPowerSeries.coeff_C_mul, (r.pow a).left.mul_left_eq_zero_iff] at this
  exact this ▸ dvd_zero _)
theorem extended_degree_frobenius_iterate {σ : W →+* W} {φ : MvPowerSeries (Fin 1) W →+* MvPowerSeries (Fin 1) W} (e : φ.comp (polynomialToPowerSeries W) = (polynomialToPowerSeries W).comp (hOrderAux p σ)) (h : 2 ≤ p)
    {c : ℕ} {G Γ : SquareMatrix5 n (MvPowerSeries (Fin 1) W)} (I : ℕ → SquareMatrix5 n (MvPowerSeries (Fin 1) W)) (h0 : I 0 = 1) (hs : ∀ N, I (N + 1) = (I N).map φ * G)
    (a : ∀ i j, IsPolynomialOfDegreeLE2 (c * p) (G i j)) (b : ∀ i j, IsPolynomialOfDegreeLE2 c (Γ i j)) (N : ℕ) (i j) : IsPolynomialOfDegreeLE2 (3 * c * p ^ N) ((Γ.map (φ ^ N :) * I N : SquareMatrix5 n _) i j) := by
  obtain ⟨D, d, t⟩ : ∃ D, D + 2 * c ≤ 2 * c * p ^ N ∧ ∀ i j, IsPolynomialOfDegreeLE2 D (I N i j) := by
    induction N with
    | zero => exact ⟨0, by simp, fun i j => by
        rw [h0, ← Matrix.map_one _ (map_zero MvPowerSeries.C) (map_one MvPowerSeries.C)]; exact isPolynomialOfDegreeLE_C _⟩
    | succ N ih =>
      obtain ⟨D, d, t⟩ := ih
      exact ⟨D * p + c * p, by rw [pow_succ]; nlinarith [Nat.mul_le_mul_right p d, Nat.mul_le_mul_left c h],
        hs N ▸ isPolynomialOfDegreeLE_matrix_mul_apply (fun i j => by simpa using (t i j).survives e 1) a⟩
  exact (isPolynomialOfDegreeLE_matrix_mul_apply (M := Γ.map (φ ^ N :)) (fun i j => (b i j).survives e N) t i j).mono (by nlinarith)
theorem pow_comp_of_semiconj2 {A B : Type} [CommRing A] [CommRing B] {φ : A →+* A} {ψ : B →+* B} {τ : A →+* B} (e : ψ.comp τ = τ.comp φ) (N : ℕ) :
    (ψ ^ N).comp τ = τ.comp (φ ^ N) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [pow_succ, pow_succ, RingHom.mul_def, RingHom.mul_def, RingHom.comp_assoc, e, ← RingHom.comp_assoc, ih, RingHom.comp_assoc]
theorem det_pow_dvd_of_mul_eq_pow_smul_one {M M' : SquareMatrix5 n W} {k : ℕ} (e : M * M' = (p : W) ^ k • 1) : M.det ^ n ∣ (p : W) ^ (k * n * n) := by
  rw [pow_mul, pow_mul]
  exact pow_dvd_pow_of_dvd ⟨M'.det, by rw [← det_mul, e]; simp⟩ n
theorem isUnit_factorial_of_lt_prime [IsLocalRing W] (hp : p.Prime) (h : ¬ IsUnit (p : W)) {c : ℕ} (hc : c < p) : IsUnit (c.factorial : W) := by
  obtain ⟨a, b, e⟩ := (Nat.isCoprime_iff_coprime.2 (hp.coprime_factorial_of_lt hc)).map (Int.castRingHom W)
  refine isUnit_of_mul_isUnit_right (x := b) ?_
  simpa using (IsLocalRing.isUnit_or_isUnit_of_add_one e).resolve_left fun t => h (by simpa using isUnit_of_mul_isUnit_right t)
end PrimePower

end PureShimura2.LatticeModel.Reduction25
