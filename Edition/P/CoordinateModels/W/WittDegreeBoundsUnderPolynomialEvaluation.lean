/- Reading edition
Shows that integer Witt vectors and polynomial evaluations of Witt families inherit
filtration degree bounds, relates Frobenius iterates to coefficient powers, and transfers
weight bounds through a substituted Witt family.
-/

module
public import P.CoordinateModels.W.WeightVanishingOnIntegerPoints

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.FiltrationTransfer
open MvPolynomial WittAuxiliary

variable {p : ℕ} [Fact p.Prime] {d n : ℕ}

section Filtration9
variable {S S' : Type} [CommRing S] [CommRing S'] {Φ : Filtration2 S} {m : ℕ} {σ : Type}

theorem degreeBound_intCast (c : ℤ) : HasWittDegreeBound Φ 0 m (c : WittVector p S) := by
  induction c using Int.induction_on with
  | zero => simpa using HasWittDegreeBound.topPath
  | succ k ih => simpa using ih.add HasWittDegreeBound.one2
  | pred k ih => simpa [sub_eq_add_neg] using ih.add HasWittDegreeBound.one2.neg2

theorem hasWittDegreeBound_aeval (hm : Monotone Φ.F) {u : σ → WittVector p S} {γ : ℤ} (hγ : 0 ≤ γ)
    (hu : ∀ i, HasWittDegreeBound Φ γ m (u i)) {P : MvPolynomial σ ℤ} {e₀ : ℕ} (hP : P.totalDegree ≤ e₀) :
    HasWittDegreeBound Φ (e₀ * γ) m (aeval u P) := by
  classical
  rw [P.as_sum, map_sum]
  refine HasWittDegreeBound.sum2 fun a ha => ?_
  have key (s : Finset σ) : HasWittDegreeBound Φ ((∑ i ∈ s, a i : ℕ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    refine Finset.induction_on s (by simpa using HasWittDegreeBound.one2) fun i s hi ih => ?_
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Nat.cast_add, add_mul]
    exact ((hu i).pow _).mul ih
  rw [aeval_monomial, algebraMap_int_eq, eq_intCast, Finsupp.prod]
  exact ((degreeBound_intCast _).mul (key _)).mono hm <| (zero_add _).trans_le <|
    mul_le_mul_of_nonneg_right (by exact_mod_cast (le_totalDegree ha).trans hP) hγ

theorem degreeBound_aeval_sub (hm : Monotone Φ.F) {u c : σ → WittVector p S} {γ : ℤ} (hγ : γ ≤ 0)
    (hc : ∀ i, HasWittDegreeBound Φ 0 m (c i)) (hu : ∀ i, HasWittDegreeBound Φ γ m (u i - c i)) (P : MvPolynomial σ ℤ) :
    HasWittDegreeBound Φ γ m (aeval u P - aeval c P) := by
  have hu0 (i : σ) : HasWittDegreeBound Φ 0 m (u i) := by simpa using ((hu i).mono hm hγ).add (hc i)
  induction P using MvPolynomial.induction_on with
  | C a => simpa using HasWittDegreeBound.topPath
  | add P Q hP hQ => simpa only [map_add, add_sub_add_comm] using hP.add hQ
  | mul_X P i hP =>
    have hZero := (hasWittDegreeBound_aeval hm le_rfl hc (le_refl P.totalDegree)).of_eq2 (mul_zero _)
    have h := ((hP.mul (hu0 i)).of_eq2 (add_zero γ)).add ((hZero.mul (hu i)).of_eq2 (zero_add γ))
    convert h using 1
    simp only [map_mul, aeval_X]; ring

theorem map_aeval_int {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (u : σ → A)
    (P : MvPolynomial σ ℤ) :
    f (aeval u P) = aeval (fun i => f (u i)) P := by
  rw [aeval_def, aeval_def, eval₂_comp_left,
    Subsingleton.elim (f.comp (algebraMap ℤ A)) (algebraMap ℤ B)]
  rfl

theorem aeval_integerWittPoint (z : σ → ℤ) (P : MvPolynomial σ ℤ) :
    aeval (integerWittPoint p S z) P = ((eval z P : ℤ) : WittVector p S) := by
  rw [← eq_intCast (Int.castRingHom (WittVector p S)), ← aeval_eq_eval, map_aeval_int]
  rfl

theorem iterateFrobenius_integerPoint {ι : Type} (k : ι → ℕ) (z : ι → ℤ) : CoordinateFamily.iterateFrobenius2 k (integerWittPoint p S z) = integerWittPoint p S z :=
  funext fun l => Function.iterate_fixed (map_intCast _ (z l)) (k l)

theorem iterateFrobenius_sub {ι : Type} (k : ι → ℕ) (x y : CoordinateFamily p ι S) :
    CoordinateFamily.iterateFrobenius2 k (x - y) = CoordinateFamily.iterateFrobenius2 k x - CoordinateFamily.iterateFrobenius2 k y :=
  funext fun l => iterate_map_sub _ (k l) (x l) (y l)

theorem coeff_iterateFrobenius [CharP S p] {ι : Type} (k : ι → ℕ) (x : CoordinateFamily p ι S) (l : ι) (j : ℕ) :
    (CoordinateFamily.iterateFrobenius2 k x l).coeff j = (x l).coeff j ^ p ^ k l :=
  WittVector.iterate_frobenius_coeff (x l) (k l) j

theorem iterateFrobenius_coeff_mem [CharP S p] {ι : Type} (k : ι → ℕ) (x : CoordinateFamily p ι S) (l : ι) {γ : ℤ}
    (h : HasWittDegreeBound Φ γ m (x l)) {j : ℕ} (hj : j ≤ m) :
    (CoordinateFamily.iterateFrobenius2 k x l).coeff j ∈ Φ.F (γ * (p : ℤ) ^ k l * (p : ℤ) ^ j) := by
  rw [coeff_iterateFrobenius, show γ * (p : ℤ) ^ k l * (p : ℤ) ^ j = ((p ^ k l : ℕ) : ℤ) * (γ * (p : ℤ) ^ j) by
    push_cast; ring]
  exact Φ.pow (h j hj) _
end Filtration9

variable {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

variable (p n K dep) in
def residue_partition_sum_mem (Ξ : ι → MvPolynomial (Fin d) ℤ) : CoordinateFamily p ι (CoordPolynomial K fun _ : Fin d => n) :=
  CoordinateFamily.iterateFrobenius2 (fun l => n - dep l) fun l => aeval (wittVariables p (fun _ : Fin d => n) K) (Ξ l)

variable [CharP K p] {Ξ : ι → MvPolynomial (Fin d) ℤ}

theorem ev_substitution_integer (hn : ∀ l, dep l ≤ n) (z : Fin d → ℤ) (R : CoordPolynomial K dep) :
    ev K _ (integerWittPoint p K z) (ev K dep (residue_partition_sum_mem p n K dep Ξ) R) =
      ev K dep (integerWittPoint p K fun l => eval z (Ξ l)) R := by
  have hTotalDegLe4 (l : ι) : WittVector.truncate n
      (WittVector.map (ev K (fun _ : Fin d => n) (integerWittPoint p K z) : _ →+* K)
        (aeval (wittVariables p (fun _ : Fin d => n) K) (Ξ l))) =
      WittVector.truncate n ((eval z (Ξ l) : ℤ) : WittVector p K) := by
    rw [map_aeval_int, map_aeval_int, ← aeval_integerWittPoint, map_aeval_int]
    congr 2
    funext i
    exact truncate_map_ev_genericWitt (K := K) (dep := fun _ : Fin d => n) (integerWittPoint p K z) i
  rw [ev_map_eq, ← iterateFrobenius_integerPoint fun l => n - dep l]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun l => TruncatedWittVector.ext fun j => ?_) R
  have hj := congrArg (TruncatedWittVector.coeff ⟨j, j.2.trans_le (hn l)⟩) (hTotalDegLe4 l)
  simp only [WittVector.coeff_truncate, WittVector.map_coeff, integerWittPoint] at hj
  simp only [WittVector.coeff_truncate, residue_partition_sum_mem, CoordinateFamily.map, WittVector.map_coeff, coeff_iterateFrobenius, map_pow,
    integerWittPoint, hj]

variable [Fintype ι] [DecidableEq ι]

omit [CharP K p] in
theorem weighted_sum_eq_indexWeight (hn : ∀ l, dep l ≤ n) (a : WittMultiIndex dep) :
    ((∑ l, (p : ℤ) ^ (n - dep l) * (slotDegree p a l : ℤ) : ℤ) : ℝ) * p = indexWeight p 1 a * (p : ℝ) ^ n := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [indexWeight_eq_sum]
  push_cast
  simp only [Finset.sum_mul, Pi.one_apply, one_mul]
  exact Finset.sum_congr rfl fun l _ => by rw [pow_sub₀ _ hp (hn l)]; field_simp

theorem truncDegWeight_eq_indexWeight (a : WittMultiIndex fun _ : Fin d => n) :
    ((Finsupp.weight (scaledCoordWeight p n Finset.univ) a : ℕ) : ℝ) * p = indexWeight p 1 a * (p : ℝ) ^ n := by
  simpa [indicatorWeight_univ] using
    scaled_weight_eq_index_weight_mul (p := p) (dep := fun _ : Fin d => n) (fun _ => le_rfl) Finset.univ a

theorem substitution_weightAtMost (hn : ∀ l, dep l ≤ n) {e₀ : ℕ} (hTotalDegLe4 : ∀ l, (Ξ l).totalDegree ≤ e₀) {N : ℝ}
    {R : CoordPolynomial K dep} (hR : R ∈ weightAtMost p dep K 1 N) :
    ev K dep (residue_partition_sum_mem p n K dep Ξ) R ∈ weightAtMost p _ K 1 (e₀ * N) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hm : Monotone (weightFiltration p (fun _ : Fin d => n) K n Finset.univ).F := weightFiltration_monotone _
  have hw (j : ℕ) (i : Fin d) : HasWittDegreeBound (weightFiltration p (fun _ : Fin d => n) K n Finset.univ) 1 j
      (wittVariables p (fun _ : Fin d => n) K i) := by
    simpa using genericWitt_degreeBound (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ i j
  have hΦ : ev K dep (residue_partition_sum_mem p n K dep Ξ) R ∈
      (weightFiltration p (fun _ : Fin d => n) K n Finset.univ).F ⌊e₀ * N * (p : ℝ) ^ n / p⌋ := by
    refine ev_mem_filtration_of_slot_bound _ hm (fun c => C_mem_weightFiltration _ c)
      (g := fun l => e₀ * 1 * (p : ℤ) ^ (n - dep l))
      (fun l j _ => iterateFrobenius_coeff_mem (fun l => n - dep l) (fun l => aeval (wittVariables p _ K) (Ξ l)) l
        (hasWittDegreeBound_aeval hm zero_le_one (hw j) (hTotalDegLe4 l)) le_rfl) fun a ha => ?_
    have e : ((∑ l, (e₀ : ℤ) * 1 * (p : ℤ) ^ (n - dep l) * (slotDegree p a l : ℤ) : ℤ) : ℝ) * p =
        e₀ * (indexWeight p 1 a * (p : ℝ) ^ n) := by
      rw [← weighted_sum_eq_indexWeight hn a]; push_cast
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [Int.le_floor, le_div_iff₀ hp, e, mul_assoc]
    gcongr
    exact mem_weightAtMost_iff.1 hR a ha
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  have h1 := mem_weightFiltration_iff.1 hΦ a ha
  rw [weight_nat_cast, Int.le_floor, le_div_iff₀ hp, Int.cast_natCast, truncDegWeight_eq_indexWeight] at h1
  exact le_of_mul_le_mul_right h1 (by positivity)

theorem substitution_translatedWeightAbove (hn : ∀ l, dep l ≤ n) (ω : Fin d → ℤ) {θ : ℝ} {R : CoordPolynomial K dep}
    (hR : R ∈ translatedWeightAbove dep K (integerWittPoint p K fun l => eval ω (Ξ l)) 1 θ) :
    ev K dep (residue_partition_sum_mem p n K dep Ξ) R ∈ translatedWeightAbove _ K (integerWittPoint p K ω) 1 θ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set Φ := vanishingFiltration (fun _ : Fin d => n) K n Finset.univ (integerWittPoint p K ω) with hΦ
  have hm : Monotone Φ.F := fun x y hxy Q hQ => weightFiltration_monotone _ hxy hQ
  have hK (c : K) : algebraMap K _ c ∈ Φ.F 0 := by
    change translateWitt _ K (integerWittPoint p K ω) (algebraMap K _ c) ∈ (weightFiltration2 K _).F 0
    rw [AlgHom.commutes]; exact C_mem_weightFiltration _ c
  set η : CoordinateFamily p ι (CoordPolynomial K fun _ : Fin d => n) := CoordinateFamily.iterateFrobenius2 (fun l => n - dep l)
    ((fun l => aeval (wittVariables p (fun _ : Fin d => n) K) (Ξ l)) - integerWittPoint p _ fun l => eval ω (Ξ l))
    with hη
  have e : residue_partition_sum_mem p n K dep Ξ = CoordinateFamily.map (algebraMap K _) (integerWittPoint p K fun l => eval ω (Ξ l)) + η := by
    rw [residue_partition_sum_mem, hη, iterateFrobenius_sub, iterateFrobenius_integerPoint, CoordinateFamily.map_integer_family, add_sub_cancel]
  have h : ev K dep η (translateWitt dep K (integerWittPoint p K fun l => eval ω (Ξ l)) R) ∈
      Φ.F (-(⌊θ * (p : ℝ) ^ n / p⌋ + 1)) := by
    refine ev_mem_filtration_of_slot_bound Φ hm hK (g := fun l => -1 * (p : ℤ) ^ (n - dep l)) (fun l j hj => ?_)
      fun a ha => ?_
    · rw [hη]
      refine iterateFrobenius_coeff_mem (fun l => n - dep l) _ l ?_ le_rfl
      rw [Pi.sub_apply, integerWittPoint, ← aeval_integerWittPoint]
      refine degreeBound_aeval_sub hm (by norm_num) (fun i => degreeBound_intCast _) (fun i => ?_) _
      have hi := sub_const_vanishing_degree_bound (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n)
        Finset.univ (integerWittPoint p K ω) i (hj.trans_le (hn l))
      rwa [CoordinateFamily.map_integer_family, ite_eq_left (Finset.mem_univ i), Nat.sub_self, pow_zero] at hi
    · simp only [neg_mul, one_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
      rw [Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, weighted_sum_eq_indexWeight hn]
      gcongr
      exact mem_weight_gt_iff.1 hR a ha
  rw [ev_translate_witt, ← e] at h
  refine mem_weight_gt_iff.2 fun a ha => ?_
  have h1 := mem_weightFiltration_iff.1 h a ha
  have h2 : Finsupp.weight (fun v => -(scaledCoordWeight p n Finset.univ v : ℤ)) a =
      -((Finsupp.weight (scaledCoordWeight p n Finset.univ) a : ℕ) : ℤ) := by
    rw [← weight_nat_cast]; simp [Finsupp.weight_apply, Finsupp.sum]
  rw [h2, neg_le_neg_iff, Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, Int.cast_natCast,
    truncDegWeight_eq_indexWeight] at h1
  exact lt_of_mul_lt_mul_right h1 (by positivity)

end AuxiliaryTheory.CoordinateModels.WittPolynomials.FiltrationTransfer
