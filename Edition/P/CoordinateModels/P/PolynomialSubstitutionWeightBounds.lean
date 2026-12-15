/- Reading edition
Tracks coefficient degree bounds of Witt vectors under integer polynomial substitution and
Frobenius, then shows substituting integer polynomials into a representation preserves
weight-at-most and translated weight-above memberships.
-/

module
public import P.CoordinateModels.R.RenamingIntoFiltrationModel

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.FiltrationTransfer
open MvPolynomial WittAuxiliary

variable {p : ℕ} [Fact p.Prime] {d n : ℕ}

section Filtration9
variable {S S' : Type} [CommRing S] [CommRing S'] {Φ : Filtration2 S} {m : ℕ} {σ : Type}

theorem degreeBound_intCast (c : ℤ) : HasWittDegreeBound Φ 0 m (c : WittVector p S) := fun j _ => by
  rw [← map_intCast (WittVector.map (p := p) (Int.castRingHom S)), WittVector.map_coeff, zero_mul]
  exact Φ.intCast2 _

theorem hasWittDegreeBound_aeval (hm : Monotone Φ.F) {u : σ → WittVector p S} {γ : ℤ} (hγ : 0 ≤ γ) (hu : ∀ i, HasWittDegreeBound Φ γ m (u i))
    {P : MvPolynomial σ ℤ} {e₀ : ℕ} (hP : P.totalDegree ≤ e₀) : HasWittDegreeBound Φ (e₀ * γ) m (aeval u P) := by
  rw [aeval_def, eval₂_eq]
  refine HasWittDegreeBound.sum2 fun a ha => ?_
  have hProdWittDeg : ∀ s : Finset σ, HasWittDegreeBound Φ (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using HasWittDegreeBound.one2
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).of_eq2 (by push_cast; ring)
  refine ((degreeBound_intCast _).mul (hProdWittDeg a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e₀ := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

theorem degreeBound_aeval_sub (hm : Monotone Φ.F) {u c : σ → WittVector p S} {γ : ℤ} (hγ : γ ≤ 0)
    (hc : ∀ i, HasWittDegreeBound Φ 0 m (c i)) (hu : ∀ i, HasWittDegreeBound Φ γ m (u i - c i)) (P : MvPolynomial σ ℤ) :
    HasWittDegreeBound Φ γ m (aeval u P - aeval c P) := by
  have hu0 : ∀ i, HasWittDegreeBound Φ 0 m (u i) := fun i => by
    simpa using ((hu i).mono hm hγ).add (hc i)
  induction P using MvPolynomial.induction_on with
  | C a => simpa using HasWittDegreeBound.topPath
  | add P Q hP hQ =>
    have e : aeval u (P + Q) - aeval c (P + Q) = (aeval u P - aeval c P) + (aeval u Q - aeval c Q) := by
      rw [map_add, map_add]; ring
    rw [e]
    exact hP.add hQ
  | mul_X P i hP =>
    have e : aeval u (P * X i) - aeval c (P * X i) =
        (aeval u P - aeval c P) * u i + aeval c P * (u i - c i) := by
      rw [map_mul, map_mul, aeval_X, aeval_X]; ring
    have hAevalWittDeg : HasWittDegreeBound Φ 0 m (aeval c P) := by simpa using hasWittDegreeBound_aeval hm le_rfl hc (le_refl P.totalDegree)
    rw [e]
    exact ((hP.mul (hu0 i)).of_eq2 (add_zero γ)).add ((hAevalWittDeg.mul (hu i)).of_eq2 (zero_add γ))

theorem map_aeval_int {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (u : σ → A) (P : MvPolynomial σ ℤ) :
    f (aeval u P) = aeval (fun i => f (u i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP => simp only [map_mul, hP, aeval_X]

theorem aeval_integerWittPoint (z : σ → ℤ) (P : MvPolynomial σ ℤ) :
    aeval (integerWittPoint p S z) P = ((eval z P : ℤ) : WittVector p S) := by
  have := map_aeval_int (Int.castRingHom (WittVector p S)) z P
  rw [aeval_eq_eval] at this
  exact this.symm

theorem iterateFrobenius_integerPoint {ι : Type} (k : ι → ℕ) (z : ι → ℤ) : CoordinateFamily.iterateFrobenius2 k (integerWittPoint p S z) = integerWittPoint p S z := by
  funext l
  exact Function.iterate_fixed (map_intCast _ _) _

theorem iterateFrobenius_sub {ι : Type} (k : ι → ℕ) (x y : CoordinateFamily p ι S) : CoordinateFamily.iterateFrobenius2 k (x - y) = CoordinateFamily.iterateFrobenius2 k x - CoordinateFamily.iterateFrobenius2 k y := by
  funext l
  exact iterate_map_sub _ _ _ _

theorem coeff_iterateFrobenius [CharP S p] {ι : Type} (k : ι → ℕ) (x : CoordinateFamily p ι S) (l : ι) (j : ℕ) :
    (CoordinateFamily.iterateFrobenius2 k x l).coeff j = (x l).coeff j ^ p ^ k l :=
  WittVector.iterate_frobenius_coeff _ _ _

theorem iterateFrobenius_coeff_mem [CharP S p] {ι : Type} (k : ι → ℕ) (x : CoordinateFamily p ι S) (l : ι) {γ : ℤ} (h : HasWittDegreeBound Φ γ m (x l))
    {j : ℕ} (hj : j ≤ m) : (CoordinateFamily.iterateFrobenius2 k x l).coeff j ∈ Φ.F (γ * (p : ℤ) ^ k l * (p : ℤ) ^ j) := by
  rw [coeff_iterateFrobenius]
  convert Φ.pow (h j hj) (p ^ k l) using 2
  push_cast
  ring
end Filtration9

variable {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

variable (p n K dep) in
def residue_partition_sum_mem (Ξ : ι → MvPolynomial (Fin d) ℤ) : CoordinateFamily p ι (CoordPolynomial K fun _ : Fin d => n) :=
  CoordinateFamily.iterateFrobenius2 (fun l => n - dep l) fun l => aeval (wittVariables p (fun _ : Fin d => n) K) (Ξ l)

variable [CharP K p] {Ξ : ι → MvPolynomial (Fin d) ℤ}

theorem ev_substitution_integer (hn : ∀ l, dep l ≤ n) (z : Fin d → ℤ) (R : CoordPolynomial K dep) :
    ev K _ (integerWittPoint p K z) (ev K dep (residue_partition_sum_mem p n K dep Ξ) R) = ev K dep (integerWittPoint p K fun l => eval z (Ξ l)) R := by
  rw [ev_map_eq, ← iterateFrobenius_integerPoint fun l => n - dep l]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun l => TruncatedWittVector.ext fun j => ?_) R
  have key : WittVector.truncate n (WittVector.map (ev K (fun _ : Fin d => n) (integerWittPoint p K z) : _ →+* K)
      (aeval (wittVariables p (fun _ : Fin d => n) K) (Ξ l))) = WittVector.truncate n (integerWittPoint p K (fun l => eval z (Ξ l)) l) := by
    rw [integerWittPoint, ← aeval_integerWittPoint, map_aeval_int, map_aeval_int, map_aeval_int]
    congr 2
    funext i
    exact truncate_map_ev_genericWitt (K := K) (dep := fun _ : Fin d => n) (integerWittPoint p K z) i
  have hj := congrArg (TruncatedWittVector.coeff ⟨j, j.2.trans_le (hn l)⟩) key
  simp only [WittVector.coeff_truncate, WittVector.map_coeff] at hj
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, coeff_iterateFrobenius, CoordinateFamily.map, WittVector.map_coeff, residue_partition_sum_mem,
    coeff_iterateFrobenius, map_pow, hj]

variable [Fintype ι] [DecidableEq ι]

omit [CharP K p] in
theorem weighted_sum_eq_indexWeight (hn : ∀ l, dep l ≤ n) (a : WittMultiIndex dep) :
    ((∑ l, (p : ℤ) ^ (n - dep l) * (slotDegree p a l : ℤ) : ℤ) : ℝ) * p = indexWeight p 1 a * (p : ℝ) ^ n := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [indexWeight_eq_sum]
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pow_sub₀ _ hp (hn l), Pi.one_apply]
  field_simp

theorem truncDegWeight_eq_indexWeight (a : WittMultiIndex fun _ : Fin d => n) :
    ((Finsupp.weight (scaledCoordWeight p n Finset.univ) a : ℕ) : ℝ) * p = indexWeight p 1 a * (p : ℝ) ^ n := by
  rw [← indicatorWeight_univ]
  exact scaled_weight_eq_index_weight_mul (fun _ => le_rfl) _ a

theorem substitution_weightAtMost (hn : ∀ l, dep l ≤ n) {e₀ : ℕ} (hFiltrationRelation : ∀ l, (Ξ l).totalDegree ≤ e₀) {N : ℝ} {R : CoordPolynomial K dep}
    (hR : R ∈ weightAtMost p dep K 1 N) : ev K dep (residue_partition_sum_mem p n K dep Ξ) R ∈ weightAtMost p _ K 1 (e₀ * N) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hm : Monotone (weightFiltration p (fun _ : Fin d => n) K n Finset.univ).F := weightFiltration_monotone _
  have h : ev K dep (residue_partition_sum_mem p n K dep Ξ) R ∈
      (weightFiltration p (fun _ : Fin d => n) K n Finset.univ).F ⌊e₀ * N * (p : ℝ) ^ n / p⌋ := by
    refine ev_mem_filtration_of_slot_bound _ hm (fun c => C_mem_weightFiltration _ c) (g := fun l => e₀ * 1 * (p : ℤ) ^ (n - dep l))
      (fun l j _ => ?_) fun a ha => ?_
    · refine iterateFrobenius_coeff_mem (fun l => n - dep l) (fun l => aeval (wittVariables p (fun _ : Fin d => n) K) (Ξ l)) l
        (hasWittDegreeBound_aeval hm zero_le_one (fun i => ?_) (hFiltrationRelation l)) (le_refl j)
      simpa using genericWitt_degreeBound (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ i j
    · rw [Int.le_floor, le_div_iff₀ hp]
      simp only [mul_one, mul_assoc]
      rw [← Finset.mul_sum, Int.cast_mul, mul_assoc, weighted_sum_eq_indexWeight hn, Int.cast_natCast]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mem_weightAtMost_iff.1 hR a ha) (by positivity))
        (Nat.cast_nonneg _)
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  have h1 := mem_weightFiltration_iff.1 h a ha
  rw [weight_nat_cast, Int.le_floor, le_div_iff₀ hp, Int.cast_natCast, truncDegWeight_eq_indexWeight] at h1
  exact le_of_mul_le_mul_right h1 (by positivity)

theorem substitution_translatedWeightAbove (hn : ∀ l, dep l ≤ n) (ω : Fin d → ℤ) {θ : ℝ} {R : CoordPolynomial K dep}
    (hR : R ∈ translatedWeightAbove dep K (integerWittPoint p K fun l => eval ω (Ξ l)) 1 θ) :
    ev K dep (residue_partition_sum_mem p n K dep Ξ) R ∈ translatedWeightAbove _ K (integerWittPoint p K ω) 1 θ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set Φ := vanishingFiltration (fun _ : Fin d => n) K n Finset.univ (integerWittPoint p K ω) with hΦ
  have hm : Monotone Φ.F := fun x y hxy Q hQ => weightFiltration_monotone _ hxy hQ
  have hK : ∀ c : K, algebraMap K _ c ∈ Φ.F 0 := fun c => by
    change translateWitt _ K (integerWittPoint p K ω) (algebraMap K _ c) ∈ (weightFiltration2 K _).F 0
    rw [AlgHom.commutes]
    exact C_mem_weightFiltration _ c
  set η : CoordinateFamily p ι (CoordPolynomial K fun _ : Fin d => n) := CoordinateFamily.iterateFrobenius2 (fun l => n - dep l)
    ((fun l => aeval (wittVariables p (fun _ : Fin d => n) K) (Ξ l)) - integerWittPoint p _ fun l => eval ω (Ξ l)) with hη
  have e : residue_partition_sum_mem p n K dep Ξ = CoordinateFamily.map (algebraMap K _) (integerWittPoint p K fun l => eval ω (Ξ l)) + η := by
    rw [hη, iterateFrobenius_sub, iterateFrobenius_integerPoint, CoordinateFamily.map_integer_family, residue_partition_sum_mem, add_sub_cancel]
  have h : ev K dep η (translateWitt dep K (integerWittPoint p K fun l => eval ω (Ξ l)) R) ∈ Φ.F (-(⌊θ * (p : ℝ) ^ n / p⌋ + 1)) := by
    refine ev_mem_filtration_of_slot_bound Φ hm hK (g := fun l => -1 * (p : ℤ) ^ (n - dep l))
      (fun l j hj => ?_) fun a ha => ?_
    · rw [hη]
      refine iterateFrobenius_coeff_mem (fun l => n - dep l) _ l ?_ (le_refl j)
      rw [Pi.sub_apply, integerWittPoint, ← aeval_integerWittPoint]
      refine degreeBound_aeval_sub hm (by norm_num) (fun i => degreeBound_intCast _) (fun i => ?_) _
      have := sub_const_vanishing_degree_bound (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ (integerWittPoint p K ω) i
        (hj.trans_le (hn l))
      rwa [CoordinateFamily.map_integer_family, ite_eq_left (Finset.mem_univ i), Nat.sub_self, pow_zero] at this
    · simp only [neg_mul, one_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
      rw [Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, weighted_sum_eq_indexWeight hn]
      exact mul_lt_mul_of_pos_right (mem_weight_gt_iff.1 hR a ha) (by positivity)
  rw [ev_translate_witt, ← e] at h
  refine mem_weight_gt_iff.2 fun a ha => ?_
  have h1 := mem_weightFiltration_iff.1 h a ha
  have h2 : Finsupp.weight (fun v => -(scaledCoordWeight p n Finset.univ v : ℤ)) a =
      -((Finsupp.weight (scaledCoordWeight p n Finset.univ) a : ℕ) : ℤ) := by
    rw [← weight_nat_cast]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [h2, neg_le_neg_iff, Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, Int.cast_natCast, truncDegWeight_eq_indexWeight] at h1
  exact lt_of_mul_lt_mul_right h1 (by positivity)

end AuxiliaryTheory.CoordinateModels.WittPolynomials.FiltrationTransfer
