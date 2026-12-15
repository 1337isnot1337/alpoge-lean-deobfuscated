import EffectiveRoth.WeightedWittEval
import EffectiveRoth.WittSetup
import RationalAbc.Auxiliary.Vanishing
import RationalAbc.Certificates.Derivative
import RationalAbc.LocalEstimate.TranslationWeights
import RationalAbc.Membership.FactorMembership
import RationalAbc.Membership.WeightTransfer
import RationalAbc.Membership.Weights

/-!
# Auxiliary Witt coordinate transfer setup

Reading edition of project 11, `P.M75506` (lines 20–36), `P.M05058` (lines 23–24), and `P.M09481`
(lines 13–394).
Defines the 2-variable Witt evaluation `wittEvalForm`, the approximation ideal `approximationIdeal`,
the 2-to-3 embedding `embedTwoToThree`, and the value relation `valueRelationWitt`, together with
weight-preservation lemmas and the `Option (Fin 3)` extended coordinate system mapping `none` to
the relation `X_2 - F(X_0, X_1)`.
-/

open MvPolynomial
open RationalAbcReading.Auxiliary
open RationalAbcReading.Certificates
open RationalAbcReading.LocalEstimate
open RationalAbcReading.Membership
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace EffectiveRothReading

open EffectiveRothReading.ValueBounds

namespace CoordinateTransferSetup

section Weights
variable {p : ℕ} [Fact p.Prime] {ι ι' : Type} {dep : ι → ℕ} {depthIn : ι' → ℕ}
  {K : Type} [CommRing K]

-- Project 11 · P.M09481 · lines 18–53
omit [Fact p.Prime] in
theorem indexWeight_smul (c : ℝ) (ω : ι → ℝ) (a : WittMultiIndex dep) :
    indexWeight p (fun l => c * ω l) a = c * indexWeight p ω a := by
  rw [indexWeight_sum_support, indexWeight_sum_support, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

omit [Fact p.Prime] in
theorem C_mem_exactWeight (ω : ι → ℝ) (x : K) :
    (C x : WittCoordinatePolynomial K dep) ∈ exactWeight p dep K ω 0 := by
  classical
  refine mem_exactWeight_iff.2 fun b hb => ?_
  rw [mem_support_iff, coeff_C] at hb
  split_ifs at hb with h
  · subst h
    simp [indexWeight]
  · exact absurd rfl hb

omit [Fact p.Prime] in
theorem monomial_mem_exactWeight (ω : ι → ℝ) (a : WittMultiIndex dep) (x : K) :
    (monomial a x : WittCoordinatePolynomial K dep) ∈
      exactWeight p dep K ω (indexWeight p ω a) :=
  mem_exactWeight_iff.2 fun b hb => by rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

omit [Fact p.Prime] in
theorem weightAtLeast_of_exactWeight {ω : ι → ℝ} {γ γ' : ℝ}
    {Q : WittCoordinatePolynomial K dep} (hQ : Q ∈ exactWeight p dep K ω γ) (h : γ' ≤ γ) :
    Q ∈ weightAtLeast p dep K ω γ' :=
  mem_weightAtLeast_iff.2 fun b hb => by rw [mem_exactWeight_iff.1 hQ b hb]; exact h

omit [Fact p.Prime] in
theorem weightAtMost_of_exactWeight {ω : ι → ℝ} {γ γ' : ℝ}
    {Q : WittCoordinatePolynomial K dep} (hQ : Q ∈ exactWeight p dep K ω γ) (h : γ ≤ γ') :
    Q ∈ weightAtMost p dep K ω γ' :=
  mem_weightAtMost_iff.2 fun b hb => by rw [mem_exactWeight_iff.1 hQ b hb]; exact h

omit [Fact p.Prime] in
theorem weightAtMost_mono {ω : ι → ℝ} {γ γ' : ℝ}
    {Q : WittCoordinatePolynomial K dep} (hQ : Q ∈ weightAtMost p dep K ω γ) (h : γ ≤ γ') :
    Q ∈ weightAtMost p dep K ω γ' :=
  mem_weightAtMost_iff.2 fun b hb => (mem_weightAtMost_iff.1 hQ b hb).trans h

theorem weightAtMost_antitone_weights {ω ω' : ι → ℝ} {γ : ℝ}
    {Q : WittCoordinatePolynomial K dep} (hω : ∀ l, ω' l ≤ ω l)
    (hQ : Q ∈ weightAtMost p dep K ω γ) : Q ∈ weightAtMost p dep K ω' γ :=
  mem_weightAtMost_iff.2 fun b hb =>
    (indexWeight_mono hω b).trans (mem_weightAtMost_iff.1 hQ b hb)

-- Project 11 · P.M28137 · lines 127–133
theorem pow_mem_weightAtMost {ω : ι → ℝ} {γ : ℝ}
    {Q : WittCoordinatePolynomial K dep} (h : Q ∈ weightAtMost p dep K ω γ) (k : ℕ) :
    Q ^ k ∈ weightAtMost p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, ← C_1]
    exact weightAtMost_of_exactWeight (C_mem_exactWeight ω 1) le_rfl
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul_mem_weightAtMost ih h

-- Project 11 · P.M09481 · lines 54–133
theorem prod_mem_exactWeight {β : Type} (s : Finset β)
    (f : β → WittCoordinatePolynomial K dep) (g : β → ℝ) {ω : ι → ℝ}
    (h : ∀ b ∈ s, f b ∈ exactWeight p dep K ω (g b)) :
    ∏ b ∈ s, f b ∈ exactWeight p dep K ω (∑ b ∈ s, g b) := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => ?_) (@fun b s hb ih h => ?_)
  · rw [Finset.prod_empty, Finset.sum_empty, ← C_1]
    exact C_mem_exactWeight ω 1
  · rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact exactWeight_mul (h b (Finset.mem_insert_self b s))
      (ih fun c hc => h c (Finset.mem_insert_of_mem hc))

theorem prod_mem_weightAtMost {β : Type} (s : Finset β)
    (f : β → WittCoordinatePolynomial K dep) (g : β → ℝ) {ω : ι → ℝ}
    (h : ∀ b ∈ s, f b ∈ weightAtMost p dep K ω (g b)) :
    ∏ b ∈ s, f b ∈ weightAtMost p dep K ω (∑ b ∈ s, g b) := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => ?_) (@fun b s hb ih h => ?_)
  · rw [Finset.prod_empty, Finset.sum_empty, ← C_1]
    exact weightAtMost_of_exactWeight (C_mem_exactWeight ω 1) le_rfl
  · rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact mul_mem_weightAtMost (h b (Finset.mem_insert_self b s))
      (ih fun c hc => h c (Finset.mem_insert_of_mem hc))

theorem aeval_monomial_mem_exactWeight (φ : WittCoordIdx dep → WittCoordinatePolynomial K depthIn)
    (c : ι → ℝ) {ω : ι' → ℝ}
    (hφ : ∀ v, φ v ∈ exactWeight p depthIn K ω (c v.1.1 * coordWeight p v))
    (a : WittMultiIndex dep) (x : K) :
    aeval φ (monomial a x) ∈ exactWeight p depthIn K ω (indexWeight p c a) := by
  rw [aeval_monomial, indexWeight_sum_support, Finsupp.prod, algebraMap_eq]
  have h := exactWeight_mul (C_mem_exactWeight (p := p) ω x)
    (prod_mem_exactWeight a.support (fun v => φ v ^ a v)
      (fun v => (a v : ℝ) * (c v.1.1 * coordWeight p v))
      fun v _ => exactWeight_pow (hφ v) (a v))
  rwa [zero_add] at h

theorem aeval_monomial_mem_weightAtMost (φ : WittCoordIdx dep → WittCoordinatePolynomial K depthIn)
    (c : ι → ℝ) {ω : ι' → ℝ}
    (hφ : ∀ v, φ v ∈ weightAtMost p depthIn K ω (c v.1.1 * coordWeight p v))
    (a : WittMultiIndex dep) (x : K) :
    aeval φ (monomial a x) ∈ weightAtMost p depthIn K ω (indexWeight p c a) := by
  rw [aeval_monomial, indexWeight_sum_support, Finsupp.prod, algebraMap_eq]
  have h := mul_mem_weightAtMost (weightAtMost_of_exactWeight (C_mem_exactWeight (p := p) ω x) le_rfl)
    (prod_mem_weightAtMost a.support (fun v => φ v ^ a v)
      (fun v => (a v : ℝ) * (c v.1.1 * coordWeight p v))
      fun v _ => pow_mem_weightAtMost (hφ v) (a v))
  rwa [zero_add] at h

theorem aeval_mem_exactWeight (φ : WittCoordIdx dep → WittCoordinatePolynomial K depthIn)
    (c : ι → ℝ) {ω : ι' → ℝ}
    (hφ : ∀ v, φ v ∈ exactWeight p depthIn K ω (c v.1.1 * coordWeight p v))
    {Q : WittCoordinatePolynomial K dep} {γ : ℝ} (hQ : Q ∈ exactWeight p dep K c γ) :
    aeval φ Q ∈ exactWeight p depthIn K ω γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [← mem_exactWeight_iff.1 hQ a ha]
  exact aeval_monomial_mem_exactWeight φ c hφ a _

theorem aeval_mem_weightAtLeast (φ : WittCoordIdx dep → WittCoordinatePolynomial K depthIn)
    (c : ι → ℝ) {ω : ι' → ℝ}
    (hφ : ∀ v, φ v ∈ exactWeight p depthIn K ω (c v.1.1 * coordWeight p v))
    {Q : WittCoordinatePolynomial K dep} {γ : ℝ} (hQ : Q ∈ weightAtLeast p dep K c γ) :
    aeval φ Q ∈ weightAtLeast p depthIn K ω γ := by
  rw [Q.as_sum, map_sum]
  exact Submodule.sum_mem _ fun a ha =>
    weightAtLeast_of_exactWeight (aeval_monomial_mem_exactWeight φ c hφ a _)
      (mem_weightAtLeast_iff.1 hQ a ha)

omit [Fact p.Prime] in
theorem rename_mem_exactWeight {κ : Type} {depthκ : κ → ℕ} {φ : κ → ι}
    (h : ∀ k, depthκ k = dep (φ k)) {ω : ι → ℝ} {c : κ → ℝ} (hω : ∀ k, ω (φ k) = c k)
    {γ : ℝ} {Q : WittCoordinatePolynomial K depthκ} (hQ : Q ∈ exactWeight p depthκ K c γ) :
    rename (Reindex.slotMap φ h) Q ∈ exactWeight p dep K ω γ := by
  classical
  have hc : (fun k => ω (φ k)) = c := funext hω
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  show indexWeight p ω _ = γ
  rw [Reindex.indexWeight_mapDomain, hc]
  exact hQ (mem_support_iff.2 hb)

omit [Fact p.Prime] in
theorem eq_zero_of_exactWeight_ne {ω : ι → ℝ} {γ : ℝ} {Q : WittCoordinatePolynomial K dep}
    (hQ : Q ∈ exactWeight p dep K ω γ) (hne : ∀ b ∈ Q.support, indexWeight p ω b ≠ γ) :
    Q = 0 := by
  by_contra h0
  obtain ⟨b, hb⟩ := MvPolynomial.ne_zero_iff.1 h0
  exact hne b (mem_support_iff.2 hb) (mem_exactWeight_iff.1 hQ b (mem_support_iff.2 hb))

theorem aeval_mul_monomial {σ : Type} (φ₁ φ₂ : σ → WittCoordinatePolynomial K depthIn)
    (a : σ →₀ ℕ) (x : K) :
    aeval (fun v => φ₁ v * φ₂ v) (monomial a x) =
      aeval φ₁ (monomial a (1 : K)) * aeval φ₂ (monomial a x) := by
  simp only [aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, map_one, one_mul]
  ring

end Weights

section WittHelpers
variable {p : ℕ} [Fact p.Prime]

-- Project 11 · P.M09481 · lines 139–165
theorem sub_coeff_eq_of_eq_lt {R : Type} [CommRing R] {n : ℕ} (z x y : WittVector p R)
    (h : ∀ i < n, x.coeff i = y.coeff i) {j : ℕ} (hj : j < n) :
    (z - x).coeff j = (z - y).coeff j := by
  have ht : WittVector.truncate n x = WittVector.truncate n y := by
    ext i
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, h i i.2]
  have h2 : WittVector.truncate n (z - x) = WittVector.truncate n (z - y) := by
    rw [map_sub, map_sub, ht]
  have h3 := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h2
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at h3

theorem wittMap_aeval {σ R S : Type} [CommRing R] [CommRing S] (g : R →+* S)
    (x : σ → WittVector p R) (G : MvPolynomial σ ℤ) :
    WittVector.map g (aeval x G) = aeval (fun i => WittVector.map g (x i)) G :=
  AlgHom.congr_fun (MvPolynomial.comp_aeval (f := x) (WittVector.map g).toIntAlgHom) G

theorem X_sub_X_isWeightedHomogeneous (e : ℕ) :
    (X 0 - X 1 : MvPolynomial (Fin 2) ℤ).IsWeightedHomogeneous (fun _ => e) e := by
  have h0 := isWeightedHomogeneous_X ℤ (fun _ : Fin 2 => e) 0
  have h1 := isWeightedHomogeneous_X ℤ (fun _ : Fin 2 => e) 1
  have h : (X 0 - X 1 : MvPolynomial (Fin 2) ℤ) ∈
      weightedHomogeneousSubmodule ℤ (fun _ : Fin 2 => e) e :=
    Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h0)
      ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h1)
  exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 h

end WittHelpers

-- Project 11 · P.M09481 · lines 168–208
abbrev extDepth (n : ℕ) : Option (Fin 3) → ℕ := fun _ => n

def extWeight (ω : Fin 3 → ℝ) (c : ℝ) : Option (Fin 3) → ℝ := fun o => o.elim c ω

def threeWeights (a b : ℝ) : Fin 3 → ℝ := fun l => if l = 2 then b else a

def slotWeightContrib (p n : ℕ) (a : WittMultiIndex (extDepth n)) (o : Option (Fin 3)) : ℝ :=
  (slotDegree p a o : ℝ) * p / (p : ℝ) ^ n

theorem slotWeightContrib_nonneg (p n : ℕ) (a : WittMultiIndex (extDepth n)) (o : Option (Fin 3)) :
    0 ≤ slotWeightContrib p n a o :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) _)

theorem indexWeight_extWeight {p : ℕ} [Fact p.Prime] {n : ℕ} (ω : Fin 3 → ℝ) (c : ℝ)
    (a : WittMultiIndex (extDepth n)) :
    indexWeight p (extWeight ω c) a =
      ω 0 * slotWeightContrib p n a (some 0) + ω 1 * slotWeightContrib p n a (some 1) +
        ω 2 * slotWeightContrib p n a (some 2) + c * slotWeightContrib p n a none := by
  rw [indexWeight_eq_sum, Fintype.sum_option, Fin.sum_univ_three]
  simp only [extWeight, Option.elim_none, Option.elim_some, slotWeightContrib]
  ring

theorem threeWeights_zero (a b : ℝ) : threeWeights a b 0 = a := ite_eq_right (by decide)
theorem threeWeights_one (a b : ℝ) : threeWeights a b 1 = a := ite_eq_right (by decide)
theorem threeWeights_two (a b : ℝ) : threeWeights a b 2 = b := ite_eq_left rfl

theorem extWeight_nonneg {ω : Fin 3 → ℝ} {c : ℝ} (hω : ∀ l, 0 ≤ ω l) (hc : 0 ≤ c)
    (o : Option (Fin 3)) : 0 ≤ extWeight ω c o := by
  cases o
  · exact hc
  · exact hω _

theorem threeWeights_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (l : Fin 3) :
    0 ≤ threeWeights a b l := by
  unfold threeWeights
  split_ifs
  · exact hb
  · exact ha

section Relation
variable (p : ℕ) [Fact p.Prime] (n : ℕ) (F : MvPolynomial (Fin 2) ℤ)

-- Project 11 · P.M09481 · lines 212–394
def embedTwoToExt :
    WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n) →ₐ[PrimeFieldClosure p]
      WittCoordinatePolynomial (PrimeFieldClosure p) (extDepth n) :=
  rename (Reindex.slotMap (depthIn := constantDepth 2 n) (dep := extDepth n)
    (fun i => some (Fin.castSucc i)) fun _ => rfl)

def embedDiffToExt :
    WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n) →ₐ[PrimeFieldClosure p]
      WittCoordinatePolynomial (PrimeFieldClosure p) (extDepth n) :=
  rename (Reindex.slotMap (depthIn := constantDepth 2 n) (dep := extDepth n)
    (fun i => if i = 0 then some 2 else none) fun _ => rfl)

def wittVarDiffTwo :
    WittVector p (WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n)) :=
  wittVariables p (constantDepth 2 n) (PrimeFieldClosure p) 0 -
    wittVariables p (constantDepth 2 n) (PrimeFieldClosure p) 1

def wittVarDiffExt :
    WittVector p (WittCoordinatePolynomial (PrimeFieldClosure p) (extDepth n)) :=
  wittVariables p (extDepth n) (PrimeFieldClosure p) (some 2) -
    wittVariables p (extDepth n) (PrimeFieldClosure p) none

def wittEvalFormThree :
    WittVector p (WittCoordinatePolynomial (PrimeFieldClosure p) (fun _ : Fin 3 => n)) :=
  WittVector.map (embedTwoToThree p n).toRingHom (wittEvalForm p n F)

def extRelPart (v : WittCoordIdx (extDepth n)) :
    WittCoordinatePolynomial (PrimeFieldClosure p) (fun _ : Unit => n) :=
  v.1.1.elim (X ⟨((), v.1.2), v.2⟩) fun _ => 1

def extCoordPart (v : WittCoordIdx (extDepth n)) :
    WittCoordinatePolynomial (PrimeFieldClosure p) (fun _ : Fin 3 => n) :=
  v.1.1.elim 1 fun l => X ⟨(l, v.1.2), v.2⟩

def extTransferImage (v : WittCoordIdx (extDepth n)) :
    WittCoordinatePolynomial (PrimeFieldClosure p) (fun _ : Fin 3 => n) :=
  evalWitt (PrimeFieldClosure p) (fun _ : Unit => n) (valueRelationWitt p n F)
      (extRelPart p n v) *
    extCoordPart p n v

def extTransferHom :
    WittCoordinatePolynomial (PrimeFieldClosure p) (extDepth n) →ₐ[PrimeFieldClosure p]
      WittCoordinatePolynomial (PrimeFieldClosure p) (fun _ : Fin 3 => n) :=
  aeval (extTransferImage p n F)

def twoToThreeWithFormHom :
    WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n) →ₐ[PrimeFieldClosure p]
      WittCoordinatePolynomial (PrimeFieldClosure p) (fun _ : Fin 3 => n) :=
  aeval fun v =>
    if v.1.1 = 0 then X ⟨(2, v.1.2), v.2⟩ else (wittEvalFormThree p n F).coeff v.1.2

theorem extTransferImage_none (j : ℕ) (hj : j < n) :
    extTransferImage p n F ⟨(none, j), hj⟩ = (valueRelationWitt p n F ()).coeff j := by
  show evalWitt _ _ _ (X _) * 1 = _
  rw [mul_one]
  exact aeval_X _ _

theorem extTransferImage_some (l : Fin 3) (j : ℕ) (hj : j < n) :
    extTransferImage p n F ⟨(some l, j), hj⟩ = X ⟨(l, j), hj⟩ := by
  show evalWitt _ _ _ 1 * X _ = _
  rw [map_one, one_mul]

theorem embedTwoToThree_X (v : WittCoordIdx (constantDepth 2 n)) :
    embedTwoToThree p n (X v) =
      (X ⟨(Fin.castSucc v.1.1, v.1.2), v.2⟩ :
        WittCoordinatePolynomial (PrimeFieldClosure p) (fun _ : Fin 3 => n)) :=
  rename_X _ _

theorem extTransferHom_embedTwoToExt
    (q : WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n)) :
    extTransferHom p n F (embedTwoToExt p n q) = embedTwoToThree p n q := by
  have h : (extTransferHom p n F).comp (embedTwoToExt p n) = embedTwoToThree p n := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, embedTwoToExt, rename_X, extTransferHom, aeval_X, embedTwoToThree_X]
    exact extTransferImage_some p n F (Fin.castSucc v.1.1) v.1.2 v.2
  exact AlgHom.congr_fun h q

theorem map_embedTwoToThree_wittVariables (i : Fin 2) :
    WittVector.map (embedTwoToThree p n).toRingHom
        (wittVariables p (constantDepth 2 n) (PrimeFieldClosure p) i) =
      wittVariables p (fun _ : Fin 3 => n) (PrimeFieldClosure p) (Fin.castSucc i) :=
  map_rename_variables (φ := Fin.castSucc) (fun _ => rfl) i

theorem valueRelationWitt_eq_sub :
    valueRelationWitt p n F () =
      wittVariables p (fun _ : Fin 3 => n) (PrimeFieldClosure p) 2 - wittEvalFormThree p n F := by
  (simp only [valueRelationWitt, valueRelation, wittEvalFormThree, wittEvalForm, wittMap_aeval,
    map_embedTwoToThree_wittVariables, map_sub, aeval_X, aeval_rename]; rfl)

theorem extTransferHom_wittVarDiffExt_coeff {j : ℕ} (hj : j < n) :
    extTransferHom p n F ((wittVarDiffExt p n).coeff j) =
      (wittEvalFormThree p n F).coeff j := by
  have hm : WittVector.map (extTransferHom p n F).toRingHom
        (wittVariables p (extDepth n) (PrimeFieldClosure p) (some 2)) =
      wittVariables p (fun _ : Fin 3 => n) (PrimeFieldClosure p) 2 := by
    ext1 i
    simp only [WittVector.map_coeff, wittVariables, WittVector.coeff_mk]
    split_ifs with hi
    · exact (aeval_X (extTransferImage p n F) _).trans (extTransferImage_some p n F 2 i hi)
    · exact map_zero _
  have hg : ∀ i < n,
      (WittVector.map (extTransferHom p n F).toRingHom
        (wittVariables p (extDepth n) (PrimeFieldClosure p) none)).coeff i =
      (valueRelationWitt p n F ()).coeff i := by
    intro i hi
    simp only [WittVector.map_coeff, wittVariables, WittVector.coeff_mk, dite_eq_left hi]
    exact (aeval_X (extTransferImage p n F) _).trans (extTransferImage_none p n F i hi)
  calc extTransferHom p n F ((wittVarDiffExt p n).coeff j)
      = (WittVector.map (extTransferHom p n F).toRingHom (wittVarDiffExt p n)).coeff j :=
        (WittVector.map_coeff (extTransferHom p n F).toRingHom (wittVarDiffExt p n) j).symm
    _ = (wittVariables p (fun _ : Fin 3 => n) (PrimeFieldClosure p) 2 -
          WittVector.map (extTransferHom p n F).toRingHom
            (wittVariables p (extDepth n) (PrimeFieldClosure p) none)).coeff j := by
        rw [wittVarDiffExt, map_sub, hm]
    _ = (wittVariables p (fun _ : Fin 3 => n) (PrimeFieldClosure p) 2 -
          valueRelationWitt p n F ()).coeff j :=
        sub_coeff_eq_of_eq_lt _ _ _ hg hj
    _ = (wittEvalFormThree p n F).coeff j := by rw [valueRelationWitt_eq_sub, sub_sub_cancel]

variable {p n F}

theorem valueRelationWitt_coeff_mem_exactWeight (hW : WeightedWittCoeffBound) {d : ℕ}
    (hF : F.IsHomogeneous d) {j : ℕ} (hj : j < n) :
    (valueRelationWitt p n F ()).coeff j ∈
      exactWeight p (fun _ : Fin 3 => n) (PrimeFieldClosure p) (threeWeights 1 d)
        ((d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  have hD := hW p (Fin 2) (fun _ => d) n d j (X 0 - X 1) (X_sub_X_isWeightedHomogeneous d) hj
  rw [map_sub, aeval_X, aeval_X] at hD
  have h0 : WittVector.map (twoToThreeWithFormHom p n F).toRingHom
        (wittVariables p (constantDepth 2 n) (PrimeFieldClosure p) 0) =
      wittVariables p (fun _ : Fin 3 => n) (PrimeFieldClosure p) 2 := by
    ext1 i
    simp only [WittVector.map_coeff, wittVariables, WittVector.coeff_mk]
    split_ifs with hi
    · exact (aeval_X _ _).trans (ite_eq_left rfl)
    · exact map_zero _
  have h1 : ∀ i < n,
      (WittVector.map (twoToThreeWithFormHom p n F).toRingHom
        (wittVariables p (constantDepth 2 n) (PrimeFieldClosure p) 1)).coeff i =
      (wittEvalFormThree p n F).coeff i := by
    intro i hi
    simp only [WittVector.map_coeff, wittVariables, WittVector.coeff_mk, dite_eq_left hi]
    exact (aeval_X _ _).trans (ite_eq_right (by simp))
  have hr : (valueRelationWitt p n F ()).coeff j = twoToThreeWithFormHom p n F
      ((wittVariables p (constantDepth 2 n) (PrimeFieldClosure p) 0 -
        wittVariables p (constantDepth 2 n) (PrimeFieldClosure p) 1).coeff j) := by
    calc (valueRelationWitt p n F ()).coeff j
        = (wittVariables p (fun _ : Fin 3 => n) (PrimeFieldClosure p) 2 -
            wittEvalFormThree p n F).coeff j := by rw [valueRelationWitt_eq_sub]
      _ = (wittVariables p (fun _ : Fin 3 => n) (PrimeFieldClosure p) 2 -
            WittVector.map (twoToThreeWithFormHom p n F).toRingHom
              (wittVariables p (constantDepth 2 n) (PrimeFieldClosure p) 1)).coeff j :=
          (sub_coeff_eq_of_eq_lt _ _ _ h1 hj).symm
      _ = (WittVector.map (twoToThreeWithFormHom p n F).toRingHom
            (wittVariables p (constantDepth 2 n) (PrimeFieldClosure p) 0 -
              wittVariables p (constantDepth 2 n) (PrimeFieldClosure p) 1)).coeff j := by
          rw [map_sub, h0]
      _ = _ := WittVector.map_coeff _ _ _
  rw [hr, twoToThreeWithFormHom]
  refine aeval_mem_exactWeight _ (fun _ => (d : ℝ)) ?_ hD
  rintro ⟨⟨l, i⟩, hi⟩
  by_cases hl : l = 0
  · subst hl
    have h := X_pow_exactWeight (p := p) (K := PrimeFieldClosure p) (dep := fun _ : Fin 3 => n)
      (ω := threeWeights 1 d) ⟨(2, i), hi⟩ 1
    rw [pow_one, Nat.cast_one, one_mul, threeWeights_two] at h
    show (if (0 : Fin 2) = 0 then _ else _) ∈ _
    rw [ite_eq_left rfl]
    exact h
  · have hf := hW p (Fin 2) 1 n d i F hF hi
    have hw : ∀ k : Fin 2, threeWeights 1 d (Fin.castSucc k) = (((1 : Fin 2 → ℕ) k : ℕ) : ℝ) := by
      intro k
      fin_cases k <;> simp [threeWeights, Fin.ext_iff]
    have he := rename_mem_exactWeight (p := p) (K := PrimeFieldClosure p)
      (dep := fun _ : Fin 3 => n) (depthκ := constantDepth 2 n)
      (φ := Fin.castSucc) (ω := threeWeights 1 d) (fun _ => rfl) hw hf
    rw [mul_div_assoc] at he
    show (if l = 0 then _ else _) ∈ _
    rw [ite_eq_right hl, wittEvalFormThree, WittVector.map_coeff]
    exact he

theorem wittVarDiffExt_coeff_mem_exactWeight (hW : WeightedWittCoeffBound) (e : ℕ)
    {w : Option (Fin 3) → ℝ} (hm : w (some 2) = e) (hg : w none = e) {j : ℕ} (hj : j < n) :
    (wittVarDiffExt p n).coeff j ∈
      exactWeight p (extDepth n) (PrimeFieldClosure p) w
        ((e : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  have hD := hW p (Fin 2) (fun _ => e) n e j (X 0 - X 1) (X_sub_X_isWeightedHomogeneous e) hj
  rw [map_sub, aeval_X, aeval_X] at hD
  have hw : ∀ k : Fin 2, w (if k = 0 then some 2 else none) = (e : ℝ) := by
    intro k
    by_cases hk : k = 0
    · rw [ite_eq_left hk, hm]
    · rw [ite_eq_right hk, hg]
  have hmap : WittVector.map (embedDiffToExt p n).toRingHom (wittVarDiffTwo p n) =
      wittVarDiffExt p n := by
    (rw [wittVarDiffTwo, map_sub, embedDiffToExt, map_rename_variables, map_rename_variables]; rfl)
  rw [← hmap, WittVector.map_coeff]
  exact rename_mem_exactWeight (p := p) (K := PrimeFieldClosure p) (dep := extDepth n)
    (depthκ := constantDepth 2 n) (φ := fun i : Fin 2 => if i = 0 then some 2 else none)
    (ω := w) (c := fun _ => (e : ℝ)) (fun _ => rfl) hw hD

end Relation

end CoordinateTransferSetup

end EffectiveRothReading
